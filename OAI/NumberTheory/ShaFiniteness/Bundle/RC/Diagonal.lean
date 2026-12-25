-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.RankCircuits.Rich.Wealth

import OAI.NumberTheory.RankCircuits.Rich.Supply
import OAI.NumberTheory.RankCircuits.NSA.Saturation

/-!
# Saturation of closed standard-part conditions on cuts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.RC
open OAI.NumberTheory.RankCircuits NSA Growth HX
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : Sig G} {C : HX G κ}

private theorem array [C.FullStock] (X : C.Obj) (u : ℕ → X.Sub) :
    ∃ b : HFin horizonN → X.Sub, Legal b ∧ ∀ n, ∃ i, b i = u n := by
  have point (n : ℕ) : ∃ i : HFin horizonN, hval i = std n := by
    have h := horizonN_gt n
    (suffices q0 : ∀ (capture : ℕ), n < capture → ∃ (i : Fin capture), i.val = n from (by
        set_option backward.isDefEq.respectTransparency false in
        have q24 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (std n) _ (fun i => n) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ n) :); have q22 := (fun
          (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 horizonN q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ horizonN _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q5 :);
          have q21 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), n < q2 (q7.run i)) => have q17 := (fun (q9 : NSA.Obj.El (HFin horizonN)) (q10 : Reidx q7.stage) (q11 : (i : ShelfModel.Sample) → Fin (q2 (q7.run (q10.run i))))
          (q12 : Rep q10.stage q9 q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ horizonN _ (fun i => q2 (q7.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q7) q10) :);
          have q14 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin horizonN) _ q9 _ q11 q13 q12 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 horizonN q9) _ q14 :); (Transfer.tr_eq _ _ (hval q9) _ _ _ q15
          (@Transfer.tr_std q10.stage ℕ n) :) :); have q18 := (Transfer.tr_ex (HFin horizonN) _ (fun i => hval i = std n) (fun i i_1 => i_1.val = n) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q7))) q17 :); have q20 := (Transfer.finish _ _ q18 (fun (q19 : ShelfModel.Sample) => q0 _ (q8 q19)) :); (Transfer.doneBase q7.stage _ q20 :) :);
          (Transfer.dischargeProof _ _ _ h _ q6 q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q22 :)
        exact Transfer.doneClose _ _ q24); clear h; intro capture h)
    exact ⟨⟨_, h⟩, rfl⟩
  obtain ⟨i, _⟩ := point 0
  obtain ⟨r⟩ := stocked_sub (h := by exact fun I => plot_fun fun J r x a => legal_auto X J) (fun _ : HFin horizonN => X)
  choose a ha using fun n => r.surj i (u n)
  obtain ⟨g, hg⟩ := extend_seq a
  have hl := r.legal_get
  refine ⟨fun j => r.get i (g (hval j)), by exact fun I => plot_fun fun J r_1 x a => Plot.app (Plot.app (hl J) (legal_auto i J)) (Plot.app (legal_ieval_const g J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ)
                                              (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
                                              (fixed ℕ) Transfer.Prog.empty horizonN) J) ‹Plot x›))), fun n => ?_⟩
  obtain ⟨j, h⟩ := point n
  exact ⟨j, by dsimp only; rw [h, hg, ha]⟩

private theorem signs (x : ℝˢ) : x ≤ₐ[2] 0 ↔
    ∀ n : ℕ, 2^n * max x 0 < 1 := by
  simp [AlmostLE, Much, Grow, abs_of_nonneg (le_max_right x 0)]

/-- Countably many standard-part upper bounds of legal observables on cuts
can be met if they can be met finitely. -/
theorem diagonal [C.FullStock] (X : C.Obj) (f : ℕ → X.Sub → G.R)
    (hf : ∀ n, Legal (f n))
    (h : ∀ n, ∃ U, ∀ i ≤ n, f i U ≤ₐ[2] 0) :
    ∃ U, ∀ i, f i U ≤ₐ[2] 0 := by
  choose u hu using h
  obtain ⟨b, hb, beta⟩ := array X u
  choose g hg using fun i =>
    (show Legal (fun j => f i (b j)) by exact fun I => plot_fun fun J r x a => Plot.app (hf i J) (Plot.app (hb J) ‹Plot x›)).approxRes
  have comp i j : f i (b j) ≤ₐ[2] 0 ↔ g i j ≤ₐ[2] 0 := by
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
     let q5 := Tropic.Step.one q4
     let q6 := Scale.R.val (f i (b j))
     let q7 := ieval (g i) j - q6
     have q8 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q5 q7) (@Iff.refl _) (hg i j)
     let q10 := f i (b j) - 0
     let q11 := @max (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val q10) (@Scale.R.val G 0)
     let q12 := Tropic.Step.zero q4
     let q13 := Tropic.Op.sub q4 q11 q12
     have q14 := Tropic.Op.subRow q4 q11 (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q6 (@Scale.R.val G 0))
     let q15 := Tropic.Step.cost q4 2
     let q16 := @Tropic.Op.sub q4 q11 (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q6 (@Scale.R.val G 0))
     let q17 := ieval (g i) j - 0
     let q18 := max q17 0
     let q19 := Tropic.Op.sub q4 q18 q17
     let q20 := Tropic.Op.sub q4 q18 q12
     let q21 := @Tropic.Basis.mk q4 (nat_lit 25) (@Tropic.fork q4 (nat_lit 6) (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q15) (Tropic.fork q4 1 (fun h => q5) fun h => q7)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => q11) fun h => q6)
       (Tropic.fork q4 5 (fun h => q13) fun h => 2))) (@Tropic.fork q4 (nat_lit 10) (@Tropic.fork q4 (nat_lit 8) (@Tropic.fork q4 (nat_lit 7) (fun (h : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El
       (fixed ℝ)) _ q6 (@Scale.R.val G 0)) (fun h => q12)) (Tropic.fork q4 9 (fun h => q16) fun h => q17)) (Tropic.fork q4 12 (Tropic.fork q4 11 (fun h => ieval (g i) j) fun h => q19) (Tropic.fork q4 13 (fun h => q18) fun h => q20))))
     have q22 := Tropic.spot_intro q4 q21 7 (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q6 (@Scale.R.val G 0)) 25 rfl rfl
     have q23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q21 9 q16 25 rfl rfl) _ _ q22 _ _ (Tropic.spot_intro q4 q21 3 q11 25 rfl rfl) q14
     have q24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q21 5 q13 25 rfl rfl) _ _ (Tropic.spot_intro q4 q21 8 q12 25 rfl rfl) _ _ (Tropic.spot_intro q4 q21 3 q11 25 rfl rfl) (Tropic.Op.subRow q4 q11 q12)
     have q25 := Tropic.Lin.rzPlus _ _ _ q23 _ (Tropic.Lin.rzNeg _ _ _ q24)
     have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 7 _ 25 rfl rfl) q12 _ (@Tropic.spot_intro q4 _ 8 q12 25 rfl rfl) q6 _ (@Tropic.spot_intro q4 _ 4 q6 25 rfl rfl)
       (@Tropic.Op.subRow q4 q6 q12))) _ q25
     have q27 := Tropic.spot_intro q4 q21 11 (ieval (g i) j) 25 rfl rfl
     have q28 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q21 10 q17 25 rfl rfl) _ _ (Tropic.spot_intro q4 q21 8 q12 25 rfl rfl) _ _ q27 (Tropic.Op.subRow q4 (ieval (g i) j) q12)
     have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q21 _ (@Tropic.Lin.radd q4 q21 q19 _ (@Tropic.spot_intro q4 q21 12 q19 25 rfl rfl) q17 _ (Tropic.spot_intro q4 q21 10 q17 25 rfl rfl) q18 _
       (@Tropic.spot_intro q4 q21 13 q18 25 rfl rfl) (@Tropic.Op.subRow q4 q18 q17))) _ (@Tropic.Lin.rzNeg q4 q21 _ (@Tropic.Lin.radd q4 q21 q7 _ (@Tropic.spot_intro q4 q21 2 q7 25 rfl rfl) q6 _
       (@Tropic.spot_intro q4 q21 4 q6 25 rfl rfl) _ _ q27 (@Tropic.Op.subRow q4 _ q6)))
     have q30 := Tropic.Lin.rzPlus _ _ _ q26 _ (Tropic.Lin.rzPlus _ _ _ q28 _ q29)
     have q31 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q12)
     have q32 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q4 q21 8 q12 25 rfl rfl) q31
     have q34 := Tropic.Lin.ofGood _ _ false q11 true _ _ (Tropic.spot_intro q4 q21 8 q12 25 rfl rfl) rfl
     have q41 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q21 12 q19 25 rfl rfl) _ _ (Tropic.spot_intro q4 q21 10 q17 25 rfl rfl) _ _ (Tropic.spot_intro q4 q21 13 q18 25 rfl rfl) (Tropic.Op.subRow q4 q18 q17)
     have q42 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q21 2 q7 25 rfl rfl) _ _ (Tropic.spot_intro q4 q21 4 q6 25 rfl rfl) _ _ q27 (Tropic.Op.subRow q4 (ieval (g i) j) q6)
     have q43 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q21 _ (@Tropic.Lin.radd q4 q21 q20 _ (Tropic.spot_intro q4 q21 14 q20 25 rfl rfl) q12 _ (Tropic.spot_intro q4 q21 8 q12 25 rfl rfl) q18 _
       (Tropic.spot_intro q4 q21 13 q18 25 rfl rfl) (@Tropic.Op.subRow q4 q18 q12))) _ q42
     have q44 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q4 q21 _ (@Tropic.Lin.radd q4 q21 _ _ q22 q12 _ (Tropic.spot_intro q4 q21 8 q12 25 rfl rfl) q6 _ (@Tropic.spot_intro q4 q21 4 q6 25 rfl rfl) (@Tropic.Op.subRow q4 q6 q12)) _
       (@Tropic.Lin.rzPlus q4 q21 _ (@Tropic.Lin.rzNeg q4 q21 _ q23) _ (@Tropic.Lin.rzNeg q4 q21 _ q28))) _ (Tropic.Lin.rzPlus _ _ _ q41 _ q43)
     have q45 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro q4 q21 8 q12 25 rfl rfl) q31
     let q51 := Tropic.Step.two q4
     have q52 := Tropic.Lin.ofZero _ _ false q18 _ (@Tropic.Lin.rzNeg q4 q21 _ (@Tropic.Lin.radd q4 q21 q20 _ (Tropic.spot_intro q4 q21 14 q20 25 rfl rfl) q12 _ (Tropic.spot_intro q4 q21 8 q12 25 rfl rfl) q18 _
       (Tropic.spot_intro q4 q21 13 q18 25 rfl rfl) (@Tropic.Op.subRow q4 q18 q12)))
     have q53 := Tropic.Lin.ofGood _ _ false q18 false _ _ (Tropic.spot_intro q4 q21 8 q12 25 rfl rfl) rfl
     have q71 := Tropic.Op.maxX q4 (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q6 (@Scale.R.val G 0)) q12
     have q72 := Tropic.Lin.ofGood _ _ true q20 false _ _ (Tropic.spot_intro q4 q21 9 q16 25 rfl rfl) q71
     have q115 := Tropic.checked q4 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 14)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 25 13))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 14)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 13)) 1))) 25 rfl rfl
     have q149 := Tropic.checked q4 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))) 1))) 25 rfl rfl
     have q153 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q21 1 q5 25 rfl rfl)
     have q154 := Tropic.Mag.ofUnit _ _ q51 _ (Tropic.Mag.negUnit _ _ _ q153)
     have q158 := fun (q156 : Tropic.Good q4 false false q15) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q156)
     have q161 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q4 q21 6 2 25 rfl rfl) _ _ (Tropic.spot_intro q4 q21 1 q5 25 rfl rfl) _ _ (Tropic.Op.castRow q4 2)
     have q162 := Tropic.Lin.ofZero q4 q21 true 2 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 1)) 2))))
       (Tropic.Lin.rzNeg _ _ _ q161)
     have q165 := Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q4 2)
     have q167 := fun (q160 : ¬Tropic.Cmp q4 q51 2 q5) => have q163 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q21 1 q5 25 rfl rfl) q160 :); have q164 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 25 1))) q163 2 :); (Tropic.Lin.finish q4 q21 true 2 true (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.spot_intro q4 q21 6 2 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                      (Nat.pow 25 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 1)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1))) 2))
                                      (Tropic.Lin.plus _ _ _ _ _ q162 _ q164) 0 (@Tropic.checked q4 q21 _ 25 rfl rfl) q165 :)
     have q170 := fun (q168 : Tropic.Good q4 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q4 2) (Tropic.Step.of_zero _ _ true q168)
     have q171 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q21 6 2 25 rfl rfl) _ _ (Tropic.spot_intro q4 q21 1 q5 25 rfl rfl) (Classical.byContradiction q167) q170 (Tropic.Mag.rootMark q4 q51)
     have q177 := fun (q155 : ¬Tropic.Cmp q4 q51 q15 q5) => have q159 := (Tropic.Mag.weak _ _ _ q51 _ _ (Tropic.spot_intro q4 q21 0 q15 25 rfl rfl) _ _ (Tropic.spot_intro q4 q21 6 2 25 rfl rfl) (Tropic.Step.cost_ub _ _ q155) q158
       (Tropic.Mag.rootMark q4 q51) :); have q172 := (Tropic.Mag.plus _ _ _ _ q154 _ (Tropic.Mag.plus _ _ _ _ q159 _ q171) :); have q173 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q21 0 q15 25 rfl rfl) _ q172
       (@Tropic.checked q4 q21 _ 25 rfl rfl) :); have q174 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q4 q21 0 q15 25 rfl rfl) q173 :); have q175 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q51 _ q153) _ q174 :);
       have q176 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q21 1 q5 25 rfl rfl) _ _ (Tropic.spot_intro q4 q21 0 q15 25 rfl rfl) q155 (Tropic.Step.cmp_z _ _ _ _ q8) _ q175 (@Tropic.checked q4 q21 _ 25 rfl rfl) :);
       (Tropic.Mag.finish _ _ q176 :)
     have q178 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q21 0 q15 25 rfl rfl) _ _ (Tropic.spot_intro q4 q21 1 q5 25 rfl rfl) (Classical.byContradiction q177) q158 (Tropic.Mag.rootMark q4 q51)
     have q179 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q21 0 q15 25 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q154 _ q178) (@Tropic.checked q4 q21 _ 25 rfl rfl)
     have q182 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q21 _ (@Tropic.Lin.radd q4 q21 _ _ q22 q12 _ (Tropic.spot_intro q4 q21 8 q12 25 rfl rfl) q6 _ (Tropic.spot_intro q4 q21 4 q6 25 rfl rfl) (@Tropic.Op.subRow q4 q6 q12))) _ q23
     have q183 := Tropic.Lin.ofGood _ _ false q11 false _ _ (Tropic.spot_intro q4 q21 8 q12 25 rfl rfl) rfl
     have q184 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q11 _ q182) (Tropic.Pack.spot (Nat.pow 25 8)) q183
     have q202 := Tropic.Lin.ofGood _ _ false q6 false _ _ (Tropic.spot_intro q4 q21 8 q12 25 rfl rfl) rfl
     have q203 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 8)) q202 2
     have q204 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q21 _ q6 _ q26) _ q203
     have q213 := Tropic.Lin.ofGood _ _ true q13 false _ _ (Tropic.spot_intro q4 q21 12 q19 25 rfl rfl) (Tropic.Op.maxX q4 q17 q12)
     have q218 := Tropic.Op.maxY q4 (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q6 (@Scale.R.val G 0)) q12
     have q230 := Tropic.checked q4 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 25 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 25 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))))))) 25 rfl rfl
     have q232 := fun (q1 : ¬(AlmostLE 2 (f i (b j)) 0 ↔ AlmostLE 2 (ieval (g i) j) 0)) => have q91 := (fun (q39 : ¬Grow 2 1 (max q10 0)) => have q49 := (fun (q47 : Tropic.Cmp q4 2 q5 q11) => Iff.mp (@Iff.refl _) (@Iff.mpr _ _
       (@Iff.refl _) q39) (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q47) :); have q58 := (fun (q56 : ¬Tropic.Cmp q4 q51 q5 q18) => q1 (@Tropic.Op.iffPos _ _ (@Iff.mpr _ _ (@Iff.refl _) q39) (@Iff.mpr _ _ (@Iff.refl _) q56)) :);
       have q59 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q58) (Tropic.Step.cmp_z _ _ _ _ q8) :); have q61 := (fun (q50 : ¬Tropic.Cmp q4 q51 q18 q20) => have q54 := (Tropic.Lin.ofSmall _ _ false _ false _ _
       (Tropic.spot_intro q4 q21 14 q20 25 rfl rfl) q50 :); have q55 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 8)) q53 (Tropic.Pack.spot (Nat.pow 25 14)) q54 :); (Tropic.Lin.finish q4 q21 false q18 false (Tropic.Pack.spot
       (Nat.pow 25 13)) (Tropic.spot_intro q4 q21 13 q18 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 14)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 25 13))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 14)))) (Tropic.Lin.plus _ _ _ _ _ q52 _ q55) 0 (@Tropic.checked q4 q21 _ 25 rfl rfl) q59 :) :);
       have q62 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q61) q59 :); have q64 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q21 1 q5 25 rfl rfl) _ _ (Tropic.spot_intro q4 q21 13 q18 25 rfl rfl)
       (Classical.byContradiction q58) (Tropic.Step.cmp_z _ _ _ _ q8) (Tropic.Mag.twoMark q4 2) :); have q67 := (fun (q46 : Tropic.Promo q4 true q20 q11) => have q63 := (Tropic.Step.cmp_link _ q51 _ _
       (Tropic.Step.promo_cmp _ _ _ _ q46) q62 :); have q65 := (Tropic.Mag.plus _ _ _ _ q64 _ (@Tropic.Mag.plus q4 q21 _ _ (@Tropic.Mag.weak q4 q21 _ q51 q18 _ (Tropic.spot_intro q4 q21 13 q18 25 rfl rfl) q20 _
       (Tropic.spot_intro q4 q21 14 q20 25 rfl rfl) (Classical.byContradiction q61) q59 (Tropic.Mag.twoMark q4 2)) _ (@Tropic.Mag.weak q4 q21 _ q51 q20 _ (Tropic.spot_intro q4 q21 14 q20 25 rfl rfl) q11 _
       (Tropic.spot_intro q4 q21 3 q11 25 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q46) q62 (Tropic.Mag.twoMark q4 2))) :); have q66 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q21 3 q11 25 rfl rfl) _ _
       (Tropic.spot_intro q4 q21 1 q5 25 rfl rfl) q49 q63 _ q65 (@Tropic.checked q4 q21 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q66 :) :); have q68 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q21 3 q11 25 rfl rfl) q67 :);
       have q69 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 8)) q45 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))) q68 :); have q70 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q20 _ q44) _ q69 :);
       have q75 := (fun (q73 : ¬Tropic.Good q4 false false q19) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q61) q59 (Tropic.Op.maxComp q4 q17 q12 q73) :); have q76 := (Tropic.Step.of_zero _ _ true
       (Classical.byContradiction q75) :); have q77 := (Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro q4 q21 12 q19 25 rfl rfl) q76 :); have q84 := (fun (q81 : Tropic.Good q4 true true q20) => have q82 := (Tropic.Step.sign_zero _ q20
       (Tropic.Op.maxY q4 q17 q12) q81 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q61) q59 q82 :) :); have q86 := (fun (q40 : ¬Tropic.Promo q4 true q20 q7) => have q78 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
       (Tropic.spot_intro q4 q21 2 q7 25 rfl rfl) q40 :); have q79 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12))) q77 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))) q78 :);
       have q80 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 9)) q72 _ q79 :); (Tropic.Lin.finish q4 q21 true q20 true (Tropic.Pack.spot (Nat.pow 25 14)) (Tropic.spot_intro q4 q21 14 q20 25 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 12))
       (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 13)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 14)) (Tropic.Pack.spot (Nat.pow 25 8)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11)))))))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))))) (Tropic.Lin.plus _ _ _ _ _ q70 _ q80) 0 (@Tropic.checked q4 q21 _ 25 rfl rfl) q84 :) :); have q87 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q86) :);
       have q88 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q21 1 q5 25 rfl rfl) _ _ (Tropic.spot_intro q4 q21 13 q18 25 rfl rfl) (Classical.byContradiction q58) (Tropic.Step.cmp_z _ _ _ _ q8) (Tropic.Mag.twoMark q4
       (Scale.v G)) :); have q89 := (Tropic.Mag.plus _ _ _ _ q88 _ (@Tropic.Mag.plus q4 q21 _ _ (@Tropic.Mag.weak q4 q21 _ q51 q18 _ (Tropic.spot_intro q4 q21 13 q18 25 rfl rfl) q20 _ (Tropic.spot_intro q4 q21 14 q20 25 rfl rfl)
       (Classical.byContradiction q61) q59 (Tropic.Mag.twoMark q4 (Scale.v G))) _ (@Tropic.Mag.weak q4 q21 _ q51 q20 _ (Tropic.spot_intro q4 q21 14 q20 25 rfl rfl) q7 _ (Tropic.spot_intro q4 q21 2 q7 25 rfl rfl) q87 q62
       (Tropic.Mag.twoMark q4 (Scale.v G)))) :); have q90 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q21 2 q7 25 rfl rfl) _ _ (Tropic.spot_intro q4 q21 1 q5 25 rfl rfl) q8 (Tropic.Step.cmp_link _ q51 _ _ q87 q62) _ q89
       (@Tropic.checked q4 q21 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q90 :) :); have q92 := (@Iff.mp _ (Tropic.Cmp q4 2 q5 q11) (@RTrop.grow G _ _ _) (Classical.byContradiction q91) :); have q93 := (Tropic.Step.cmp_link _ _ _ _ q92
       (Tropic.Step.cmp_z _ _ _ _ q8) :); have q95 := (fun (q33 : ¬Tropic.Good q4 false false q16) => have q35 := (Tropic.Op.maxComp q4 (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q6
       (@Scale.R.val G 0)) q12 q33 :); have q36 := (Tropic.Lin.ofGood _ _ false q11 true _ _ (Tropic.spot_intro q4 q21 5 q13 25 rfl rfl) q35 :); have q37 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))) q34
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))) q36 :); have q38 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q21 _ q11 _ q24) _ q37 :); (Tropic.Lin.finish q4 q21 false q11 true (Tropic.Pack.spot (Nat.pow 25 3))
       (Tropic.spot_intro q4 q21 3 q11 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))))) q38 0 (@Tropic.checked q4 q21 _ 25 rfl rfl) q93 :) :); have q96 := (Tropic.Step.of_zero _ _ true
       (Classical.byContradiction q95) :); have q97 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q4 q21 9 q16 25 rfl rfl) q96 :); have q98 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 8)) q32 (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 25 9))) q97 :); have q99 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q30) _ q98 :); have q141 := (fun (q102 : ¬Grow 2 1 (max q10 0)) => have q107 := (fun
       (q105 : Tropic.Cmp q4 2 q5 q11) => Iff.mp (@Iff.refl _) q102 (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q105) :); have q111 := (fun (q109 : ¬Tropic.Cmp q4 q51 q5 q18) => q1 (@Tropic.Op.iffPos _ _ q102 (@Iff.mpr _ _ (@Iff.refl _) q109)) :);
       have q112 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q111) (Tropic.Step.cmp_z _ _ _ _ q8) :); have q117 := (fun (q108 : ¬Tropic.Cmp q4 q51 q18 q20) => have q113 := (Tropic.Lin.ofSmall _ _ false _ false _ _
       (Tropic.spot_intro q4 q21 14 q20 25 rfl rfl) q108 :); have q114 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 8)) q53 (Tropic.Pack.spot (Nat.pow 25 14)) q113 :); (Tropic.Lin.finish q4 q21 false q18 false (Tropic.Pack.spot
       (Nat.pow 25 13)) (Tropic.spot_intro q4 q21 13 q18 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 14)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 25 13))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 14)))) (Tropic.Lin.plus _ _ _ _ _ q52 _ q114) 0 q115 q112 :) :); have q118 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q117) q112 :); have q121 := (fun (q104 : Tropic.Promo q4 true q20 q11) => have q119 := (Tropic.Step.cmp_link _ q51 _ _ (Tropic.Step.promo_cmp _ _ _ _ q104) q118 :);
       have q120 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q21 3 q11 25 rfl rfl) _ _ (Tropic.spot_intro q4 q21 1 q5 25 rfl rfl) q107 q119 _ (@Tropic.Mag.plus q4 q21 _ _ (@Tropic.Mag.weak q4 q21 _ q51 q5 _
       (Tropic.spot_intro q4 q21 1 q5 25 rfl rfl) q18 _ (Tropic.spot_intro q4 q21 13 q18 25 rfl rfl) (Classical.byContradiction q111) (Tropic.Step.cmp_z _ _ _ _ q8) (Tropic.Mag.twoMark q4 2)) _ (@Tropic.Mag.plus q4 q21 _ _
       (@Tropic.Mag.weak q4 q21 _ q51 q18 _ (Tropic.spot_intro q4 q21 13 q18 25 rfl rfl) q20 _ (Tropic.spot_intro q4 q21 14 q20 25 rfl rfl) (Classical.byContradiction q117) q112 (Tropic.Mag.twoMark q4 2)) _
       (@Tropic.Mag.weak q4 q21 _ q51 q20 _ (Tropic.spot_intro q4 q21 14 q20 25 rfl rfl) q11 _ (Tropic.spot_intro q4 q21 3 q11 25 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q104) q118 (Tropic.Mag.twoMark q4 2))))
       (@Tropic.checked q4 q21 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q120 :) :); have q122 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q21 3 q11 25 rfl rfl) q121 :); have q123 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
       (Nat.pow 25 8)) q45 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))) q122 :); have q124 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q20 _ q44) _ q123 :); have q127 := (fun (q125 : ¬Tropic.Good q4 false false q19) =>
       Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q117) q112 (Tropic.Op.maxComp q4 q17 q12 q125) :); have q128 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q127) :);
       have q129 := (Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro q4 q21 12 q19 25 rfl rfl) q128 :); have q136 := (fun (q133 : Tropic.Good q4 true true q20) => have q134 := (Tropic.Step.sign_zero _ q20
       (Tropic.Op.maxY q4 q17 q12) q133 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q117) q112 q134 :) :); have q138 := (fun (q103 : ¬Tropic.Promo q4 true q20 q7) => have q130 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
       (Tropic.spot_intro q4 q21 2 q7 25 rfl rfl) q103 :); have q131 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12))) q129 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))) q130 :);
       have q132 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 9)) q72 _ q131 :); (Tropic.Lin.finish q4 q21 true q20 true (Tropic.Pack.spot (Nat.pow 25 14)) (Tropic.spot_intro q4 q21 14 q20 25 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 12))
       (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 13)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 14)) (Tropic.Pack.spot (Nat.pow 25 8)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11)))))))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))))) (Tropic.Lin.plus _ _ _ _ _ q124 _ q132) 0 (@Tropic.checked q4 q21 _ 25 rfl rfl) q136 :) :); have q139 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q138) :);
       have q140 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q21 2 q7 25 rfl rfl) _ _ (Tropic.spot_intro q4 q21 1 q5 25 rfl rfl) q8 (Tropic.Step.cmp_link _ q51 _ _ q139 q118) _ (@Tropic.Mag.plus q4 q21 _ _
       (@Tropic.Mag.weak q4 q21 _ q51 q5 _ (Tropic.spot_intro q4 q21 1 q5 25 rfl rfl) q18 _ (Tropic.spot_intro q4 q21 13 q18 25 rfl rfl) (Classical.byContradiction q111) (Tropic.Step.cmp_z _ _ _ _ q8) (Tropic.Mag.twoMark q4 (Scale.v G))) _
       (@Tropic.Mag.plus q4 q21 _ _ (@Tropic.Mag.weak q4 q21 _ q51 q18 _ (Tropic.spot_intro q4 q21 13 q18 25 rfl rfl) q20 _ (Tropic.spot_intro q4 q21 14 q20 25 rfl rfl) (Classical.byContradiction q117) q112 (Tropic.Mag.twoMark q4
       (Scale.v G))) _ (@Tropic.Mag.weak q4 q21 _ q51 q20 _ (Tropic.spot_intro q4 q21 14 q20 25 rfl rfl) q7 _ (Tropic.spot_intro q4 q21 2 q7 25 rfl rfl) q139 q118 (Tropic.Mag.twoMark q4 (Scale.v G)))))
       (@Tropic.checked q4 q21 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q140 :) :); have q143 := (fun (q101 : ¬¬Grow 2 1 q18) => have q142 := (Tropic.Op.iffNeg (AlmostLE 2 (f i (b j)) 0) (AlmostLE 2 (ieval (g i) j) 0) q141 q101 :);
       (q1 q142 :) :); have q144 := (@Iff.mp _ (¬Tropic.Cmp q4 q51 q5 q18) (@Iff.refl _) (Classical.byContradiction q143) :); have q151 := (fun (q145 : Tropic.Good q4 false false q13) =>
       have q146 := (Tropic.Lin.ofGood _ _ false q11 true _ _ (Tropic.spot_intro q4 q21 5 q13 25 rfl rfl) q145 :); have q147 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))) q34 (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 25 5))) q146 :); have q148 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q21 _ q11 _ q24) _ q147 :); (Tropic.Lin.finish q4 q21 false q11 true (Tropic.Pack.spot (Nat.pow 25 3))
       (Tropic.spot_intro q4 q21 3 q11 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))))) q148 0 q149 q93 :) :); have q180 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q4 q21 1 q5 25 rfl rfl) _ _ (Tropic.spot_intro q4 q21 3 q11 25 rfl rfl) q92 (Tropic.Step.cmp_z _ _ _ _ q8) q179 :); have q188 := (fun (q186 : Tropic.Cmp q4 q51 q11 q16) => Tropic.Step.cmp_link _ _ _ _ q186 q93
       (Classical.byContradiction q95) :); have q189 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q21 9 q16 25 rfl rfl) q188 :); have q192 := (fun (q181 : ¬Tropic.Cmp q4 q51 q11 q6) =>
       have q185 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q21 4 q6 25 rfl rfl) q181 :); have q190 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))) q185 (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 25 9))) q189 :); (Tropic.Lin.finish q4 q21 false q11 true (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.spot_intro q4 q21 3 q11 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))))) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 25 9))))) (Tropic.Lin.plus _ _ _ _ _ q184 _ q190) 0 (@Tropic.checked q4 q21 _ 25 rfl rfl) q93 :) :); have q193 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q21 3 q11 25 rfl rfl) _ _
       (Tropic.spot_intro q4 q21 4 q6 25 rfl rfl) (Classical.byContradiction q192) q93 (Tropic.Mag.rootMark q4 q51) :); have q196 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q192) q93 :); have q198 := (fun
       (q195 : Tropic.Cmp q4 q51 q6 q16) => Tropic.Step.cmp_link _ _ _ _ q195 q196 (Classical.byContradiction q95) :); have q199 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q21 9 q16 25 rfl rfl) q198 :);
       have q206 := (fun (q194 : ¬Tropic.Cmp q4 q51 q6 q13) => have q200 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q21 5 q13 25 rfl rfl) q194 :); have q201 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 25 9))) q199 (Tropic.Pack.spot (Nat.pow 25 5)) q200 :); (Tropic.Lin.finish q4 q21 false q6 false (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.spot_intro q4 q21 4 q6 25 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 8)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 25 9))) (Tropic.Pack.spot (Nat.pow 25 5)))) (Tropic.Lin.plus _ _ _ _ _ q204 _ q201) 0 (@Tropic.checked q4 q21 _ 25 rfl rfl) q196 :) :); have q207 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q21 4 q6 25 rfl rfl) _ _
       (Tropic.spot_intro q4 q21 5 q13 25 rfl rfl) (Classical.byContradiction q206) q196 (Tropic.Mag.rootMark q4 q51) :); have q211 := (fun (q100 : Tropic.Promo q4 true q13 q18) => have q152 := (Tropic.Step.cmp_link _ q51 _ _
       (Tropic.Step.promo_cmp _ _ _ _ q100) q151 :); have q208 := (Tropic.Mag.weak _ _ _ q51 _ _ (Tropic.spot_intro q4 q21 5 q13 25 rfl rfl) _ _ (Tropic.spot_intro q4 q21 13 q18 25 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q100) q151
       (Tropic.Mag.rootMark q4 q51) :); have q209 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q180 _ q193) _ (Tropic.Mag.plus _ _ _ _ q207 _ q208) :); have q210 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q4 q21 13 q18 25 rfl rfl) _ _ (Tropic.spot_intro q4 q21 1 q5 25 rfl rfl) q144 q152 _ q209 (@Tropic.checked q4 q21 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q210 :) :); have q212 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
       (Tropic.spot_intro q4 q21 13 q18 25 rfl rfl) q211 :); have q223 := (fun (q217 : Tropic.Good q4 true true q13) => have q219 := (Tropic.Lin.ofGood _ _ false q11 true _ _ (Tropic.spot_intro q4 q21 5 q13 25 rfl rfl)
       (Tropic.Step.sign_zero _ q13 q218 q217) :); have q220 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))) q34 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))) q219 :);
       have q221 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q21 _ q11 _ q24) _ q220 :); (Tropic.Lin.finish q4 q21 false q11 true (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.spot_intro q4 q21 3 q11 25 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))))) q221 0 q149 q93 :) :); have q225 := (fun (q9 : ¬Tropic.Promo q4 false q13 q7) => have q214 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q21 2 q7 25 rfl rfl) q9 :);
       have q215 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 12)) q213 (Tropic.Pack.spot (Nat.pow 25 2)) q214 :); have q216 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 13))) q212 _ q215 :);
       (Tropic.Lin.finish q4 q21 true q13 true (Tropic.Pack.spot (Nat.pow 25 5)) (@Tropic.spot_intro q4 _ 5 q13 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9))
       (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 25 3))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 12)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 13))))) (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 25 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 13))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 12)) (Tropic.Pack.spot (Nat.pow 25 2)))))
       (Tropic.Lin.plus _ _ _ _ _ q99 _ q216) 0 (@Tropic.checked q4 q21 _ 25 rfl rfl) q223 :) :); have q226 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q225) :); have q227 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q4 q21 1 q5 25 rfl rfl) _ _ (Tropic.spot_intro q4 q21 3 q11 25 rfl rfl) q92 (Tropic.Step.cmp_z _ _ _ _ q8) (@Tropic.Mag.forceMark q4 q21 _ _ _ (Tropic.spot_intro q4 q21 0 q15 25 rfl rfl) _
       (@Tropic.Mag.plus q4 q21 _ _ (@Tropic.Mag.ofUnit q4 q21 _ _ (Tropic.Mag.negUnit _ _ _ q153)) _ (@Tropic.Mag.weak q4 q21 _ q51 q15 _ (Tropic.spot_intro q4 q21 0 q15 25 rfl rfl) q5 _ (Tropic.spot_intro q4 q21 1 q5 25 rfl rfl)
       (Classical.byContradiction q177) q158 (Tropic.Mag.twoMark q4 (Scale.v G)))) (@Tropic.checked q4 q21 _ 25 rfl rfl)) :); have q228 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q21 3 q11 25 rfl rfl) _ _
       (Tropic.spot_intro q4 q21 4 q6 25 rfl rfl) (Classical.byContradiction q192) q93 (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q229 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q227 _ q228) _ (@Tropic.Mag.plus q4 q21 _ _
       (@Tropic.Mag.weak q4 q21 _ q51 q6 _ (Tropic.spot_intro q4 q21 4 q6 25 rfl rfl) q13 _ (Tropic.spot_intro q4 q21 5 q13 25 rfl rfl) (Classical.byContradiction q206) q196 (Tropic.Mag.twoMark q4 (Scale.v G))) _
       (@Tropic.Mag.weak q4 q21 _ q51 q13 _ (Tropic.spot_intro q4 q21 5 q13 25 rfl rfl) q7 _ (Tropic.spot_intro q4 q21 2 q7 25 rfl rfl) q226 q151 (Tropic.Mag.twoMark q4 (Scale.v G)))) :); have q231 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q4 q21 2 q7 25 rfl rfl) _ _ (Tropic.spot_intro q4 q21 1 q5 25 rfl rfl) q8 (Tropic.Step.cmp_link _ q51 _ _ q226 q151) _ q229 q230 :); (Tropic.Mag.finish _ _ q231 :)
     exact Classical.byContradiction q232)
  obtain ⟨j, hj⟩ := saturation (fun n j =>
      2 ^ n.unpair.2 * max (g n.unpair.1 j) 0 < 1)
    (fun n => by exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ρ.1.2 < ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
      (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ =>
      ℝ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty (2 ^ (Nat.unpair n).2)) J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => max ρ.1.2 ρ.2) (Transfer.Prog.plot_push
      ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Plot.app (legal_ieval_const (g (Nat.unpair n).1) J) ‹Plot x›)) (legal_auto 0 J)))))) (legal_auto 1 J)))
    (fun n => by
      obtain ⟨j, hj⟩ := beta n
      exact ⟨j, fun k hkn => (signs _).mp ((comp _ _).mp
        (by rw [hj]; exact hu n _ ((Nat.unpair_left_le k).trans hkn))) _⟩)
  exact ⟨b j, fun i => (comp _ _).mpr ((signs _).mpr (fun n => by
    simpa using hj (i.pair n)))⟩

end OAI.NumberTheory.ShaFiniteness.RC
