-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.RankCircuits.Igneous.Job
public import OAI.NumberTheory.RankCircuits.Igneous.Rack

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous
open NSA Growth ScaleSeq

namespace Rack

variable {E : EC.Env}
variable (r : Rack) (u : EC.Job E)

/-- Step exponent. Clamp so all relevant products fit by construction. -/
def stride := if 12 * r.levels * r.width^8 ≤ u.k then r.width^8 else 0

def step := E.ℓ ^ (r.stride u)

def cut (i : r.Level) := (r.step u) ^ (12 * i.val)

def height (i : r.Level) := u.k - 12 * i.val * r.stride u

def side (i : r.Level) := E.ℓ ^ r.height u i

theorem stride_le : 12 * r.levels * r.stride u ≤ u.k := by
  unfold stride
  split
  · assumption
  · simp

theorem stride_le' (i : r.Level) : 12 * i.val * r.stride u ≤ u.k :=
  (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ i.isLt.le)).trans (r.stride_le u)

theorem cut_pow (i : r.Level) : r.cut u i = E.ℓ ^ (12 * i.val * r.stride u) := by
  rw [cut, step, ← pow_mul, mul_comm]

theorem side_cut (i : r.Level) : r.side u i * r.cut u i = u.d := by
  rw [side, height, cut_pow, ← pow_add, Nat.sub_add_cancel (r.stride_le' u i)]
  rfl

instance : NeZero (r.step u) := ⟨(pow_pos E.ell.prop.pos _).ne'⟩
instance (i : r.Level) : NeZero (r.side u i) := ⟨(pow_pos E.ell.prop.pos _).ne'⟩
instance (i : r.Level) : NeZero (r.cut u i) := by unfold cut; infer_instance

end Rack

variable (E : EC.Env)

def strideN : ℕˢ :=
  Transfer.Prog.read ((_ : (_ : PUnit.{1}) × Rack) × EC.Job E) (fun ρ => ℕ) (fun ρ => Rack.stride (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Rack) (fun ρ => EC.Job E) (fixed (EC.Job E))
    (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty rack) (job E)) (fixed ℕ) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q13 := fun (q1 : ShelfModel.Stage) => have q11 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q9 := (fun (q4 : ShelfModel.Sample → EC.Job E) (q5 : Rep q1 (job E) q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ (job E) _ q4 q6 q5 :);
         have q8 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Rack.stride ρ.1.2 ρ.2) _ (fixed ℕ) _ q7 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type
         (EC.Job E)) q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q11 :)
       exact Transfer.doneClose _ _ q13))

def stride : ℝˢ := strideN E

theorem stride_cast :
    (strideN E : ℝˢ) = stride E := rfl

def stepN : ℕˢ :=
  Transfer.Prog.read ((_ : (_ : PUnit.{1}) × Rack) × EC.Job E) (fun ρ => ℕ) (fun ρ => Rack.step (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Rack) (fun ρ => EC.Job E) (fixed (EC.Job E))
    (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty rack) (job E)) (fixed ℕ) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q13 := fun (q1 : ShelfModel.Stage) => have q11 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q9 := (fun (q4 : ShelfModel.Sample → EC.Job E) (q5 : Rep q1 (job E) q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ (job E) _ q4 q6 q5 :);
         have q8 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Rack.step ρ.1.2 ρ.2) _ (fixed ℕ) _ q7 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type
         (EC.Job E)) q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q11 :)
       exact Transfer.doneClose _ _ q13))

def step : ℝˢ := stepN E

theorem step_cast :
    (stepN E : ℝˢ) = step E := rfl

def cutN (i : Level) : ℕˢ :=
  Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Rack) × EC.Job E) × Fin (delta% (delta% ρ.1).2).levels) (fun ρ => ℕ) (fun ρ => Rack.cut (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push
    ((_ : (_ : PUnit.{1}) × Rack) × EC.Job E) (fun ρ => Fin (delta% (delta% ρ.1).2).levels) Level (Transfer.Prog.push ((_ : PUnit.{1}) × Rack) (fun ρ => EC.Job E) (fixed (EC.Job E)) (Transfer.Prog.push PUnit.{1} (fun ρ => Rack)
    (fixed Rack) Transfer.Prog.empty rack) (job E)) i) (fixed ℕ) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q22 := fun (q1 : ShelfModel.Stage) => have q20 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _ levelCount._proof_1 _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ levelCount _ (fun i => (q2 i).levels)
         (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q8 :); have q18 := (fun (q4 : ShelfModel.Sample → EC.Job E) (q5 : Rep q1 (job E) q4) => have q17 := (fun (q10 : Reidx q1)
         (q11 : (i : ShelfModel.Sample) → Fin (q2 (q10.run i)).levels) (q12 : Rep q10.stage i q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ (fun i => q2 (q10.run i))
         (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q3 q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ (job E) _ (fun i => q4 (q10.run i)) q13 (Rep.reidx q5 q10) :);
         have q15 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.2.levels) Level _ i _ q11 q14 q12 :); have q16 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Rack.cut ρ.1.1.2 ρ.1.2 ρ.2) _ (fixed ℕ) _ q15
         (@Transfer.tr_std q10.stage Type ℕ) :); (Transfer.doneBase q10.stage _ q16 :) :); (Transfer.discharge _ _ Level _ _ q9 q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (EC.Job E)) q18 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q20 :)
       exact Transfer.doneClose _ _ q22))

def cut (i : Level) : ℝˢ := cutN E i

theorem cut_cast (i : Level) :
    (cutN E i : ℝˢ) = cut E i := rfl

def sideN (i : Level) : ℕˢ :=
  Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Rack) × EC.Job E) × Fin (delta% (delta% ρ.1).2).levels) (fun ρ => ℕ) (fun ρ => Rack.side (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push
    ((_ : (_ : PUnit.{1}) × Rack) × EC.Job E) (fun ρ => Fin (delta% (delta% ρ.1).2).levels) Level (Transfer.Prog.push ((_ : PUnit.{1}) × Rack) (fun ρ => EC.Job E) (fixed (EC.Job E)) (Transfer.Prog.push PUnit.{1} (fun ρ => Rack)
    (fixed Rack) Transfer.Prog.empty rack) (job E)) i) (fixed ℕ) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q22 := fun (q1 : ShelfModel.Stage) => have q20 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _ levelCount._proof_1 _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ levelCount _ (fun i => (q2 i).levels)
         (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q8 :); have q18 := (fun (q4 : ShelfModel.Sample → EC.Job E) (q5 : Rep q1 (job E) q4) => have q17 := (fun (q10 : Reidx q1)
         (q11 : (i : ShelfModel.Sample) → Fin (q2 (q10.run i)).levels) (q12 : Rep q10.stage i q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ (fun i => q2 (q10.run i))
         (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q3 q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ (job E) _ (fun i => q4 (q10.run i)) q13 (Rep.reidx q5 q10) :);
         have q15 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.2.levels) Level _ i _ q11 q14 q12 :); have q16 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Rack.side ρ.1.1.2 ρ.1.2 ρ.2) _ (fixed ℕ) _ q15
         (@Transfer.tr_std q10.stage Type ℕ) :); (Transfer.doneBase q10.stage _ q16 :) :); (Transfer.discharge _ _ Level _ _ q9 q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (EC.Job E)) q18 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q20 :)
       exact Transfer.doneClose _ _ q22))

def side (i : Level) : ℝˢ := sideN E i

theorem side_cast (i : Level) :
    (sideN E i : ℝˢ) = side E i := rfl

def heightN (i : Level) : ℕˢ :=
  Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Rack) × EC.Job E) × Fin (delta% (delta% ρ.1).2).levels) (fun ρ => ℕ) (fun ρ => Rack.height (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push
    ((_ : (_ : PUnit.{1}) × Rack) × EC.Job E) (fun ρ => Fin (delta% (delta% ρ.1).2).levels) Level (Transfer.Prog.push ((_ : PUnit.{1}) × Rack) (fun ρ => EC.Job E) (fixed (EC.Job E)) (Transfer.Prog.push PUnit.{1} (fun ρ => Rack)
    (fixed Rack) Transfer.Prog.empty rack) (job E)) i) (fixed ℕ) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q22 := fun (q1 : ShelfModel.Stage) => have q20 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _ levelCount._proof_1 _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ levelCount _ (fun i => (q2 i).levels)
         (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q8 :); have q18 := (fun (q4 : ShelfModel.Sample → EC.Job E) (q5 : Rep q1 (job E) q4) => have q17 := (fun (q10 : Reidx q1)
         (q11 : (i : ShelfModel.Sample) → Fin (q2 (q10.run i)).levels) (q12 : Rep q10.stage i q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ (fun i => q2 (q10.run i))
         (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q3 q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ (job E) _ (fun i => q4 (q10.run i)) q13 (Rep.reidx q5 q10) :);
         have q15 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.2.levels) Level _ i _ q11 q14 q12 :); have q16 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Rack.height ρ.1.1.2 ρ.1.2 ρ.2) _ (fixed ℕ) _ q15
         (@Transfer.tr_std q10.stage Type ℕ) :); (Transfer.doneBase q10.stage _ q16 :) :); (Transfer.discharge _ _ Level _ _ q9 q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (EC.Job E)) q18 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q20 :)
       exact Transfer.doneClose _ _ q22))

def height (i : Level) : ℝˢ := heightN E i

theorem height_cast (i : Level) :
    (heightN E i : ℝˢ) = height E i := rfl

def level (i : Level) : ℝˢ := hval i

set_option maxHeartbeats 4000000 in
theorem strideN_eq : strideN E = widthCount ^ 8 := by
  have h :
      12 * (levelCount : ℝˢ) * (widthCount : ℝˢ)^8 ≤ (depthN E : ℝˢ) := by (set_option backward.isDefEq.respectTransparency false in
                                                                            have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 10)
                                                                            let q3 : (Hy ℝ) := 12 * hnatCast levelCount
                                                                            let q4 : (Hy ℝ) := hnatCast widthCount
                                                                            let q5 := q3 * q4 ^ 8
                                                                            have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                            let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                                                            have q10 := fun (q6 : Tropic.Good q8 false false (Tropic.Step.one q8)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q6)
                                                                            let q11 := Q 0
                                                                            let q12 := J ^ 8
                                                                            let q13 : (Tropic.Basis q8) := { base := 32839, env := Tropic.fork q8 7 (Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => Tropic.Step.one q8) fun h =>
                                                                                                               Q 200) (Tropic.fork q8 2 (fun h => q4) fun h => q4 ^ 8)) (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q3) fun h => q5)
                                                                                                               (Tropic.fork q8 6 (fun h => q11) fun h => U ^ 1024))) (Tropic.fork q8 11 (Tropic.fork q8 9 (Tropic.fork q8 8 (fun h => q12)
                                                                              fun h => Tropic.Step.cost q8 q11) (Tropic.fork q8 10 (fun h => Tropic.Op.sub q8 q5 (hnatCast (depthN E))) fun h => hnatCast (depthN E))) (Tropic.fork q8 13
                                                                              (Tropic.fork q8 12 (fun h => Tropic.Op.sub q8 (hnatCast (depthN E)) q12) fun h => hnatCast levelCount) (Tropic.fork q8 14 (fun h => Tropic.Op.sub q8
                                                                              (hnatCast levelCount) (Q 200)) fun h => Tropic.Op.sub q8 q4 (U ^ 1024)))) }
                                                                            have q14 := Tropic.spot_intro q8 q13 0 (Tropic.Step.one q8) 32839 rfl rfl
                                                                            have q15 := Tropic.Mag.ofUnit _ _ q11 _ (Tropic.Mag.ofOne _ _ _ q14)
                                                                            have q16 := Tropic.spot_intro q8 q13 3 (q4 ^ 8) 32839 rfl rfl
                                                                            have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q13 _ (@Tropic.Lin.radd q8 q13 _ _ (@Tropic.spot_intro q8 q13 10 _ 32839 rfl rfl) _ _
                                                                              (@Tropic.spot_intro q8 q13 11 _ 32839 rfl rfl) q5 _ (@Tropic.spot_intro q8 q13 5 q5 32839 rfl rfl) (@Tropic.Op.subRow q8 q5 _))) _ (@Tropic.Lin.rzNeg q8 q13 _
                                                                              (@Tropic.Lin.radd q8 q13 _ _ (@Tropic.spot_intro q8 q13 12 _ 32839 rfl rfl) q12 _ (Tropic.spot_intro q8 q13 8 q12 32839 rfl rfl) _ _
                                                                              (@Tropic.spot_intro q8 q13 11 _ 32839 rfl rfl) (@Tropic.Op.subRow q8 _ q12)))
                                                                            have q26 := Tropic.spot_intro q8 q13 12 (Tropic.Op.sub q8 (hnatCast (depthN E)) q12) 32839 rfl rfl
                                                                            have q27 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q8 _ q12) (@depthN_cast E))
                                                                            have q30 := Q_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 200 rfl)
                                                                            have q31 := @Iff.mp _ (¬Tropic.Cmp q8 q11 (Q 200) (Tropic.Step.one q8)) (@Iff.refl _) q30
                                                                            have q34 := fun (q29 : Tropic.Good q8 true true q12) => have q32 := (Tropic.Step.sign_zero _ _ (Tropic.Step.pow_even q8 (Q 200) q12 4 rfl) q29 :);
                                                                              have q33 := (@Iff.mp (Tropic.Good q8 false false q12) (Tropic.Good q8 false false (Q 200)) (Tropic.Step.pow_zero_link q8 (Q 200) q12 7 rfl) q32 :);
                                                                              (Tropic.Step.cmp_z _ _ _ _ q31 q33 :)
                                                                            have q40 := fun (q38 : Tropic.Good q8 false false q12) => Tropic.Step.cmp_z _ _ _ _ q31 (@Iff.mp _ _ (Tropic.Step.pow_zero_link q8 (Q 200) q12 7 rfl) q38)
                                                                            let q42 := Tropic.Step.two q8
                                                                            have q45 := Tropic.Mag.times q8 q13 q11 (Tropic.Pack.spot (Nat.pow 32839 0)) q15 7
                                                                            have q47 := Tropic.spot_intro q8 q13 7 (U ^ 1024) 32839 rfl rfl
                                                                            have q50 := fun (q48 : Tropic.Good q8 false false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q8 true true q11) (Tropic.Op.ltNot q8 (Tropic.Step.zero q8) q11)
                                                                              (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q8 q11 true q48)
                                                                            have q51 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q8 q13 6 q11 32839 rfl rfl) _ _ q47 _ rfl q50
                                                                            have q52 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q11 _ q51) 8
                                                                            have q53 := Tropic.Mag.ofUnit _ _ q11 _ (@Tropic.Mag.negUnit q8 q13 _ (@Tropic.Mag.ofPow q8 q13 _ _ (@Tropic.spot_intro q8 q13 1 _ 32839 rfl rfl) q12 _
                                                                              (Tropic.spot_intro q8 q13 8 q12 32839 rfl rfl) 8 rfl (@Tropic.Step.cmp_z q8 q11 _ _ q31)))
                                                                            have q56 := Tropic.spot_intro q8 q13 9 (Tropic.Step.cost q8 q11) 32839 rfl rfl
                                                                            have q57 := Tropic.Mag.marked _ _ _ _ _ q56 (Tropic.Mag.rootMark q8 q11)
                                                                            have q58 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q8 q13 q11 _ (@Tropic.Mag.weak q8 q13 q11 q42 q11 _ (Tropic.spot_intro q8 q13 6 q11 32839 rfl rfl) _ _ q56
                                                                              (@Tropic.Step.cost_lb q8 q11) q50 (@Tropic.Mag.twoMark q8 q11)) 8192) _ (@Tropic.Mag.times q8 q13 q11 _ (@Tropic.Mag.strong q8 q13 q11 q11 _ _ q14 _ _
                                                                              (@Tropic.spot_intro q8 q13 1 _ 32839 rfl rfl) q31 q10) 6)
                                                                            have q59 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q57 8192) _ q58
                                                                            have q62 := Tropic.spot_intro q8 q13 13 (hnatCast levelCount) 32839 rfl rfl
                                                                            have q63 := Tropic.Op.scaleMul q8 12 (hnatCast levelCount) q3 1 12 rfl (Tropic.Op.castRow q8 12)
                                                                            have q64 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q8 q13 4 q3 32839 rfl rfl) _ _ q62 _ _ q63
                                                                            have q65 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q64) _ (@Tropic.Lin.rzTimes q8 q13 _ (@Tropic.Lin.radd q8 q13 _ _
                                                                              (@Tropic.spot_intro q8 q13 14 _ 32839 rfl rfl) _ _ (Tropic.spot_intro q8 q13 1 (Q 200) 32839 rfl rfl) _ _ q62 (@Tropic.Op.subRow q8 _ _)) 12)
                                                                            have q68 := Tropic.spot_intro q8 q13 14 (Tropic.Op.sub q8 (hnatCast levelCount) (Q 200)) 32839 rfl rfl
                                                                            have q69 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q8 _ _) levelCount_cast)
                                                                            have q70 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32839 14))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q68 q69) 12
                                                                            have q83 := Tropic.spot_intro q8 q13 15 (Tropic.Op.sub q8 q4 (U ^ 1024)) 32839 rfl rfl
                                                                            have q84 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q4 _) widthCount_cast)
                                                                            have q95 := Tropic.checked q8 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32839 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32839 0))))
                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 32839 0)) 7) (Tropic.Pack.plus (Tropic.Pack.times
                                                                              (Tropic.Pack.spot (Nat.pow 32839 2)) 8) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32839 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                              (Tropic.Pack.spot (Nat.pow 32839 4)) (Tropic.Pack.spot (Nat.pow 32839 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32839 5)))) (Tropic.Pack.plus
                                                                              (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 32839 6)) 1024) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32839 7)))) 8)
                                                                              (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 32839 1)) 8) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32839 8))))))))
                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32839 9))) 8192) (Tropic.Pack.plus (Tropic.Pack.times
                                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32839 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32839 6)))) 8192) (Tropic.Pack.times (Tropic.Pack.plus
                                                                              (Tropic.Pack.spot (Nat.pow 32839 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32839 0)))) 6))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                              (Nat.pow 32839 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32839 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32839 1))
                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32839 4)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32839 7)) (Tropic.Pack.swap
                                                                              (Tropic.Pack.spot (Nat.pow 32839 2)))) 8)))))) 32839 rfl rfl
                                                                            have q97 := fun (q1 : ¬q5 ≤ hnatCast (depthN E)) => have q24 := (fun (q22 : ¬Tropic.Good q8 true false (Tropic.Op.sub q8 q5 (hnatCast (depthN E)))) => q1
                                                                              (@Iff.mpr _ _ (@Tropic.Op.leSub q8 q5 _) (@Tropic.Step.sign_cover q8 _ q22)) :); have q25 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _
                                                                              (@Tropic.spot_intro q8 q13 10 _ 32839 rfl rfl) (Classical.byContradiction q24) :); have q28 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 32839 10)) q25
                                                                              (Tropic.Pack.spot (Nat.pow 32839 12)) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q26 q27) :); have q36 := (fun (q18 : ¬Tropic.Promo q8 true q12 q5) =>
                                                                              have q20 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q13 5 q5 32839 rfl rfl) q18 :); have q21 := (Tropic.Lin.plus _ _ _ _ _
                                                                              (Tropic.Lin.ofZero _ _ true q12 _ q19) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32839 5))) q20 :); (Tropic.Lin.finish q8 q13 true q12 true (Tropic.Pack.spot
                                                                              (Nat.pow 32839 8)) (Tropic.spot_intro q8 q13 8 q12 32839 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32839 10)) (Tropic.Pack.spot (Nat.pow 32839 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32839 5)))))
                                                                              (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32839 12)) (Tropic.Pack.spot (Nat.pow 32839 8))) (Tropic.Pack.swap
                                                                              (Tropic.Pack.spot (Nat.pow 32839 11)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32839 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32839 10))
                                                                              (Tropic.Pack.spot (Nat.pow 32839 12)))) (Tropic.Lin.plus _ _ _ _ _ q21 _ q28) 0 (@Tropic.checked q8 q13 _ 32839 rfl rfl) q34 :) :);
                                                                              have q37 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q36) :); have q43 := (fun (q17 : Tropic.Good q8 false false q4) =>
                                                                              have q41 := (Tropic.Step.prod_right q8 q3 (q4 ^ 8) q5 rfl (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q8 q4 _ 7 rfl) q17) :);
                                                                              (Tropic.Step.cmp_link _ q42 _ _ q37 q40 q41 :) :); have q44 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q8 q13 2 q4 32839 rfl rfl) _ _ q16 _ rfl q43 :);
                                                                              have q46 := (Tropic.Mag.ofUnit _ _ q11 _ q44 :); have q54 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q13 q11 _ (@Tropic.Mag.ofMul q8 q13 q3 _
                                                                              (@Tropic.spot_intro q8 q13 4 q3 32839 rfl rfl) _ _ q16 q5 _ (Tropic.spot_intro q8 q13 5 q5 32839 rfl rfl) rfl (@Tropic.Step.cmp_link q8 q42 q12 q5 q37 q40))) _
                                                                              (Tropic.Mag.plus _ _ _ _ q52 _ q53) :); have q55 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q45 _ q46) _ q54 :);
                                                                              have q60 := (Tropic.Mag.weak _ _ _ q42 _ _ (Tropic.spot_intro q8 q13 8 q12 32839 rfl rfl) _ _ (Tropic.spot_intro q8 q13 5 q5 32839 rfl rfl) q37 q40
                                                                              (Tropic.Mag.twoMark q8 q11) :); have q75 := (fun (q72 : Tropic.Good q8 true true q3) => have q73 := (Tropic.Step.prod_sign q8 q3 (q4 ^ 8) q5 rfl true false q72
                                                                              (Tropic.Step.pow_even q8 q4 (q4 ^ 8) 4 rfl) :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q36) q73 :) :); have q77 := (fun
                                                                              (q61 : ¬Tropic.Cmp q8 q42 q3 (Q 200)) => have q66 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q13 1 (Q 200) 32839 rfl rfl) q61 :);
                                                                              have q67 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32839 1))) q66 12 :); have q71 := (Tropic.Lin.plus _ _ _ _ _
                                                                              (Tropic.Lin.ofZero _ _ true q3 _ q65) _ (Tropic.Lin.plus _ _ _ _ _ q67 _ q70) :); (Tropic.Lin.finish q8 q13 true q3 true (Tropic.Pack.spot (Nat.pow 32839 4))
                                                                              (Tropic.spot_intro q8 q13 4 q3 32839 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                              (Nat.pow 32839 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 32839 13)) 12)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
                                                                              (Tropic.Pack.spot (Nat.pow 32839 14)) (Tropic.Pack.spot (Nat.pow 32839 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32839 13)))) 12)) (Tropic.Pack.plus
                                                                              (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32839 1))) 12) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                                              (Nat.pow 32839 14))) 12))) q71 0 (@Tropic.checked q8 q13 _ 32839 rfl rfl) q75 :) :); have q80 := (fun (q78 : Tropic.Good q8 false false q3) =>
                                                                              Tropic.Step.cmp_link _ q42 _ _ q37 q40 (Tropic.Step.prod_left q8 q3 (q4 ^ 8) q5 rfl q78) :); have q81 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                              (Tropic.spot_intro q8 q13 4 q3 32839 rfl rfl) _ _ (Tropic.spot_intro q8 q13 1 (Q 200) 32839 rfl rfl) (Classical.byContradiction q77) q80
                                                                              (Tropic.Mag.twoMark q8 q11) :); have q89 := (fun (q87 : Tropic.Good q8 true true q4) => have q88 := (Tropic.Step.prod_right q8 q3 (q4 ^ 8) q5 rfl (@Iff.mpr _ _
                                                                              (@Tropic.Step.pow_zero_link q8 q4 _ 7 rfl) (@Tropic.Step.sign_zero q8 q4 (@trop_hnatCast _) q87)) :); (Tropic.Step.cmp_link _ q42 _ _ q37 q40 q88 :) :);
                                                                              have q91 := (fun (q82 : ¬Tropic.Cmp q8 q42 q4 (U ^ 1024)) => have q85 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32839 7)))
                                                                              (Tropic.Lin.ofSmall _ _ true _ true _ _ q47 q82) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32839 15))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q83 q84) :);
                                                                              have q86 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q13 _ q4 _ (@Tropic.Lin.radd q8 q13 _ _ (@Tropic.spot_intro q8 q13 15 _ 32839 rfl rfl) _ _ q47 q4 _
                                                                              (Tropic.spot_intro q8 q13 2 q4 32839 rfl rfl) (@Tropic.Op.subRow q8 q4 _))) _ q85 :); (Tropic.Lin.finish q8 q13 true q4 true (Tropic.Pack.spot (Nat.pow 32839 2))
                                                                              (Tropic.spot_intro q8 q13 2 q4 32839 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32839 15)) (Tropic.Pack.spot
                                                                              (Nat.pow 32839 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32839 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32839 7)))
                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32839 15))))) q86 0 (@Tropic.checked q8 q13 _ 32839 rfl rfl) q89 :) :); have q92 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                              (Tropic.spot_intro q8 q13 2 q4 32839 rfl rfl) _ _ q47 (Classical.byContradiction q91) q43 (Tropic.Mag.twoMark q8 q11) :);
                                                                              have q93 := (Tropic.Mag.plus _ _ _ _ q81 _ (Tropic.Mag.times _ _ _ _ q92 8) :); have q94 := (Tropic.Mag.plus _ _ _ _ q59 _ (Tropic.Mag.plus _ _ _ _ q60 _ q93) :);
                                                                              have q96 := (Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ (Tropic.spot_intro q8 q13 1 (Q 200) 32839 rfl rfl) q31 q10 _ (Tropic.Mag.plus _ _ _ _ q55 _ q94) q95 :);
                                                                              (Tropic.Mag.finish _ _ q96 :)
                                                                            exact Classical.byContradiction q97)
  (suffices q0 : ∀ (capture : Rack) (capture_1 : EC.Job E), HMul.hMul (α := ℝ) (Nat.cast (nat_lit 12)) (Nat.cast capture.levels) * HPow.hPow (α := ℝ) (Nat.cast capture.width) (OfNat.ofNat
     (nat_lit 8)) ≤ Nat.cast capture_1.k → Rack.stride capture capture_1 = capture.width ^ OfNat.ofNat (nat_lit 8) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 10)
      let q7 : (Hy ℝ) := 12 * hnatCast levelCount
      let q8 : (Hy ℝ) := hnatCast widthCount ^ 8
      have q9 := @instMulHy._proof_1 ℝ Real.instMul 12 (hnatCast levelCount)
      have q17 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 8 (hnatCast widthCount)
      have q44 := fun (q32 : ShelfModel.Stage) => have q42 := (fun (q33 : ShelfModel.Sample → Rack) (q34 : Rep q32 rack q33) => have q37 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q33
        (@Transfer.Prog.models_empty q32) q34 :); have q40 := (fun (q35 : ShelfModel.Sample → EC.Job E) (q36 : Rep q32 (job E) q35) => have q38 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _
        (job E) _ q35 q37 q36 :); have q39 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Rack.stride ρ.1.2 ρ.2) _ (fixed ℕ) _ q38 (@Transfer.tr_std q32 Type ℕ) :); (Transfer.doneBase q32 _ q39 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q32 Type (EC.Job E)) q40 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q32 Type Rack) q42 :)
      have q46 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow 8 widthCount
      have q57 := fun (q1 : ShelfModel.Stage) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 12 _ (fun i => Nat.cast 12) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ (Nat.cast 12)) :); have q55 := (fun
        (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q12 := (Transfer.Prog.rep_read _ _ _ _ _ levelCount._proof_1 _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ levelCount _ (fun i => (q2 i).levels) (@Transfer.Prog.models_empty q1) q12 :);
        have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast levelCount) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast levelCount) _ (fun i => Nat.cast
        (q2 i).levels) q10 q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q7 _ (fun i => Nat.cast 12 * Nat.cast (q2 i).levels) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q9 _ q15) :);
        have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ widthCount _ (fun i => (q2 i).width) (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_read q1 _ _ _ _ _ widthCount._proof_1 _ q11) :);
        have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast widthCount) _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast widthCount) _ (fun i => Nat.cast (q2 i).width)
        (@Transfer.Prog.models_empty q1) q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q8 _ (fun i => Nat.cast (q2 i).width ^ 8) q16 (Transfer.Prog.rep_read _ _ _ _ _ q17 _ q20) :);
        have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q7 q8) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (q7 * q8) _ (fun i => Nat.cast 12 * Nat.cast
        (q2 i).levels * Nat.cast (q2 i).width ^ 8) (@Transfer.Prog.models_empty q1) q22 :); have q53 := (fun (q4 : ShelfModel.Sample → EC.Job E) (q5 : Rep q1 (job E) q4) => have q24 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed
        (EC.Job E)) _ (job E) _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (depthN._proof_1 E) _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (depthN E) _ (fun i =>
        (q4 i).k) (@Transfer.Prog.models_empty q1) q25 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (depthN E)) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
        (hnatCast (depthN E)) _ (fun i => Nat.cast (q4 i).k) q23 q27 :); have q29 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q28 :); have q52 := (fun (q30 : Reidx q1) (q31 : ∀ (i : ShelfModel.Sample), HMul.hMul (α := ℝ)
        (Nat.cast (nat_lit 12)) (Nat.cast (q2 (q30.run i)).levels) * HPow.hPow (α := ℝ) (Nat.cast (q2 (q30.run i)).width) (OfNat.ofNat (nat_lit 8)) ≤ Nat.cast (q4 (q30.run i)).k) => have q45 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q44) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q30)) (@Rep.reidx q1 _ _ _ q4 q5 q30)) :);
        have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ widthCount _ (fun i => (q2 (q30.run i)).width) (@Transfer.Prog.models_empty q30.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ widthCount._proof_1 _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q30.stage) (@Rep.reidx q1 _ _ _ q2 q3 q30))) :); have q48 := (Transfer.tr_eq _ _ (strideN E) _ _ _ q45
        (Transfer.Prog.rep_read _ _ _ _ _ q46 _ q47) :); have q50 := (fun (q49 : ShelfModel.Sample) => q0 _ _ (q31 q49) :); (Transfer.doneBase q30.stage _ (Transfer.finish _ _ q48 q50) :) :);
        (Transfer.dischargeProof _ _ _ h _ q29 q52 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (EC.Job E)) q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q55 :)
      exact Transfer.doneClose _ _ q57); clear h; intro capture capture h)
  exact if_pos (by exact_mod_cast h)

theorem stride_eq : stride E = W ^ 8 := by
  rw [← stride_cast, strideN_eq, ← widthCount_cast]
  (suffices q0 : ∀ (capture : Rack), Nat.cast (capture.width ^ OfNat.ofNat (nat_lit 8)) = HPow.hPow (α := ℝ) (Nat.cast capture.width) (OfNat.ofNat (nat_lit 8)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := widthCount ^ 8
      have q5 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow 8 widthCount
      have q11 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 8 (hnatCast widthCount)
      have q19 := fun (q1 : ShelfModel.Stage) => have q17 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _ widthCount._proof_1 _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ widthCount _ (fun i => (q2 i).width)
        (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => (q2 i).width ^ 8) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q5 _ q8) :);
        have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q4) _ q9 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast widthCount) _ q8 :);
        have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast widthCount) _ (fun i => Nat.cast (q2 i).width) (@Transfer.Prog.models_empty q1) q12 :); have q14 := (Transfer.tr_eq _ _ (hnatCast q4) _ _ _ q10
        (Transfer.Prog.rep_read _ _ _ _ _ q11 _ q13) :); have q16 := (Transfer.finish _ _ q14 (fun (q15 : ShelfModel.Sample) => q0 (q2 q15)) :); (Transfer.doneBase q1 _ q16 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q17 :)
      exact Transfer.doneClose _ _ q19); intro capture); norm_cast

theorem side_cut (i : Level) : side E i * cut E i = master E := by
  (suffices q0 : ∀ (capture : Rack) (capture_1 : EC.Job E) (i : Fin capture.levels), HMul.hMul (α := ℝ) (Nat.cast (Rack.side capture capture_1 i)) (Nat.cast (Rack.cut capture capture_1 i)) = Nat.cast (EC.Job.d capture_1) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed Rack
      have q14 := @instMulHy._proof_1 ℝ Real.instMul (side E i) (cut E i)
      have q15 := @hnatCast._proof_1 ℝ Real.instNatCast (sideN E i)
      have q37 := fun (q16 : ShelfModel.Stage) => have q35 := (fun (q17 : ShelfModel.Sample → Rack) (q18 : Rep q16 rack q17) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ q17
        (@Transfer.Prog.models_empty q16) q18 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ levelCount._proof_1 _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ levelCount _ (fun i => (q17 i).levels)
        (@Transfer.Prog.models_empty q16) q22 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q23 :); have q33 := (fun (q19 : ShelfModel.Sample → EC.Job E) (q20 : Rep q16 (job E) q19) => have q32 := (fun
        (q25 : Reidx q16) (q26 : (i : ShelfModel.Sample) → Fin (q17 (q25.run i)).levels) (q27 : Rep q25.stage i q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ (fun i => q17 (q25.run i))
        (@Transfer.Prog.models_empty q25.stage) (Rep.reidx q18 q25) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ (job E) _ (fun i => q19 (q25.run i)) q28 (Rep.reidx q20 q25) :);
        have q30 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.2.levels) Level _ i _ q26 q29 q27 :); have q31 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Rack.side ρ.1.1.2 ρ.1.2 ρ.2) _ (fixed ℕ) _ q30
        (@Transfer.tr_std q25.stage Type ℕ) :); (Transfer.doneBase q25.stage _ q31 :) :); (Transfer.discharge _ _ Level _ _ q24 q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 Type (EC.Job E)) q33 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 Type Rack) q35 :)
      have q67 := fun (q46 : ShelfModel.Stage) => have q65 := (fun (q47 : ShelfModel.Sample → Rack) (q48 : Rep q46 rack q47) => have q51 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ q47
        (@Transfer.Prog.models_empty q46) q48 :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _ levelCount._proof_1 _ q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ levelCount _ (fun i => (q47 i).levels)
        (@Transfer.Prog.models_empty q46) q52 :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q53 :); have q63 := (fun (q49 : ShelfModel.Sample → EC.Job E) (q50 : Rep q46 (job E) q49) => have q62 := (fun
        (q55 : Reidx q46) (q56 : (i : ShelfModel.Sample) → Fin (q47 (q55.run i)).levels) (q57 : Rep q55.stage i q56) => have q58 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ (fun i => q47 (q55.run i))
        (@Transfer.Prog.models_empty q55.stage) (Rep.reidx q48 q55) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ (job E) _ (fun i => q49 (q55.run i)) q58 (Rep.reidx q50 q55) :);
        have q60 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.2.levels) Level _ i _ q56 q59 q57 :); have q61 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Rack.cut ρ.1.1.2 ρ.1.2 ρ.2) _ (fixed ℕ) _ q60
        (@Transfer.tr_std q55.stage Type ℕ) :); (Transfer.doneBase q55.stage _ q61 :) :); (Transfer.discharge _ _ Level _ _ q54 q62 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q46 Type (EC.Job E)) q63 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q46 Type Rack) q65 :)
      have q72 := @hnatCast._proof_1 ℝ Real.instNatCast (masterN E)
      have q86 := fun (q1 : ShelfModel.Stage) => have q84 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q8 := (Transfer.Prog.rep_read _ _ _ _ _ levelCount._proof_1 _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ levelCount _ (fun i => (q2 i).levels) (@Transfer.Prog.models_empty q1) q8 :);
        have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q9 :); have q82 := (fun (q5 : ShelfModel.Sample → EC.Job E) (q6 : Rep q1 (job E) q5) => have q81 := (fun (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → Fin (q2
        (q11.run i)).levels) (q13 : Rep q11.stage i q12) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ (fun i => q2 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q3 q11) :);
        have q39 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ (job E) _ (fun i => q5 (q11.run i)) q38 (Rep.reidx q6 q11) :); have q40 := (Transfer.Prog.models_push _ (fun ρ =>
        Fin ρ.1.2.levels) Level _ i _ q12 q39 q13 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q37) _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (sideN E i) _ (fun i => Rack.side
        (q2 (q11.run i)) (q5 (q11.run i)) (q12 i)) (@Transfer.Prog.models_empty q11.stage) q41 :); have q43 := (@Transfer.Prog.models_empty q11.stage :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ q15 _ q42 :);
        have q45 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (side E i) _ (fun i => Nat.cast (Rack.side (q2 (q11.run i)) (q5 (q11.run i)) (q12 i))) q43 q44 :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q67) _ q40 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (cutN E i) _ (fun i => Rack.cut (q2 (q11.run i)) (q5 (q11.run i)) (q12 i)) q43 q68 :);
        have q70 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (cutN E i)) _ q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (cut E i) _ (fun i => Nat.cast (Rack.cut (q2 (q11.run i))
        (q5 (q11.run i)) (q12 i))) q45 q70 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ (job E) _ (fun i => q5 (q11.run i)) q43 (Rep.reidx q6 q11) :); have q74 := (Transfer.Prog.rep_read _ _ _ _ _
        (masterN._proof_1 E) _ q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (masterN E) _ (fun i => EC.Job.d (q5 (q11.run i))) q43 q74 :); have q76 := (Transfer.tr_eq _ _ _ (master E) _ _
        (Transfer.Prog.rep_read _ _ _ _ _ q14 _ q71) (Transfer.Prog.rep_read _ _ _ _ _ q72 _ q75) :); have q79 := (fun (q77 : ShelfModel.Sample) => q0 (q2 (q11.run q77)) (q5 (q11.run q77)) (q12 q77) :); (Transfer.doneBase q11.stage _
        (Transfer.finish _ _ q76 q79) :) :); (Transfer.discharge _ _ Level _ _ q10 q81 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (EC.Job E)) q82 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q84 :)
      exact Transfer.doneClose _ _ q86); clear i; intro capture capture i); exact_mod_cast Rack.side_cut ..

theorem level_range (i : Level) :
    0 ≤ level i ∧ level i < J := by
  rw [← levelCount_cast]
  (suffices q0 : ∀ (capture : Rack), ∀ (x3 : Fin capture.levels), @And (@LE.le ℝ _ 0 (Nat.cast x3.val)) (@LT.lt ℝ _ (Nat.cast x3.val) (Nat.cast capture.levels)) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q29 := fun (q1 : ShelfModel.Stage) => have q27 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_read _ _ _ _ _ levelCount._proof_1 _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ levelCount _ (fun i => (q2 i).levels)
        (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q6 :); have q26 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → Fin (q2 (q8.run i)).levels) (q10 : Rep q8.stage i q9) =>
        have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q8.stage) (@Transfer.tr_std q8.stage ℝ 0) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ levelCount _ (fun i => (q2 (q8.run i)).levels) (@Transfer.Prog.models_empty q8.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ levelCount._proof_1 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty q8.stage) (@Rep.reidx q1 _ _ _ q2 q3 q8))) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin levelCount) _ i _ q9 q12 q10 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hval._proof_1 levelCount i) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q9 i).val) (@Transfer.Prog.models_empty q8.stage) q14 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast (hval i)) _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (level i) _ (fun i => Nat.cast (q9 i).val) q11 q16 :); have q18 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (level i) _ (fun i => Nat.cast (q9 i).val) (@Transfer.Prog.models_empty q8.stage) q16 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast levelCount) _ q12 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast levelCount) _ (fun i => Nat.cast (q2 (q8.run i)).levels) q19 q20 :);
        have q22 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q21 :); have q24 := (fun (q23 : ShelfModel.Sample) => q0 (q2 (q8.run q23)) (q9 q23) :); have q25 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q18 q22) q24 :);
        (Transfer.doneBase q8.stage _ q25 :) :); (Transfer.discharge _ _ Level _ _ q7 q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q27 :)
      exact Transfer.doneClose _ _ q29); clear i; intro capture i)
  exact ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr i.isLt⟩

set_option maxHeartbeats 4000000 in
theorem height_eq (i : Level) :
    height E i = J ^ 8 - 12 * level i * stride E := by
  rw [← depthN_cast E]
  (suffices q0 : ∀ (capture : Rack) (capture_1 : EC.Job E) (i : Fin capture.levels), Nat.cast (Rack.height capture capture_1 i) = Nat.cast capture_1.k - HMul.hMul (α := ℝ) (Nat.cast (nat_lit 12)) (Nat.cast i.val) * Nat.cast
     (Rack.stride capture capture_1) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed Rack
      have q14 := @hnatCast._proof_1 ℝ Real.instNatCast (heightN E i)
      have q36 := fun (q15 : ShelfModel.Stage) => have q34 := (fun (q16 : ShelfModel.Sample → Rack) (q17 : Rep q15 rack q16) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ q16
        (@Transfer.Prog.models_empty q15) q17 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ levelCount._proof_1 _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ levelCount _ (fun i => (q16 i).levels)
        (@Transfer.Prog.models_empty q15) q21 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q22 :); have q32 := (fun (q18 : ShelfModel.Sample → EC.Job E) (q19 : Rep q15 (job E) q18) => have q31 := (fun
        (q24 : Reidx q15) (q25 : (i : ShelfModel.Sample) → Fin (q16 (q24.run i)).levels) (q26 : Rep q24.stage i q25) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ (fun i => q16 (q24.run i))
        (@Transfer.Prog.models_empty q24.stage) (Rep.reidx q17 q24) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ (job E) _ (fun i => q18 (q24.run i)) q27 (Rep.reidx q19 q24) :);
        have q29 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.2.levels) Level _ i _ q25 q28 q26 :); have q30 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Rack.height ρ.1.1.2 ρ.1.2 ρ.2) _ (fixed ℕ) _ q29
        (@Transfer.tr_std q24.stage Type ℕ) :); (Transfer.doneBase q24.stage _ q30 :) :); (Transfer.discharge _ _ Level _ _ q23 q31 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15 Type (EC.Job E)) q32 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15 Type Rack) q34 :)
      have q42 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 10)
      let q43 := 12 * level i
      let q44 := q43 * stride E
      have q45 := @instSubHy._proof_1 ℝ Real.instSub (hnatCast (depthN E)) q44
      have q51 := @instMulHy._proof_1 ℝ Real.instMul q43 (stride E)
      have q61 := @hnatCast._proof_1 ℝ Real.instNatCast (strideN E)
      have q74 := fun (q62 : ShelfModel.Stage) => have q72 := (fun (q63 : ShelfModel.Sample → Rack) (q64 : Rep q62 rack q63) => have q67 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ q63
        (@Transfer.Prog.models_empty q62) q64 :); have q70 := (fun (q65 : ShelfModel.Sample → EC.Job E) (q66 : Rep q62 (job E) q65) => have q68 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _
        (job E) _ q65 q67 q66 :); have q69 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Rack.stride ρ.1.2 ρ.2) _ (fixed ℕ) _ q68 (@Transfer.tr_std q62 Type ℕ) :); (Transfer.doneBase q62 _ q69 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q62 Type (EC.Job E)) q70 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q62 Type Rack) q72 :)
      have q89 := fun (q1 : ShelfModel.Stage) => have q87 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q8 := (Transfer.Prog.rep_read _ _ _ _ _ levelCount._proof_1 _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ levelCount _ (fun i => (q2 i).levels) (@Transfer.Prog.models_empty q1) q8 :);
        have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q9 :); have q85 := (fun (q5 : ShelfModel.Sample → EC.Job E) (q6 : Rep q1 (job E) q5) => have q84 := (fun (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → Fin (q2
        (q11.run i)).levels) (q13 : Rep q11.stage i q12) => have q37 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ (fun i => q2 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q3 q11) :);
        have q38 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ (job E) _ (fun i => q5 (q11.run i)) q37 (Rep.reidx q6 q11) :); have q39 := (Transfer.Prog.models_push _ (fun ρ =>
        Fin ρ.1.2.levels) Level _ i _ q12 q38 q13 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q36) _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (heightN E i) _ (fun i =>
        Rack.height (q2 (q11.run i)) (q5 (q11.run i)) (q12 i)) (@Transfer.Prog.models_empty q11.stage) q40 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ (job E) _ (fun i => q5 (q11.run i))
        (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q6 q11) :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (depthN._proof_1 E) _ q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (depthN E) _ (fun i => (q5
        (q11.run i)).k) (@Transfer.Prog.models_empty q11.stage) q47 :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (depthN E)) _ q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ (hnatCast (depthN E)) _ (fun i => Nat.cast (q5 (q11.run i)).k) (@Transfer.Prog.models_empty q11.stage) q49 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 12 _ (fun i => Nat.cast 12)
        (@Transfer.Prog.models_empty q11.stage) (@Transfer.tr_std q11.stage ℝ (Nat.cast 12)) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ levelCount _ (fun i => (q2 (q11.run i)).levels)
        (@Transfer.Prog.models_empty q11.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ levelCount._proof_1 _ q37) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin levelCount) _ i _ q12 q53 q13 :);
        have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 levelCount i) _ q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q12 i).val)
        (@Transfer.Prog.models_empty q11.stage) q55 :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hval i)) _ q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (level i) _
        (fun i => Nat.cast (q12 i).val) q52 q57 :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul 12 (level i)) _ q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q43 _ (fun i =>
        Nat.cast 12 * Nat.cast (q12 i).val) (@Transfer.Prog.models_empty q11.stage) q59 :); have q75 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q74) _ q38 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ (strideN E) _ (fun i => Rack.stride (q2 (q11.run i)) (q5 (q11.run i))) (@Transfer.Prog.models_empty q11.stage) q75 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (stride E) _ (fun i => Nat.cast
        (Rack.stride (q2 (q11.run i)) (q5 (q11.run i)))) q60 (Transfer.Prog.rep_read _ _ _ _ _ q61 _ q76) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q44 _ (fun i => Nat.cast 12 * Nat.cast (q12 i).val * Nat.cast
        (Rack.stride (q2 (q11.run i)) (q5 (q11.run i)))) q50 (Transfer.Prog.rep_read _ _ _ _ _ q51 _ q77) :); have q79 := (Transfer.tr_eq _ _ (height E i) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q14 _ q41)
        (Transfer.Prog.rep_read _ _ _ _ _ q45 _ q78) :); have q82 := (fun (q80 : ShelfModel.Sample) => q0 (q2 (q11.run q80)) (q5 (q11.run q80)) (q12 q80) :); (Transfer.doneBase q11.stage _ (Transfer.finish _ _ q79 q82) :) :);
        (Transfer.discharge _ _ Level _ _ q10 q84 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (EC.Job E)) q85 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q87 :)
      exact Transfer.doneClose _ _ q89); clear i; intro capture capture i)
  rw [Rack.height, Nat.cast_sub (Rack.stride_le' ..)]
  norm_cast

set_option maxHeartbeats 4000000 in
theorem log_step :
    hlog (step E) = stride E * primeLog E := by
  (suffices q0 : ∀ (capture : Rack) (capture_1 : EC.Job E), Real.log (Nat.cast (Rack.step capture capture_1)) = Nat.cast (Rack.stride capture capture_1) * Real.log (Nat.cast (EC.Base.ℓ E.toBase)) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q18 := fun (q6 : ShelfModel.Stage) => have q16 := (fun (q7 : ShelfModel.Sample → Rack) (q8 : Rep q6 rack q7) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q7
        (@Transfer.Prog.models_empty q6) q8 :); have q14 := (fun (q9 : ShelfModel.Sample → EC.Job E) (q10 : Rep q6 (job E) q9) => have q12 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ (job E) _ q9 q11 q10 :);
        have q13 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Rack.step ρ.1.2 ρ.2) _ (fixed ℕ) _ q12 (@Transfer.tr_std q6 Type ℕ) :); (Transfer.doneBase q6 _ q13 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 Type
        (EC.Job E)) q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 Type Rack) q16 :)
      have q26 := @instMulHy._proof_1 ℝ Real.instMul (stride E) (primeLog E)
      have q27 := @hnatCast._proof_1 ℝ Real.instNatCast (strideN E)
      have q40 := fun (q28 : ShelfModel.Stage) => have q38 := (fun (q29 : ShelfModel.Sample → Rack) (q30 : Rep q28 rack q29) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q29
        (@Transfer.Prog.models_empty q28) q30 :); have q36 := (fun (q31 : ShelfModel.Sample → EC.Job E) (q32 : Rep q28 (job E) q31) => have q34 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _
        (job E) _ q31 q33 q32 :); have q35 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Rack.stride ρ.1.2 ρ.2) _ (fixed ℕ) _ q34 (@Transfer.tr_std q28 Type ℕ) :); (Transfer.doneBase q28 _ q35 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q28 Type (EC.Job E)) q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28 Type Rack) q38 :)
      have q56 := fun (q1 : ShelfModel.Stage) => have q44 := (@Transfer.tr_std q1 ℝ (Nat.cast (EC.Base.ℓ E.toBase)) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (primeBase E) _ (fun i => Nat.cast
        (EC.Base.ℓ E.toBase)) (@Transfer.Prog.models_empty q1) q44 :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (primeBase E)) _ q45 :); have q54 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) =>
        have q19 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q52 := (fun (q4 : ShelfModel.Sample → EC.Job E) (q5 : Rep q1 (job E) q4) =>
        have q20 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ (job E) _ q4 q19 q5 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q18) _ q20 :); have q22 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ (stepN E) _ (fun i => Rack.step (q2 i) (q4 i)) (@Transfer.Prog.models_empty q1) q21 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (stepN E)) _ q22 :);
        have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (step E) _ (fun i => Nat.cast (Rack.step (q2 i) (q4 i))) (@Transfer.Prog.models_empty q1) q23 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1
        (step E)) _ q24 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q40) _ q20 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (strideN E) _ (fun i => Rack.stride (q2 i) (q4 i))
        (@Transfer.Prog.models_empty q1) q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (stride E) _ (fun i => Nat.cast (Rack.stride (q2 i) (q4 i))) (@Transfer.Prog.models_empty q1)
        (Transfer.Prog.rep_read _ _ _ _ _ q27 _ q42) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (primeLog E) _ (fun i => Real.log (Nat.cast (EC.Base.ℓ E.toBase))) q43 q46 :); have q48 := (Transfer.tr_eq _ _ (hlog
        (step E)) _ _ _ q25 (Transfer.Prog.rep_read _ _ _ _ _ q26 _ q47) :); have q50 := (fun (q49 : ShelfModel.Sample) => q0 (q2 q49) (q4 q49) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q48 q50) :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (EC.Job E)) q52 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q54 :)
      exact Transfer.doneClose _ _ q56); intro capture capture)
  simp [Rack.step, Real.log_pow]

set_option maxHeartbeats 4000000 in
theorem step_size :
    0 < step E ∧ 1 ≺ₐ[expU 8190] step E ∧ 1 ≺ₐ[step E] expU 8192 := by
  have p : 0 < step E := by (suffices q0 : ∀ (capture : Rack), ∀ (x3 : EC.Job E), @LT.lt ℝ _ 0 (Nat.cast (Rack.step capture x3)) from (by
                                set_option backward.isDefEq.respectTransparency false in
                                have q19 := fun (q7 : ShelfModel.Stage) => have q17 := (fun (q8 : ShelfModel.Sample → Rack) (q9 : Rep q7 rack q8) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q8
                                  (@Transfer.Prog.models_empty q7) q9 :); have q15 := (fun (q10 : ShelfModel.Sample → EC.Job E) (q11 : Rep q7 (job E) q10) => have q13 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _
                                  (job E) _ q10 q12 q11 :); have q14 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Rack.step ρ.1.2 ρ.2) _ (fixed ℕ) _ q13 (@Transfer.tr_std q7 Type ℕ) :); (Transfer.doneBase q7 _ q14 :) :);
                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 Type (EC.Job E)) q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 Type Rack) q17 :)
                                have q34 := fun (q1 : ShelfModel.Stage) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q32 := (fun
                                  (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q30 := (fun
                                  (q4 : ShelfModel.Sample → EC.Job E) (q5 : Rep q1 (job E) q4) => have q21 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ (job E) _ q4 q20 q5 :);
                                  have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q19) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (stepN E) _ (fun i => Rack.step (q2 i) (q4 i))
                                  (@Transfer.Prog.models_empty q1) q22 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (stepN E)) _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                  (fixed ℝ) _ (step E) _ (fun i => Nat.cast (Rack.step (q2 i) (q4 i))) q6 q24 :); have q26 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q25 :); have q28 := (fun (q27 : ShelfModel.Sample) => q0
                                  (q2 q27) (q4 q27) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q26 q28) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (EC.Job E)) q30 :) :);
                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q32 :)
                                exact Transfer.doneClose _ _ q34); intro capture capture); exact Nat.cast_pos.mpr (NeZero.pos _)
  refine ⟨p, log_gap_lt (by (set_option backward.isDefEq.respectTransparency false in
                             have q2 := fun (q1 : ¬0 < expU 8190) => q1 (@And.left _ _ (@expU_large _))
                             exact Classical.byContradiction q2)) p ?_ ?_ ?_, log_gap_lt p (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                have q2 := fun (q1 : ¬0 < expU 8192) => q1 (@And.left _ _ (@expU_large _))
                                                                                                exact Classical.byContradiction q2)) ?_ ?_ ?_⟩ <;>
    simp only [log_step, log_expU, Nat.reduceAdd] <;> (first
                                                       | (set_option backward.isDefEq.respectTransparency false in
                                                          have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                          let q3 := U ^ 8191
                                                          let q4 := stride E * primeLog E
                                                          have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                          let q7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                          let q8 := Tropic.Step.one q7
                                                          have q10 := fun (q5 : Tropic.Good q7 false false q8) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q5)
                                                          let q11 := Tropic.Step.two q7
                                                          let q12 := Q 0
                                                          let q13 := W ^ 8
                                                          let q14 : (Tropic.Basis q7) := { base := 16415, env := Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q12) (Tropic.fork q7 2 (fun h => stride E)
                                                                                             (Tropic.fork q7 3 (fun h => primeLog E) fun h => q4))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => q3) fun h => U ^ 1024) (Tropic.fork q7 7
                                                            (fun h => q13) (Tropic.fork q7 8 (fun h => Tropic.Op.sub q7 (stride E) q13) fun h => Tropic.Op.sub q7 q8 (primeLog E)))) }
                                                          have q15 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q14 0 q8 16415 rfl rfl)
                                                          have q16 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q11 _ q15) 2
                                                          have q17 := Tropic.spot_intro q7 q14 2 (stride E) 16415 rfl rfl
                                                          have q18 := Tropic.spot_intro q7 q14 3 (primeLog E) 16415 rfl rfl
                                                          have q20 := Tropic.Lin.ofZero _ _ true q13 _ (@Tropic.Lin.rzNeg q7 q14 _ (@Tropic.Lin.radd q7 q14 _ _ (@Tropic.spot_intro q7 q14 8 _ 16415 rfl rfl) q13 _
                                                            (Tropic.spot_intro q7 q14 7 q13 16415 rfl rfl) _ _ q17 (@Tropic.Op.subRow q7 _ q13)))
                                                          have q21 := Tropic.spot_intro q7 q14 8 (Tropic.Op.sub q7 (stride E) q13) 16415 rfl rfl
                                                          have q22 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 _ q13) (@stride_eq E))
                                                          have q25 := Tropic.Step.pow_zero_link q7 q12 (U ^ 1024) 1023 rfl
                                                          have q30 := fun (q24 : Tropic.Good q7 true true q13) => have q26 := (@Iff.mp (Tropic.Good q7 false false (U ^ 1024)) (Tropic.Good q7 false false q12) q25 (@Iff.mp _ _
                                                            (@Tropic.Step.pow_zero_link q7 _ q13 7 rfl) (@Tropic.Step.sign_zero q7 q13 (@Tropic.Step.pow_even q7 _ q13 4 rfl) q24)) :); have q27 := (@Iff.mpr (Tropic.Good q7 false false q3)
                                                            (Tropic.Good q7 false false q12) (Tropic.Step.pow_zero_link q7 q12 q3 8190 rfl) q26 :); have q28 := (Iff.mp (Tropic.Step.pow_odd q7 q12 q3 4095 rfl true)
                                                            (Tropic.Step.of_zero q7 q3 true q27) :); (@Iff.mp (0 < q12) (¬Tropic.Good q7 true true q12) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q12) (@And.left _ _ (@Q_large _)) q28 :)
                                                          have q32 := fun (q19 : ¬Tropic.Promo q7 true q13 (stride E)) => have q23 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16415 2)))
                                                            (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q17 q19) (Tropic.Pack.spot (Nat.pow 16415 8)) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q21 q22) :);
                                                            (Tropic.Lin.finish q7 q14 true q13 true (Tropic.Pack.spot (Nat.pow 16415 7)) (Tropic.spot_intro q7 q14 7 q13 16415 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16415 8)) (Tropic.Pack.spot (Nat.pow 16415 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16415 2))))) (Tropic.Pack.plus
                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16415 2))) (Tropic.Pack.spot (Nat.pow 16415 8)))) (Tropic.Lin.plus _ _ _ _ _ q20 _ q23) 0
                                                               (@Tropic.checked q7 q14 _ 16415 rfl rfl) q30 :)
                                                          have q33 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q32)
                                                          have q38 := fun (q34 : Tropic.Good q7 false false q13) => have q35 := (@Iff.mpr (Tropic.Good q7 false false q3) (Tropic.Good q7 false false q12)
                                                            (Tropic.Step.pow_zero_link q7 q12 q3 8190 rfl) (@Iff.mp _ _ q25 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 _ q13 7 rfl) q34)) :); have q36 := (Iff.mp
                                                            (Tropic.Step.pow_odd q7 q12 q3 4095 rfl true) (Tropic.Step.of_zero q7 q3 true q35) :);
                                                            (@Iff.mp (0 < q12) (¬Tropic.Good q7 true true q12) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q12) (@And.left _ _ (@Q_large _)) q36 :)
                                                          have q40 := Tropic.spot_intro q7 q14 9 (Tropic.Op.sub q7 q8 (primeLog E)) 16415 rfl rfl
                                                          have q41 := @Iff.mp (1 ≤ primeLog E) (Tropic.Good q7 true true (Tropic.Op.sub q7 q8 (primeLog E))) (Tropic.Op.leSub q7 q8 (primeLog E)) (And.left (primeLog_size E))
                                                          have q45 := fun (q39 : ¬Tropic.Promo q7 true q8 (primeLog E)) => have q42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16415 3)))
                                                            (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q18 q39) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16415 9))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q40 q41) :);
                                                            have q43 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q14 _ q8 _ (@Tropic.Lin.radd q7 q14 _ _ (@Tropic.spot_intro q7 q14 9 _ 16415 rfl rfl) _ _ q18 q8 _
                                                            (Tropic.spot_intro q7 q14 0 q8 16415 rfl rfl) (@Tropic.Op.subRow q7 q8 _))) _ q42 :);
                                                            (Tropic.Lin.finish q7 q14 true q8 true (Tropic.Pack.spot (Nat.pow 16415 0)) (Tropic.spot_intro q7 q14 0 q8 16415 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.spot (Nat.pow 16415 9)) (Tropic.Pack.spot (Nat.pow 16415 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16415 0)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                               (Tropic.Pack.spot (Nat.pow 16415 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16415 9))))) q43 0 (@Tropic.checked q7 q14 _ 16415 rfl rfl) (Tropic.Step.pos_one q7) :)
                                                          have q46 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q45)
                                                          have q47 := Tropic.Step.prod_nz q7 (stride E) (primeLog E) q4 rfl (Tropic.Step.cmp_link _ q11 _ _ q33 q38) (Tropic.Step.cmp_link _ q11 _ _ q46 q10)
                                                          have q48 := Tropic.Mag.ofMul _ _ _ _ q17 _ _ q18 _ _ (Tropic.spot_intro q7 q14 4 q4 16415 rfl rfl) rfl q47
                                                          have q49 := Tropic.Mag.ofUnit _ _ q11 _ (Tropic.Mag.negUnit _ _ _ q48)
                                                          have q52 := fun (q50 : Tropic.Good q7 false false q12) => @Iff.mp (0 < q12) (¬Tropic.Good q7 true true q12) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q12) (@And.left _ _
                                                            (@Q_large _)) (@Iff.mp _ _ (Tropic.Step.pow_odd q7 q12 q3 4095 rfl true) (@Tropic.Step.of_zero q7 q3 _ (@Iff.mpr _ _ (Tropic.Step.pow_zero_link q7 q12 q3 8190 rfl) q50)))
                                                          have q53 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q7 q14 1 q12 16415 rfl rfl) _ _ (Tropic.spot_intro q7 q14 5 q3 16415 rfl rfl) _ rfl q52
                                                          have q59 := Tropic.Mag.ofUnit _ _ q11 _ (@Tropic.Mag.negUnit q7 q14 _ (@Tropic.Mag.ofPow q7 q14 q12 _ (Tropic.spot_intro q7 q14 1 q12 16415 rfl rfl) _ _
                                                            (@Tropic.spot_intro q7 q14 6 _ 16415 rfl rfl) 1024 rfl q52))
                                                          have q60 := Tropic.spot_intro q7 q14 6 (U ^ 1024) 16415 rfl rfl
                                                          have q65 := fun (q61 : Tropic.Good q7 false false (U ^ 1024)) => have q62 := (Tropic.Step.of_zero q7 q3 true (@Iff.mpr _ _ (Tropic.Step.pow_zero_link q7 q12 q3 8190 rfl)
                                                            (@Iff.mp _ _ q25 q61)) :); have q63 := (Iff.mp (Tropic.Step.pow_odd q7 q12 q3 4095 rfl true) q62 :);
                                                            (@Iff.mp (0 < q12) (¬Tropic.Good q7 true true q12) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q12) (@And.left _ _ (@Q_large _)) q63 :)
                                                          have q66 := Tropic.Mag.ofPow _ _ _ _ q60 _ _ (Tropic.spot_intro q7 q14 7 q13 16415 rfl rfl) _ rfl q65
                                                          have q67 := Tropic.Mag.ofUnit _ _ q11 _ (Tropic.Mag.negUnit _ _ _ q66)
                                                          have q68 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q59 8) _ q67
                                                          have q69 := Tropic.Mag.plus _ _ _ _ q68 _ (@Tropic.Mag.plus q7 q14 q11 _ (@Tropic.Mag.weak q7 q14 q11 q11 q8 _ (Tropic.spot_intro q7 q14 0 q8 16415 rfl rfl) _ _ q18 q46 q10
                                                            (Tropic.Mag.rootMark q7 q11)) _ (@Tropic.Mag.weak q7 q14 q11 q11 q13 _ (Tropic.spot_intro q7 q14 7 q13 16415 rfl rfl) _ _ q17 q33 q38 (Tropic.Mag.rootMark q7 q11)))
                                                          have q70 := @Iff.mp _ (¬Tropic.Cmp q7 q11 q12 q8) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                                          have q71 := Tropic.checked q7 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16415 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16415 0)))) (Tropic.Pack.plus
                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 16415 0)) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                            (Nat.pow 16415 2)) (Tropic.Pack.spot (Nat.pow 16415 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16415 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                            (Tropic.Pack.spot (Nat.pow 16415 1)) 8191) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16415 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16415 5)) (Tropic.Pack.swap
                                                            (Tropic.Pack.spot (Nat.pow 16415 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                            (Nat.pow 16415 1)) 1024) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16415 6))))) 8) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 16415 6)) 8)
                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16415 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16415 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 16415 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16415 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16415 7)))))))) 16415 rfl rfl
                                                          have q73 := fun (q1 : ¬Much 2 q3 q4) => have q55 := (fun (q54 : ¬Tropic.Cmp q7 q11 q4 q3) => q1 (@Iff.mpr _ _ (@Iff.refl _) q54) :); have q56 := (Tropic.Mag.weak _ _ _ _ _ _
                                                            (Tropic.spot_intro q7 q14 4 q4 16415 rfl rfl) _ _ (Tropic.spot_intro q7 q14 5 q3 16415 rfl rfl) (Classical.byContradiction q55) q47 (Tropic.Mag.rootMark q7 q11) :);
                                                            have q57 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q11 _ q53) _ q56 :); have q58 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q16 _ q49) _ q57 :);
                                                            have q72 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q14 0 q8 16415 rfl rfl) _ _ (Tropic.spot_intro q7 q14 1 q12 16415 rfl rfl) q70 q10 _
                                                            (Tropic.Mag.plus _ _ _ _ q58 _ q69) q71 :); (Tropic.Mag.finish _ _ q72 :)
                                                          exact Classical.byContradiction q73)
                                                       | (set_option backward.isDefEq.respectTransparency false in
                                                          let q2 := stride E
                                                          let q3 := primeLog E
                                                          let q4 := q2 * q3
                                                          have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                          let q7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                          let q8 := W ^ 8
                                                          let q9 := Tropic.Step.one q7
                                                          let q10 := Tropic.Op.sub q7 q9 q3
                                                          let q11 : (Tropic.Basis q7) := { base := 7, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => Tropic.Op.sub q7 q2 q8) (Tropic.fork q7 1 (fun h => q8) fun h => q2))
                                                                                             (Tropic.fork q7 3 (fun h => q10) (Tropic.fork q7 4 (fun h => q3) fun h => q9)) }
                                                          have q12 := Tropic.spot_intro q7 q11 0 (Tropic.Op.sub q7 q2 q8) 7 rfl rfl
                                                          have q13 := Tropic.Lin.radd _ _ _ _ q12 _ _ (Tropic.spot_intro q7 q11 1 q8 7 rfl rfl) _ _ (Tropic.spot_intro q7 q11 2 q2 7 rfl rfl) (Tropic.Op.subRow q7 q2 q8)
                                                          have q14 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzNeg _ _ _ q13)
                                                          have q16 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q2 q8) (@stride_eq E))
                                                          let q19 := Q 0
                                                          have q20 := Tropic.Step.pow_zero_link q7 q19 (U ^ 1024) 1023 rfl
                                                          have q23 := fun (q18 : Tropic.Good q7 true true q8) => have q21 := (@Iff.mp (Tropic.Good q7 false false (U ^ 1024)) (Tropic.Good q7 false false q19) q20 (@Iff.mp _ _
                                                            (@Tropic.Step.pow_zero_link q7 _ q8 7 rfl) (@Tropic.Step.sign_zero q7 q8 (@Tropic.Step.pow_even q7 _ q8 4 rfl) q18)) :);
                                                            (@Iff.mp (0 < q19) (¬Tropic.Good q7 true true q19) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q19) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q7 q19 true q21) :)
                                                          have q25 := fun (q5 : ¬Tropic.Promo q7 true q8 q2) => have q15 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q11 2 q2 7 rfl rfl) q5 :);
                                                            have q17 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) q15 (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q12 q16) :);
                                                            (Tropic.Lin.finish q7 q11 true q8 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q7 _ 1 q8 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                               (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Lin.plus _ _ _ _ _ q14 _ q17) 0 (@Tropic.checked q7 q11 _ 7 rfl rfl) q23 :)
                                                          have q27 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q25)
                                                          have q31 := fun (q28 : Tropic.Good q7 false false q8) => have q29 := (Tropic.Step.of_zero q7 q19 true (@Iff.mp _ _ q20 (@Iff.mp _ _
                                                            (@Tropic.Step.pow_zero_link q7 _ q8 7 rfl) q28)) :); (@Iff.mp (0 < q19) (¬Tropic.Good q7 true true q19) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q19) (@And.left _ _
                                                                                                                    (@Q_large _)) q29 :)
                                                          let q32 := Tropic.Step.two q7
                                                          have q35 := @Iff.mp (1 ≤ q3) (Tropic.Good q7 true true q10) (Tropic.Op.leSub q7 q9 q3) (And.left (primeLog_size E))
                                                          have q36 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q7 q11 3 q10 7 rfl rfl) q35
                                                          have q40 := fun (q33 : ¬Tropic.Promo q7 true q9 q3) => have q34 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q11 4 q3 7 rfl rfl) q33 :);
                                                            have q37 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 4))) q34 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) q36 :);
                                                            have q38 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q11 _ q9 _ (@Tropic.Lin.radd q7 q11 q10 _ (@Tropic.spot_intro q7 q11 3 q10 7 rfl rfl) q3 _
                                                            (@Tropic.spot_intro q7 q11 4 q3 7 rfl rfl) q9 _ (Tropic.spot_intro q7 q11 5 q9 7 rfl rfl) (@Tropic.Op.subRow q7 q9 q3))) _ q37 :);
                                                            (Tropic.Lin.finish q7 q11 true q9 true (Tropic.Pack.spot (Nat.pow 7 5)) (Tropic.spot_intro q7 q11 5 q9 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 7 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q38 0 (@Tropic.checked q7 q11 _ 7 rfl rfl) (Tropic.Step.pos_one q7) :)
                                                          have q41 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q40)
                                                          have q44 := fun (q42 : Tropic.Good q7 false false q9) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q42)
                                                          have q47 := fun (q45 : ¬Tropic.Good q7 true false q3) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q40) (Tropic.Step.sign_cover _ _ q45)
                                                          have q55 := fun (q1 : ¬0 < q4) => have q50 := (fun (q49 : ¬Tropic.Good q7 true true q4) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q7 _ q4) q49) :); have q53 := (fun
                                                            (q26 : Tropic.Good q7 true false q2) => have q48 := (Tropic.Step.prod_sign q7 q2 q3 q4 rfl false false q26 (Classical.byContradiction q47) :);
                                                            have q51 := (Tropic.Step.sign_zero _ _ q48 (Classical.byContradiction q50) :); (Tropic.Step.prod_nz q7 q2 q3 q4 rfl (Tropic.Step.cmp_link _ q32 _ _ q27 q31)
                                                            (Tropic.Step.cmp_link _ q32 _ _ q41 q44) q51 :) :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q25) (Tropic.Step.sign_cover _ _ q53) :)
                                                          exact Classical.byContradiction q55)
                                                       | (set_option backward.isDefEq.respectTransparency false in
                                                          have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                          let q3 := stride E * primeLog E
                                                          have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                          let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                          let q7 := Tropic.Step.one q6
                                                          have q9 := fun (q4 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
                                                          let q10 := Tropic.Step.two q6
                                                          let q11 := Q 0
                                                          let q12 := W ^ 8
                                                          let q13 : (Tropic.Basis q6) := { base := 32795, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q11) (Tropic.fork q6 2 (fun h => stride E) fun h =>
                                                                                             primeLog E)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q3) fun h => U ^ 1024) (Tropic.fork q6 6 (fun h => q12) (Tropic.fork q6 7 (fun h =>
                                                            Tropic.Op.sub q6 (stride E) q12) fun h => Tropic.Op.sub q6 q7 (primeLog E)))) }
                                                          have q14 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q13 0 q7 32795 rfl rfl)
                                                          have q15 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q10 _ q14) 8192
                                                          have q16 := Tropic.spot_intro q6 q13 2 (stride E) 32795 rfl rfl
                                                          have q17 := Tropic.spot_intro q6 q13 3 (primeLog E) 32795 rfl rfl
                                                          have q19 := Tropic.Lin.ofZero _ _ true q12 _ (@Tropic.Lin.rzNeg q6 q13 _ (@Tropic.Lin.radd q6 q13 _ _ (@Tropic.spot_intro q6 q13 7 _ 32795 rfl rfl) q12 _
                                                            (Tropic.spot_intro q6 q13 6 q12 32795 rfl rfl) _ _ q16 (@Tropic.Op.subRow q6 _ q12)))
                                                          have q20 := Tropic.spot_intro q6 q13 7 (Tropic.Op.sub q6 (stride E) q12) 32795 rfl rfl
                                                          have q21 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ q12) (@stride_eq E))
                                                          have q24 := Tropic.Step.pow_zero_link q6 q11 (U ^ 1024) 1023 rfl
                                                          have q27 := fun (q23 : Tropic.Good q6 true true q12) => have q25 := (@Iff.mp (Tropic.Good q6 false false (U ^ 1024)) (Tropic.Good q6 false false q11) q24 (@Iff.mp _ _
                                                            (@Tropic.Step.pow_zero_link q6 _ q12 7 rfl) (@Tropic.Step.sign_zero q6 q12 (@Tropic.Step.pow_even q6 _ q12 4 rfl) q23)) :);
                                                            (@Iff.mp (0 < q11) (¬Tropic.Good q6 true true q11) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q11) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q6 q11 true q25) :)
                                                          have q29 := fun (q18 : ¬Tropic.Promo q6 true q12 (stride E)) => have q22 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32795 2)))
                                                            (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q16 q18) (Tropic.Pack.spot (Nat.pow 32795 7)) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q20 q21) :);
                                                            (Tropic.Lin.finish q6 q13 true q12 true (Tropic.Pack.spot (Nat.pow 32795 6)) (Tropic.spot_intro q6 q13 6 q12 32795 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32795 7)) (Tropic.Pack.spot (Nat.pow 32795 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32795 2))))) (Tropic.Pack.plus
                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32795 2))) (Tropic.Pack.spot (Nat.pow 32795 7)))) (Tropic.Lin.plus _ _ _ _ _ q19 _ q22) 0
                                                               (@Tropic.checked q6 q13 _ 32795 rfl rfl) q27 :)
                                                          have q30 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q29)
                                                          have q34 := fun (q31 : Tropic.Good q6 false false q12) => have q32 := (Tropic.Step.of_zero q6 q11 true (@Iff.mp _ _ q24 (@Iff.mp _ _
                                                            (@Tropic.Step.pow_zero_link q6 _ q12 7 rfl) q31)) :); (@Iff.mp (0 < q11) (¬Tropic.Good q6 true true q11) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q11) (@And.left _ _
                                                                                                                     (@Q_large _)) q32 :)
                                                          have q36 := Tropic.spot_intro q6 q13 8 (Tropic.Op.sub q6 q7 (primeLog E)) 32795 rfl rfl
                                                          have q37 := @Iff.mp (1 ≤ primeLog E) (Tropic.Good q6 true true (Tropic.Op.sub q6 q7 (primeLog E))) (Tropic.Op.leSub q6 q7 (primeLog E)) (And.left (primeLog_size E))
                                                          have q41 := fun (q35 : ¬Tropic.Promo q6 true q7 (primeLog E)) => have q38 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32795 3)))
                                                            (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q17 q35) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32795 8))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q36 q37) :);
                                                            have q39 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q13 _ q7 _ (@Tropic.Lin.radd q6 q13 _ _ (@Tropic.spot_intro q6 q13 8 _ 32795 rfl rfl) _ _ q17 q7 _
                                                            (Tropic.spot_intro q6 q13 0 q7 32795 rfl rfl) (@Tropic.Op.subRow q6 q7 _))) _ q38 :);
                                                            (Tropic.Lin.finish q6 q13 true q7 true (Tropic.Pack.spot (Nat.pow 32795 0)) (Tropic.spot_intro q6 q13 0 q7 32795 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.spot (Nat.pow 32795 8)) (Tropic.Pack.spot (Nat.pow 32795 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32795 0)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                               (Tropic.Pack.spot (Nat.pow 32795 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32795 8))))) q39 0 (@Tropic.checked q6 q13 _ 32795 rfl rfl) (Tropic.Step.pos_one q6) :)
                                                          have q42 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q41)
                                                          have q43 := Tropic.Step.prod_nz q6 (stride E) (primeLog E) q3 rfl (Tropic.Step.cmp_link _ q10 _ _ q30 q34) (Tropic.Step.cmp_link _ q10 _ _ q42 q9)
                                                          have q44 := Tropic.Mag.ofMul _ _ _ _ q16 _ _ q17 _ _ (Tropic.spot_intro q6 q13 4 q3 32795 rfl rfl) rfl q43
                                                          have q45 := Tropic.Mag.ofUnit _ _ q10 _ (Tropic.Mag.negUnit _ _ _ q44)
                                                          have q49 := Tropic.spot_intro q6 q13 5 (U ^ 1024) 32795 rfl rfl
                                                          have q52 := fun (q50 : Tropic.Good q6 false false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q6 true true q11) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q11) (@And.left _ _
                                                            (@Q_large _)) (Tropic.Step.of_zero q6 q11 true q50)
                                                          have q53 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q6 q13 1 q11 32795 rfl rfl) _ _ q49 _ rfl q52
                                                          have q54 := Tropic.Mag.ofUnit _ _ q10 _ (Tropic.Mag.negUnit _ _ _ q53)
                                                          have q60 := fun (q57 : Tropic.Good q6 false false (U ^ 1024)) => have q58 := (Tropic.Step.of_zero q6 q11 true (@Iff.mp _ _ q24 q57) :);
                                                            (@Iff.mp (0 < q11) (¬Tropic.Good q6 true true q11) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q11) (@And.left _ _ (@Q_large _)) q58 :)
                                                          have q61 := Tropic.Mag.ofPow _ _ _ _ q49 _ _ (Tropic.spot_intro q6 q13 6 q12 32795 rfl rfl) _ rfl q60
                                                          have q62 := Tropic.Mag.ofUnit _ _ q10 _ (Tropic.Mag.negUnit _ _ _ q61)
                                                          have q63 := Tropic.Mag.strong _ _ q10 _ _ _ (Tropic.spot_intro q6 q13 0 q7 32795 rfl rfl) _ _ (Tropic.spot_intro q6 q13 1 q11 32795 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                            (@And.right _ _ (@Q_large _))) q9
                                                          have q64 := Tropic.Mag.plus _ _ _ _ q62 _ (Tropic.Mag.times _ _ _ _ q63 8191)
                                                          have q65 := Tropic.Mag.plus _ _ _ _ q64 _ (@Tropic.Mag.plus q6 q13 q10 _ (@Tropic.Mag.weak q6 q13 q10 q10 q7 _ (Tropic.spot_intro q6 q13 0 q7 32795 rfl rfl) _ _ q17 q42 q9
                                                            (Tropic.Mag.rootMark q6 q10)) _ (@Tropic.Mag.weak q6 q13 q10 q10 q12 _ (Tropic.spot_intro q6 q13 6 q12 32795 rfl rfl) _ _ q16 q30 q34 (Tropic.Mag.rootMark q6 q10)))
                                                          have q66 := @Iff.mp _ (¬Tropic.Cmp q6 q10 q11 q7) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                                          have q67 := Tropic.checked q6 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32795 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32795 0)))) (Tropic.Pack.plus
                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 32795 0)) 8192) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                            (Nat.pow 32795 2)) (Tropic.Pack.spot (Nat.pow 32795 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32795 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                            (Nat.pow 32795 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32795 4)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                            (Nat.pow 32795 1)) 1024) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32795 5))))) 8))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                                            (Tropic.Pack.spot (Nat.pow 32795 5)) 8) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32795 6))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32795 1))
                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32795 0)))) 8191)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32795 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 32795 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32795 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32795 6)))))))) 32795 rfl rfl
                                                          have q69 := fun (q1 : ¬Much 2 1 q3) => have q47 := (fun (q46 : ¬Tropic.Cmp q6 q10 q3 q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q46) :); have q48 := (Tropic.Mag.weak _ _ _ _ _ _
                                                            (Tropic.spot_intro q6 q13 4 q3 32795 rfl rfl) _ _ (Tropic.spot_intro q6 q13 0 q7 32795 rfl rfl) (Classical.byContradiction q47) q43 (Tropic.Mag.rootMark q6 q10) :);
                                                            have q55 := (Tropic.Mag.plus _ _ _ _ q48 _ (Tropic.Mag.times _ _ _ _ q54 8) :); have q56 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q15 _ q45) _ q55 :);
                                                            have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q13 0 q7 32795 rfl rfl) _ _ (Tropic.spot_intro q6 q13 1 q11 32795 rfl rfl) q66 q9 _
                                                            (Tropic.Mag.plus _ _ _ _ q56 _ q65) q67 :); (Tropic.Mag.finish _ _ q68 :)
                                                          exact Classical.byContradiction q69)
                                                       | (set_option backward.isDefEq.respectTransparency false in
                                                          have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                          let q3 := stride E
                                                          let q4 := primeLog E
                                                          let q5 := q3 * q4
                                                          let q6 := U ^ 8193
                                                          have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                          let q9 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                                                          let q11 := Tropic.Step.two q9
                                                          let q14 := Q 0
                                                          have q16 := fun (q13 : Tropic.Good q9 false false q6) => @Iff.mp (0 < q14) (¬Tropic.Good q9 true true q14) (Tropic.Op.ltNot q9 (Tropic.Step.zero q9) q14) (@And.left _ _ (@Q_large _))
                                                            (@Iff.mp _ _ (@Tropic.Step.pow_odd q9 q14 q6 4096 rfl _) (@Tropic.Step.of_zero q9 q6 _ q13))
                                                          let q19 := Tropic.Step.one q9
                                                          have q25 := fun (q21 : Tropic.Good q9 false false q14) => have q22 := (Tropic.Step.of_zero q9 q6 true (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q9 q14 q6 8192 rfl) q21) :);
                                                            have q23 := (Iff.mp (Tropic.Step.pow_odd q9 q14 q6 4096 rfl true) q22 :);
                                                            (@Iff.mp (0 < q14) (¬Tropic.Good q9 true true q14) (Tropic.Op.ltNot q9 (Tropic.Step.zero q9) q14) (@And.left _ _ (@Q_large _)) q23 :)
                                                          let q26 := W ^ 8
                                                          let q27 := Tropic.Op.sub q9 q3 q26
                                                          let q28 : (Tropic.Basis q9) := { base := 16415, env := Tropic.fork q9 3 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q19) fun h => q14) (Tropic.fork q9 2 (fun h => q6) fun h => q3))
                                                                                             (Tropic.fork q9 5 (Tropic.fork q9 4 (fun h => q4) fun h => q5) (Tropic.fork q9 6 (fun h => U ^ 1024) (Tropic.fork q9 7 (fun h => q26) fun h =>
                                                            q27))) }
                                                          have q29 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q9 q28 1 q14 16415 rfl rfl) _ _ (Tropic.spot_intro q9 q28 2 q6 16415 rfl rfl) _ (@Eq.refl (Obj.El (fixed ℝ)) q6) q25
                                                          have q30 := Tropic.Mag.ofUnit _ _ q11 _ (Tropic.Mag.negUnit _ _ _ q29)
                                                          have q33 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q9 q28 q11 _ (@Tropic.Mag.ofPow q9 q28 q14 _ (Tropic.spot_intro q9 q28 1 q14 16415 rfl rfl) _ _
                                                            (@Tropic.spot_intro q9 q28 6 _ 16415 rfl rfl) 1024 rfl q25)) 8
                                                          have q34 := Tropic.spot_intro q9 q28 6 (U ^ 1024) 16415 rfl rfl
                                                          have q39 := fun (q35 : Tropic.Good q9 false false (U ^ 1024)) => have q36 := (Tropic.Step.of_zero q9 q6 true (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q9 q14 q6 8192 (@Eq.refl
                                                            (Obj.El (fixed ℝ)) q6)) (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q9 q14 _ 1023 rfl) q35)) :); have q37 := (Iff.mp (Tropic.Step.pow_odd q9 q14 q6 4096 rfl true) q36 :);
                                                            (@Iff.mp (0 < q14) (¬Tropic.Good q9 true true q14) (Tropic.Op.ltNot q9 (Tropic.Step.zero q9) q14) (@And.left _ _ (@Q_large _)) q37 :)
                                                          have q40 := Tropic.Mag.ofPow _ _ _ _ q34 _ _ (Tropic.spot_intro q9 q28 7 q26 16415 rfl rfl) _ (@Eq.refl (Obj.El (fixed ℝ)) q26) q39
                                                          have q41 := Tropic.Mag.plus _ _ _ _ q33 _ (Tropic.Mag.ofUnit _ _ q11 _ q40)
                                                          have q44 := Tropic.Lin.ofZero _ _ false q3 _ (@Tropic.Lin.rzNeg q9 q28 _ (@Tropic.Lin.radd q9 q28 q27 _ (@Tropic.spot_intro q9 q28 8 q27 16415 rfl rfl) q26 _
                                                            (Tropic.spot_intro q9 q28 7 q26 16415 rfl rfl) q3 _ (Tropic.spot_intro q9 q28 3 q3 16415 rfl rfl) (@Tropic.Op.subRow q9 q3 q26)))
                                                          have q46 := @Iff.mp _ (Tropic.Good q9 false false q27) (Tropic.Op.eqSub q9 q3 q26) (stride_eq E)
                                                          have q47 := Tropic.Lin.ofGood _ _ _ q3 _ _ _ (Tropic.spot_intro q9 q28 8 q27 16415 rfl rfl) q46
                                                          have q57 := @Iff.mp _ (¬Tropic.Cmp q9 q11 q14 q19) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                                          have q58 := Tropic.checked q9 q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16415 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16415 0)))) (Tropic.Pack.plus
                                                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 16415 1)) 8193) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16415 2)))))
                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16415 3)) (Tropic.Pack.spot (Nat.pow 16415 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 16415 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16415 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16415 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                            (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 16415 1)) 1024) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16415 6)))) 8) (Tropic.Pack.plus
                                                            (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 16415 6)) 8) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16415 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                            (Nat.pow 16415 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16415 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16415 7)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 16415 3)))))))) 16415 rfl rfl
                                                          have q60 := fun (q1 : ¬Much 2 q5 q6) => have q12 := (fun (q10 : ¬Tropic.Cmp q9 q11 q6 q5) => q1 (@Iff.mpr _ _ (@Iff.refl _) q10) :); have q18 := (fun
                                                            (q7 : Tropic.Good q9 false false q4) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q12) q16 (Tropic.Step.prod_right q9 q3 q4 q5 rfl q7) :);
                                                            have q20 := (Tropic.Step.cmp_link q9 q11 q4 q19 (And.right (primeLog_size E)) q18 :); have q31 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q28 2 q6 16415 rfl rfl) _ _
                                                            (Tropic.spot_intro q9 q28 5 q5 16415 rfl rfl) (Classical.byContradiction q12) q16 (Tropic.Mag.rootMark q9 q11) :); have q32 := (Tropic.Mag.plus _ _ _ _
                                                            (@Tropic.Mag.ofUnit q9 q28 q11 _ (@Tropic.Mag.ofMul q9 q28 q3 _ (@Tropic.spot_intro q9 q28 3 q3 16415 rfl rfl) q4 _ (@Tropic.spot_intro q9 q28 4 q4 16415 rfl rfl) q5 _
                                                            (@Tropic.spot_intro q9 q28 5 q5 16415 rfl rfl) rfl (@Tropic.Step.cmp_link q9 q11 q6 q5 (Classical.byContradiction q12) q16))) _ q31 :);
                                                            have q42 := (Tropic.Mag.weak q9 q28 q11 q11 q4 (Tropic.Pack.spot (Nat.pow 16415 4)) (Tropic.spot_intro q9 q28 4 q4 16415 rfl rfl) q19 (Tropic.Pack.spot (Nat.pow 16415 0))
                                                            (Tropic.spot_intro q9 q28 0 q19 16415 rfl rfl) (And.right (primeLog_size E)) q18 (Tropic.Mag.rootMark q9 q11) :); have q51 := (fun (q49 : Tropic.Good q9 false false q3) =>
                                                            Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q12) q16 (Tropic.Step.prod_left q9 q3 q4 q5 rfl q49) :); have q53 := (fun (q43 : ¬Tropic.Cmp q9 q11 q3 q26) =>
                                                            have q45 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q28 7 q26 16415 rfl rfl) q43 :); have q48 := (Tropic.Lin.plus q9 q28 false q3 (Tropic.Pack.spot
                                                            (Nat.pow 16415 7)) q45 (Tropic.Pack.spot (Nat.pow 16415 8)) q47 :); (Tropic.Lin.finish q9 q28 false q3 false (Tropic.Pack.spot (Nat.pow 16415 3))
                                                            (Tropic.spot_intro q9 q28 3 q3 16415 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16415 8)) (Tropic.Pack.spot
                                                            (Nat.pow 16415 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16415 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16415 7)) (Tropic.Pack.spot (Nat.pow 16415 8))))
                                                            (Tropic.Lin.plus _ _ _ _ _ q44 _ q48) 0 (@Tropic.checked q9 q28 _ 16415 rfl rfl) q51 :) :); have q54 := (Tropic.Mag.weak _ _ _ _ _ _
                                                            (Tropic.spot_intro q9 q28 3 q3 16415 rfl rfl) _ _ (Tropic.spot_intro q9 q28 7 q26 16415 rfl rfl) (Classical.byContradiction q53) q51 (Tropic.Mag.rootMark q9 q11) :);
                                                            have q55 := (Tropic.Mag.plus q9 q28 q11 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16415 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16415 4)))) q42 (Tropic.Pack.plus
                                                            (Tropic.Pack.spot (Nat.pow 16415 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16415 3)))) q54 :); have q56 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q30 _ q32) _
                                                            (Tropic.Mag.plus _ _ _ _ q41 _ q55) :); have q59 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q28 0 q19 16415 rfl rfl) _ _
                                                            (Tropic.spot_intro q9 q28 1 q14 16415 rfl rfl) q57 q20 _ q56 q58 :); (Tropic.Mag.finish _ _ q59 :)
                                                          exact Classical.byContradiction q60)
                                                       | (set_option backward.isDefEq.respectTransparency false in
                                                          let q2 := U ^ 8193
                                                          have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                          let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                          let q5 := Tropic.Step.zero q4
                                                          have q8 := fun (q6 : Tropic.Good q4 true true q2) => @Iff.mp (0 < Q 0) (¬Tropic.Good q4 true true (Q 0)) (Tropic.Op.ltNot q4 q5 (Q 0)) (@And.left _ _ (@Q_large _)) (@Iff.mp _ _
                                                            (@Tropic.Step.pow_odd q4 _ q2 4096 rfl _) q6)
                                                          have q9 := @Iff.mpr (0 < q2) (¬Tropic.Good q4 true true q2) (Tropic.Op.ltNot q4 q5 q2) q8
                                                          exact Classical.byContradiction (fun (q1 : ¬0 < q2) => q1 q9))
                                                       | (set_option backward.isDefEq.respectTransparency false in
                                                          have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                          let q3 := U ^ 8193
                                                          have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                          let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                          let q7 := Tropic.Step.two q6
                                                          let q10 := Q 0
                                                          have q12 := fun (q9 : Tropic.Good q6 false false q3) => @Iff.mp (0 < q10) (¬Tropic.Good q6 true true q10) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q10) (@And.left _ _ (@Q_large _))
                                                            (@Iff.mp _ _ (@Tropic.Step.pow_odd q6 q10 q3 4096 rfl _) (@Tropic.Step.of_zero q6 q3 _ q9))
                                                          have q14 := Tropic.spot_intro q6 ({ base := 32775, env := Tropic.fork q6 0 (fun h => Tropic.Step.one q6) (Tropic.fork q6 1 (fun h => q10) fun h => q3) }) 0
                                                            (Tropic.Step.one q6) 32775 rfl rfl
                                                          have q15 := Tropic.Mag.ofUnit _ _ q7 _ (Tropic.Mag.ofOne _ _ _ q14)
                                                          have q20 := fun (q16 : Tropic.Good q6 false false q10) => have q17 := (Tropic.Step.of_zero q6 q3 true (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q6 q10 q3 8192 rfl) q16) :);
                                                            have q18 := (Iff.mp (Tropic.Step.pow_odd q6 q10 q3 4096 rfl true) q17 :);
                                                            (@Iff.mp (0 < q10) (¬Tropic.Good q6 true true q10) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q10) (@And.left _ _ (@Q_large _)) q18 :)
                                                          have q21 := Tropic.spot_intro q6 ({ base := 32775, env := Tropic.fork q6 0 (fun h => Tropic.Step.one q6) (Tropic.fork q6 1 (fun h => q10) fun h => q3) }) 1 q10 32775 rfl rfl
                                                          have q22 := Tropic.spot_intro q6 ({ base := 32775, env := Tropic.fork q6 0 (fun h => Tropic.Step.one q6) (Tropic.fork q6 1 (fun h => q10) fun h => q3) }) 2 q3 32775 rfl rfl
                                                          have q23 := Tropic.Mag.ofPow _ _ _ _ q21 _ _ q22 _ (@Eq.refl (Obj.El (fixed ℝ)) q3) q20
                                                          have q24 := Tropic.Mag.ofUnit _ _ q7 _ (Tropic.Mag.negUnit _ _ _ q23)
                                                          have q25 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q15 8192) _ q24
                                                          have q28 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q10 (Tropic.Step.one q6)) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                                          have q29 := Tropic.checked q6 ({ base := 32775, env := Tropic.fork q6 0 (fun h => Tropic.Step.one q6) (Tropic.fork q6 1 (fun h => q10) fun h => q3) }) (Tropic.Pack.plus
                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32775 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32775 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                            (Tropic.Pack.spot (Nat.pow 32775 0)) 8192) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 32775 1)) 8193) (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 32775 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32775 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32775 2)))) (Tropic.Pack.times
                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32775 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32775 0)))) 8192)))) 32775 rfl rfl
                                                          have q31 := fun (q1 : ¬Much 2 1 q3) => have q8 := (fun (q4 : ¬Tropic.Cmp q6 q7 q3 (Tropic.Step.one q6)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q4) :);
                                                            have q13 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q8) q12 :); have q26 := (Tropic.Mag.strong _ _ q7 _ _ _ q14 _ _ q21 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                            (@Q_large _))) q13 :); have q27 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 _ q7 q7 q3 _ q22 _ _ q14 (Classical.byContradiction q8) q12 (@Tropic.Mag.rootMark q6 q7)) _
                                                            (Tropic.Mag.times _ _ _ _ q26 8192) :); have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ q21 q28 q13 _ (Tropic.Mag.plus _ _ _ _ q25 _ q27) q29 :); (Tropic.Mag.finish _ _ q30 :)
                                                          exact Classical.byContradiction q31))

theorem log_cut (i : Level) :
    hlog (cut E i) = 12 * level i * hlog (step E) := by
  (suffices q0 : ∀ (capture : Rack) (capture_1 : EC.Job E) (i : Fin capture.levels), Real.log (Nat.cast (Rack.cut capture capture_1 i)) = Nat.cast (nat_lit 12) * Nat.cast i.val * Real.log (Nat.cast (Rack.step capture capture_1)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed Rack
      have q35 := fun (q14 : ShelfModel.Stage) => have q33 := (fun (q15 : ShelfModel.Sample → Rack) (q16 : Rep q14 rack q15) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ q15
        (@Transfer.Prog.models_empty q14) q16 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ levelCount._proof_1 _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ levelCount _ (fun i => (q15 i).levels)
        (@Transfer.Prog.models_empty q14) q20 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q21 :); have q31 := (fun (q17 : ShelfModel.Sample → EC.Job E) (q18 : Rep q14 (job E) q17) => have q30 := (fun
        (q23 : Reidx q14) (q24 : (i : ShelfModel.Sample) → Fin (q15 (q23.run i)).levels) (q25 : Rep q23.stage i q24) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ (fun i => q15 (q23.run i))
        (@Transfer.Prog.models_empty q23.stage) (Rep.reidx q16 q23) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ (job E) _ (fun i => q17 (q23.run i)) q26 (Rep.reidx q18 q23) :);
        have q28 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.2.levels) Level _ i _ q24 q27 q25 :); have q29 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Rack.cut ρ.1.1.2 ρ.1.2 ρ.2) _ (fixed ℕ) _ q28
        (@Transfer.tr_std q23.stage Type ℕ) :); (Transfer.doneBase q23.stage _ q29 :) :); (Transfer.discharge _ _ Level _ _ q22 q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 Type (EC.Job E)) q31 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 Type Rack) q33 :)
      have q44 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 10)
      have q45 := @instMulHy._proof_1 ℝ Real.instMul (12 * level i) (hlog (step E))
      have q67 := fun (q55 : ShelfModel.Stage) => have q65 := (fun (q56 : ShelfModel.Sample → Rack) (q57 : Rep q55 rack q56) => have q60 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ q56
        (@Transfer.Prog.models_empty q55) q57 :); have q63 := (fun (q58 : ShelfModel.Sample → EC.Job E) (q59 : Rep q55 (job E) q58) => have q61 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _
        (job E) _ q58 q60 q59 :); have q62 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Rack.step ρ.1.2 ρ.2) _ (fixed ℕ) _ q61 (@Transfer.tr_std q55 Type ℕ) :); (Transfer.doneBase q55 _ q62 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q55 Type (EC.Job E)) q63 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q55 Type Rack) q65 :)
      have q84 := fun (q1 : ShelfModel.Stage) => have q82 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q8 := (Transfer.Prog.rep_read _ _ _ _ _ levelCount._proof_1 _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ levelCount _ (fun i => (q2 i).levels) (@Transfer.Prog.models_empty q1) q8 :);
        have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q9 :); have q80 := (fun (q5 : ShelfModel.Sample → EC.Job E) (q6 : Rep q1 (job E) q5) => have q79 := (fun (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → Fin (q2
        (q11.run i)).levels) (q13 : Rep q11.stage i q12) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ (fun i => q2 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q3 q11) :);
        have q37 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ (job E) _ (fun i => q5 (q11.run i)) q36 (Rep.reidx q6 q11) :); have q38 := (Transfer.Prog.models_push _ (fun ρ =>
        Fin ρ.1.2.levels) Level _ i _ q12 q37 q13 :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q35) _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (cutN E i) _ (fun i => Rack.cut (q2
        (q11.run i)) (q5 (q11.run i)) (q12 i)) (@Transfer.Prog.models_empty q11.stage) q39 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (cutN E i)) _ q40 :);
        have q42 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (cut E i) _ (fun i => Nat.cast (Rack.cut (q2 (q11.run i)) (q5 (q11.run i)) (q12 i))) (@Transfer.Prog.models_empty q11.stage) q41 :);
        have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (cut E i)) _ q42 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 12 _ (fun i => Nat.cast 12) (@Transfer.Prog.models_empty q11.stage)
        (@Transfer.tr_std q11.stage ℝ (Nat.cast 12)) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ levelCount _ (fun i => (q2 (q11.run i)).levels) (@Transfer.Prog.models_empty q11.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ _ levelCount._proof_1 _ q36) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin levelCount) _ i _ q12 q47 q13 :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hval._proof_1 levelCount i) _ q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q12 i).val) (@Transfer.Prog.models_empty q11.stage) q49 :);
        have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hval i)) _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (level i) _ (fun i => Nat.cast (q12 i).val) q46 q51 :);
        have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul 12 (level i)) _ q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (12 * level i) _ (fun i => Nat.cast 12 * Nat.cast
        (q12 i).val) (@Transfer.Prog.models_empty q11.stage) q53 :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q67) _ q37 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (stepN E) _
        (fun i => Rack.step (q2 (q11.run i)) (q5 (q11.run i))) (@Transfer.Prog.models_empty q11.stage) q68 :); have q70 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (stepN E)) _ q69 :);
        have q71 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (step E) _ (fun i => Nat.cast (Rack.step (q2 (q11.run i)) (q5 (q11.run i)))) (@Transfer.Prog.models_empty q11.stage) q70 :);
        have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (step E)) _ q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hlog (step E)) _ (fun i => Real.log (Nat.cast (Rack.step (q2 (q11.run i)) (q5
        (q11.run i))))) q54 q72 :); have q74 := (Transfer.tr_eq _ _ (hlog (cut E i)) _ _ _ q43 (Transfer.Prog.rep_read _ _ _ _ _ q45 _ q73) :); have q77 := (fun (q75 : ShelfModel.Sample) => q0 (q2 (q11.run q75)) (q5 (q11.run q75))
        (q12 q75) :); (Transfer.doneBase q11.stage _ (Transfer.finish _ _ q74 q77) :) :); (Transfer.discharge _ _ Level _ _ q10 q79 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (EC.Job E)) q80 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q82 :)
      exact Transfer.doneClose _ _ q84); clear i; intro capture capture i)
  simp [Rack.cut, Real.log_pow]

theorem log_side (i : Level) :
    hlog (side E i) = height E i * primeLog E := by
  (suffices q0 : ∀ (capture : Rack) (capture_1 : EC.Job E) (i : Fin capture.levels), Real.log (Nat.cast (Rack.side capture capture_1 i)) = Nat.cast (Rack.height capture capture_1 i) * Real.log (Nat.cast (EC.Base.ℓ E.toBase)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed Rack
      have q14 := @hnatCast._proof_1 ℝ Real.instNatCast (sideN E i)
      have q36 := fun (q15 : ShelfModel.Stage) => have q34 := (fun (q16 : ShelfModel.Sample → Rack) (q17 : Rep q15 rack q16) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ q16
        (@Transfer.Prog.models_empty q15) q17 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ levelCount._proof_1 _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ levelCount _ (fun i => (q16 i).levels)
        (@Transfer.Prog.models_empty q15) q21 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q22 :); have q32 := (fun (q18 : ShelfModel.Sample → EC.Job E) (q19 : Rep q15 (job E) q18) => have q31 := (fun
        (q24 : Reidx q15) (q25 : (i : ShelfModel.Sample) → Fin (q16 (q24.run i)).levels) (q26 : Rep q24.stage i q25) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ (fun i => q16 (q24.run i))
        (@Transfer.Prog.models_empty q24.stage) (Rep.reidx q17 q24) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ (job E) _ (fun i => q18 (q24.run i)) q27 (Rep.reidx q19 q24) :);
        have q29 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.2.levels) Level _ i _ q25 q28 q26 :); have q30 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Rack.side ρ.1.1.2 ρ.1.2 ρ.2) _ (fixed ℕ) _ q29
        (@Transfer.tr_std q24.stage Type ℕ) :); (Transfer.doneBase q24.stage _ q30 :) :); (Transfer.discharge _ _ Level _ _ q23 q31 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15 Type (EC.Job E)) q32 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15 Type Rack) q34 :)
      have q46 := @instMulHy._proof_1 ℝ Real.instMul (height E i) (primeLog E)
      have q47 := @hnatCast._proof_1 ℝ Real.instNatCast (heightN E i)
      have q69 := fun (q48 : ShelfModel.Stage) => have q67 := (fun (q49 : ShelfModel.Sample → Rack) (q50 : Rep q48 rack q49) => have q53 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ q49
        (@Transfer.Prog.models_empty q48) q50 :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ levelCount._proof_1 _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ levelCount _ (fun i => (q49 i).levels)
        (@Transfer.Prog.models_empty q48) q54 :); have q56 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q55 :); have q65 := (fun (q51 : ShelfModel.Sample → EC.Job E) (q52 : Rep q48 (job E) q51) => have q64 := (fun
        (q57 : Reidx q48) (q58 : (i : ShelfModel.Sample) → Fin (q49 (q57.run i)).levels) (q59 : Rep q57.stage i q58) => have q60 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ (fun i => q49 (q57.run i))
        (@Transfer.Prog.models_empty q57.stage) (Rep.reidx q50 q57) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ (job E) _ (fun i => q51 (q57.run i)) q60 (Rep.reidx q52 q57) :);
        have q62 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.2.levels) Level _ i _ q58 q61 q59 :); have q63 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Rack.height ρ.1.1.2 ρ.1.2 ρ.2) _ (fixed ℕ) _ q62
        (@Transfer.tr_std q57.stage Type ℕ) :); (Transfer.doneBase q57.stage _ q63 :) :); (Transfer.discharge _ _ Level _ _ q56 q64 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q48 Type (EC.Job E)) q65 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q48 Type Rack) q67 :)
      have q88 := fun (q1 : ShelfModel.Stage) => have q86 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q8 := (Transfer.Prog.rep_read _ _ _ _ _ levelCount._proof_1 _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ levelCount _ (fun i => (q2 i).levels) (@Transfer.Prog.models_empty q1) q8 :);
        have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q9 :); have q84 := (fun (q5 : ShelfModel.Sample → EC.Job E) (q6 : Rep q1 (job E) q5) => have q83 := (fun (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → Fin (q2
        (q11.run i)).levels) (q13 : Rep q11.stage i q12) => have q37 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ (fun i => q2 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q3 q11) :);
        have q38 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ (job E) _ (fun i => q5 (q11.run i)) q37 (Rep.reidx q6 q11) :); have q39 := (Transfer.Prog.models_push _ (fun ρ =>
        Fin ρ.1.2.levels) Level _ i _ q12 q38 q13 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q36) _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (sideN E i) _ (fun i => Rack.side
        (q2 (q11.run i)) (q5 (q11.run i)) (q12 i)) (@Transfer.Prog.models_empty q11.stage) q40 :); have q42 := (@Transfer.Prog.models_empty q11.stage :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ q14 _ q41 :);
        have q44 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (side E i) _ (fun i => Nat.cast (Rack.side (q2 (q11.run i)) (q5 (q11.run i)) (q12 i))) q42 q43 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1
        (side E i)) _ q44 :); have q70 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q69) _ q39 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (heightN E i) _ (fun i => Rack.height (q2 (q11.run i)) (q5
        (q11.run i)) (q12 i)) q42 q70 :); have q72 := (Transfer.Prog.rep_read _ _ _ _ _ q47 _ q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (height E i) _ (fun i => Nat.cast (Rack.height (q2 (q11.run i)) (q5
        (q11.run i)) (q12 i))) q42 q72 :); have q74 := (@Transfer.tr_std q11.stage ℝ (Nat.cast (EC.Base.ℓ E.toBase)) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (primeBase E) _ (fun i => Nat.cast
        (EC.Base.ℓ E.toBase)) q42 q74 :); have q76 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (primeBase E)) _ q75 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (primeLog E) _ (fun i => Real.log (Nat.cast
        (EC.Base.ℓ E.toBase))) q73 q76 :); have q78 := (Transfer.tr_eq _ _ (hlog (side E i)) _ _ _ q45 (Transfer.Prog.rep_read _ _ _ _ _ q46 _ q77) :); have q81 := (fun (q79 : ShelfModel.Sample) => q0 (q2 (q11.run q79)) (q5 (q11.run q79))
        (q12 q79) :); (Transfer.doneBase q11.stage _ (Transfer.finish _ _ q78 q81) :) :); (Transfer.discharge _ _ Level _ _ q10 q83 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (EC.Job E)) q84 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q86 :)
      exact Transfer.doneClose _ _ q88); clear i; intro capture capture i)
  simp [Rack.side, Real.log_pow]

set_option maxHeartbeats 4000000 in
theorem cut_size (i : Level) :
    1 ≤ cut E i ∧ 1 ≺ₐ[cut E i] expJ 1 := by
  have p : 1 ≤ cut E i := by
    (suffices q0 : ∀ (capture : Rack), ∀ (x4 : EC.Job E), ∀ (x5 : Fin capture.levels), @LE.le ℝ _ 1 (Nat.cast (Rack.cut capture x4 x5)) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q35 := fun (q14 : ShelfModel.Stage) => have q33 := (fun (q15 : ShelfModel.Sample → Rack) (q16 : Rep q14 rack q15) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q15
          (@Transfer.Prog.models_empty q14) q16 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ levelCount._proof_1 _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ levelCount _ (fun i => (q15 i).levels)
          (@Transfer.Prog.models_empty q14) q20 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q21 :); have q31 := (fun (q17 : ShelfModel.Sample → EC.Job E) (q18 : Rep q14 (job E) q17) => have q30 := (fun
          (q23 : Reidx q14) (q24 : (i : ShelfModel.Sample) → Fin (q15 (q23.run i)).levels) (q25 : Rep q23.stage i q24) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ (fun i => q15 (q23.run i))
          (@Transfer.Prog.models_empty q23.stage) (Rep.reidx q16 q23) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ (job E) _ (fun i => q17 (q23.run i)) q26 (Rep.reidx q18 q23) :);
          have q28 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.2.levels) Level _ i _ q24 q27 q25 :); have q29 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => Rack.cut ρ.1.1.2 ρ.1.2 ρ.2) _ (fixed ℕ) _ q28
          (@Transfer.tr_std q23.stage Type ℕ) :); (Transfer.doneBase q23.stage _ q29 :) :); (Transfer.discharge _ _ Level _ _ q22 q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 Type (EC.Job E)) q31 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 Type Rack) q33 :)
        have q53 := fun (q1 : ShelfModel.Stage) => have q51 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _ levelCount._proof_1 _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ levelCount _ (fun i => (q2 i).levels)
          (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q8 :); have q49 := (fun (q4 : ShelfModel.Sample → EC.Job E) (q5 : Rep q1 (job E) q4) => have q48 := (fun (q10 : Reidx q1)
          (q11 : (i : ShelfModel.Sample) → Fin (q2 (q10.run i)).levels) (q12 : Rep q10.stage i q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q10.stage)
          (@Transfer.tr_std q10.stage ℝ 1) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ (fun i => q2 (q10.run i)) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q3 q10) :);
          have q37 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ (job E) _ (fun i => q4 (q10.run i)) q36 (Rep.reidx q5 q10) :); have q38 := (Transfer.Prog.models_push _ (fun ρ =>
          Fin ρ.1.2.levels) Level _ i _ q11 q37 q12 :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q35) _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (cutN E i) _ (fun i => Rack.cut
          (q2 (q10.run i)) (q4 (q10.run i)) (q11 i)) (@Transfer.Prog.models_empty q10.stage) q39 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (cutN E i)) _ q40 :);
          have q42 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (cut E i) _ (fun i => Nat.cast (Rack.cut (q2 (q10.run i)) (q4 (q10.run i)) (q11 i))) q13 q41 :); have q43 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 ≤ ρ.2) _ _ q42 :); have q46 := (fun (q44 : ShelfModel.Sample) => q0 (q2 (q10.run q44)) (q4 (q10.run q44)) (q11 q44) :); (Transfer.doneBase q10.stage _ (Transfer.finish _ _ q43 q46) :) :);
          (Transfer.discharge _ _ Level _ _ q9 q48 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (EC.Job E)) q49 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q51 :)
        exact Transfer.doneClose _ _ q53); clear i; intro capture capture i)
    exact_mod_cast (Nat.succ_le_of_lt (NeZero.pos _))
  refine ⟨p, log_gap_lt (by (set_option backward.isDefEq.respectTransparency false in
                             have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                             let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                             have q6 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (Tropic.Step.one q4) (cut E i)) (Tropic.fork q4 1 (fun h => cut E i) fun h => Tropic.Step.one q4) }) 1
                               (cut E i) 7 rfl rfl
                             have q8 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (Tropic.Step.one q4) (cut E i)) (Tropic.fork q4 1 (fun h => cut E i) fun h => Tropic.Step.one q4) }) 0
                               (Tropic.Op.sub q4 (Tropic.Step.one q4) (cut E i)) 7 rfl rfl
                             have q9 := Tropic.Op.leSub q4 (Tropic.Step.one q4) (cut E i)
                             have q10 := @Iff.mp (1 ≤ cut E i) (Tropic.Good q4 true true (Tropic.Op.sub q4 (Tropic.Step.one q4) (cut E i))) q9 p
                             have q11 := Tropic.Lin.ofGood _ _ _ (Tropic.Step.one q4) _ _ _ q8 q10
                             have q15 := fun (q1 : ¬0 < cut E i) => have q5 := (fun (q2 : ¬Tropic.Good q4 true true (cut E i)) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q4 _ _) q2) :); have q7 := (Tropic.Lin.ofGood _ _ _
                               (Tropic.Step.one q4) _ _ _ q6 (Classical.byContradiction q5) :); have q12 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) q7 (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 7 0))) q11 :); have q13 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero _ _ _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) _ _
                               (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) (@Tropic.Op.subRow _ _ _))) _ q12 :);
                               (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) _ q13 0 (@Tropic.checked q4 _ _ 7 rfl rfl) (Tropic.Step.pos_one q4) :)
                             exact Classical.byContradiction q15)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                        have q2 := fun (q1 : ¬0 < expJ 1) => q1 (@And.left _ _ (@expJ_large _))
                                                                        exact Classical.byContradiction q2)) ?_ ?_ ?_⟩ <;> rw [log_expJ] <;>
    simp only [Nat.reduceAdd] <;> (first
                                   | (set_option backward.isDefEq.respectTransparency false in
                                      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                      let q3 := hlog (cut E i)
                                      have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                      let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                      let q7 := Tropic.Step.one q6
                                      have q9 := fun (q4 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
                                      have q10 := Q_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 200 rfl)
                                      let q11 := Q 0
                                      have q12 := @Iff.mp _ (¬Tropic.Cmp q6 q11 (Q 200) q7) (@Iff.refl _) q10
                                      have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 10)
                                      let q14 := level i
                                      let q15 := 12 * q14
                                      let q16 := hlog (step E)
                                      let q17 := stride E
                                      let q18 : (Tropic.Basis q6) := { base := 32811, env := Tropic.fork q6 9 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Q 200) (Tropic.fork q6 2 (fun h => J ^ 2)
                                                                         (Tropic.fork q6 3 (fun h => q3) fun h => q15))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => q16) fun h => q15 * q16) (Tropic.fork q6 7 (fun h => q17)
                                                                         (Tropic.fork q6 8 (fun h => primeLog E) fun h => q17 * primeLog E)))) (Tropic.fork q6 14 (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => q11) fun h => U ^ 1024)
                                        (Tropic.fork q6 12 (fun h => W ^ 8) (Tropic.fork q6 13 (fun h => Tropic.Step.cost q6 q11) fun h => q14))) (Tropic.fork q6 16 (Tropic.fork q6 15 (fun h => Tropic.Op.sub q6 q3 (q15 * q16)) fun h =>
                                        Tropic.Op.sub q6 q16 (q17 * primeLog E)) (Tropic.fork q6 17 (fun h => Tropic.Op.sub q6 q7 (primeLog E)) (Tropic.fork q6 18 (fun h => Tropic.Op.sub q6 (Q 200) q14) fun h => Tropic.Op.sub q6 q17
                                        (W ^ 8))))) }
                                      have q19 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q6 q18 1 (Q 200) 32811 rfl rfl) _ _ (Tropic.spot_intro q6 q18 2 (J ^ 2) 32811 rfl rfl) _ (@Eq.refl (Obj.El (fixed ℝ)) (J ^ 2))
                                        (Tropic.Step.cmp_z _ _ _ _ q12)
                                      have q20 := Tropic.Mag.ofUnit _ _ q11 _ (Tropic.Mag.negUnit _ _ _ q19)
                                      let q22 := Tropic.Step.two q6
                                      have q26 := fun (q24 : Tropic.Good q6 false false (J ^ 2)) => Tropic.Step.cmp_z _ _ _ _ q12 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 _ _ 1 (@Eq.refl (Obj.El (fixed ℝ)) (J ^ 2))) q24)
                                      have q29 := Tropic.Lin.ofZero _ _ false q3 _ (@Tropic.Lin.rzNeg q6 q18 _ (@Tropic.Lin.radd q6 q18 _ _ (@Tropic.spot_intro q6 q18 15 _ 32811 rfl rfl) _ _
                                        (@Tropic.spot_intro q6 q18 6 _ 32811 rfl rfl) q3 _ (Tropic.spot_intro q6 q18 3 q3 32811 rfl rfl) (@Tropic.Op.subRow q6 q3 _)))
                                      have q31 := Tropic.spot_intro q6 q18 15 (Tropic.Op.sub q6 q3 (q15 * q16)) 32811 rfl rfl
                                      have q32 := @Iff.mp _ (Tropic.Good q6 false false (Tropic.Op.sub q6 q3 (q15 * q16))) (@Tropic.Op.eqSub q6 q3 _) (log_cut E i)
                                      have q41 := Tropic.spot_intro q6 q18 8 (primeLog E) 32811 rfl rfl
                                      have q42 := Tropic.spot_intro q6 q18 9 (q17 * primeLog E) 32811 rfl rfl
                                      have q44 := Tropic.Lin.ofZero _ _ false q16 _ (@Tropic.Lin.rzNeg q6 q18 _ (@Tropic.Lin.radd q6 q18 _ _ (@Tropic.spot_intro q6 q18 16 _ 32811 rfl rfl) _ _ q42 q16 _
                                        (Tropic.spot_intro q6 q18 5 q16 32811 rfl rfl) (@Tropic.Op.subRow q6 q16 _)))
                                      have q45 := Tropic.spot_intro q6 q18 16 (Tropic.Op.sub q6 q16 (q17 * primeLog E)) 32811 rfl rfl
                                      have q46 := @Iff.mp _ (Tropic.Good q6 false false (Tropic.Op.sub q6 q16 (q17 * primeLog E))) (Tropic.Op.eqSub q6 q16 (q17 * primeLog E)) (log_step E)
                                      have q55 := Tropic.spot_intro q6 q18 11 (U ^ 1024) 32811 rfl rfl
                                      have q58 := fun (q56 : Tropic.Good q6 false false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q6 true true q11) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q11) (@And.left _ _ (@Q_large _))
                                        (Tropic.Step.of_zero q6 q11 true q56)
                                      have q59 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q6 q18 10 q11 32811 rfl rfl) _ _ q55 _ rfl q58
                                      have q60 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q11 _ q59) 8
                                      have q62 := Tropic.spot_intro q6 q18 12 (W ^ 8) 32811 rfl rfl
                                      have q66 := fun (q63 : Tropic.Good q6 false false (U ^ 1024)) => have q64 := (Tropic.Step.of_zero q6 q11 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 q11 _ 1023 rfl) q63) :);
                                        (@Iff.mp (0 < q11) (¬Tropic.Good q6 true true q11) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q11) (@And.left _ _ (@Q_large _)) q64 :)
                                      have q67 := Tropic.Mag.ofUnit _ _ q11 _ (Tropic.Mag.ofPow _ _ _ _ q55 _ _ q62 _ rfl q66)
                                      have q69 := Tropic.spot_intro q6 q18 17 (Tropic.Op.sub q6 q7 (primeLog E)) 32811 rfl rfl
                                      have q70 := @Iff.mp (1 ≤ primeLog E) (Tropic.Good q6 true true (Tropic.Op.sub q6 q7 (primeLog E))) (Tropic.Op.leSub q6 q7 (primeLog E)) (And.left (primeLog_size E))
                                      have q74 := fun (q68 : ¬Tropic.Promo q6 true q7 (primeLog E)) => have q71 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32811 8))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q41 q68)
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32811 17))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q69 q70) :); have q72 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q18 _ q7 _
                                        (@Tropic.Lin.radd q6 q18 _ _ (@Tropic.spot_intro q6 q18 17 _ 32811 rfl rfl) _ _ q41 q7 _ (Tropic.spot_intro q6 q18 0 q7 32811 rfl rfl) (@Tropic.Op.subRow q6 q7 _))) _ q71 :);
                                        (Tropic.Lin.finish q6 q18 true q7 true (Tropic.Pack.spot (Nat.pow 32811 0)) (Tropic.spot_intro q6 q18 0 q7 32811 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                           (Nat.pow 32811 17)) (Tropic.Pack.spot (Nat.pow 32811 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32811 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32811 8)))
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32811 17))))) q72 0 (@Tropic.checked q6 q18 _ 32811 rfl rfl) (Tropic.Step.pos_one q6) :)
                                      have q75 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q74)
                                      have q76 := Tropic.Mag.weak _ _ _ q22 _ _ q41 _ _ (Tropic.spot_intro q6 q18 0 q7 32811 rfl rfl) (And.right (primeLog_size E)) (Tropic.Step.cmp_link _ q22 _ _ q75 q9) (Tropic.Mag.twoMark q6 q11)
                                      have q78 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q18 13 _ 32811 rfl rfl) (Tropic.Mag.rootMark q6 q11)
                                      have q82 := Tropic.Op.scaleMul q6 12 q14 q15 1 12 rfl (Tropic.Op.castRow q6 12)
                                      have q83 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q18 4 q15 32811 rfl rfl) _ _ (Tropic.spot_intro q6 q18 14 q14 32811 rfl rfl) _ _ q82
                                      have q84 := Tropic.Lin.ofZero _ _ false q15 _ (Tropic.Lin.rzNeg _ _ _ q83)
                                      have q94 := Tropic.Lin.ofZero _ _ true q14 _ (@Tropic.Lin.rzNeg q6 q18 _ (@Tropic.Lin.radd q6 q18 _ _ (@Tropic.spot_intro q6 q18 18 _ 32811 rfl rfl) q14 _
                                        (Tropic.spot_intro q6 q18 14 q14 32811 rfl rfl) _ _ (Tropic.spot_intro q6 q18 1 (Q 200) 32811 rfl rfl) (@Tropic.Op.subRow q6 _ q14)))
                                      have q98 := fun (q96 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 (Q 200) q14)) => Iff.mp (Tropic.Op.ltNot q6 q14 (Q 200)) (And.right (level_range i)) (@Iff.mpr _ _ (@Tropic.Op.leSub q6 _ q14)
                                        (@Tropic.Step.sign_cover q6 _ q96))
                                      have q99 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro q6 q18 18 _ 32811 rfl rfl) (Classical.byContradiction q98)
                                      have q111 := Tropic.Lin.ofZero _ _ false q17 _ (@Tropic.Lin.rzNeg q6 q18 _ (@Tropic.Lin.radd q6 q18 _ _ (@Tropic.spot_intro q6 q18 19 _ 32811 rfl rfl) _ _ q62 q17 _
                                        (Tropic.spot_intro q6 q18 7 q17 32811 rfl rfl) (@Tropic.Op.subRow q6 q17 _)))
                                      have q113 := Tropic.spot_intro q6 q18 19 (Tropic.Op.sub q6 q17 (W ^ 8)) 32811 rfl rfl
                                      have q114 := @Iff.mp _ (Tropic.Good q6 false false (Tropic.Op.sub q6 q17 (W ^ 8))) (Tropic.Op.eqSub q6 q17 (W ^ 8)) (stride_eq E)
                                      have q125 := Tropic.checked q6 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32811 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32811 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 32811 1)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32811 2))))) (Tropic.Pack.plus
                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32811 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32811 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32811 4))
                                        (Tropic.Pack.spot (Nat.pow 32811 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32811 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                        (Nat.pow 32811 7)) (Tropic.Pack.spot (Nat.pow 32811 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32811 9)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                        (Nat.pow 32811 10)) 1024) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32811 11)))) 8)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 32811 11)) 8)
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32811 12)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32811 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32811 8))))))) (Tropic.Pack.plus
                                        (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32811 13))) 8192) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32811 13))
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32811 10)))) 8192) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32811 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32811 3)))))) (Tropic.Pack.plus
                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32811 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32811 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32811 1))
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32811 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32811 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32811 5))))
                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32811 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32811 7))))))))) 32811 rfl rfl
                                      have q127 := fun (q1 : ¬Much 2 q3 (J ^ 2)) => have q23 := (fun (q21 : ¬Tropic.Cmp q6 q22 (J ^ 2) q3) => q1 (@Iff.mpr _ _ (@Iff.refl _) q21) :); have q27 := (Tropic.Mag.weak _ _ _ _ _ _
                                        (Tropic.spot_intro q6 q18 2 (J ^ 2) 32811 rfl rfl) _ _ (Tropic.spot_intro q6 q18 3 q3 32811 rfl rfl) (Classical.byContradiction q23) q26 (Tropic.Mag.twoMark q6 q11) :);
                                        have q34 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q23) q26 :); have q36 := (fun (q28 : ¬Tropic.Cmp q6 q22 q3 (q15 * q16)) => have q30 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                        (@Tropic.spot_intro q6 q18 6 _ 32811 rfl rfl) q28 :); have q33 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 32811 6)) q30 (Tropic.Pack.spot (Nat.pow 32811 15))
                                        (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q31 q32) :); (Tropic.Lin.finish q6 q18 false q3 false (Tropic.Pack.spot (Nat.pow 32811 3)) (Tropic.spot_intro q6 q18 3 q3 32811 rfl rfl) (Tropic.Pack.plus
                                        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32811 15)) (Tropic.Pack.spot (Nat.pow 32811 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32811 3)))))
                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32811 6)) (Tropic.Pack.spot (Nat.pow 32811 15)))) (Tropic.Lin.plus _ _ _ _ _ q29 _ q33) 0 (@Tropic.checked q6 q18 _ 32811 rfl rfl) q34 :) :);
                                        have q37 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) q34 :); have q38 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q18 4 q15 32811 rfl rfl) _ _
                                        (Tropic.spot_intro q6 q18 5 q16 32811 rfl rfl) _ _ (@Tropic.spot_intro q6 q18 6 _ 32811 rfl rfl) rfl q37 :); have q39 := (Tropic.Mag.ofUnit _ _ q11 _ q38 :); have q40 := (Tropic.Mag.plus _ _ _ _ q20 _
                                        (Tropic.Mag.plus _ _ _ _ q27 _ q39) :); have q50 := (fun (q48 : Tropic.Good q6 false false q16) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) q34
                                        (@Tropic.Step.prod_right q6 q15 q16 _ rfl q48) :); have q52 := (fun (q43 : ¬Tropic.Cmp q6 q22 q16 (q17 * primeLog E)) => have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 32811 9))
                                        (Tropic.Lin.ofSmall _ _ false _ false _ _ q42 q43) (Tropic.Pack.spot (Nat.pow 32811 16)) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q45 q46) :); (Tropic.Lin.finish q6 q18 false q16 false (Tropic.Pack.spot
                                        (Nat.pow 32811 5)) (Tropic.spot_intro q6 q18 5 q16 32811 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32811 16)) (Tropic.Pack.spot
                                        (Nat.pow 32811 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32811 5))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32811 9)) (Tropic.Pack.spot (Nat.pow 32811 16))))
                                        (Tropic.Lin.plus _ _ _ _ _ q44 _ q47) 0 (@Tropic.checked q6 q18 _ 32811 rfl rfl) q50 :) :); have q53 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q52) q50 :);
                                        have q54 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q18 7 q17 32811 rfl rfl) _ _ q41 _ _ q42 rfl q53 :); have q61 := (Tropic.Mag.ofUnit _ _ q11 _ q54 :); have q77 := (Tropic.Mag.plus _ _ _ _
                                        (Tropic.Mag.plus _ _ _ _ q61 _ q60) _ (Tropic.Mag.plus _ _ _ _ q67 _ q76) :); have q79 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 q18 q11 _ (@Tropic.Mag.weak q6 q18 q11 q22 q11 _
                                        (Tropic.spot_intro q6 q18 10 q11 32811 rfl rfl) _ _ (@Tropic.spot_intro q6 q18 13 _ 32811 rfl rfl) (@Tropic.Step.cost_lb q6 q11) q58 (Tropic.Mag.twoMark q6 q11)) 8192) _
                                        (@Tropic.Mag.weak q6 q18 q11 q22 q3 _ (Tropic.spot_intro q6 q18 3 q3 32811 rfl rfl) _ _ (@Tropic.spot_intro q6 q18 6 _ 32811 rfl rfl) (Classical.byContradiction q36) q34
                                        (Tropic.Mag.twoMark q6 q11)) :); have q80 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q78 8192) _ q79 :); have q89 := (fun (q87 : Tropic.Good q6 false false q15) =>
                                        Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) q34 (@Tropic.Step.prod_left q6 q15 q16 _ rfl q87) :); have q91 := (fun (q81 : ¬Tropic.Cmp q6 q22 q15 q14) =>
                                        have q85 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q18 14 q14 32811 rfl rfl) q81 :); have q86 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 32811 14))) q85 12 :); (Tropic.Lin.finish q6 q18 false q15 true (Tropic.Pack.spot (Nat.pow 32811 4)) (Tropic.spot_intro q6 q18 4 q15 32811 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                        (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 32811 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 32811 14)) 12)))) (Tropic.Pack.times (Tropic.Pack.swap
                                        (Tropic.Pack.spot (Nat.pow 32811 14))) 12)) (Tropic.Lin.plus _ _ _ _ _ q84 _ q86) 0 (@Tropic.checked q6 q18 _ 32811 rfl rfl) q89 :) :); have q92 := (Tropic.Mag.weak _ _ _ _ _ _
                                        (Tropic.spot_intro q6 q18 4 q15 32811 rfl rfl) _ _ (Tropic.spot_intro q6 q18 14 q14 32811 rfl rfl) (Classical.byContradiction q91) q89 (Tropic.Mag.twoMark q6 q11) :); have q104 := (fun
                                        (q101 : Tropic.Good q6 true true q14) => have q102 := (Tropic.Step.sign_zero q6 q14 (And.left (level_range i)) q101 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q91) q89 q102 :) :);
                                        have q106 := (fun (q93 : ¬Tropic.Cmp q6 q22 q14 (Q 200)) => have q95 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q18 1 (Q 200) 32811 rfl rfl) q93 :);
                                        have q100 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32811 1))) q95 (Tropic.Pack.spot (Nat.pow 32811 18)) q99 :); (Tropic.Lin.finish q6 q18 true q14 true
                                        (Tropic.Pack.spot (Nat.pow 32811 14)) (Tropic.spot_intro q6 q18 14 q14 32811 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32811 18))
                                        (Tropic.Pack.spot (Nat.pow 32811 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32811 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32811 1))) (Tropic.Pack.spot
                                        (Nat.pow 32811 18)))) (Tropic.Lin.plus _ _ _ _ _ q94 _ q100) 0 (@Tropic.checked q6 q18 _ 32811 rfl rfl) q104 :) :); have q107 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q91) q89 :);
                                        have q108 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 14 q14 32811 rfl rfl) _ _ (Tropic.spot_intro q6 q18 1 (Q 200) 32811 rfl rfl) (Classical.byContradiction q106) q107
                                        (Tropic.Mag.twoMark q6 q11) :); have q109 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 5 q16 32811 rfl rfl) _ _ q42 (Classical.byContradiction q52) q50 (Tropic.Mag.twoMark q6 q11) :);
                                        have q119 := (fun (q116 : Tropic.Good q6 false false q17) => have q117 := (Tropic.Step.prod_left q6 q17 (primeLog E) (q17 * primeLog E) rfl q116 :); (Tropic.Step.cmp_link _ _ _ _
                                        (Classical.byContradiction q52) q50 q117 :) :); have q121 := (fun (q110 : ¬Tropic.Cmp q6 q22 q17 (W ^ 8)) => have q112 := (Tropic.Lin.ofSmall _ _ false _ false _ _ q62 q110 :);
                                        have q115 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 32811 12)) q112 (Tropic.Pack.spot (Nat.pow 32811 19)) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q113 q114) :);
                                        (Tropic.Lin.finish q6 q18 false q17 false (Tropic.Pack.spot (Nat.pow 32811 7)) (Tropic.spot_intro q6 q18 7 q17 32811 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.spot (Nat.pow 32811 19)) (Tropic.Pack.spot (Nat.pow 32811 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32811 7))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32811 12))
                                        (Tropic.Pack.spot (Nat.pow 32811 19)))) (Tropic.Lin.plus _ _ _ _ _ q111 _ q115) 0 (@Tropic.checked q6 q18 _ 32811 rfl rfl) q119 :) :); have q122 := (Tropic.Mag.weak _ _ _ _ _ _
                                        (Tropic.spot_intro q6 q18 7 q17 32811 rfl rfl) _ _ q62 (Classical.byContradiction q121) q119 (Tropic.Mag.twoMark q6 q11) :); have q123 := (Tropic.Mag.plus _ _ _ _
                                        (Tropic.Mag.plus _ _ _ _ q92 _ q108) _ (Tropic.Mag.plus _ _ _ _ q109 _ q122) :); have q124 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q40 _ q77) _ (Tropic.Mag.plus _ _ _ _ q80 _ q123) :);
                                        have q126 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 0 q7 32811 rfl rfl) _ _ (Tropic.spot_intro q6 q18 1 (Q 200) 32811 rfl rfl) q12 q9 _ q124 q125 :); (Tropic.Mag.finish _ _ q126 :)
                                      exact Classical.byContradiction q127)
                                   | (set_option backward.isDefEq.respectTransparency false in
                                      let q2 := J ^ 2
                                      have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                      let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                      let q5 := Q 200
                                      have q11 := fun (q1 : ¬0 < q2) => have q7 := (fun (q6 : ¬Tropic.Good q4 true true q2) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q4 _ q2) q6) :); have q8 := (Tropic.Step.sign_zero _ _
                                        (Tropic.Step.pow_even q4 q5 q2 1 rfl) (Classical.byContradiction q7) :); have q9 := (@Iff.mp (Tropic.Good q4 false false q2) (Tropic.Good q4 false false q5)
                                        (Tropic.Step.pow_zero_link q4 q5 q2 1 rfl) q8 :); (@Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _ (@Q_large _))
                                                                                             (Tropic.Step.of_zero q4 q5 true q9) :)
                                      exact Classical.byContradiction q11)
                                   | (set_option backward.isDefEq.respectTransparency false in
                                      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                      have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                      let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                      let q6 := Tropic.Step.two q5
                                      let q9 := Q 200
                                      have q12 := fun (q8 : Tropic.Good q5 false false (J ^ 2)) => have q10 := (Tropic.Step.of_zero q5 q9 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q5 q9 _ 1 rfl) q8) :);
                                        (@Iff.mp (0 < q9) (¬Tropic.Good q5 true true q9) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q9) (@And.left _ _ (@Q_large _)) q10 :)
                                      have q16 := fun (q14 : Tropic.Good q5 false false q9) => @Iff.mp (0 < q9) (¬Tropic.Good q5 true true q9) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q9) (@And.left _ _ (@Q_large _))
                                        (Tropic.Step.of_zero q5 q9 true q14)
                                      have q17 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => q9) fun h => J ^ 2) }) 1 q9 11 rfl rfl
                                      have q18 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => q9) fun h => J ^ 2) }) 2 (J ^ 2) 11 rfl rfl
                                      have q19 := Tropic.Mag.ofPow _ _ _ _ q17 _ _ q18 _ (@Eq.refl (Obj.El (fixed ℝ)) (J ^ 2)) q16
                                      have q20 := Tropic.Mag.ofUnit _ _ q6 _ (Tropic.Mag.negUnit _ _ _ q19)
                                      have q21 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q6 _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 _ 11 rfl rfl))) _ q20
                                      have q24 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => q9) fun h => J ^ 2) }) 0 (Tropic.Step.one q5) 11 rfl rfl
                                      have q25 := @Iff.mp _ (¬Tropic.Cmp q5 q6 q9 (Tropic.Step.one q5)) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                      have q26 := Tropic.checked q5 ({ base := 11, env := Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => q9) fun h => J ^ 2) }) (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.plus
                                        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap
                                        (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))))) 11 rfl rfl
                                      have q28 := fun (q1 : ¬Much 2 1 (J ^ 2)) => have q7 := (fun (q3 : ¬Tropic.Cmp q5 q6 (J ^ 2) (Tropic.Step.one q5)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q3) :); have q13 := (Tropic.Step.cmp_link _ _ _ _
                                        (Classical.byContradiction q7) q12 :); have q22 := (Tropic.Mag.strong _ _ q6 _ _ _ (@Tropic.spot_intro q5 _ 0 _ 11 rfl rfl) _ _ q17 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q13 :);
                                        have q23 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 _ q6 q6 _ _ q18 _ _ (@Tropic.spot_intro q5 _ 0 _ 11 rfl rfl) (Classical.byContradiction q7) q12 (@Tropic.Mag.rootMark q5 q6)) _ q22 :);
                                        have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ q17 q25 q13 _ (Tropic.Mag.plus _ _ _ _ q21 _ q23) q26 :); (Tropic.Mag.finish _ _ q27 :)
                                      exact Classical.byContradiction q28))

theorem side_eq (i : Level) :
    side E i = master E / cut E i :=
  (eq_div_iff (by (set_option backward.isDefEq.respectTransparency false in
                   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                   let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                   let q7 := Tropic.Step.one q4
                   have q8 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q7 (cut E i)) (Tropic.fork q4 1 (fun h => cut E i) fun h => q7) }) 1 (cut E i) 7 rfl rfl
                   have q9 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q7 (cut E i)) (Tropic.fork q4 1 (fun h => cut E i) fun h => q7) }) 0 (Tropic.Op.sub q4 q7 (cut E i)) 7 rfl rfl
                   have q10 := @Iff.mp (1 ≤ cut E i) (Tropic.Good q4 true true (Tropic.Op.sub q4 q7 (cut E i))) (Tropic.Op.leSub q4 q7 (cut E i)) (@And.left _ _ (@cut_size E i))
                   have q14 := fun (q1 : ¬cut E i ≠ 0) => have q5 := (fun (q2 : ¬Tropic.Good q4 false false (cut E i)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q2) :); have q6 := (Tropic.Step.of_zero q4 (cut E i) true
                     (Classical.byContradiction q5) :); have q11 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q8 q6) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))
                     (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q9 q10) :); have q12 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero _ _ _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _
                     (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) (@Tropic.Op.subRow _ _ _))) _ q11 :);
                     (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) _ q12 0 (@Tropic.checked q4 _ _ 7 rfl rfl) (Tropic.Step.pos_one q4) :)
                   exact Classical.byContradiction q14))).mpr (side_cut ..)

example (i : Level) : 1 ≺ₐ[S] side E i := by (set_option backward.isDefEq.respectTransparency false in
                                              let q2 := side E i
                                              have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                              let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                              let q5 := expJ 6
                                              let q6 := master E
                                              let q7 := Tropic.Step.one q4
                                              have q8 := @Iff.mp _ (¬Tropic.Cmp q4 q5 q6 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@master_size E)))
                                              have q11 := fun (q9 : Tropic.Good q4 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q9)
                                              let q13 := expJ 3
                                              let q16 := cut E i
                                              let q17 := q6 / q16
                                              let q18 := Tropic.Op.inv q4 q16
                                              let q19 := expJ 1
                                              let q20 := Tropic.Op.sub q4 q7 q16
                                              let q21 : (Tropic.Basis q4) := { base := 15, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q7) (Tropic.fork q4 1 (fun h => q6) fun h => q2)) (Tropic.fork q4 4
                                                                                 (Tropic.fork q4 3 (fun h => q16) fun h => q18) (Tropic.fork q4 5 (fun h => q17) fun h => Tropic.Step.cost q4 q16))) (Tropic.fork q4 10 (Tropic.fork q4 8
                                                (Tropic.fork q4 7 (fun h => q5) fun h => Tropic.Step.cost q4 q5) (Tropic.fork q4 9 (fun h => q19) fun h => Tropic.Step.cost q4 q19)) (Tropic.fork q4 12 (Tropic.fork q4 11 (fun h => q13)
                                                fun h => Tropic.Step.cost q4 q13) (Tropic.fork q4 13 (fun h => Tropic.Op.sub q4 q2 q17) fun h => q20))) }
                                              have q22 := Tropic.spot_intro q4 q21 13 (Tropic.Op.sub q4 q2 q17) 15 rfl rfl
                                              have q23 := Tropic.Lin.radd _ _ _ _ q22 _ _ (Tropic.spot_intro q4 q21 5 q17 15 rfl rfl) _ _ (Tropic.spot_intro q4 q21 2 q2 15 rfl rfl) (Tropic.Op.subRow q4 q2 q17)
                                              have q24 := Tropic.Lin.ofZero _ _ true q17 _ (Tropic.Lin.rzNeg _ _ _ q23)
                                              have q26 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q2 q17) (@side_eq E i))
                                              let q30 := Tropic.Step.zero q4
                                              have q32 := fun (q29 : Tropic.Good q4 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q4 true true q6) (Tropic.Op.ltNot q4 q30 q6) (@And.left _ _ (@master_size E))
                                                (Tropic.Step.of_zero q4 q6 true q29)
                                              have q36 := @Iff.mp (1 ≤ q16) (Tropic.Good q4 true true q20) (Tropic.Op.leSub q4 q7 q16) (@And.left _ _ (@cut_size E i))
                                              have q37 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q4 q21 14 q20 15 rfl rfl) q36
                                              have q41 := fun (q34 : ¬Tropic.Promo q4 true q7 q16) => have q35 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q21 3 q16 15 rfl rfl) q34 :); have q38 := (Tropic.Lin.plus _ _ _ _
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) q35 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 14))) q37 :); have q39 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q21 _ q7 _
                                                (@Tropic.Lin.radd q4 q21 q20 _ (@Tropic.spot_intro q4 q21 14 q20 15 rfl rfl) q16 _ (@Tropic.spot_intro q4 q21 3 q16 15 rfl rfl) q7 _ (Tropic.spot_intro q4 q21 0 q7 15 rfl rfl)
                                                (@Tropic.Op.subRow q4 q7 q16))) _ q38 :); (Tropic.Lin.finish q4 q21 true q7 true (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.spot_intro q4 q21 0 q7 15 rfl rfl) (Tropic.Pack.plus
                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 14)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                             (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                             (Nat.pow 15 14))))) q39 0 (@Tropic.checked q4 q21 _ 15 rfl rfl) (Tropic.Step.pos_one q4) :)
                                              have q42 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q41)
                                              let q43 := Tropic.Step.two q4
                                              have q45 := fun (q33 : Tropic.Good q4 false false q18) => Tropic.Step.cmp_link _ q43 _ _ q42 q11 (@Iff.mp _ _ (@Tropic.Step.inv_good q4 q16 q18 rfl _ _) q33)
                                              have q48 := fun (q46 : ¬Tropic.Good q4 true false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q4 true true q6) (Tropic.Op.ltNot q4 q30 q6) (@And.left _ _ (@master_size E))
                                                (Tropic.Step.sign_cover _ _ q46)
                                              have q51 := fun (q49 : ¬Tropic.Good q4 true false q18) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q41) (@Iff.mp _ _ (@Tropic.Step.inv_good q4 q16 q18 rfl _ _)
                                                (@Tropic.Step.sign_cover q4 q18 q49))
                                              have q52 := Tropic.Step.prod_sign q4 q6 q18 q17 (Tropic.Op.divRow q4 q6 q16) false false (Classical.byContradiction q48) (Classical.byContradiction q51)
                                              have q54 := fun (q28 : Tropic.Good q4 true true q17) => Tropic.Step.prod_nz q4 q6 q18 q17 (Tropic.Op.divRow q4 q6 q16) q32 q45 (Tropic.Step.sign_zero _ _ q52 q28)
                                              have q56 := fun (q15 : ¬Tropic.Promo q4 true q17 q2) => have q25 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q21 2 q2 15 rfl rfl) q15 :); have q27 := (Tropic.Lin.plus _ _ _ _
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) q25 (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q22 q26) :);
                                                (Tropic.Lin.finish q4 q21 true q17 true (Tropic.Pack.spot (Nat.pow 15 5)) (@Tropic.spot_intro q4 _ 5 q17 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 15 2))) (Tropic.Pack.spot (Nat.pow 15 13)))) (Tropic.Lin.plus _ _ _ _ _ q24 _ q27) 0 (@Tropic.checked q4 q21 _ 15 rfl rfl) q54 :)
                                              have q57 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q56)
                                              have q58 := Tropic.Step.prod_nz q4 q6 q18 q17 (Tropic.Op.divRow q4 q6 q16) q32 q45
                                              let q59 := Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 q5 q13) q16) q19
                                              have q60 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q4 q59)
                                              have q61 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q60)
                                              have q63 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q4 q21 3 q16 15 rfl rfl) _ _ (Tropic.spot_intro q4 q21 4 q18 15 rfl rfl) rfl (Tropic.Step.cmp_link _ q43 _ _ q42 q11)
                                              have q64 := Tropic.Mag.ofUnit _ _ q59 _ (@Tropic.Mag.negUnit q4 q21 _ (@Tropic.Mag.ofMul q4 q21 q6 _ (@Tropic.spot_intro q4 q21 1 q6 15 rfl rfl) q18 _
                                                (Tropic.spot_intro q4 q21 4 q18 15 rfl rfl) q17 _ (Tropic.spot_intro q4 q21 5 q17 15 rfl rfl) (Tropic.Op.divRow q4 q6 q16) q58))
                                              have q65 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q59 _ q63) _ q64
                                              have q66 := Tropic.spot_intro q4 q21 6 (Tropic.Step.cost q4 q16) 15 rfl rfl
                                              have q67 := Tropic.Mag.marked _ _ _ _ _ q66 (@Tropic.Mag.rightMark q4 q59 _ q16 q60)
                                              have q68 := Tropic.Mag.plus _ _ _ _ q67 _ (@Tropic.Mag.plus q4 q21 q59 _ (@Tropic.Mag.weak q4 q21 q59 q43 q16 _ (Tropic.spot_intro q4 q21 3 q16 15 rfl rfl) _ _ q66 (@Tropic.Step.cost_lb q4 q16)
                                                (Tropic.Step.cmp_link _ q43 _ _ q42 q11) (@Tropic.Mag.twoMark q4 q59)) _ (@Tropic.Mag.weak q4 q21 q59 q43 q17 _ (Tropic.spot_intro q4 q21 5 q17 15 rfl rfl) q2 _
                                                (Tropic.spot_intro q4 q21 2 q2 15 rfl rfl) q57 q58 (@Tropic.Mag.twoMark q4 q59)))
                                              have q70 := Tropic.checked q4 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3))
                                                (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap
                                                (Tropic.Pack.spot (Nat.pow 15 5))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6))
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))))))) 15 rfl rfl
                                              have q72 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q21 0 q7 15 rfl rfl)
                                              have q73 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q60)
                                              have q74 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q4 q21 8 _ 15 rfl rfl) q73
                                              have q75 := expJ_gap _ _ (@Nat.le_of_ble_eq_true (Nat.succ 3) 6 rfl)
                                              have q76 := @Iff.mp _ (¬Tropic.Cmp q4 q13 q5 q7) (@Iff.refl _) q75
                                              have q77 := Tropic.spot_intro q4 q21 8 (Tropic.Step.cost q4 q5) 15 rfl rfl
                                              have q78 := Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q4 q21 7 q5 15 rfl rfl) _ _ q77 (Tropic.Step.cost_lb q4 q5) (Tropic.Step.cmp_z _ _ _ _ q76) (Tropic.Mag.twoMark q4 q59)
                                              have q79 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q59 _ q72) _ (Tropic.Mag.plus _ _ _ _ q74 _ q78)
                                              have q80 := Tropic.checked q4 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                (Nat.pow 15 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 15 7))))))) 15 rfl rfl
                                              have q81 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q21 0 q7 15 rfl rfl) _ _ (Tropic.spot_intro q4 q21 7 q5 15 rfl rfl) q76 q11 _ q79 q80
                                              have q82 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q4 q21 10 _ 15 rfl rfl) (@Tropic.Mag.rightMark q4 q59 _ q19 (Tropic.Mag.rootMark q4 q59))
                                              have q85 := fun (q83 : Tropic.Good q4 false false q19) => @Iff.mp (0 < q19) (¬Tropic.Good q4 true true q19) (Tropic.Op.ltNot q4 q30 q19) (@And.left _ _ (@expJ_large _))
                                                (Tropic.Step.of_zero q4 q19 true q83)
                                              have q86 := Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q4 q21 9 q19 15 rfl rfl) _ _ (@Tropic.spot_intro q4 q21 10 _ 15 rfl rfl) (Tropic.Step.cost_lb q4 q19) q85 (Tropic.Mag.twoMark q4 q59)
                                              have q87 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q59 _ q72) _ (Tropic.Mag.plus _ _ _ _ q82 _ q86)
                                              have q88 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q21 0 q7 15 rfl rfl) _ _ (Tropic.spot_intro q4 q21 9 q19 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                (@cut_size E i))) q11 _ q87 (@Tropic.checked q4 q21 _ 15 rfl rfl)
                                              have q90 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q4 q21 12 _ 15 rfl rfl) q61
                                              have q91 := expJ_gap _ _ (@Nat.le_of_ble_eq_true (Nat.succ 1) 3 rfl)
                                              have q92 := @Iff.mp _ (¬Tropic.Cmp q4 q19 q13 q7) (@Iff.refl _) q91
                                              have q93 := Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q4 q21 11 q13 15 rfl rfl) _ _ (@Tropic.spot_intro q4 q21 12 _ 15 rfl rfl) (Tropic.Step.cost_lb q4 q13)
                                                (Tropic.Step.cmp_z _ _ _ _ q92) (Tropic.Mag.twoMark q4 q59)
                                              have q94 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q59 _ q72) _ (Tropic.Mag.plus _ _ _ _ q90 _ q93)
                                              have q95 := Tropic.checked q4 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                (Nat.pow 15 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 12)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 15 11))))))) 15 rfl rfl
                                              have q96 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q21 0 q7 15 rfl rfl) _ _ (Tropic.spot_intro q4 q21 11 q13 15 rfl rfl) q92 q11 _ q94 q95
                                              have q98 := fun (q1 : ¬Much S 1 q2) => have q14 := (fun (q12 : ¬Tropic.Cmp q4 q13 q2 q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q12) :); have q62 := (Tropic.Mag.weak _ _ _ _ _ _
                                                (Tropic.spot_intro q4 q21 2 q2 15 rfl rfl) _ _ (Tropic.spot_intro q4 q21 0 q7 15 rfl rfl) (Classical.byContradiction q14) (Tropic.Step.cmp_link _ q43 _ _ q57 q58) q61 :);
                                                have q69 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q62 _ q65) _ q68 :); have q71 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q21 0 q7 15 rfl rfl) _ _
                                                (Tropic.spot_intro q4 q21 1 q6 15 rfl rfl) q8 q11 _ q69 q70 :); have q89 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q71 q81) q88 :);
                                                (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q89 q96) :)
                                              exact Classical.byContradiction q98)
example : 1 ≺ₐ[step E] master E := by (set_option backward.isDefEq.respectTransparency false in
                                       let q2 := master E
                                       have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                       let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                       let q6 := Tropic.Step.one q5
                                       let q9 := Tropic.Step.zero q5
                                       have q11 := fun (q8 : Tropic.Good q5 false false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q5 true true q2) (Tropic.Op.ltNot q5 q9 q2) (@And.left _ _ (@master_size E)) (Tropic.Step.of_zero q5 q2 true q8)
                                       let q13 := expU 8192
                                       let q14 := expU 1000000
                                       let q15 := expJ 6
                                       let q16 := Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q13 q14) q15) (step E)
                                       have q17 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q16)
                                       have q18 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q17)
                                       let q19 : (Tropic.Basis q5) := { base := 7, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q14) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q14) fun h => q15))
                                                                          (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q15) fun h => q2) (Tropic.fork q5 6 (fun h => q13) fun h => Tropic.Step.cost q5 q13)) }
                                       have q20 := Tropic.spot_intro q5 q19 2 (Tropic.Step.cost q5 q14) 7 rfl rfl
                                       have q21 := @Nat.le_of_ble_eq_true (Nat.succ 8192) 1000000 rfl
                                       have q22 := @Iff.mp _ (¬Tropic.Cmp q5 q13 q14 q6) (@Iff.refl _) (expU_gap _ _ q21)
                                       let q23 := Tropic.Step.two q5
                                       have q24 := Tropic.Mag.weak q5 q19 q16 q23 q14 (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.spot_intro q5 q19 1 q14 7 rfl rfl) (Tropic.Step.cost q5 q14) (Tropic.Pack.spot (Nat.pow 7 2)) q20
                                         (Tropic.Step.cost_lb q5 q14) (Tropic.Step.cmp_z _ _ _ _ q22) (Tropic.Mag.twoMark q5 q16)
                                       have q25 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q20 q18) _ q24
                                       have q26 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q6 7 rfl rfl))) _ q25
                                       have q27 := Tropic.checked q5 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                         (Nat.pow 7 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 7 1))))))) 7 rfl rfl
                                       have q29 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q19 0 q6 7 rfl rfl)
                                       have q30 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q19 4 _ 7 rfl rfl) (@Tropic.Mag.rightMark q5 q16 _ q15 q17)
                                       have q33 := fun (q31 : Tropic.Good q5 false false q15) => @Iff.mp (0 < q15) (¬Tropic.Good q5 true true q15) (Tropic.Op.ltNot q5 q9 q15) (@And.left _ _ (@expJ_large _))
                                         (Tropic.Step.of_zero q5 q15 true q31)
                                       have q34 := Tropic.spot_intro q5 q19 4 (Tropic.Step.cost q5 q15) 7 rfl rfl
                                       have q35 := Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q5 q19 3 q15 7 rfl rfl) _ _ q34 (Tropic.Step.cost_lb q5 q15) q33 (Tropic.Mag.twoMark q5 q16)
                                       have q36 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q16 _ q29) _ (Tropic.Mag.plus _ _ _ _ q30 _ q35)
                                       have q38 := @Iff.mp _ (¬Tropic.Cmp q5 q15 q2 q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@master_size E)))
                                       have q42 := @Iff.mp _ (¬Tropic.Cmp q5 (step E) q13 q6) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@step_size E)))
                                       have q43 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q17)
                                       have q44 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q19 7 _ 7 rfl rfl) q43
                                       have q45 := expU_gap _ _ (@Nat.le_of_ble_eq_true (Nat.succ 8190) 8192 rfl)
                                       have q46 := @Iff.mp _ (¬Tropic.Cmp q5 (expU 8190) q13 q6) (@Iff.refl _) q45
                                       have q47 := Tropic.spot_intro q5 q19 7 (Tropic.Step.cost q5 q13) 7 rfl rfl
                                       have q48 := Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q5 q19 6 q13 7 rfl rfl) _ _ q47 (Tropic.Step.cost_lb q5 q13) (Tropic.Step.cmp_z _ _ _ _ q46) (Tropic.Mag.twoMark q5 q16)
                                       have q49 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q16 _ q29) _ (Tropic.Mag.plus _ _ _ _ q44 _ q48)
                                       have q52 := fun (q1 : ¬Much (step E) 1 q2) => have q7 := (fun (q3 : ¬Tropic.Cmp q5 (step E) q2 q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q3) :); have q12 := (Tropic.Step.cmp_link _ _ _ _
                                         (Classical.byContradiction q7) q11 :); have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q19 0 q6 7 rfl rfl) _ _ (Tropic.spot_intro q5 q19 1 q14 7 rfl rfl) q22 q12 _ q26 q27 :);
                                         have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q19 0 q6 7 rfl rfl) _ _ (Tropic.spot_intro q5 q19 3 q15 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                         (@expJ_large _))) q12 _ q36 (@Tropic.checked q5 q19 _ 7 rfl rfl) :); have q39 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q19 5 q2 7 rfl rfl) _ _ (Tropic.spot_intro q5 q19 0 q6 7 rfl rfl)
                                         (Classical.byContradiction q7) q11 (@Tropic.Mag.rightMark q5 q16 _ _ (Tropic.Mag.rootMark q5 q16)) :); have q40 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q19 0 q6 7 rfl rfl) _ _
                                         (Tropic.spot_intro q5 q19 5 q2 7 rfl rfl) q38 q12 _ q39 (@Tropic.checked q5 q19 _ 7 rfl rfl) :); have q41 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q28 q37) q40 :);
                                         have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q19 0 q6 7 rfl rfl) _ _ (Tropic.spot_intro q5 q19 6 q13 7 rfl rfl) q42 q12 _ q49 (@Tropic.checked q5 q19 _ 7 rfl rfl) :);
                                         (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q41 q50) :)
                                       exact Classical.byContradiction q52)
example (i : Level) : 0 < side E i := by (set_option backward.isDefEq.respectTransparency false in
                                          have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                          let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                          let q4 := master E
                                          let q5 := cut E i
                                          let q6 := q4 / q5
                                          let q7 := Tropic.Step.one q3
                                          let q8 := Tropic.Op.sub q3 q7 q5
                                          let q9 : (Tropic.Basis q3) := { base := 7, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (side E i) q6) (Tropic.fork q3 1 (fun h => q6) fun h => side E i)) (Tropic.fork q3 3
                                            (fun h => q8) (Tropic.fork q3 4 (fun h => q5) fun h => q7)) }
                                          have q10 := Tropic.spot_intro q3 q9 0 (Tropic.Op.sub q3 (side E i) q6) 7 rfl rfl
                                          have q11 := Tropic.Lin.radd _ _ _ _ q10 _ _ (Tropic.spot_intro q3 q9 1 q6 7 rfl rfl) _ _ (Tropic.spot_intro q3 q9 2 (side E i) 7 rfl rfl) (Tropic.Op.subRow q3 (side E i) q6)
                                          have q12 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzNeg _ _ _ q11)
                                          have q16 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q3 _ q6) (@side_eq E i))
                                          have q21 := fun (q19 : Tropic.Good q3 false false q4) => @Iff.mp (0 < q4) (¬Tropic.Good q3 true true q4) (Tropic.Op.ltNot q3 (Tropic.Step.zero q3) q4) (@And.left _ _ (@master_size E))
                                            (Tropic.Step.of_zero q3 q4 true q19)
                                          let q23 := Tropic.Op.inv q3 q5
                                          have q26 := @Iff.mp (1 ≤ q5) (Tropic.Good q3 true true q8) (Tropic.Op.leSub q3 q7 q5) (@And.left _ _ (@cut_size E i))
                                          have q27 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q3 q9 3 q8 7 rfl rfl) q26
                                          have q31 := fun (q24 : ¬Tropic.Promo q3 true q7 q5) => have q25 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q3 q9 4 q5 7 rfl rfl) q24 :); have q28 := (Tropic.Lin.plus _ _ _ _
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 4))) q25 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) q27 :); have q29 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q3 q9 _ q7 _
                                            (@Tropic.Lin.radd q3 q9 q8 _ (@Tropic.spot_intro q3 q9 3 q8 7 rfl rfl) q5 _ (@Tropic.spot_intro q3 q9 4 q5 7 rfl rfl) q7 _ (Tropic.spot_intro q3 q9 5 q7 7 rfl rfl)
                                            (@Tropic.Op.subRow q3 q7 q5))) _ q28 :); (Tropic.Lin.finish q3 q9 true q7 true (Tropic.Pack.spot (Nat.pow 7 5)) (Tropic.spot_intro q3 q9 5 q7 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 5))))
                                                                                        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q29 0
                                                                                        (@Tropic.checked q3 q9 _ 7 rfl rfl) (Tropic.Step.pos_one q3) :)
                                          have q32 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q31)
                                          have q35 := fun (q33 : Tropic.Good q3 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q33)
                                          have q37 := fun (q22 : Tropic.Good q3 false false q23) => Tropic.Step.cmp_link _ (Tropic.Step.two q3) _ _ q32 q35 (@Iff.mp _ _ (@Tropic.Step.inv_good q3 q5 q23 rfl _ _) q22)
                                          have q40 := fun (q38 : ¬Tropic.Good q3 true false q4) => @Iff.mp (0 < q4) (¬Tropic.Good q3 true true q4) (Tropic.Op.ltNot q3 (Tropic.Step.zero q3) q4) (@And.left _ _ (@master_size E))
                                            (Tropic.Step.sign_cover _ _ q38)
                                          have q43 := fun (q41 : ¬Tropic.Good q3 true false q23) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q31) (@Iff.mp _ _ (@Tropic.Step.inv_good q3 q5 q23 rfl _ _)
                                            (@Tropic.Step.sign_cover q3 q23 q41))
                                          have q44 := Tropic.Step.prod_sign q3 q4 q23 q6 (Tropic.Op.divRow q3 q4 q5) false false (Classical.byContradiction q40) (Classical.byContradiction q43)
                                          have q46 := fun (q18 : Tropic.Good q3 true true q6) => Tropic.Step.prod_nz q3 q4 q23 q6 (Tropic.Op.divRow q3 q4 q5) q21 q37 (Tropic.Step.sign_zero _ _ q44 q18)
                                          have q48 := fun (q1 : ¬0 < side E i) => have q14 := (fun (q13 : ¬Tropic.Good q3 true true (side E i)) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q3 _ _) q13) :);
                                            have q15 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro q3 q9 2 (side E i) 7 rfl rfl) (Classical.byContradiction q14) :); have q17 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                            (Tropic.Pack.spot (Nat.pow 7 2))) q15 (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q10 q16) :);
                                            (Tropic.Lin.finish q3 q9 true q6 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))
                                               (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Lin.plus _ _ _ _ _ q12 _ q17) 0 (@Tropic.checked q3 q9 _ 7 rfl rfl) q46 :)
                                          exact Classical.byContradiction q48)

end OAI.NumberTheory.RankCircuits.Igneous
