-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.Line.Shift
public import OAI.NumberTheory.ShaAV.Line.ShiftAlgebra

/-!
# Recurrence for the translation scalar: isometry
-/

public section
noncomputable section

open OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness

namespace SAV.AV

open ShiftAlgebra

variable (X : AV) [X.Standard]

lemma shift_ne_zero (m : ℕ) (x y : X) : X.shift m x y ≠ 0 := by
  induction m using Nat.twoStepInduction with
  | zero => rw [shift]; exact one_ne_zero
  | one => rw [shift]; exact X.para_ne_zero _ _
  | more m h h' =>
    rw [shift]
    exact mul_ne_zero (div_ne_zero (pow_ne_zero _ h') h) (X.para_ne_zero _ _)

lemma Stable.shift_act {X : AV} [X.Standard] {g : AutC}
    (hg : X.Stable g) (m : ℕ) (x y : X) :
    X.shift m (X.act g x) (X.act g y) = g (X.shift m x y) := by
  induction m using Nat.twoStepInduction with
  | zero => rw [shift, shift, map_one]
  | one => rw [shift, shift, hg.para_act]
  | more m h h' =>
    conv_rhs => rw [shift]
    rw [shift, h', h, ←hg.act_nsmul, ←hg.act_sub, hg.para_act, map_mul, map_div₀, map_pow]

variable [X.Algebraic] [MetricKit] (w : World)

/-- Inverse metric weight as a unit; scalar norms for trivializing sections
then have exactly the same formulas as the associated line bundles. -/
def inverseWeight (x : X) : ℝˣ :=
  (Units.mk0 (X.weight w x) (X.weight_pos w x).ne')⁻¹

lemma inverseWeight_val (x : X) :
    (X.inverseWeight w x : ℝ) = (X.weight w x)⁻¹ := by simp [inverseWeight]

lemma normer_norm (m : ℕ) (x : X) :
    w.v (X.normer m x) =
      ↑(X.inverseWeight w x ^ (m^2) / X.inverseWeight w (m • x)) := by
  simp only [Units.val_div_eq_div_val, Units.val_pow_eq_pow_val, inverseWeight_val]
  rw [inv_pow]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3
   let q2 := DFunLike.coe (World.v w) (normer X (Nat.cast m) x)
   let q3 := weight X w x
   let q4 := q3 ^ m ^ 2
   let q5 := weight X w (m • x)
   have q6 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv q4
   let q7 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q4
   let q8 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q5)
   let q9 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.div OAI.NumberTheory.RankCircuits.Mist.kit q7 (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q5)
   let q10 := Real.log q9
   let q11 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) q10
   let q12 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.mul OAI.NumberTheory.RankCircuits.Mist.kit q2 q4
   let q13 := @OAI.NumberTheory.RankCircuits.Tropic.Basis.mk OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 31) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 6)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 2) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 0) (fun (h : Nat) => Real.log q7)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 1) (fun (h : Nat) => Real.log q4) fun (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 4) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 3) (fun (h : Nat) => Real.log
     (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q5)) fun (h : Nat) => Real.log q5) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 5) (fun (h : Nat) =>
     Real.log q8) fun (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q7) (Real.log q8)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit
     (nat_lit 9) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 7) (fun (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q7) (Real.log q8)) q10) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 8) (fun (h : Nat) => q10)
     fun (h : Nat) => q11)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 11) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 10) (fun (h : Nat) =>
     Real.log q2) fun (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q4)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit
     (nat_lit 12) (fun (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q4))
     (Real.log q12)) fun (h : Nat) => Real.log q12))))
   have q14 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q13 0 (Real.log q7) 31 rfl rfl
   have q15 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q13 1 (Real.log q4) 31 rfl rfl
   have q16 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q13 2 (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) 31 rfl rfl
   have q17 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q14 _ _ q15 _ _ q16 q6
   have q18 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q17
   have q19 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q13 4 (Real.log q5) 31 rfl rfl
   have q20 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv q5
   have q21 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q13 3 _ 31 rfl rfl) _ _ q19 _ _ q16 q20
   have q22 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q18 _ q21
   have q23 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q13 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q13 _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q13 5 _ 31 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q13 3 _ 31 rfl rfl) _ _ q16 (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv _))) _
     (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q13 _ _ q14 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q13 5 _ 31 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q13 6 _ 31 rfl rfl) rfl)
   have q24 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q22 _ q23
   have q25 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q13 8 q10 31 rfl rfl
   have q26 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q13 7 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q7) (Real.log q8)) q10) 31 rfl rfl
   have q27 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q13 6 (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q7) (Real.log q8)) 31 rfl rfl
   have q28 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q7) (Real.log q8)) q10
   have q29 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q26 _ _ q25 _ _ q27 q28
   have q30 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q29
   have q31 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q13 9 q11 31 rfl rfl
   have q32 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q13 10 (Real.log q2) 31 rfl rfl
   have q33 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) q10
   have q34 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q31 _ _ q25 _ _ q32 q33
   have q35 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q30 _ q34
   have q36 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q13 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q13 _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q13 12 _ 31 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q13 13 _ 31 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q13 11 _ 31 rfl rfl)
     (@OAI.NumberTheory.RankCircuits.Tropic.Op.subRow _ _ _))) _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.req _ q13 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q13 13 _ 31 rfl rfl) _ _ q19
     (@OAI.NumberTheory.RankCircuits.Mist.Rule.eq_log q12 q5 (@weight_normer_nat qi3 X qi1 qi2 w m x)))
   have q37 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q13 _ _ q32 _ _ q15 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q13 11 _ 31 rfl rfl) rfl) _ q36
   have q38 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q35 _ q37
   have q39 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q24 _ q38
   have q40 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofZero _ _ true q11 _ q39
   have q41 := @Eq.refl ℝ (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)
   have q42 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero _ _ true q41
   have q43 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q11 _ _ _ q16 q42
   have q44 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q40 (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 2))) q43
   have q45 := OAI.NumberTheory.RankCircuits.Tropic.Op.divRow OAI.NumberTheory.RankCircuits.Mist.kit q7 (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q5)
   have q47 := OAI.NumberTheory.RankCircuits.Tropic.Op.ltNot OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) q5
   have q48 := OAI.NumberTheory.RankCircuits.Mist.Rule.eq_sign _ _ true (@weight_normer_nat qi3 _ qi1 qi2 w m x)
   have q49 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit q4 q7 rfl false false
   have q54 := fun (q46 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q7) => have q50 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_right OAI.NumberTheory.RankCircuits.Mist.kit q2 q4 q12
     (@Eq.refl ℝ q12) (Iff.mp q49 q46) :); have q51 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q12 true q50 :); have q52 := (@Iff.mp
     (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q12) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q5) q48 q51 :);
     (@Iff.mp (0 < q5) (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q5) q47 (@weight_pos qi3 _ qi1 qi2 w (m • x)) q52 :)
   have q56 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit q5 (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q5) rfl true true
   have q57 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good _ _ _ (@Eq.refl ℝ q8) true true
   have q60 := fun (q55 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q8) =>
     have q58 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q8 true q55 :);
     (@Iff.mp (0 < q5) (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q5) q47 (@weight_pos qi3 _ qi1 qi2 w (m • x)) (Iff.mp q56 (Iff.mp q57 q58)) :)
   have q61 := OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q7 q8 q9 q45 q54 q60
   have q62 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ q45 q61
   have q63 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q7) (Real.log q8)) q10) false q62
   have q64 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q11 _ _ _ q26 q63
   have q69 := fun (q65 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q12) =>
     have q66 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q12 true q65 :); have q67 := (@Iff.mp
     (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q12) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q5) q48 q66 :);
     (@Iff.mp (0 < q5) (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q5) q47 (@weight_pos qi3 _ qi1 qi2 w (m • x)) q67 :)
   have q70 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ rfl q69
   have q71 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q4)) (Real.log q12)) false q70
   have q72 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q11 _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q13 12 _ 31 rfl rfl) q71
   have q73 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 7)) q64 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 12)) q72
   have q74 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q44 _ q73
   let q76 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q2 q9
   have q77 := OAI.NumberTheory.RankCircuits.Tropic.Op.eqSub OAI.NumberTheory.RankCircuits.Mist.kit q2 q9
   have q80 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit q4 q7 rfl true false
   have q82 := OAI.NumberTheory.RankCircuits.Tropic.Op.ltNot OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) q3
   have q85 := fun (q81 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q3) => have q83 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover _ _ q81 :);
     (@Iff.mp (0 < q3) (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q3) q82 (@weight_pos qi3 _ qi1 qi2 w x) q83 :)
   have q86 := OAI.NumberTheory.RankCircuits.Mist.powFacts q3 (m ^ 2 :)
   have q87 := OAI.NumberTheory.RankCircuits.Tropic.Op.impApp _ _ (And.left (And.right q86)) (Classical.byContradiction q85)
   have q91 := fun (q88 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q8) => have q89 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover _ _ q88 :);
     (@Iff.mp (0 < q5) (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q5) q47 (@weight_pos qi3 _ qi1 qi2 w (m • x)) (Iff.mp q56 (Iff.mp q57 q89)) :)
   have q92 := OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ q9 q45 _ _ (Iff.mpr q80 q87) (Classical.byContradiction q91)
   have q95 := fun (q79 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q9) => have q93 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ q92 q79 :);
     (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q7 q8 q9 q45 q54 q60 q93 :)
   have q97 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q13 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q13 5 _ 31 rfl rfl) _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q13 3 _ 31 rfl rfl) _ _ q16 (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv _)) _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q13 _
     (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q13 _ _ q14 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q13 5 _ 31 rfl rfl) _ _ q27 rfl))
   have q98 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ q13 _ q17 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q13 _ q21)) _ q97
   have q99 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q13 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q13 12 _ 31 rfl rfl) _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q13 13 _ 31 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q13 11 _ 31 rfl rfl) (@OAI.NumberTheory.RankCircuits.Tropic.Op.subRow _ _ _)) _
     (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q13 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.req _ q13 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q13 13 _ 31 rfl rfl) _ _ q19
     (@OAI.NumberTheory.RankCircuits.Mist.Rule.eq_log q12 q5 (@weight_normer_nat qi3 _ qi1 qi2 w m x))))
   have q100 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q13 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q13 _ _ q32 _ _ q15 _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q13 11 _ 31 rfl rfl) rfl)) _ q99
   have q101 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ q13 _ q29 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q13 _ q34)) _ q100
   have q102 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q98 _ q101
   have q103 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofZero _ _ true q11 _ q102
   have q104 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero _ _ false q41
   have q105 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q11 _ _ _ q16 q104
   have q106 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q103 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 2)) q105
   have q107 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q7) (Real.log q8)) q10) true q62
   have q108 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q11 _ _ _ q26 q107
   have q109 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q13 12 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q4)) (Real.log q12)) 31 rfl rfl
   have q110 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q4)) (Real.log q12)) true q70
   have q111 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q11 _ _ _ q109 q110
   have q112 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 7))) q108 (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 12))) q111
   have q113 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q106 _ q112
   have q115 := fun (q96 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q11) => OAI.NumberTheory.RankCircuits.Tropic.Lin.finish OAI.NumberTheory.RankCircuits.Mist.kit q13 true q11 true
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 9)) q31 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 0)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 1))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 31 2)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 3))
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 4))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 2)))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 5)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 3)))
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 2)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 0)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 5))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 6))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 7)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 8))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 6)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 9)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 8))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 31 10)))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 10)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 1))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 31 11))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 12))
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 13))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 11)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 13)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 4)))))))))
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 2))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 7)))
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 12))))) q113 0 (@OAI.NumberTheory.RankCircuits.Tropic.checked _ q13 _ 31 rfl rfl) q96
   have q117 := fun (q78 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q76) => OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_s _ _ false q78 q95 (Classical.byContradiction q115)
   have q125 := fun (q121 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q2) => have q122 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign OAI.NumberTheory.RankCircuits.Mist.kit q2 q4 q12
     (@Eq.refl ℝ q12) true false q121 q87 :); have q123 := (@Iff.mp (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q12)
     (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q5) q48 q122 :);
     (@Iff.mp (0 < q5) (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q5) q47 (@weight_pos qi3 _ qi1 qi2 w (m • x)) q123 :)
   have q128 := fun (q1 : ¬q2 = q4⁻¹ / q5⁻¹) => have q120 := (fun (q75 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q76) =>
     have q118 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ q75 (Classical.byContradiction q117) :); have q119 := (@Iff.mpr _
     (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q76) q77 q118 :); (q1 q119 :) :); have q126 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_sr q2 q9 false q120 q125 :);
     (OAI.NumberTheory.RankCircuits.Tropic.Lin.finish OAI.NumberTheory.RankCircuits.Mist.kit q13 true q11 false (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 9))
        (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 9 _ 31 rfl rfl) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 0)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 1))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 2))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 3))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 4))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 2))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 5))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 3))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 2))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 0)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 5))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 6)))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 7)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 8)))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 6))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 9)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 8))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
        (Nat.pow 31 10))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 10))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 1))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 11)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 12))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 13))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 11))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 13)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 4)))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 2)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 7)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
        (Nat.pow 31 12)))) q74 0 (@OAI.NumberTheory.RankCircuits.Tropic.checked _ q13 _ 31 rfl rfl) q126 :)
   exact Classical.byContradiction q128)

lemma para_norm (x y : X) :
    w.v (X.para x y) =
      ↑(X.inverseWeight w x ^ 2 * X.inverseWeight w y ^ 2 /
        (X.inverseWeight w (x+y) * X.inverseWeight w (x-y))) := by
  simp only [Units.val_div_eq_div_val, Units.val_mul, Units.val_pow_eq_pow_val, inverseWeight_val]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3
   let q2 := DFunLike.coe (World.v w) (para X x y)
   let q3 := weight X w x
   let q4 := weight X w y
   let q5 := weight X w (x + y)
   let q6 := weight X w (x - y)
   have q7 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv q3
   let q8 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3) 2
   let q9 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q4) 2
   let q10 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.mul OAI.NumberTheory.RankCircuits.Mist.kit q8 q9
   let q11 := Real.log q10
   let q12 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q5
   let q13 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q6
   let q14 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.mul OAI.NumberTheory.RankCircuits.Mist.kit q12 q13
   let q15 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q14
   let q16 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.div OAI.NumberTheory.RankCircuits.Mist.kit q10 q14
   let q17 := Real.log q16
   let q18 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) q17
   let q19 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit q3 2
   let q20 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.mul OAI.NumberTheory.RankCircuits.Mist.kit q2 q19
   let q21 := Real.log q20
   let q22 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit q4 2
   let q23 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.mul OAI.NumberTheory.RankCircuits.Mist.kit q20 q22
   let q24 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.mul OAI.NumberTheory.RankCircuits.Mist.kit q5 q6
   let q25 := @OAI.NumberTheory.RankCircuits.Tropic.Basis.mk OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 85) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 16)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 7) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 3)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 1) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 0) (fun (h : Nat) => Real.log
     (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3)) fun (h : Nat) => Real.log q3) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 2) (fun (h : Nat) =>
     OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) fun (h : Nat) => Real.log q8)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 5)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 4) (fun (h : Nat) => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q4)) fun (h : Nat) =>
     Real.log q4) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 6) (fun (h : Nat) => Real.log q9) fun (h : Nat) =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log q9)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 11)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 9) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 8) (fun (h : Nat) =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log q9)) q11) fun (h : Nat) => q11)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 10) (fun (h : Nat) => Real.log q12) fun (h : Nat) => Real.log q5))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 13) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 12) (fun (h : Nat) => Real.log q13) fun
     (h : Nat) => Real.log q6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 14) (fun (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit
     (Real.log q12) (Real.log q13)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 15) (fun (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q12) (Real.log q13)) (Real.log q14)) fun (h : Nat) => Real.log q14)))))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 24) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 20)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 18) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 17) (fun (h : Nat) => Real.log q15) fun
     (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q11 (Real.log q15)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 19) (fun (h : Nat) =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q11 (Real.log q15)) q17) fun (h : Nat) => q17))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 22) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 21) (fun (h : Nat) => q18) fun (h : Nat) =>
     Real.log q2) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 23) (fun (h : Nat) => Real.log q19) fun (h : Nat) =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q19)))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 28)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 26) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 25) (fun (h : Nat) =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q19)) q21) fun (h : Nat) => q21)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 27) (fun (h : Nat) => Real.log q22) fun (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q21
     (Real.log q22))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 30) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 29) (fun (h : Nat) =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q21 (Real.log q22)) (Real.log q23)) fun (h : Nat) => Real.log q23)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 31) (fun (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q5) (Real.log q6))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 32) (fun (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q5) (Real.log q6)) (Real.log q24)) fun (h : Nat) => Real.log q24))))))
   have q26 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q25 0 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3)) 85 rfl rfl
   have q27 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q25 1 (Real.log q3) 85 rfl rfl
   have q28 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q25 2 (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) 85 rfl rfl
   have q29 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q26 _ _ q27 _ _ q28 q7
   have q30 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q29
   have q31 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ q30 2
   have q32 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q31 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q25 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ q25 _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q25 3 _ 85 rfl rfl) _ _ q26 1 2 (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow _ 2)))
   have q33 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q25 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q25 _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q25 4 _ 85 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q25 5 _ 85 rfl rfl) _ _ q28 (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv q4))) 2
   have q34 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q25 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ q25 _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q25 6 _ 85 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q25 4 _ 85 rfl rfl) 1 2 (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow _ 2))) _
     (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q25 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q25 3 _ 85 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q25 6 _ 85 rfl rfl) _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q25 7 _ 85 rfl rfl) rfl)
   have q35 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q33 _ q34
   have q36 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q32 _ q35
   have q37 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q25 9 q11 85 rfl rfl
   have q38 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q25 8 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log q9)) q11) 85 rfl rfl
   have q39 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q25 7 (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log q9)) 85 rfl rfl
   have q40 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log q9)) q11
   have q41 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q38 _ _ q37 _ _ q39 q40
   have q42 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q41
   have q43 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q25 10 (Real.log q12) 85 rfl rfl
   have q44 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q25 11 (Real.log q5) 85 rfl rfl
   have q45 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv q5
   have q46 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q43 _ _ q44 _ _ q28 q45
   have q47 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q25 12 (Real.log q13) 85 rfl rfl
   have q48 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q25 13 (Real.log q6) 85 rfl rfl
   have q49 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv q6
   have q50 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q47 _ _ q48 _ _ q28 q49
   have q51 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q46 _ q50
   have q52 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q42 _ q51
   have q53 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q25 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q25 15 _ 85 rfl rfl) _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q25 16 _ 85 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q25 14 _ 85 rfl rfl) (@OAI.NumberTheory.RankCircuits.Tropic.Op.subRow _ _ _)) _
     (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q25 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q25 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q25 17 _ 85 rfl rfl) _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q25 16 _ 85 rfl rfl) _ _ q28 (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv q14)))
   have q54 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q25 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q25 _ _ q43 _ _ q47 _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q25 14 _ 85 rfl rfl) rfl)) _ q53
   have q55 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q52 _ q54
   have q56 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q36 _ q55
   have q57 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q25 21 q18 85 rfl rfl
   have q58 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q25 20 q17 85 rfl rfl
   have q59 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q25 22 (Real.log q2) 85 rfl rfl
   have q60 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) q17
   have q61 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q57 _ _ q58 _ _ q59 q60
   have q62 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q25 19 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q11 (Real.log q15)) q17) 85 rfl rfl
   have q63 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q25 18 (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q11 (Real.log q15)) 85 rfl rfl
   have q64 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q11 (Real.log q15)) q17
   have q65 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q62 _ _ q58 _ _ q63 q64
   have q66 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q65
   have q67 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q66 _ q61
   have q68 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q25 q11 _ q37 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q25 17 _ 85 rfl rfl) _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q25 18 _ 85 rfl rfl) rfl) _ q67
   have q69 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q25 23 (Real.log q19) 85 rfl rfl
   have q70 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q59 _ _ q69 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q25 24 _ 85 rfl rfl) rfl
   have q71 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q25 26 q21 85 rfl rfl
   have q72 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q25 25 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q19)) q21) 85 rfl rfl
   have q73 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q25 24 (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q19)) 85 rfl rfl
   have q74 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q19)) q21
   have q75 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q72 _ _ q71 _ _ q73 q74
   have q76 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q75
   have q77 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q70 _ q76
   have q78 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q25 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ q25 _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q25 23 _ 85 rfl rfl) _ _ q27 1 2 (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow q3 2))) _ q77
   have q79 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q68 _ q78
   have q80 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q25 q21 _ q71 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q25 27 _ 85 rfl rfl) _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q25 28 _ 85 rfl rfl) rfl) _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q25 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q25 _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q25 29 _ 85 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q25 30 _ 85 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q25 28 _ 85 rfl rfl)
     (@OAI.NumberTheory.RankCircuits.Tropic.Op.subRow _ _ _)))
   have q81 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q25 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ q25 _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q25 27 _ 85 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q25 5 _ 85 rfl rfl) 1 2 (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow q4 2))) _ q80
   have q82 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q25 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q25 32 _ 85 rfl rfl) _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q25 33 _ 85 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q25 31 _ 85 rfl rfl) (@OAI.NumberTheory.RankCircuits.Tropic.Op.subRow _ _ _)) _
     (@OAI.NumberTheory.RankCircuits.Tropic.Lin.req _ q25 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q25 30 _ 85 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q25 33 _ 85 rfl rfl)
     (@OAI.NumberTheory.RankCircuits.Mist.Rule.eq_log q23 q24 (@weight_para qi3 X qi1 qi2 w x y)))
   have q83 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q25 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q25 _ _ q44 _ _ q48 _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q25 31 _ 85 rfl rfl) rfl)) _ q82
   have q84 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q81 _ q83
   have q85 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q79 _ q84
   have q86 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q56 _ q85
   have q87 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofZero _ _ true q18 _ q86
   have q88 := @Eq.refl ℝ (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)
   have q89 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero _ _ true q88
   have q90 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q18 _ _ _ q28 q89
   have q91 := OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 2))) q90 3
   have q92 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q87 _ q91
   have q95 := OAI.NumberTheory.RankCircuits.Tropic.Op.ltNot OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) q5
   have q96 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit q5 q12 rfl true true
   have q97 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit q5 q12 rfl false false
   have q100 := fun (q94 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q5) => have q98 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q12 true
     (Iff.mpr q97 q94) :); (@Iff.mp (0 < q5) (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q5) q95 (@weight_pos qi3 _ qi1 qi2 w (x + y)) (Iff.mp q96 q98) :)
   have q102 := OAI.NumberTheory.RankCircuits.Tropic.Op.ltNot OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) q6
   have q103 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit q6 q13 rfl true true
   have q104 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit q6 q13 rfl false false
   have q107 := fun (q101 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q6) => have q105 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q13 true
     (Iff.mpr q104 q101) :); (@Iff.mp (0 < q6) (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q6) q102 (@weight_pos qi3 _ qi1 qi2 w (x - y)) (Iff.mp q103 q105) :)
   have q108 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit q5 q12 rfl true false
   have q112 := fun (q109 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q12) => have q110 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover _ _ q109 :);
     (@Iff.mp (0 < q5) (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q5) q95 (@weight_pos qi3 _ qi1 qi2 w (x + y)) (Iff.mp q96 q110) :)
   have q113 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit q6 q13 rfl true false
   have q117 := fun (q114 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q13) => have q115 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover _ _ q114 :);
     (@Iff.mp (0 < q6) (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q6) q102 (@weight_pos qi3 _ qi1 qi2 w (x - y)) (Iff.mp q103 q115) :)
   have q118 := OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ q24 rfl _ _ (Iff.mp q108 (Classical.byContradiction q112)) (Iff.mp q113 (Classical.byContradiction q117))
   have q119 := OAI.NumberTheory.RankCircuits.Mist.Rule.eq_sign _ _ true (@weight_para qi3 _ qi1 qi2 w x y)
   have q120 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_zero_link OAI.NumberTheory.RankCircuits.Mist.kit q3 q19 1 rfl
   have q121 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit q3 (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3) rfl false false
   have q122 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_zero_link _ _ _ _ (@Eq.refl ℝ q8)
   have q131 := fun (q93 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q8) => have q123 := (@Iff.mp
     (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q8) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false
     (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3)) q122 q93 :); have q124 := (@Iff.mpr (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q19)
     (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q3) q120 (Iff.mp q121 q123) :);
     have q125 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_right OAI.NumberTheory.RankCircuits.Mist.kit q2 q19 q20 rfl q124 :);
     have q126 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_left OAI.NumberTheory.RankCircuits.Mist.kit q20 q22 q23 (@Eq.refl ℝ q23) q125 :);
     have q127 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q23 true q126 :); have q128 := (@Iff.mp
     (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q23) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q24) q119 q127 :);
     have q129 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ q118 q128 :); (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q5 q6 q24 rfl q100 q107 q129 :)
   have q133 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_zero_link OAI.NumberTheory.RankCircuits.Mist.kit q4 q22 1 rfl
   have q134 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit q4 (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q4) rfl false false
   have q135 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_zero_link _ _ _ _ (@Eq.refl ℝ q9)
   have q143 := fun (q132 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q9) => have q136 := (@Iff.mp
     (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q9) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false
     (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q4)) q135 q132 :); have q137 := (@Iff.mpr (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q22)
     (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q4) q133 (Iff.mp q134 q136) :);
     have q138 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_right OAI.NumberTheory.RankCircuits.Mist.kit q20 q22 q23 (@Eq.refl ℝ q23) q137 :);
     have q139 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q23 true q138 :); have q140 := (@Iff.mp
     (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q23) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q24) q119 q139 :);
     have q141 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ q118 q140 :); (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q5 q6 q24 rfl q100 q107 q141 :)
   have q144 := OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q8 q9 q10 (@Eq.refl ℝ q10) q131 q143
   have q145 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ rfl q144
   have q146 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log q9)) q11) false q145
   have q147 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q18 _ _ _ q38 q146
   have q151 := fun (q148 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q12) =>
     have q149 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q12 true q148 :);
     (@Iff.mp (0 < q5) (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q5) q95 (@weight_pos qi3 _ qi1 qi2 w (x + y)) (Iff.mp q96 q149) :)
   have q155 := fun (q152 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q13) =>
     have q153 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q13 true q152 :);
     (@Iff.mp (0 < q6) (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q6) q102 (@weight_pos qi3 _ qi1 qi2 w (x - y)) (Iff.mp q103 q153) :)
   have q156 := OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q12 q13 q14 (@Eq.refl ℝ q14) q151 q155
   have q157 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ rfl q156
   have q158 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q12) (Real.log q13)) (Real.log q14)) true q157
   have q159 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q25 15 _ 85 rfl rfl) q158
   have q160 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 8)) q147 (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 85 15))) q159
   have q161 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q92 _ q160
   have q162 := OAI.NumberTheory.RankCircuits.Tropic.Op.divRow OAI.NumberTheory.RankCircuits.Mist.kit q10 q14
   have q164 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit q14 q15 (@Eq.refl ℝ q15) false false
   have q166 := fun (q163 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q15) => OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q12 q13 q14
     (@Eq.refl ℝ q14) q151 q155 (Iff.mp q164 q163)
   have q167 := OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q10 q15 q16 q162 q144 q166
   have q168 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ q162 q167
   have q169 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q11 (Real.log q15)) q17) false q168
   have q170 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q18 _ _ _ q62 q169
   have q177 := fun (q171 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q20) =>
     have q172 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_left OAI.NumberTheory.RankCircuits.Mist.kit q20 q22 q23 (@Eq.refl ℝ q23) q171 :);
     have q173 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q23 true q172 :); have q174 := (@Iff.mp
     (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q23) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q24) q119 q173 :);
     have q175 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ q118 q174 :); (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q5 q6 q24 rfl q100 q107 q175 :)
   have q178 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ rfl q177
   have q179 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q19)) q21) false q178
   have q180 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q18 _ _ _ q72 q179
   have q181 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 19)) q170 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 25)) q180
   have q187 := fun (q182 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q23) =>
     have q183 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q23 true q182 :); have q184 := (@Iff.mp
     (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q23) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q24) q119 q183 :);
     have q185 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ q118 q184 :); (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q5 q6 q24 rfl q100 q107 q185 :)
   have q188 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ rfl q187
   have q189 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q21 (Real.log q22)) (Real.log q23)) false q188
   have q190 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q25 29 _ 85 rfl rfl) q189
   have q191 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q25 32 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q5) (Real.log q6)) (Real.log q24)) 85 rfl rfl
   have q192 := OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q5 q6 q24 rfl q100 q107
   have q193 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ rfl q192
   have q194 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q5) (Real.log q6)) (Real.log q24)) true q193
   have q195 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q18 _ _ _ q191 q194
   have q196 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 29)) q190 (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 85 32))) q195
   have q197 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q181 _ q196
   have q198 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q161 _ q197
   let q200 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q2 q16
   have q201 := OAI.NumberTheory.RankCircuits.Tropic.Op.eqSub OAI.NumberTheory.RankCircuits.Mist.kit q2 q16
   have q204 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_even OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q3) q8 1 rfl
   have q205 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_even OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q4) q9 1 rfl
   have q206 := OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl false false q204 q205
   have q207 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit q14 q15 (@Eq.refl ℝ q15) true false
   have q208 := OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl _ _ (Classical.byContradiction q112) (Classical.byContradiction q117)
   have q209 := OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ q16 q162 false _ q206 (Iff.mpr q207 q208)
   have q212 := fun (q203 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q16) => have q210 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ q209 q203 :);
     (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q10 q15 q16 q162 q144 q166 q210 :)
   have q214 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ q25 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q25 6 _ 85 rfl rfl) _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q25 4 _ 85 rfl rfl) 1 2 (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow _ 2)) _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q25 _
     (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q25 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q25 3 _ 85 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q25 6 _ 85 rfl rfl) _ _ q39 rfl))
   have q215 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ q25 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q25 _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q25 4 _ 85 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q25 5 _ 85 rfl rfl) _ _ q28 (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv q4)) 2) _ q214
   have q216 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ q25 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ q25 _ q29 2) _
     (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ q25 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q25 3 _ 85 rfl rfl) _ _ q26 1 2 (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow _ 2))) _ q215
   have q217 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q25 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q25 _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q25 15 _ 85 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q25 16 _ 85 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q25 14 _ 85 rfl rfl)
     (@OAI.NumberTheory.RankCircuits.Tropic.Op.subRow _ _ _))) _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q25 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q25 17 _ 85 rfl rfl) _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q25 16 _ 85 rfl rfl) _ _ q28 (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv q14))
   have q218 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q25 _ _ q43 _ _ q47 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q25 14 _ 85 rfl rfl) rfl) _ q217
   have q219 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ q25 _ q41 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ q25 _
     (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q25 _ q46) _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q25 _ q50))) _ q218
   have q220 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q216 _ q219
   have q221 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q25 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q25 q11 _ q37 _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q25 17 _ 85 rfl rfl) _ _ q63 rfl)) _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ q25 _ q65 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q25 _ q61))
   have q222 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q221 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ q25 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ q25 _ _ q69 _ _ q27 1 2
     (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow q3 2)) _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ q25 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q25 _ q70) _ q75))
   have q223 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q25 27 (Real.log q22) 85 rfl rfl
   have q224 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q25 5 (Real.log q4) 85 rfl rfl
   have q225 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow q4 2
   have q226 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ _ _ _ q223 _ _ q224 _ _ q225
   have q227 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q25 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q25 q21 _ q71 _ _ q223 _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q25 28 _ 85 rfl rfl) rfl)) _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q25 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q25 29 _ 85 rfl rfl) _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q25 30 _ 85 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q25 28 _ 85 rfl rfl) (@OAI.NumberTheory.RankCircuits.Tropic.Op.subRow _ _ _))
   have q228 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q226 _ q227
   have q229 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q25 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q25 _ _ q191 _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q25 33 _ 85 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q25 31 _ 85 rfl rfl) (@OAI.NumberTheory.RankCircuits.Tropic.Op.subRow _ _ _))) _
     (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q25 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.req _ q25 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q25 30 _ 85 rfl rfl) _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q25 33 _ 85 rfl rfl) (@OAI.NumberTheory.RankCircuits.Mist.Rule.eq_log q23 q24 (@weight_para qi3 _ qi1 qi2 w x y))))
   have q230 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q25 _ _ q44 _ _ q48 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q25 31 _ 85 rfl rfl) rfl) _ q229
   have q231 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q228 _ q230
   have q232 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q222 _ q231
   have q233 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q220 _ q232
   have q234 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofZero _ _ true q18 _ q233
   have q235 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero _ _ false q88
   have q236 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q18 _ _ _ q28 q235
   have q237 := OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 2)) q236 3
   have q238 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q234 _ q237
   have q239 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log q9)) q11) true q145
   have q240 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q18 _ _ _ q38 q239
   have q241 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q25 15 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q12) (Real.log q13)) (Real.log q14)) 85 rfl rfl
   have q242 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q12) (Real.log q13)) (Real.log q14)) false q157
   have q243 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q18 _ _ _ q241 q242
   have q244 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 8))) q240 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 85 15)) q243
   have q245 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q238 _ q244
   have q246 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q11 (Real.log q15)) q17) true q168
   have q247 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q18 _ _ _ q62 q246
   have q248 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q19)) q21) true q178
   have q249 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q18 _ _ _ q72 q248
   have q250 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 19))) q247 (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 25))) q249
   have q251 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q25 29 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q21 (Real.log q22)) (Real.log q23)) 85 rfl rfl
   have q252 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q21 (Real.log q22)) (Real.log q23)) true q188
   have q253 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q18 _ _ _ q251 q252
   have q254 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q5) (Real.log q6)) (Real.log q24)) false q193
   have q255 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q18 _ _ _ q191 q254
   have q256 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 29))) q253 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 85 32)) q255
   have q257 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q250 _ q256
   have q258 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q245 _ q257
   have q260 := fun (q213 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q18) => OAI.NumberTheory.RankCircuits.Tropic.Lin.finish OAI.NumberTheory.RankCircuits.Mist.kit q25 true q18 true
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 21)) q57 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 0))
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 1))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 2)))) 2) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 3)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 0)) 2)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 4)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 5))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 2)))) 2) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 6)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 4)) 2)))
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 3))
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 6))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 7)))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 8))
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 9))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 7)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 10))
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 11))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 2))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 12)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 13)))
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 2))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 10)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 12))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 14)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 15)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 16))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 14))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 17))
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 16))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 2)))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 9)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 17))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 18))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 19)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 20))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 85 18)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 21))
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 20))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 22))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 23)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 1)) 2))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 22)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 23)))
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 24))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 25)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 26))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 85 24))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 27)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 5)) 2)))
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 26)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 27))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 85 28))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 29)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 85 30))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 28)))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 11)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 13))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 31)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 32)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 33))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 31))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 30))
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 33)))))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 85 2)) 3)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 8))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 85 15)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 19)))
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 25)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 29))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 32))))) q258 0 (@OAI.NumberTheory.RankCircuits.Tropic.checked _ q25 _ 85 rfl rfl) q213
   have q262 := fun (q202 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q200) => OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_s _ _ false q202 q212 (Classical.byContradiction q260)
   have q274 := fun (q266 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q2) => have q267 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero OAI.NumberTheory.RankCircuits.Mist.kit q2
     (@And.left _ _ (@OAI.NumberTheory.RankCircuits.Mist.Abs.basic _ _ _ _)) q266 :); have q268 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_left OAI.NumberTheory.RankCircuits.Mist.kit q2 q19 q20 rfl q267 :);
     have q269 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_left OAI.NumberTheory.RankCircuits.Mist.kit q20 q22 q23 (@Eq.refl ℝ q23) q268 :);
     have q270 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q23 true q269 :); have q271 := (@Iff.mp
     (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q23) (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q24) q119 q270 :);
     have q272 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ q118 q271 :); (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q5 q6 q24 rfl q100 q107 q272 :)
   have q277 := fun (q1 : (¬q2 = q3⁻¹ ^ 2 * q4⁻¹ ^ 2 / (q5⁻¹ * q6⁻¹) :)) => have q265 := (fun (q199 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q200) =>
     have q263 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ q199 (Classical.byContradiction q262) :); have q264 := (@Iff.mpr _
     (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q200) q201 q263 :); (q1 q264 :) :); have q275 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_sr q2 q16 false q265 q274 :);
     (OAI.NumberTheory.RankCircuits.Tropic.Lin.finish OAI.NumberTheory.RankCircuits.Mist.kit q25 true q18 false (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 21))
        (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 21 _ 85 rfl rfl) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 0)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 1))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
        (Nat.pow 85 2))))) 2) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
        (Nat.pow 85 3)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 0)) 2)))))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 4)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 5))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 2))))) 2) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 6)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 4)) 2)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 3))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 6))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 7))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 8)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 9))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
        (Nat.pow 85 7))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 10))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 11))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 2)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 12)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 13))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 2)))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 10)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 12))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 14))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 15)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 16))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
        (Nat.pow 85 14)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 17))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 16))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 2))))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 9)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 17))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
        (Nat.pow 85 18)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 19)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 20))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
        (Nat.pow 85 18))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 21)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
        (Nat.pow 85 20))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 22)))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 23)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 1)) 2)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 22)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 23))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 24)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 25)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 26))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
        (Nat.pow 85 24)))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 27)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 5)) 2)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 26)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 27))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
        (Nat.pow 85 28)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 29))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 30))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 28))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 11))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 13))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 31))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 32)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 33)))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 31)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 30))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 33))))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 2))) 3)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 8)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 15))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 19))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 25))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 29)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 85 32)))))) q198 0 (@OAI.NumberTheory.RankCircuits.Tropic.checked _ q25 _ 85 rfl rfl) q275 :)
   exact Classical.byContradiction q277)

lemma shift_norm (m : ℕ) (x y : X) :
    w.v (X.shift m x y) =
      ↑(ratio m (X.inverseWeight w x) (X.inverseWeight w y)
        (X.inverseWeight w (x+y)) (X.inverseWeight w (x - m • y))) := by
  induction m using Nat.twoStepInduction with
  | zero => simp [shift]
  | one => rw [shift, one_smul, ratio_one, para_norm]
  | more m h h' =>
    have he : x - (m+1) • y + y = x - m • y := by rw [succ_nsmul]; abel
    have hd : x - (m+1) • y - y = x - (m+2) • y := by rw [sub_sub, ←succ_nsmul]
    rw [shift, map_mul, map_div₀, map_pow, h, h', para_norm, he, hd,
      ratio_step m _ _ _ (X.inverseWeight w (x - m • y)) (X.inverseWeight w (x - (m+1) • y))]
    simp only [Units.val_mul, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val]

lemma weight_shift (m : ℕ) (x y : X) :
    w.v (X.shift m x y) * X.weight w x ^ (m+1) * X.weight w y ^ (m*(m+1)) =
      X.weight w (x+y) ^ m * X.weight w (x - m • y) := by
  rw [shift_norm]
  simp only [ratio, Units.val_div_eq_div_val, Units.val_mul, Units.val_pow_eq_pow_val,
    inverseWeight_val, inv_pow]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3
   let q2 := weight X w x
   let q3 := m + 1
   let q4 := q2 ^ q3
   let q5 := weight X w y
   let q6 := q5 ^ (m * q3)
   let q7 := weight X w (x + y)
   let q8 := q7 ^ m
   let q9 := weight X w (x - m • y)
   let q10 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q4
   let q11 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q6
   let q12 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.mul OAI.NumberTheory.RankCircuits.Mist.kit q10 q11
   let q13 := Real.log q12
   let q14 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q8
   let q15 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q9
   let q16 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.mul OAI.NumberTheory.RankCircuits.Mist.kit q14 q15
   let q17 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit q16
   let q18 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.div OAI.NumberTheory.RankCircuits.Mist.kit q12 q16
   let q19 := Real.log q18
   let q20 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.mul OAI.NumberTheory.RankCircuits.Mist.kit q18 q4
   let q21 := Real.log q20
   let q22 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.mul OAI.NumberTheory.RankCircuits.Mist.kit q20 q6
   let q23 := Real.log q22
   let q24 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.mul OAI.NumberTheory.RankCircuits.Mist.kit q8 q9
   let q25 := Real.log q24
   let q26 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q23 q25
   let q27 := @OAI.NumberTheory.RankCircuits.Tropic.Basis.mk OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 63) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 13)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 6) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 2)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 0) (fun (h : Nat) => Real.log q10) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 1) (fun
     (h : Nat) => Real.log q4) fun (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 4)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 3) (fun (h : Nat) => Real.log q11) fun (h : Nat) => Real.log q6)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 5) (fun (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q10) (Real.log q11)) fun
     (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q10) (Real.log q11)) q13)))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 9) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 7) (fun (h : Nat) => q13)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 8) (fun (h : Nat) => Real.log q14) fun (h : Nat) => Real.log q8))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 11) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 10) (fun (h : Nat) => Real.log q15) fun
     (h : Nat) => Real.log q9) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 12) (fun (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit
     (Real.log q14) (Real.log q15)) fun (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q14)
     (Real.log q15)) (Real.log q16))))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 20) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 16)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 14) (fun (h : Nat) => Real.log q16) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 15) (fun
     (h : Nat) => Real.log q17) fun (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q13 (Real.log q17))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit
     (nat_lit 18) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 17) (fun (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q13 (Real.log q17)) q19) fun (h : Nat) => q19) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 19) (fun
     (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q19 (Real.log q4)) fun (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q19 (Real.log q4)) q21))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 24)
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 22) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 21) (fun (h : Nat) => q21) fun (h : Nat) =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q21 (Real.log q6)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 23) (fun (h : Nat) =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q21 (Real.log q6)) q23) fun (h : Nat) => q23))
     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 26) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 25) (fun (h : Nat) =>
     OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log q9)) fun (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log q9)) q25) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 27) (fun (h : Nat) => q25)
     fun (h : Nat) => q26)))))
   have q28 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q27 0 (Real.log q10) 63 rfl rfl
   have q29 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q27 3 (Real.log q11) 63 rfl rfl
   have q30 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q27 5 (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q10) (Real.log q11)) 63 rfl rfl
   have q31 := @Eq.refl ℝ (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q10) (Real.log q11))
   have q32 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q28 _ _ q29 _ _ q30 q31
   have q33 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q32
   have q34 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q27 7 q13 63 rfl rfl
   have q35 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q27 6 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q10) (Real.log q11)) q13) 63 rfl rfl
   have q36 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q10) (Real.log q11)) q13
   have q37 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q35 _ _ q34 _ _ q30 q36
   have q38 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q33 _ q37
   have q39 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 0 _ 63 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 1 _ 63 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 2 _ 63 rfl rfl)
     (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv q4)) _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 3 _ 63 rfl rfl) _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 4 _ 63 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 2 _ 63 rfl rfl) (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv q6))) _ q38
   have q40 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q27 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q27 _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q27 8 _ 63 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q27 9 _ 63 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q27 2 _ 63 rfl rfl)
     (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv q8))) _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q27 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q27 _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q27 10 _ 63 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q27 11 _ 63 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q27 2 _ 63 rfl rfl)
     (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv q9)))
   have q41 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q27 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q27 _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q27 13 _ 63 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q27 14 _ 63 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q27 12 _ 63 rfl rfl)
     (@OAI.NumberTheory.RankCircuits.Tropic.Op.subRow _ _ _))) _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q27 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q27 15 _ 63 rfl rfl) _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q27 14 _ 63 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q27 2 _ 63 rfl rfl) (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv q16))
   have q42 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q27 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q27 8 _ 63 rfl rfl) _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q27 10 _ 63 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q27 12 _ 63 rfl rfl) rfl) _ q41
   have q43 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q40 _ q42
   have q44 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q39 _ q43
   have q45 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q27 q13 _ q34 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q27 15 _ 63 rfl rfl) _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q27 16 _ 63 rfl rfl) rfl)
   have q46 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q27 18 q19 63 rfl rfl
   have q47 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q27 17 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q13 (Real.log q17)) q19) 63 rfl rfl
   have q48 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q27 16 (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q13 (Real.log q17)) 63 rfl rfl
   have q49 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q13 (Real.log q17)) q19
   have q50 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q47 _ _ q46 _ _ q48 q49
   have q51 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q45 _ q50
   have q52 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q27 q19 _ q46 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q27 1 _ 63 rfl rfl) _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q27 19 _ 63 rfl rfl) rfl)
   have q53 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q27 21 q21 63 rfl rfl
   have q54 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q27 20 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q19 (Real.log q4)) q21) 63 rfl rfl
   have q55 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q27 19 (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q19 (Real.log q4)) 63 rfl rfl
   have q56 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q19 (Real.log q4)) q21
   have q57 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q54 _ _ q53 _ _ q55 q56
   have q58 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q52 _ q57
   have q59 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q51 _ q58
   have q60 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q27 q21 _ q53 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q27 4 _ 63 rfl rfl) _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q27 22 _ 63 rfl rfl) rfl)
   have q61 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q27 24 q23 63 rfl rfl
   have q62 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q27 23 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q21 (Real.log q6)) q23) 63 rfl rfl
   have q63 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q27 22 (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q21 (Real.log q6)) 63 rfl rfl
   have q64 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q21 (Real.log q6)) q23
   have q65 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q62 _ _ q61 _ _ q63 q64
   have q66 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q60 _ q65
   have q67 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q27 28 q26 63 rfl rfl
   have q68 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q27 27 q25 63 rfl rfl
   have q69 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q23 q25
   have q70 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q67 _ _ q68 _ _ q61 q69
   have q71 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q27 26 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log q9)) q25) 63 rfl rfl
   have q72 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q27 25 (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log q9)) 63 rfl rfl
   have q73 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log q9)) q25
   have q74 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q71 _ _ q68 _ _ q72 q73
   have q75 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q74
   have q76 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q75 _ q70
   have q77 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q27 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q27 9 _ 63 rfl rfl) _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q27 11 _ 63 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q27 25 _ 63 rfl rfl) rfl) _ q76
   have q78 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q66 _ q77
   have q79 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q59 _ q78
   have q80 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q44 _ q79
   have q81 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofZero _ _ true q26 _ q80
   have q82 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q27 2 (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) 63 rfl rfl
   have q83 := @Eq.refl ℝ (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)
   have q84 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero _ _ false q83
   have q85 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q26 _ _ _ q82 q84
   have q86 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q81 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 2)) q85
   have q88 := OAI.NumberTheory.RankCircuits.Tropic.Op.ltNot OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) q2
   have q89 := OAI.NumberTheory.RankCircuits.Mist.powFacts q2 q3
   have q90 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit q4 q10 rfl false false
   have q94 := fun (q87 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q10) => have q91 := (And.left (Iff.mp (And.left q89) (Iff.mp q90 q87)) :);
     have q92 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q2 true q91 :);
     (@Iff.mp (0 < q2) (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q2) q88 (@weight_pos qi3 _ qi1 qi2 w x) q92 :)
   have q96 := OAI.NumberTheory.RankCircuits.Tropic.Op.ltNot OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) q5
   have q97 := OAI.NumberTheory.RankCircuits.Mist.powFacts q5 (m * q3)
   have q98 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit q6 q11 rfl false false
   have q102 := fun (q95 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q11) => have q99 := (And.left (Iff.mp (And.left q97) (Iff.mp q98 q95)) :);
     have q100 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q5 true q99 :);
     (@Iff.mp (0 < q5) (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q5) q96 (@weight_pos qi3 _ qi1 qi2 w y) q100 :)
   have q103 := OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q10 q11 q12 (@Eq.refl ℝ q12) q94 q102
   have q104 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ rfl q103
   have q105 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q10) (Real.log q11)) q13) true q104
   have q106 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q26 _ _ _ q35 q105
   have q108 := OAI.NumberTheory.RankCircuits.Tropic.Op.ltNot OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) q7
   have q109 := And.left (OAI.NumberTheory.RankCircuits.Mist.powFacts q7 m)
   have q110 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit q8 q14 rfl false false
   have q113 := fun (q107 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q14) => have q111 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q7 true
     (And.left (Iff.mp q109 (Iff.mp q110 q107))) :); (@Iff.mp (0 < q7) (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q7) q108 (@weight_pos qi3 _ qi1 qi2 w (x + y)) q111 :)
   have q115 := OAI.NumberTheory.RankCircuits.Tropic.Op.ltNot OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) q9
   have q116 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit q9 q15 rfl true true
   have q119 := fun (q114 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q15) =>
     have q117 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q15 true q114 :);
     (@Iff.mp (0 < q9) (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q9) q115 (@weight_pos qi3 _ qi1 qi2 w (x - m • y)) (Iff.mp q116 q117) :)
   have q120 := OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q14 q15 q16 (@Eq.refl ℝ q16) q113 q119
   have q121 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ rfl q120
   have q122 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q14) (Real.log q15)) (Real.log q16)) false q121
   have q123 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q26 _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q27 13 _ 63 rfl rfl) q122
   have q124 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 6))) q106 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 63 13)) q123
   have q125 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q86 _ q124
   have q126 := OAI.NumberTheory.RankCircuits.Tropic.Op.divRow OAI.NumberTheory.RankCircuits.Mist.kit q12 q16
   have q128 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit q16 q17 (@Eq.refl ℝ q17) false false
   have q130 := fun (q127 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q17) => OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q14 q15 q16
     (@Eq.refl ℝ q16) q113 q119 (Iff.mp q128 q127)
   have q131 := OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q12 q17 q18 q126 q103 q130
   have q132 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ q126 q131
   have q133 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q13 (Real.log q17)) q19) true q132
   have q134 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q26 _ _ _ q47 q133
   have q138 := fun (q135 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q4) => have q136 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q2 true
     (And.left (@Iff.mp _ _ (And.left q89) q135)) :); (@Iff.mp (0 < q2) (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q2) q88 (@weight_pos qi3 _ qi1 qi2 w x) q136 :)
   have q139 := OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q18 q4 q20 (@Eq.refl ℝ q20) q131 q138
   have q140 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ rfl q139
   have q141 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q19 (Real.log q4)) q21) true q140
   have q142 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q26 _ _ _ q54 q141
   have q143 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 17))) q134 (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 20))) q142
   have q147 := fun (q144 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q6) => have q145 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q5 true
     (And.left (@Iff.mp _ _ (And.left q97) q144)) :); (@Iff.mp (0 < q5) (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q5) q96 (@weight_pos qi3 _ qi1 qi2 w y) q145 :)
   have q148 := OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q20 q6 q22 (@Eq.refl ℝ q22) q139 q147
   have q149 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ rfl q148
   have q150 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q21 (Real.log q6)) q23) true q149
   have q151 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q26 _ _ _ q62 q150
   have q155 := fun (q152 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q8) => have q153 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q7 true
     (And.left (@Iff.mp _ _ q109 q152)) :); (@Iff.mp (0 < q7) (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q7) q108 (@weight_pos qi3 _ qi1 qi2 w (x + y)) q153 :)
   have q157 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit q9 q15 rfl false false
   have q160 := fun (q156 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q9) => have q158 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q15 true
     (Iff.mpr q157 q156) :); (@Iff.mp (0 < q9) (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q9) q115 (@weight_pos qi3 _ qi1 qi2 w (x - m • y)) (Iff.mp q116 q158) :)
   have q161 := OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q8 q9 q24 rfl q155 q160
   have q162 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ rfl q161
   have q163 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log q9)) q25) false q162
   have q164 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q26 _ _ _ q71 q163
   have q165 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 23))) q151 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 63 26)) q164
   have q166 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q143 _ q165
   have q167 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q125 _ q166
   let q169 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q22 q24
   have q170 := OAI.NumberTheory.RankCircuits.Tropic.Op.eqSub OAI.NumberTheory.RankCircuits.Mist.kit q22 q24
   have q176 := fun (q173 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q7) => have q174 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover _ _ q173 :);
     (@Iff.mp (0 < q7) (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q7) q108 (@weight_pos qi3 _ qi1 qi2 w (x + y)) q174 :)
   have q177 := OAI.NumberTheory.RankCircuits.Tropic.Op.impApp _ _ (@And.left _ _ (@And.right _ _ (OAI.NumberTheory.RankCircuits.Mist.powFacts q7 m))) (Classical.byContradiction q176)
   have q178 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit q9 q15 rfl true false
   have q182 := fun (q179 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q15) => have q180 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover _ _ q179 :);
     (@Iff.mp (0 < q9) (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q9) q115 (@weight_pos qi3 _ qi1 qi2 w (x - m • y)) (Iff.mp q116 q180) :)
   have q183 := OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign OAI.NumberTheory.RankCircuits.Mist.kit q8 q9 q24 (@Eq.refl ℝ q24) false false q177 (Iff.mp q178 (Classical.byContradiction q182))
   have q186 := fun (q172 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q24) => have q184 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ q183 q172 :);
     (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q8 q9 q24 rfl q155 q160 q184 :)
   have q188 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q27 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q27 _ _ q28 _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q27 1 _ 63 rfl rfl) _ _ q82 (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv q4))) _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q27 _
     (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q27 _ _ q29 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q27 4 _ 63 rfl rfl) _ _ q82 (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv q6)))
   have q189 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q188 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ q27 _ q32 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q27 _ q37))
   have q190 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q27 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q27 13 _ 63 rfl rfl) _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q27 14 _ 63 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q27 12 _ 63 rfl rfl) (@OAI.NumberTheory.RankCircuits.Tropic.Op.subRow _ _ _)) _
     (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q27 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q27 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q27 15 _ 63 rfl rfl) _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q27 14 _ 63 rfl rfl) _ _ q82 (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv q16)))
   have q191 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q27 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q27 _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q27 8 _ 63 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q27 10 _ 63 rfl rfl) _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q27 12 _ 63 rfl rfl) rfl)) _ q190
   have q192 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ q27 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q27 _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q27 8 _ 63 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q27 9 _ 63 rfl rfl) _ _ q82 (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv q8)) _
     (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q27 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q27 10 _ 63 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q27 11 _ 63 rfl rfl) _ _ q82
     (@OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv q9))) _ q191
   have q193 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q189 _ q192
   have q194 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ q27 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q27 q13 _ q34 _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q27 15 _ 63 rfl rfl) _ _ q48 rfl) _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q27 _ q50)) _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ q27 _
     (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q27 q19 _ q46 _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q27 1 _ 63 rfl rfl) _ _ q55 rfl) _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q27 _ q57))
   have q195 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q27 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q27 _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q27 9 _ 63 rfl rfl) _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q27 11 _ 63 rfl rfl) _ _ q72 rfl)) _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ q27 _ q74 _
     (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q27 _ q70))
   have q196 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ q27 _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ q27 q21 _ q53 _ _
     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q27 4 _ 63 rfl rfl) _ _ q63 rfl) _ (@OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ q27 _ q65)) _ q195
   have q197 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q194 _ q196
   have q198 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q193 _ q197
   have q199 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofZero _ _ true q26 _ q198
   have q200 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero _ _ true q83
   have q201 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q26 _ _ _ q82 q200
   have q202 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q199 (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 2))) q201
   have q203 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q10) (Real.log q11)) q13) false q104
   have q204 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q26 _ _ _ q35 q203
   have q205 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q27 13 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q14) (Real.log q15)) (Real.log q16)) 63 rfl rfl
   have q206 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q14) (Real.log q15)) (Real.log q16)) true q121
   have q207 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q26 _ _ _ q205 q206
   have q208 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 6)) q204 (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 63 13))) q207
   have q209 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q202 _ q208
   have q210 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q13 (Real.log q17)) q19) false q132
   have q211 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q26 _ _ _ q47 q210
   have q212 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q19 (Real.log q4)) q21) false q140
   have q213 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q26 _ _ _ q54 q212
   have q214 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 17)) q211 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 20)) q213
   have q215 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q21 (Real.log q6)) q23) false q149
   have q216 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q26 _ _ _ q62 q215
   have q217 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
     (OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q8) (Real.log q9)) q25) true q162
   have q218 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q26 _ _ _ q71 q217
   have q219 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 23)) q216 (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 63 26))) q218
   have q220 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q214 _ q219
   have q221 := OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q209 _ q220
   have q223 := fun (q187 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q26) => OAI.NumberTheory.RankCircuits.Tropic.Lin.finish OAI.NumberTheory.RankCircuits.Mist.kit q27 true q26 true
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 28)) q67 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 0))
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 1))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 2))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 3)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 4)))
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 2)))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 0)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 3))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 5)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 6)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 7))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 63 5))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 8)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 9))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 63 2)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 10)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 63 11))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 2))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 8)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 10)))
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 12))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 13)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 14))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 12)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 15)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 14))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 63 2))))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 7)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 15))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 16)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 17)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 18))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 63 16)))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 18))
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 1))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 19)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 20)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 21)))
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 19))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 21)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 4)))
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 22)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 23)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 24))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 22)))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 9)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 11))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 25))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 26)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 27))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
     (Nat.pow 63 25)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 28))
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 27))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 24)))))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 2)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 6)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 13))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 17))
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 20))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 23)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 26)))))) q221 0 (@OAI.NumberTheory.RankCircuits.Tropic.checked _ q27 _ 63 rfl rfl) q187
   have q225 := fun (q171 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q169) => OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_s _ _ false q171 q186 (Classical.byContradiction q223)
   have q230 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit q4 q10 rfl true false
   have q234 := fun (q231 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q2) => have q232 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover _ _ q231 :);
     (@Iff.mp (0 < q2) (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q2) q88 (@weight_pos qi3 _ qi1 qi2 w x) q232 :)
   have q235 := OAI.NumberTheory.RankCircuits.Tropic.Op.impApp _ _ (@And.left _ _ (@And.right _ _ q89)) (Classical.byContradiction q234)
   have q236 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit q6 q11 rfl true false
   have q240 := fun (q237 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q5) => have q238 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover _ _ q237 :);
     (@Iff.mp (0 < q5) (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q5) q96 (@weight_pos qi3 _ qi1 qi2 w y) q238 :)
   have q241 := OAI.NumberTheory.RankCircuits.Tropic.Op.impApp _ _ (@And.left _ _ (@And.right _ _ q97)) (Classical.byContradiction q240)
   have q242 := OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl _ _ (Iff.mpr q230 q235) (Iff.mpr q236 q241)
   have q243 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit q16 q17 (@Eq.refl ℝ q17) true false
   have q244 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit q8 q14 rfl true false
   have q245 := OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ _ (@Eq.refl ℝ q16) _ _ (Iff.mpr q244 q177) (Classical.byContradiction q182)
   have q246 := OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ q18 q126 false _ q242 (Iff.mpr q243 q245)
   have q247 := OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl false false q246 q235
   have q248 := OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl false false q247 q241
   have q251 := fun (q229 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q22) => have q249 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ q248 q229 :);
     (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q20 q6 q22 (@Eq.refl ℝ q22) q139 q147 q249 :)
   have q254 := fun (q1 : (¬q4⁻¹ * q6⁻¹ / (q8⁻¹ * q9⁻¹) * q2 ^ q3 * q5 ^ (m * q3) = q7 ^ m * q9 :)) => have q228 := (fun (q168 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q169) =>
     have q226 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ q168 (Classical.byContradiction q225) :); have q227 := (@Iff.mpr _
     (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q169) q170 q226 :); (q1 q227 :) :); have q252 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_sr q22 q24 false q228 q251 :);
     (OAI.NumberTheory.RankCircuits.Tropic.Lin.finish OAI.NumberTheory.RankCircuits.Mist.kit q27 true q26 false (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 28))
        (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 28 _ 63 rfl rfl) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 0)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 1)))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 2)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 3)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 4))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
        (Nat.pow 63 2))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 0)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 3))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
        (Nat.pow 63 5))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 6)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
        (Nat.pow 63 7))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 5)))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 8))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 9))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 2))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 10)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 11)))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 2)))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 8)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 10))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 12)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 13)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 14))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 12))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 15))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 14))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 2)))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 7)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 15))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 16))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 17))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 18))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 16))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 18))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 1))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 19))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 20)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 21))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 19)))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 21)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 4)))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 22))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 23)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 24))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
        (Nat.pow 63 22))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 9))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 11))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 25)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 26))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 27))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 25))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 28)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 27))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 24))))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 2))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 6))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 13)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 17))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 20))))
        (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 63 23))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
        (Nat.pow 63 26))))) q167 0 (@OAI.NumberTheory.RankCircuits.Tropic.checked _ q27 _ 63 rfl rfl) q252 :)
   exact Classical.byContradiction q254)

end SAV.AV
