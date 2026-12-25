-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Cash
public import OAI.NumberTheory.RankCircuits.NSA.Real

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Cash.NSARules

open OAI.NumberTheory.RankCircuits.NSA

instance : Embedding ℕˢ ℝˢ where
  order := inferInstance
  send := hnatCast
  mono := hnatCast_strictMono
  discrete := true
  gap _ x y h := by
    simpa [hnatCast_add] using (hnatCast_le (α := ℝ)).mpr (hnat_lt.mp h)

instance : Embedding ℤˢ ℝˢ where
  order := inferInstance
  send := hintCast
  mono := hintCast_strictMono
  discrete := true
  gap _ x y h := by
    simpa [hintCast_add] using (hintCast_le (α := ℝ)).mpr (hint_lt.mp h)

instance : Preferred ℕˢ := ⟨ℝˢ⟩
instance : Preferred ℤˢ := ⟨ℝˢ⟩

instance : Embedding ℝ ℝˢ where
  order := inferInstance
  send := std
  mono := std_strictMono

theorem nat_natCast (n : ℕ) :
    (hnatCast (n : ℕˢ) : ℝˢ) = n := hnatCast_natCast n

theorem nat_num (n : ℕ) [n.AtLeastTwo] :
    (hnatCast (ofNat(n) : ℕˢ) : ℝˢ) = ofNat(n) := hnatCast_ofNat n

theorem nat_one :
    (hnatCast (1 : ℕˢ) : ℝˢ) = 1 := hnatCast_one

theorem nat_zero :
    (hnatCast (0 : ℕˢ) : ℝˢ) = 0 := hnatCast_zero

theorem nat_add (x y : ℕˢ) :
    (hnatCast (x + y) : ℝˢ) = hnatCast x + hnatCast y := hnatCast_add x y

theorem nat_mul (x y : ℕˢ) :
    (hnatCast (x * y) : ℝˢ) = hnatCast x * hnatCast y := hnatCast_mul x y

theorem nat_pow (x : ℕˢ) (n : ℕ) :
    (hnatCast (x ^ n) : ℝˢ) = hnatCast x ^ n := hnatCast_pow x n

theorem nat_max (x y : ℕˢ) :
    (hnatCast (max x y) : ℝˢ) = max (hnatCast x) (hnatCast y) :=
  by (suffices q0 : ∀ (x y : ℕ), Eq (α := ℝ) (Nat.cast (max x y)) (max (Nat.cast x) (Nat.cast y)) from (by
         set_option backward.isDefEq.respectTransparency false in
         have q11 := @instMaxHy._proof_1 ℝ Real.instMax (hnatCast x) (hnatCast y)
         have q25 := fun (q1 : ShelfModel.Stage) => have q23 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 x q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :);
           have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast x) _ q6 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast x) _ (fun i => Nat.cast (q2 i))
           (@Transfer.Prog.models_empty q1) q12 :); have q21 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 y q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ y _ q4 q6 q5 :);
           have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMaxHy._proof_1 ℕ Nat.instMax x y) _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (max x y) _ (fun i => max (q2 i) (q4 i))
           (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (max x y)) _ q9 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ y _ q4
           (@Transfer.Prog.models_empty q1) q5 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast y) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast y) _ (fun i =>
           Nat.cast (q4 i)) q13 q15 :); have q17 := (Transfer.tr_eq _ _ (hnatCast (max x y)) _ _ _ q10 (Transfer.Prog.rep_read _ _ _ _ _ q11 _ q16) :); have q19 := (fun (q18 : ShelfModel.Sample) => q0 (q2 q18) (q4 q18) :);
           (Transfer.doneBase q1 _ (Transfer.finish _ _ q17 q19) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q23 :)
         exact Transfer.doneClose _ _ q25); clear x y; intro x y); exact Nat.cast_max ..

theorem nat_min (x y : ℕˢ) :
    (hnatCast (min x y) : ℝˢ) = min (hnatCast x) (hnatCast y) :=
  by (suffices q0 : ∀ (x y : ℕ), Eq (α := ℝ) (Nat.cast (min x y)) (min (Nat.cast x) (Nat.cast y)) from (by
         set_option backward.isDefEq.respectTransparency false in
         have q11 := @instMinHy._proof_1 ℝ Real.instMin (hnatCast x) (hnatCast y)
         have q25 := fun (q1 : ShelfModel.Stage) => have q23 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 x q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :);
           have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast x) _ q6 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast x) _ (fun i => Nat.cast (q2 i))
           (@Transfer.Prog.models_empty q1) q12 :); have q21 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 y q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ y _ q4 q6 q5 :);
           have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMinHy._proof_1 ℕ instMinNat x y) _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (min x y) _ (fun i => min (q2 i) (q4 i))
           (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (min x y)) _ q9 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ y _ q4
           (@Transfer.Prog.models_empty q1) q5 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast y) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast y) _ (fun i =>
           Nat.cast (q4 i)) q13 q15 :); have q17 := (Transfer.tr_eq _ _ (hnatCast (min x y)) _ _ _ q10 (Transfer.Prog.rep_read _ _ _ _ _ q11 _ q16) :); have q19 := (fun (q18 : ShelfModel.Sample) => q0 (q2 q18) (q4 q18) :);
           (Transfer.doneBase q1 _ (Transfer.finish _ _ q17 q19) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q23 :)
         exact Transfer.doneClose _ _ q25); clear x y; intro x y); exact Nat.cast_min ..

theorem nat_hpow (x : ℕˢ) (n : ℕˢ) :
    (hnatCast (x ^ n) : ℝˢ) = hnatCast x ^ n := hnatCast_hpow x n

theorem int_natCast (n : ℕ) :
    (hintCast (n : ℤˢ) : ℝˢ) = n := hintCast_natCast n

theorem int_num (n : ℕ) [n.AtLeastTwo] :
    (hintCast (ofNat(n) : ℤˢ) : ℝˢ) = ofNat(n) := hintCast_ofNat n

theorem int_one :
    (hintCast (1 : ℤˢ) : ℝˢ) = 1 := hintCast_one

theorem int_zero :
    (hintCast (0 : ℤˢ) : ℝˢ) = 0 := hintCast_zero

theorem int_add (x y : ℤˢ) :
    (hintCast (x + y) : ℝˢ) = hintCast x + hintCast y := hintCast_add x y

theorem int_mul (x y : ℤˢ) :
    (hintCast (x * y) : ℝˢ) = hintCast x * hintCast y := hintCast_mul x y

theorem int_pow (x : ℤˢ) (n : ℕ) :
    (hintCast (x ^ n) : ℝˢ) = hintCast x ^ n := hintCast_pow x n

theorem int_max (x y : ℤˢ) :
    (hintCast (max x y) : ℝˢ) = max (hintCast x) (hintCast y) := by (suffices q0 : ∀ (x y : ℤ), Eq (α := ℝ) (Int.cast (max x y)) (max (Int.cast x) (Int.cast y)) from (by
                                                                        set_option backward.isDefEq.respectTransparency false in
                                                                        have q11 := @instMaxHy._proof_1 ℝ Real.instMax (hintCast x) (hintCast y)
                                                                        have q25 := fun (q1 : ShelfModel.Stage) => have q23 := (fun (q2 : ShelfModel.Sample → ℤ) (q3 : Rep q1 x q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℤ)
                                                                          (fixed ℤ) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast x) _ q6 :);
                                                                          have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hintCast x) _ (fun i => Int.cast (q2 i)) (@Transfer.Prog.models_empty q1) q12 :); have q21 := (fun
                                                                          (q4 : ShelfModel.Sample → ℤ) (q5 : Rep q1 y q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ y _ q4 q6 q5 :);
                                                                          have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMaxHy._proof_1 ℤ Int.instMax x y) _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _
                                                                          (max x y) _ (fun i => max (q2 i) (q4 i)) (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast
                                                                          (max x y)) _ q9 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ y _ q4 (@Transfer.Prog.models_empty q1) q5 :);
                                                                          have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast y) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
                                                                          (hintCast y) _ (fun i => Int.cast (q4 i)) q13 q15 :); have q17 := (Transfer.tr_eq _ _ (hintCast (max x y)) _ _ _ q10 (Transfer.Prog.rep_read _ _ _ _ _ q11 _ q16) :);
                                                                          have q19 := (fun (q18 : ShelfModel.Sample) => q0 (q2 q18) (q4 q18) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q17 q19) :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                          (@Transfer.tr_std q1 Type ℤ) q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q23 :)
                                                                        exact Transfer.doneClose _ _ q25); clear x y; intro x y); exact Int.cast_max

theorem int_min (x y : ℤˢ) :
    (hintCast (min x y) : ℝˢ) = min (hintCast x) (hintCast y) := by (suffices q0 : ∀ (x y : ℤ), Eq (α := ℝ) (Int.cast (min x y)) (min (Int.cast x) (Int.cast y)) from (by
                                                                        set_option backward.isDefEq.respectTransparency false in
                                                                        have q11 := @instMinHy._proof_1 ℝ Real.instMin (hintCast x) (hintCast y)
                                                                        have q25 := fun (q1 : ShelfModel.Stage) => have q23 := (fun (q2 : ShelfModel.Sample → ℤ) (q3 : Rep q1 x q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℤ)
                                                                          (fixed ℤ) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast x) _ q6 :);
                                                                          have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hintCast x) _ (fun i => Int.cast (q2 i)) (@Transfer.Prog.models_empty q1) q12 :); have q21 := (fun
                                                                          (q4 : ShelfModel.Sample → ℤ) (q5 : Rep q1 y q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ y _ q4 q6 q5 :);
                                                                          have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMinHy._proof_1 ℤ Int.instMin x y) _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _
                                                                          (min x y) _ (fun i => min (q2 i) (q4 i)) (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast
                                                                          (min x y)) _ q9 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ y _ q4 (@Transfer.Prog.models_empty q1) q5 :);
                                                                          have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast y) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
                                                                          (hintCast y) _ (fun i => Int.cast (q4 i)) q13 q15 :); have q17 := (Transfer.tr_eq _ _ (hintCast (min x y)) _ _ _ q10 (Transfer.Prog.rep_read _ _ _ _ _ q11 _ q16) :);
                                                                          have q19 := (fun (q18 : ShelfModel.Sample) => q0 (q2 q18) (q4 q18) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q17 q19) :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                          (@Transfer.tr_std q1 Type ℤ) q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q23 :)
                                                                        exact Transfer.doneClose _ _ q25); clear x y; intro x y); exact Int.cast_min

theorem int_sub (x y : ℤˢ) :
    (hintCast (x - y) : ℝˢ) = hintCast x - hintCast y := hintCast_sub x y

theorem int_neg (x : ℤˢ) :
    (hintCast (-x) : ℝˢ) = -hintCast x := hintCast_neg x

theorem int_abs (x : ℤˢ) :
    (hintCast |x| : ℝˢ) = |hintCast x| := by (suffices q0 : ∀ (x2 : ℤ), @Eq ℝ (@Int.cast ℝ _ (@abs ℤ instDistribLatticeOfLinearOrder.toLattice _ x2)) (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ (Int.cast x2)) from (by
                                                 set_option backward.isDefEq.respectTransparency false in
                                                 have q4 := @internal_abs ℤ Int.instLinearOrder Int.instAddGroup x
                                                 have q12 := fun (q5 : ShelfModel.Stage) => have q10 := (fun (q6 : ShelfModel.Sample → ℤ) (q7 : Rep q5 x q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ x _ q6
                                                   (@Transfer.Prog.models_empty q5) q7 :); have q9 := (Transfer.Prog.fits _ (fun ρ => ℤ) (fun ρ => |ρ.2|) _ (fixed ℤ) _ q8 (@Transfer.tr_std q5 Type ℤ) :); (Transfer.doneBase q5 _ q9 :) :);
                                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5 Type ℤ) q10 :)
                                                 have q17 := @internal_abs ℝ Real.linearOrder Real.instAddGroup (hintCast x)
                                                 have q25 := fun (q18 : ShelfModel.Stage) => have q23 := (fun (q19 : ShelfModel.Sample → ℝ) (q20 : Rep q18 (I := fixed ℝ) (α := fun (i : ShelfModel.Sample) => ℝ) (hintCast x) q19) =>
                                                   have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hintCast x) _ q19 (@Transfer.Prog.models_empty q18) q20 :); have q22 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ =>
                                                   |ρ.2|) _ (fixed ℝ) _ q21 (@Transfer.tr_std q18 Type ℝ) :); (Transfer.doneBase q18 _ q22 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 Type ℝ) q23 :)
                                                 have q34 := fun (q1 : ShelfModel.Stage) => have q32 := (fun (q2 : ShelfModel.Sample → ℤ) (q3 : Rep q1 x q2) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ x _ q2
                                                   (@Transfer.Prog.models_empty q1) q3 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q12) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℤ)
                                                   (fixed ℤ) _ (|x|) _ (fun i => |q2 i|) (@Transfer.Prog.models_empty q1) (Transfer.rep_rewrite _ _ _ q4 _ _ q14) :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _
                                                   (@hintCast._proof_1 ℝ Real.instIntCast (|x|)) _ q15 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast x) _ q13 :);
                                                   have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hintCast x) _ (fun i => Int.cast (q2 i)) (@Transfer.Prog.models_empty q1) q26 :);
                                                   have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q25) _ q27 :); have q29 := (Transfer.tr_eq _ _ (hintCast |x|) _ _ _ q16 (Transfer.rep_rewrite _ _ _ q17 _ _ q28) :);
                                                   have q31 := (Transfer.finish _ _ q29 (fun (q30 : ShelfModel.Sample) => q0 (q2 q30)) :); (Transfer.doneBase q1 _ q31 :) :);
                                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q32 :)
                                                 exact Transfer.doneClose _ _ q34); clear x; intro x); exact Int.cast_abs

theorem int_intCast (n : ℤ) :
    (hintCast (n : ℤˢ) : ℝˢ) = n := hintCast_intCast n

theorem int_hpow (x : ℤˢ) (n : ℕˢ) :
    (hintCast (x ^ n) : ℝˢ) = hintCast x ^ n := hintCast_hpow x n

theorem real_natCast (n : ℕ) :
    (std (n : ℝ) : ℝˢ) = n := rfl

theorem real_num (n : ℕ) [n.AtLeastTwo] :
    (std (ofNat(n) : ℝ) : ℝˢ) = ofNat(n) := rfl

theorem real_one :
    (std (1 : ℝ) : ℝˢ) = 1 := rfl

theorem real_zero :
    (std (0 : ℝ) : ℝˢ) = 0 := rfl

theorem real_add (x y : ℝ) :
    (std (x + y) : ℝˢ) = std x + std y := std_add x y

theorem real_mul (x y : ℝ) :
    (std (x * y) : ℝˢ) = std x * std y := std_mul x y

theorem real_pow (x : ℝ) (n : ℕ) :
    (std (x ^ n) : ℝˢ) = std x ^ n := std_pow x n

theorem real_max (x y : ℝ) :
    (std (max x y) : ℝˢ) = max (std x) (std y) := by (suffices q0 : max x y = max x y from (by
                                                         set_option backward.isDefEq.respectTransparency false in
                                                         have q1 := @Transfer.tr_std ShelfModel.Stage.first ℝ (max x y)
                                                         have q2 := @instMaxHy._proof_1 ℝ Real.instMax (std x) (std y)
                                                         have q3 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                                         have q4 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (std x) _ (fun i => x) q3 (@Transfer.tr_std ShelfModel.Stage.first ℝ x)
                                                         have q5 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (std y) _ (fun i => y) q4 (@Transfer.tr_std ShelfModel.Stage.first ℝ y)
                                                         have q6 := Transfer.tr_eq _ _ _ _ _ _ q1 (Transfer.Prog.rep_read _ _ _ _ _ q2 _ q5)
                                                         exact Transfer.finish _ _ q6 (fun (q7 : ShelfModel.Sample) => q0))); rfl

theorem real_min (x y : ℝ) :
    (std (min x y) : ℝˢ) = min (std x) (std y) := by (suffices q0 : min x y = min x y from (by
                                                         set_option backward.isDefEq.respectTransparency false in
                                                         have q1 := @Transfer.tr_std ShelfModel.Stage.first ℝ (min x y)
                                                         have q2 := @instMinHy._proof_1 ℝ Real.instMin (std x) (std y)
                                                         have q3 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                                         have q4 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (std x) _ (fun i => x) q3 (@Transfer.tr_std ShelfModel.Stage.first ℝ x)
                                                         have q5 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (std y) _ (fun i => y) q4 (@Transfer.tr_std ShelfModel.Stage.first ℝ y)
                                                         have q6 := Transfer.tr_eq _ _ _ _ _ _ q1 (Transfer.Prog.rep_read _ _ _ _ _ q2 _ q5)
                                                         exact Transfer.finish _ _ q6 (fun (q7 : ShelfModel.Sample) => q0))); rfl

theorem real_sub (x y : ℝ) :
    (std (x - y) : ℝˢ) = std x - std y := std_sub x y

theorem real_neg (x : ℝ) :
    (std (-x) : ℝˢ) = -std x := std_neg x

theorem real_abs (x : ℝ) :
    (std |x| : ℝˢ) = |std x| := std_abs x

theorem real_intCast (n : ℤ) :
    (std (n : ℝ) : ℝˢ) = n := rfl

local instance : Proof.Setup ℝ := ⟨inferInstance, inferInstance, inferInstance⟩
theorem nat_sub (x y : ℕˢ) :
    ((x-y : ℕˢ) : ℝˢ) = max ((x : ℝˢ) - y) 0 := by
  (suffices q0 : ∀ (x y : ℕ), Nat.cast (x - y) = max (HSub.hSub (α := ℝ) (Nat.cast x) (Nat.cast y)) (OfNat.ofNat (nat_lit 0)) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q11 := @instMaxHy._proof_1 ℝ Real.instMax (hnatCast x - hnatCast y) 0
      have q12 := @instSubHy._proof_1 ℝ Real.instSub (hnatCast x) (hnatCast y)
      have q28 := fun (q1 : ShelfModel.Stage) => have q26 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 x q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast x) _ q6 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast x) _ (fun i => Nat.cast (q2 i))
        (@Transfer.Prog.models_empty q1) q13 :); have q24 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 y q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ y _ q4 q6 q5 :);
        have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat x y) _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (x - y) _ (fun i => q2 i - q4 i) (@Transfer.Prog.models_empty q1) q8 :);
        have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (x - y)) _ q9 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ y _ q4 (@Transfer.Prog.models_empty q1) q5 :);
        have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast y) _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast y) _ (fun i => Nat.cast (q4 i)) q14 q16 :);
        have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast x - hnatCast y) _ (fun i => Nat.cast (q2 i) - Nat.cast (q4 i)) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q12 _ q17) :);
        have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) q18 (@Transfer.tr_std q1 ℝ 0) :); have q20 := (Transfer.tr_eq _ _ (hnatCast (x - y)) _ _ _ q10 (Transfer.Prog.rep_read _ _ _ _ _ q11 _ q19) :);
        have q22 := (fun (q21 : ShelfModel.Sample) => q0 (q2 q21) (q4 q21) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q20 q22) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q24 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q26 :)
      exact Transfer.doneClose _ _ q28); clear x y; intro x y)
  exact Rules.castNatSub (K := ℝ) x y

theorem nat_nonneg (x : ℕˢ) :
    0 ≤ (x : ℝˢ) := by (suffices q0 : ∀ (x2 : ℕ), @LE.le ℝ _ 0 (Nat.cast x2) from (by
                           set_option backward.isDefEq.respectTransparency false in
                           have q13 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q11 := (fun
                             (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 x q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _
                             (@hnatCast._proof_1 ℝ Real.instNatCast x) _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast x) _ (fun i => Nat.cast (q2 i)) q4 q6 :); have q8 := (Transfer.Prog.tr_readProp _
                             (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q7 :); have q10 := (Transfer.finish _ _ q8 (fun (q9 : ShelfModel.Sample) => q0 (q2 q9)) :); (Transfer.doneBase q1 _ q10 :) :);
                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q11 :)
                           exact Transfer.doneClose _ _ q13); clear x; intro x); exact Nat.cast_nonneg _

theorem nat_div (x y : ℕˢ) :
    ((x/y : ℕˢ) : ℝˢ) ≤ x ∧
    x / y * y ≤ x ∧
    (y = 0 ∨ x < (x/y+1)*y) ∧
    (x/y = 0 ∨ y > 0) := by
  (suffices q0 : ∀ (x y : ℕ), LE.le (α := ℝ) (Nat.cast (x / y)) (Nat.cast x) ∧ x / y * y ≤ x ∧ (y = OfNat.ofNat (nat_lit 0) ∨ x < (x / y + OfNat.ofNat (nat_lit 1)) * y) ∧ (x / y = OfNat.ofNat (nat_lit 0) ∨ OfNat.ofNat (nat_lit 0) < y) from
     (by
      set_option backward.isDefEq.respectTransparency false in
      let q6 := x / y
      let q21 := q6 + 1
      have q41 := fun (q1 : ShelfModel.Stage) => have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :); have q39 := (fun (q2 : ShelfModel.Sample → ℕ)
        (q3 : Rep q1 x q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast x) _ q7 :);
        have q37 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 y q4) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ y _ q4 q7 q5 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instDivHy._proof_1 ℕ Nat.instDiv x y) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q6 _ (fun i => q2 i / q4 i) (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast q6) _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast q6) _ (fun i => Nat.cast (q2 i / q4 i)) (@Transfer.Prog.models_empty q1) q11 :);
        have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast x) _ (fun i => Nat.cast (q2 i)) q12 q13 :); have q15 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q14 :);
        have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat q6 y) _ (@Transfer.Prog.models_push q1 _ _ _ _ y _ q4 q10 q5) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q6 * y) _ (fun i =>
        q2 i / q4 i * q4 i) (@Transfer.Prog.models_empty q1) q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ x _ q2 q17 q3 :); have q19 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q18 :);
        have q20 := (Transfer.tr_eq _ _ _ _ _ _ q5 (@Transfer.tr_std q1 ℕ 0) :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q6 1) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ q10
        (@Transfer.tr_std q1 ℕ _)) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q21 _ (fun i => q2 i / q4 i + 1) (@Transfer.Prog.models_empty q1) q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ y _ q4 q23 q5 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat q21 y) _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q21 * y) _ (fun i =>
        (q2 i / q4 i + 1) * q4 i) q7 q25 :); have q27 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q26 :); have q28 := (Transfer.tr_eq _ _ _ _ _ _ q9 (@Transfer.tr_std q1 ℕ 0) :); have q30 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ y _ q4 q29 q5 :); have q31 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q30 :); have q32 := (Transfer.tr_and _ _ _ _ (Transfer.tr_or _ _ _ _ q20 q27) (Transfer.tr_or _ _ _ _ q28 q31) :);
        have q33 := (Transfer.tr_and _ _ _ _ q15 (Transfer.tr_and _ _ _ _ q19 q32) :); have q35 := (fun (q34 : ShelfModel.Sample) => q0 (q2 q34) (q4 q34) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q33 q35) :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q39 :)
      exact Transfer.doneClose _ _ q41); clear x y; intro x y)
  exact Rules.castNatDiv (K := ℝ) x y

theorem nat_mod (x y : ℕˢ) :
    ((x % y : ℕˢ) : ℝˢ) = x - y*↑(x/y) := by
  (suffices q0 : ∀ (x y : ℕ), Nat.cast (x % y) = Nat.cast x - HMul.hMul (α := ℝ) (Nat.cast y) (Nat.cast (x / y)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q11 : (Hy ℝ) := hnatCast (x / y)
      have q12 := @instSubHy._proof_1 ℝ Real.instSub (hnatCast x) (hnatCast y * q11)
      have q15 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast y) q11
      have q32 := fun (q1 : ShelfModel.Stage) => have q30 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 x q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast x) _ q6 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast x) _ (fun i => Nat.cast (q2 i))
        (@Transfer.Prog.models_empty q1) q13 :); have q28 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 y q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ y _ q4 q6 q5 :);
        have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (@instModHy._proof_1 ℕ Nat.instMod x y) _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (x % y) _ (fun i => q2 i % q4 i) (@Transfer.Prog.models_empty q1) q8 :);
        have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (x % y)) _ q9 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ y _ q4 (@Transfer.Prog.models_empty q1) q5 :);
        have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast y) _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast y) _ (fun i => Nat.cast (q4 i))
        (@Transfer.Prog.models_empty q1) q17 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@instDivHy._proof_1 ℕ Nat.instDiv x y) _ q7 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (x / y) _ (fun i =>
        q2 i / q4 i) (@Transfer.Prog.models_empty q1) q19 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (x / y)) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q11 _
        (fun i => Nat.cast (q2 i / q4 i)) q18 q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast y * q11) _ (fun i => Nat.cast (q4 i) * Nat.cast (q2 i / q4 i)) q14
        (Transfer.Prog.rep_read _ _ _ _ _ q15 _ q22) :); have q24 := (Transfer.tr_eq _ _ (hnatCast (x % y)) _ _ _ q10 (Transfer.Prog.rep_read _ _ _ _ _ q12 _ q23) :); have q26 := (fun (q25 : ShelfModel.Sample) => q0 (q2 q25) (q4 q25) :);
        (Transfer.doneBase q1 _ (Transfer.finish _ _ q24 q26) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q30 :)
      exact Transfer.doneClose _ _ q32); clear x y; intro x y)
  exact Rules.castNatMod (K := ℝ) x y

theorem int_nat (x : ℕˢ) :
    ((x : ℤˢ) : ℝˢ) = x :=
  hintCast_hnatCast x

theorem nat_std (x : ℕ) :
    ((std x : ℕˢ) : ℝˢ) = x :=
  hnatCast_std x

theorem int_std (x : ℤ) :
    ((std x : ℤˢ) : ℝˢ) = x :=
  hintCast_std x

theorem real_div (x y : ℝ) :
    std (x / y) = std x / std y := std_div x y

theorem real_inv (x : ℝ) :
    std (x⁻¹) = (std x)⁻¹ := std_inv x

theorem real_zpow (x : ℝ) (z : ℤ) :
    std (x ^ z) = std x ^ z := std_zpow x z

theorem real_hnorm (x : ℝ) :
    std ‖x‖ = |std x| := real_abs x

theorem real_hdist (x y : ℝ) :
    std (dist x y) = |std x - std y| := by rw [Rules.realDist, real_abs, real_sub]

theorem real_sqrt (x : ℝ) :
    std (√x) = hsqrt (std x) := by (suffices q0 : √x = √x from (by
                                       set_option backward.isDefEq.respectTransparency false in
                                       have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                       have q2 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (std x) _ (fun i => x) q1 (@Transfer.tr_std ShelfModel.Stage.first ℝ x)
                                       have q3 := Transfer.Prog.rep_read _ _ _ _ _ (hsqrt._proof_1 (std x)) _ q2
                                       have q4 := Transfer.tr_eq _ _ _ (hsqrt (std x)) _ _ (@Transfer.tr_std ShelfModel.Stage.first ℝ √x) q3
                                       exact Transfer.finish _ _ q4 (fun (q5 : ShelfModel.Sample) => q0))); rfl

set_option maxHeartbeats 4000000 in
theorem hyper_sqrt (x : ℝˢ) :
    0 ≤ hsqrt x ∧
    x ≤ hsqrt x^2 ∧
    (x < 0 ∨ hsqrt x^2 = x) ∧
    (hsqrt x = 0 ∨ 0 < x) ∧
    (x ≤ 0 ∨ 0 < hsqrt x) :=
  by (suffices q0 : ∀ (x : ℝ), 0 ≤ √x ∧ x ≤ √x ^ 2 ∧ (x < 0 ∨ √x ^ 2 = x) ∧ (√x = 0 ∨ 0 < x) ∧ (x ≤ 0 ∨ 0 < √x) from (by
         set_option backward.isDefEq.respectTransparency false in
         have q9 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 2 (hsqrt x)
         have q28 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q26 := (fun
           (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 x q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _
           (hsqrt._proof_1 x) _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hsqrt x) _ (fun i => √(q2 i)) q4 q6 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q7 :);
           have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hsqrt x) _ (fun i => √(q2 i)) (@Transfer.Prog.models_empty q1) q6 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hsqrt x ^ 2) _ (fun i =>
           √(q2 i) ^ 2) q5 (Transfer.Prog.rep_read _ _ _ _ _ q9 _ q10) :); have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q11 :); have q13 := (Transfer.tr_eq _ _ (hsqrt x) _ _ _ q6 (@Transfer.tr_std q1 ℝ 0) :);
           have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q2 q4 q3 :); have q15 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _
           (fun i => 0) q5 (@Transfer.tr_std q1 ℝ 0) :); have q17 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q16 :); have q18 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :);
           have q19 := (Transfer.tr_and _ _ _ _ (Transfer.tr_or _ _ _ _ q13 q15) (Transfer.tr_or _ _ _ _ q17 q18) :); have q20 := (Transfer.tr_eq _ _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q9 _ q10) q3 :);
           have q21 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q16 :); have q22 := (Transfer.tr_and _ _ _ _ (Transfer.tr_or _ _ _ _ q21 q20) q19 :); have q23 := (Transfer.tr_and _ _ _ _ q8
           (Transfer.tr_and _ _ _ _ q12 q22) :); have q25 := (Transfer.finish _ _ q23 (fun (q24 : ShelfModel.Sample) => q0 (q2 q24)) :); (Transfer.doneBase q1 _ q25 :) :);
           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q26 :)
         exact Transfer.doneClose _ _ q28); clear x; intro x); exact Rules.realSqrt x

theorem hyper_floor (x : ℝˢ) :
    (hfloor x : ℝˢ) ≤ x ∧ x < (hfloor x : ℝˢ) + 1 :=
  by (suffices q0 : ∀ (x : ℝ), Int.cast ⌊x⌋ ≤ x ∧ x < Int.cast ⌊x⌋ + 1 from (by
         set_option backward.isDefEq.respectTransparency false in
         have q11 := @instAddHy._proof_1 ℝ Real.instAdd (hintCast (hfloor x)) 1
         have q19 := fun (q1 : ShelfModel.Stage) => have q17 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :);
           have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (hfloor._proof_1 x) _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hfloor x) _ (fun i => ⌊q2 i⌋) (@Transfer.Prog.models_empty q1) q5 :);
           have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast (hfloor x)) _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hintCast (hfloor x)) _ (fun i => Int.cast ⌊q2 i⌋)
           (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q2 q8 q3 :); have q10 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q9 :);
           have q12 := (Transfer.Prog.rep_read _ _ _ _ _ q11 _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ q8 (@Transfer.tr_std q1 ℝ _)) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hintCast (hfloor x) + 1) _
           (fun i => Int.cast ⌊q2 i⌋ + 1) q4 q12 :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q13 :); have q16 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q10 q14) (fun (q15 : ShelfModel.Sample) => q0
           (q2 q15)) :); (Transfer.doneBase q1 _ q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q17 :)
         exact Transfer.doneClose _ _ q19); clear x; intro x); exact Rules.realFloor x

theorem hyper_ceil (x : ℝˢ) :
    x ≤ (hceil x : ℝˢ) ∧ (hceil x : ℝˢ) < x + 1 :=
  by (suffices q0 : ∀ (x : ℝ), x ≤ Int.cast ⌈x⌉ ∧ Int.cast ⌈x⌉ < x + 1 from (by
         set_option backward.isDefEq.respectTransparency false in
         have q19 := fun (q1 : ShelfModel.Stage) => have q17 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :);
           have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (hceil._proof_1 x) _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hceil x) _ (fun i => ⌈q2 i⌉) (@Transfer.Prog.models_empty q1) q5 :);
           have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast (hceil x)) _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hintCast (hceil x)) _ (fun i => Int.cast ⌈q2 i⌉) q4 q7 :);
           have q9 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hintCast (hceil x)) _ (fun i => Int.cast ⌈q2 i⌉) (@Transfer.Prog.models_empty q1) q7 :);
           have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) q4 (@Transfer.tr_std q1 ℝ 1) :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd x 1) _ q11 :);
           have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (x + 1) _ (fun i => q2 i + 1) q10 q12 :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q13 :); have q16 := (Transfer.finish _ _
           (Transfer.tr_and _ _ _ _ q9 q14) (fun (q15 : ShelfModel.Sample) => q0 (q2 q15)) :); (Transfer.doneBase q1 _ q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q17 :)
         exact Transfer.doneClose _ _ q19); clear x; intro x); exact Rules.realCeil x

theorem hyper_nfloor (x : ℝˢ) :
    (hnfloor x : ℝˢ) = max (hfloor x : ℝˢ) 0 :=
  by (suffices q0 : ∀ (x2 : ℝ), @Eq ℝ (Nat.cast ⌊x2⌋₊) (max (Int.cast ⌊x2⌋) 0) from (by
         set_option backward.isDefEq.respectTransparency false in
         have q4 := @hnatCast._proof_1 ℝ Real.instNatCast (hnfloor x)
         have q8 := @instMaxHy._proof_1 ℝ Real.instMax (hintCast (hfloor x)) 0
         have q19 := fun (q1 : ShelfModel.Stage) => have q17 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 x q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :);
           have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (hnfloor._proof_1 x) _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hnfloor x) _ (fun i => ⌊q2 i⌋₊) (@Transfer.Prog.models_empty q1) q6 :);
           have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (hfloor._proof_1 x) _ q5 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hfloor x) _ (fun i => ⌊q2 i⌋) (@Transfer.Prog.models_empty q1) q9 :);
           have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast (hfloor x)) _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hintCast (hfloor x)) _ (fun i => Int.cast ⌊q2 i⌋)
           (@Transfer.Prog.models_empty q1) q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) q12 (@Transfer.tr_std q1 ℝ 0) :); have q14 := (Transfer.tr_eq _ _ (hnatCast (hnfloor x)) _ _ _
           (Transfer.Prog.rep_read _ _ _ _ _ q4 _ q7) (Transfer.Prog.rep_read _ _ _ _ _ q8 _ q13) :); have q16 := (Transfer.finish _ _ q14 (fun (q15 : ShelfModel.Sample) => q0 (q2 q15)) :); (Transfer.doneBase q1 _ q16 :) :);
           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q17 :)
         exact Transfer.doneClose _ _ q19); clear x; intro x); rw [Rules.realNFloor]; exact Rules.castIntToNat (K := ℝ) _

theorem hyper_nceil (x : ℝˢ) :
    (hnceil x : ℝˢ) = max (hceil x : ℝˢ) 0 :=
  by (suffices q0 : ∀ (x2 : ℝ), @Eq ℝ (Nat.cast ⌈x2⌉₊) (max (Int.cast ⌈x2⌉) 0) from (by
         set_option backward.isDefEq.respectTransparency false in
         have q8 := @instMaxHy._proof_1 ℝ Real.instMax (hintCast (hceil x)) 0
         have q19 := fun (q1 : ShelfModel.Stage) => have q17 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :);
           have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (hnceil._proof_1 x) _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hnceil x) _ (fun i => ⌈q2 i⌉₊) (@Transfer.Prog.models_empty q1) q5 :);
           have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hnceil x)) _ q6 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (hceil._proof_1 x) _ q4 :); have q10 := (Transfer.Prog.models_push _ (fun ρ =>
           ℤ) (fixed ℤ) _ (hceil x) _ (fun i => ⌈q2 i⌉) (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast (hceil x)) _ q10 :);
           have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hintCast (hceil x)) _ (fun i => Int.cast ⌈q2 i⌉) (@Transfer.Prog.models_empty q1) q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _
           (fun i => 0) q12 (@Transfer.tr_std q1 ℝ 0) :); have q14 := (Transfer.tr_eq _ _ (hnatCast (hnceil x)) _ _ _ q7 (Transfer.Prog.rep_read _ _ _ _ _ q8 _ q13) :); have q16 := (Transfer.finish _ _ q14 (fun (q15 : ShelfModel.Sample) =>
           q0 (q2 q15)) :); (Transfer.doneBase q1 _ q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q17 :)
         exact Transfer.doneClose _ _ q19); clear x; intro x); rw [Rules.realNCeil]; exact Rules.castIntToNat (K := ℝ) _

theorem hyper_powAdd (x : ℝˢ) (m n : ℕˢ) :
    x ^ (m+n) = x^m * x^n := by (suffices q0 : ∀ (x : ℝ) (m n : ℕ), x ^ (m + n) = x ^ m * x ^ n from (by
                                    set_option backward.isDefEq.respectTransparency false in
                                    have q14 := @instMulHy._proof_1 ℝ Real.instMul (x ^ m) (x ^ n)
                                    have q31 := fun (q1 : ShelfModel.Stage) => have q29 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 x q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q2
                                      (@Transfer.Prog.models_empty q1) q3 :); have q27 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 m q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q4
                                      (@Transfer.Prog.models_empty q1) q5 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q4 q8 q5 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _
                                      (@instPowHy._proof_1 ℝ ℕ NPow.toPow x m) _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (x ^ m) _ (fun i => q2 i ^ q4 i) (@Transfer.Prog.models_empty q1) q16 :);
                                      have q25 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 n q6) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q6 q9 q7 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _
                                      (@instAddHy._proof_1 ℕ instAddNat m n) _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (m + n) _ (fun i => q4 i + q6 i) q8 q11 :);
                                      have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℝ ℕ NPow.toPow x (m + n)) _ q12 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q6 q8 q7 :);
                                      have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℝ ℕ NPow.toPow x n) _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (x ^ n) _ (fun i =>
                                      q2 i ^ q6 i) q17 q19 :); have q21 := (Transfer.tr_eq _ _ _ _ _ _ q13 (Transfer.Prog.rep_read _ _ _ _ _ q14 _ q20) :); have q23 := (fun (q22 : ShelfModel.Sample) => q0 (q2 q22) (q4 q22) (q6 q22) :);
                                      (Transfer.doneBase q1 _ (Transfer.finish _ _ q21 q23) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q25 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                      (@Transfer.tr_std q1 Type ℕ) q27 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q29 :)
                                    exact Transfer.doneClose _ _ q31); clear x m n; intro x m n); exact pow_add _ _ _

theorem hyper_powCast (x : ℝˢ) (n : ℕ) :
    x ^ (n : ℕˢ) = x ^ n := by (suffices q0 : ∀ (x : ℝ), x ^ Nat.cast n = x ^ n from (by
                                   set_option backward.isDefEq.respectTransparency false in
                                   have q4 := @instPowHy._proof_1 ℝ ℕ NPow.toPow x (Nat.cast n)
                                   have q7 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow n x
                                   have q13 := fun (q1 : ShelfModel.Stage) => have q11 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 x q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q2
                                     (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Nat.cast n) _ (fun i => Nat.cast n) q5 (@Transfer.tr_std q1 ℕ (Nat.cast n)) :);
                                     have q8 := (Transfer.tr_eq _ _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q4 _ q6) (Transfer.Prog.rep_read _ _ _ _ _ q7 _ q5) :); have q10 := (Transfer.finish _ _ q8 (fun (q9 : ShelfModel.Sample) => q0
                                     (q2 q9)) :); (Transfer.doneBase q1 _ q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q11 :)
                                   exact Transfer.doneClose _ _ q13); clear x; intro x); rfl

theorem hyper_powStd (x : ℝˢ) (n : ℕ) :
    x ^ (std n) = x ^ n := by (suffices q0 : ∀ (x : ℝ), x ^ n = x ^ n from (by
                                  set_option backward.isDefEq.respectTransparency false in
                                  have q7 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow n x
                                  have q13 := fun (q1 : ShelfModel.Stage) => have q11 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q2
                                    (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (std n) _ (fun i => n) q4 (@Transfer.tr_std q1 ℕ n) :);
                                    have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℝ ℕ NPow.toPow x (std n)) _ q5 :); have q8 := (Transfer.tr_eq _ _ _ _ _ _ q6 (Transfer.Prog.rep_read _ _ _ _ _ q7 _ q4) :);
                                    have q10 := (Transfer.finish _ _ q8 (fun (q9 : ShelfModel.Sample) => q0 (q2 q9)) :); (Transfer.doneBase q1 _ q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q11 :)
                                  exact Transfer.doneClose _ _ q13); clear x; intro x); rfl

theorem hyper_powNum (x : ℝˢ) (n : ℕ) [n.AtLeastTwo] :
    x ^ (ofNat(n) : ℕˢ) = x ^ n := hyper_powCast x n

theorem hyper_powZero (x : ℝˢ) :
    x ^ (0 : ℕˢ) = 1 := by (suffices q0 : ∀ (x : ℝ), x ^ 0 = 1 from (by
                               set_option backward.isDefEq.respectTransparency false in
                               have q12 := fun (q1 : ShelfModel.Stage) => have q10 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q2
                                 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) q4 (@Transfer.tr_std q1 ℕ 0) :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _
                                 (@instPowHy._proof_1 ℝ ℕ NPow.toPow x 0) _ q5 :); have q7 := (Transfer.tr_eq _ _ _ _ _ _ q6 (@Transfer.tr_std q1 ℝ 1) :); have q9 := (Transfer.finish _ _ q7 (fun (q8 : ShelfModel.Sample) => q0 (q2 q8)) :);
                                 (Transfer.doneBase q1 _ q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q10 :)
                               exact Transfer.doneClose _ _ q12); clear x; intro x); exact pow_zero _

theorem hyper_powOne (x : ℝˢ) :
    x ^ (1 : ℕˢ) = x := by (suffices q0 : ∀ (x : ℝ), x ^ 1 = x from (by
                               set_option backward.isDefEq.respectTransparency false in
                               have q11 := fun (q1 : ShelfModel.Stage) => have q9 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q2
                                 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q4 (@Transfer.tr_std q1 ℕ 1) :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _
                                 (@instPowHy._proof_1 ℝ ℕ NPow.toPow x 1) _ q5 :); have q8 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q6 q3) (fun (q7 : ShelfModel.Sample) => q0 (q2 q7)) :); (Transfer.doneBase q1 _ q8 :) :);
                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q9 :)
                               exact Transfer.doneClose _ _ q11); clear x; intro x); exact pow_one _

theorem hyper_powFacts (x : ℝˢ) (n : ℕˢ) :
    (0 ≤ x^n ∨ x < 0) ∧
    (0 < x^n ∨ x ≤ 0) ∧
    (1 ≤ x^n ∨ x < 1) := by
  (suffices q0 : ∀ (x : ℝ) (n : ℕ), (0 ≤ x ^ n ∨ x < 0) ∧ (0 < x ^ n ∨ x ≤ 0) ∧ (1 ≤ x ^ n ∨ x < 1) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q30 := fun (q1 : ShelfModel.Stage) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q16 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 1) :); have q28 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 x q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) q7 (@Transfer.tr_std q1 ℝ 0) :); have q13 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 < ρ.2) _ _ q12 :); have q15 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q12 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) q7 (@Transfer.tr_std q1 ℝ 1) :);
        have q20 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q19 :); have q26 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q4 q7 q5 :);
        have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℝ ℕ NPow.toPow x n) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (x ^ n) _ (fun i => q2 i ^ q4 i) q6 q9 :);
        have q11 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q10 :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q10 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (x ^ n) _
        (fun i => q2 i ^ q4 i) q16 q9 :); have q18 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q17 :); have q21 := (Transfer.tr_and _ _ _ _ (Transfer.tr_or _ _ _ _ q14 q15) (Transfer.tr_or _ _ _ _ q18 q20) :);
        have q22 := (Transfer.tr_and _ _ _ _ (Transfer.tr_or _ _ _ _ q11 q13) q21 :); have q24 := (fun (q23 : ShelfModel.Sample) => q0 (q2 q23) (q4 q23) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q22 q24) :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q28 :)
      exact Transfer.doneClose _ _ q30); clear x n; intro x n)
  exact Rules.powFacts (K := ℝ) x n
