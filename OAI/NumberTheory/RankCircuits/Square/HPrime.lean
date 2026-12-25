-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.NSA.Analytic
public import OAI.NumberTheory.RankCircuits.Trop

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA

/-- Internal primes index. Use `p : HPrime` for dot notation. -/
abbrev hPrimes : NSA.Obj := fixed Nat.Primes
abbrev HPrime : Type := hPrimes

namespace HPrime

variable (p : HPrime)

def nat : ℕˢ := Transfer.Prog.read ((_ : PUnit.{1}) × Nat.Primes) (fun ρ => ℕ) (fun ρ => (delta% ρ.2).val) (Transfer.Prog.push PUnit.{1} (fun ρ => Nat.Primes) hPrimes Transfer.Prog.empty p) (fixed ℕ) (by
                    (set_option backward.isDefEq.respectTransparency false in
                     have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Nat.Primes) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q2
                       (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.val) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q5 :) :);
                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q6 :)
                     exact Transfer.doneClose _ _ q8))
def num : ℝˢ := p.nat
def log : ℝˢ := hlog p.num

theorem nat_two_le : 2 ≤ p.nat := by
  (suffices q0 : ∀ (p : Nat.Primes), Nat.cast (nat_lit 2) ≤ p.val from (by
      set_option backward.isDefEq.respectTransparency false in
      have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q13 := fun (q6 : ShelfModel.Stage) => have q11 := (fun (q7 : ShelfModel.Sample → Nat.Primes) (q8 : Rep q6 p q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q7
        (@Transfer.Prog.models_empty q6) q8 :); have q10 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.val) _ (fixed ℕ) _ q9 (@Transfer.tr_std q6 Type ℕ) :); (Transfer.doneBase q6 _ q10 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 Type Nat.Primes) q11 :)
      have q22 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ (Nat.cast 2)) :); have q20 := (fun
        (q2 : ShelfModel.Sample → Nat.Primes) (q3 : Rep q1 p q2) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q13) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (nat p) _ (fun i => (q2 i).val) q5 q15 :); have q17 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q16 :);
        have q19 := (Transfer.finish _ _ q17 (fun (q18 : ShelfModel.Sample) => q0 (q2 q18)) :); (Transfer.doneBase q1 _ q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q20 :)
      exact Transfer.doneClose _ _ q22); clear p nat_two_le; intro p)
  exact p.2.two_le

theorem num_two_le : 2 ≤ p.num := by
  (suffices q0 : ∀ (p : Nat.Primes), LE.le (α := ℝ) (Nat.cast (nat_lit 2)) (Nat.cast (p.val (p := fun (p : ℕ) => Nat.Prime p))) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q13 := fun (q6 : ShelfModel.Stage) => have q11 := (fun (q7 : ShelfModel.Sample → Nat.Primes) (q8 : Rep q6 p q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q7
        (@Transfer.Prog.models_empty q6) q8 :); have q10 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.val) _ (fixed ℕ) _ q9 (@Transfer.tr_std q6 Type ℕ) :); (Transfer.doneBase q6 _ q10 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 Type Nat.Primes) q11 :)
      have q24 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ (Nat.cast 2)) :); have q22 := (fun
        (q2 : ShelfModel.Sample → Nat.Primes) (q3 : Rep q1 p q2) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q13) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (nat p) _ (fun i => (q2 i).val) (@Transfer.Prog.models_empty q1) q15 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast (nat p)) _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (num p) _ (fun i => Nat.cast (q2 i).val) q5 q17 :); have q19 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q18 :); have q21 := (Transfer.finish _ _ q19 (fun (q20 : ShelfModel.Sample) => q0 (q2 q20)) :); (Transfer.doneBase q1 _ q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q22 :)
      exact Transfer.doneClose _ _ q24); clear p num_two_le; intro p)
  exact_mod_cast p.2.two_le

theorem nat_pos : 0 < p.nat := lt_of_lt_of_le (by norm_num) p.nat_two_le
theorem num_pos : 0 < p.num := by (set_option backward.isDefEq.respectTransparency false in
                                   have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                   let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                   let q4 := Tropic.Step.one q3
                                   have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                   have q6 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2 (num p)) fun h => num p) }) 0 2 11 rfl rfl
                                   have q7 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2 (num p)) fun h => num p) }) 1 q4 11 rfl rfl
                                   have q8 := Tropic.Lin.rscale _ _ _ _ q6 _ _ q7 _ _ (Tropic.Op.castRow q3 2)
                                   have q9 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q3 _ 2 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 3 _ 11 rfl rfl) _ _ q6 (Tropic.Op.subRow q3 2 (num p))
                                   have q10 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q8 _ q9)
                                   have q13 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2 (num p)) fun h => num p) }) 3
                                     (num p) 11 rfl rfl
                                   have q15 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2 (num p)) fun h => num p) }) 2
                                     (Tropic.Op.sub q3 2 (num p)) 11 rfl rfl
                                   have q16 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 2 (num p))) (Tropic.Op.leSub q3 2 (num p)) (num_two_le p)
                                   have q19 := fun (q1 : ¬0 < num p) => have q12 := (fun (q11 : ¬Tropic.Good q3 true true (num p)) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q3 _ _) q11) :); have q14 := (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q13
                                     (Classical.byContradiction q12) :); have q17 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q14 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))
                                     (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q15 q16) :); (Tropic.Lin.finish q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2
                                                                                       (num p)) fun h => num p) }) true q4 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2)))
                                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                       (Nat.pow 11 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))
                                                                                       (Tropic.Lin.plus _ _ _ _ _ q10 _ q17) 1 (@Tropic.checked q3 _ _ 11 rfl rfl) (Tropic.Step.pos_one q3) :)
                                   exact Classical.byContradiction q19)

theorem log_bounds : 1/2 ≤ p.log ∧ p.log ≤ p.num := by
  have h := p.num_two_le
  (suffices q0 : ∀ (p : Nat.Primes), LE.le (α := ℝ) (Nat.cast (nat_lit 2)) (Nat.cast (p.val (p := fun (p : ℕ) => Nat.Prime p))) → OfNat.ofNat (nat_lit 1) / Nat.cast (nat_lit 2) ≤ Real.log (Nat.cast (p.val (p := fun (p : ℕ) =>
     Nat.Prime p))) ∧ Real.log (Nat.cast (p.val (p := fun (p : ℕ) => Nat.Prime p))) ≤ Nat.cast (p.val (p := fun (p : ℕ) => Nat.Prime p)) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q13 := fun (q6 : ShelfModel.Stage) => have q11 := (fun (q7 : ShelfModel.Sample → Nat.Primes) (q8 : Rep q6 p q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q7
        (@Transfer.Prog.models_empty q6) q8 :); have q10 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.val) _ (fixed ℕ) _ q9 (@Transfer.tr_std q6 Type ℕ) :); (Transfer.doneBase q6 _ q10 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 Type Nat.Primes) q11 :)
      have q22 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv 1 2
      have q39 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ (Nat.cast 2)) :); have q37 := (fun
        (q2 : ShelfModel.Sample → Nat.Primes) (q3 : Rep q1 p q2) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q13) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (nat p) _ (fun i => (q2 i).val) (@Transfer.Prog.models_empty q1) q15 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast (nat p)) _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (num p) _ (fun i => Nat.cast (q2 i).val) q5 q17 :); have q19 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q18 :); have q36 := (fun (q20 : Reidx q1) (q21 : ∀ (i : ShelfModel.Sample), LE.le (α := ℝ) (Nat.cast (nat_lit 2)) (Nat.cast ((q2 (q20.run i)).val (p := fun (p : ℕ) => Nat.Prime p)))) =>
        have q23 := (Transfer.Prog.rep_read _ _ _ _ _ q22 _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q20.stage) (@Transfer.tr_std _ ℝ _))
        (@Transfer.tr_std _ ℝ _)) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (1 / 2) _ (fun i => 1 / Nat.cast 2) (@Transfer.Prog.models_empty q20.stage) q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ =>
        ℕ) (fixed ℕ) _ (nat p) _ (fun i => (q2 (q20.run i)).val) (@Transfer.Prog.models_empty q20.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (Transfer.doneClose _ _ q13) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _
        (@Transfer.Prog.models_empty q20.stage) (@Rep.reidx q1 _ _ p q2 q3 q20))) :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (nat p)) _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) (fixed ℝ) _ (num p) _ (fun i => Nat.cast (q2 (q20.run i)).val) (@Transfer.Prog.models_empty q20.stage) q26 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (num p)) _ q27 :);
        have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (log p) _ (fun i => Real.log (Nat.cast (q2 (q20.run i)).val)) q24 q28 :); have q30 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q29 :);
        have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (log p) _ (fun i => Real.log (Nat.cast (q2 (q20.run i)).val)) (@Transfer.Prog.models_empty q20.stage) q28 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ (num p) _ (fun i => Nat.cast (q2 (q20.run i)).val) q31 q26 :); have q33 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q32 :); have q35 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q30 q33) (fun
        (q34 : ShelfModel.Sample) => q0 _ (q21 q34)) :); (Transfer.doneBase q20.stage _ q35 :) :); (Transfer.dischargeProof _ _ _ h _ q19 q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q37 :)
      exact Transfer.doneClose _ _ q39); clear p log_bounds h; intro p h)
  constructor
  · have t : 1/2 ≤ Real.log 2 := by
      linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]
    exact t.trans (Real.log_le_log (by norm_num) h)
  · exact Real.log_le_self (by linarith)

theorem log_pos : 0 < p.log := by (set_option backward.isDefEq.respectTransparency false in
                                   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                   let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                   have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                   let q7 : (Obj.El (fixed ℝ)) := 1 / 2
                                   have q8 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q7 (log p)) (Tropic.fork q4 1 (fun h => log p) fun h => q7) }) 1 (log p) 7 rfl rfl
                                   have q10 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q7 (log p)) (Tropic.fork q4 1 (fun h => log p) fun h => q7) }) 0 (Tropic.Op.sub q4 q7 (log p)) 7 rfl rfl
                                   have q11 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 q7 (log p))) (Tropic.Op.leSub q4 q7 (log p)) (And.left (log_bounds p))
                                   have q13 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.radd q4 _ _ _ q10 _ _ q8 q7 _ (@Tropic.spot_intro q4 _ 2 q7 7 rfl rfl) (@Tropic.Op.subRow q4 q7 _))
                                   have q14 := Tropic.Op.scaleMul _ _ _ q7 _ _ (Tropic.Op.divRow q4 (Tropic.Step.one q4) 2) (Tropic.Op.oneRow q4)
                                   have q15 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q4 2)
                                   have q16 := Tropic.Op.scalePos q4 q7 1 0 (Tropic.Op.chain _ q7 _ 1 1 _ _ q14 q15)
                                   have q18 := fun (q1 : ¬0 < log p) => have q5 := (fun (q2 : ¬Tropic.Good q4 true true (log p)) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q4 _ _) q2) :); have q9 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q8
                                     (Classical.byContradiction q5) :); have q12 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) q9 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))
                                     (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q10 q11) :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q13 _ q12) 0 (@Tropic.checked q4 _ _ 7 rfl rfl) q16 :)
                                   exact Classical.byContradiction q18)

end HPrime
end OAI.NumberTheory.RankCircuits
