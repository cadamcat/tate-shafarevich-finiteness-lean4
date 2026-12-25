-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: station refactoring. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Mode

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

namespace Params
variable (z : Params)

/-- Smallest nonnegative step count with fare at least x -/
def step (p : HPrime) (x : ℝˢ) : ℕˢ :=
  Transfer.Prog.read ((_ : (_ : (_ : PUnit.{1}) × ℝ) × ℕ) × Nat.Primes) (fun ρ => ℕ) (fun ρ => ⌈(delta% (delta% (delta% ρ.1).1).2) * Nat.cast (delta% (delta% ρ.1).2) / Real.log (Nat.cast (delta% ρ.2).val)⌉₊) (Transfer.Prog.push
    ((_ : (_ : PUnit.{1}) × ℝ) × ℕ) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty x) (delta% z.toSettings.9)) p)
    (fixed ℕ) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q18 := fun (q1 : ShelfModel.Stage) => have q16 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 z.n q2) => have q14 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q12 := (fun
         (q6 : ShelfModel.Sample → ℝ) (q7 : Rep q1 x q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q6 (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
         (fixed ℕ) _ z.n _ q2 q8 q3 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q4 q9 q5 :); have q11 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ⌈ρ.1.1.2 * Nat.cast ρ.1.2 / Real.log
         (Nat.cast ρ.2.val)⌉₊) _ (fixed ℕ) _ q10 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q11 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q12 :) :); (Transfer.dischargeFixed _ _ _ _ _
         (@Transfer.tr_std q1 Type Nat.Primes) q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q16 :)
       exact Transfer.doneClose _ _ q18))

theorem fare_mono (p : HPrime) (e d : ℤˢ) :
    z.fare p e ≤ z.fare p d ↔ e ≤ d := by
  have h := z.n_pos; have g := p.log_pos
  (suffices q0 : ∀ (capture : ℕ), (@LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) capture) → ∀ (p : Nat.Primes), 0 < Real.log (Nat.cast p.val) → ∀ (e d : ℤ), Int.cast e * Real.log
     (Nat.cast p.val) / Nat.cast capture ≤ Int.cast d * Real.log (Nat.cast p.val) / Nat.cast capture ↔ e ≤ d from (by
      set_option backward.isDefEq.respectTransparency false in
      let q11 := fixed ℝ
      have q13 := @hnatCast._proof_1 ℝ Real.instNatCast (HPrime.nat p)
      let q19 := HPrime.log p
      let q28 : (Hy ℝ) := hnatCast z.n
      have q29 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (hintCast e * q19) q28
      have q30 := @instMulHy._proof_1 ℝ Real.instMul (hintCast e) q19
      have q43 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (hintCast d * q19) q28
      have q44 := @instMulHy._proof_1 ℝ Real.instMul (hintCast d) q19
      have q69 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :); have q67 := (fun (q2 : ShelfModel.Sample → ℕ)
        (q3 : Rep q1 z.n q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q5 :); have q66 := (fun (q7 : Reidx q1)
        (q8 : ∀ (i : ShelfModel.Sample), 0 < q2 (q7.run i)) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q7.stage) (@Transfer.tr_std q7.stage ℝ 0) :); have q64 := (fun
        (q9 : ShelfModel.Sample → Nat.Primes) (q10 : Rep q7.stage p q9) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q9 (@Transfer.Prog.models_empty q7.stage) q10 :);
        have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (HPrime.nat._proof_1 p) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HPrime.nat p) _ (fun i => (q9 i).val) (@Transfer.Prog.models_empty q7.stage) q15 :);
        have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (HPrime.num p) _ (fun i => Nat.cast (q9 i).val) (@Transfer.Prog.models_empty q7.stage) (Transfer.Prog.rep_read _ _ _ _ _ q13 _ q16) :);
        have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (HPrime.num p)) _ q17 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q19 _ (fun i => Real.log (Nat.cast (q9 i).val)) q12 q18 :);
        have q21 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q20 :); have q63 := (fun (q22 : Reidx q7.stage) (q23 : ∀ (i : ShelfModel.Sample), 0 < Real.log (Nat.cast (q9 (q22.run i)).val)) =>
        have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HPrime.nat p) _ (fun i => (q9 (q22.run i)).val) (@Transfer.Prog.models_empty q22.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (HPrime.nat._proof_1 p) _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q22.stage) (@Rep.reidx _ _ _ p q9 q10 q22))) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (HPrime.num p) _ (fun i => Nat.cast (q9
        (q22.run i)).val) (@Transfer.Prog.models_empty q22.stage) (Transfer.Prog.rep_read _ _ _ _ _ q13 _ q34) :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (HPrime.num p)) _ q35 :);
        have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q2 (q7.run (q22.run i))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx q3 q7) q22) :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast z.n) _ q39 :); have q61 := (fun (q24 : ShelfModel.Sample → ℤ) (q25 : Rep q22.stage e q24) => have q31 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ e _ q24
        (@Transfer.Prog.models_empty q22.stage) q25 :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast e) _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (hintCast e) _ (fun i =>
        Int.cast (q24 i)) (@Transfer.Prog.models_empty q22.stage) q32 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q19 _ (fun i => Real.log (Nat.cast (q9 (q22.run i)).val)) q33 q36 :);
        have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (hintCast e * q19) _ (fun i => Int.cast (q24 i) * Real.log (Nat.cast (q9 (q22.run i)).val)) (@Transfer.Prog.models_empty q22.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ q30 _ q37) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q28 _ (fun i => Nat.cast (q2 (q7.run (q22.run i)))) q38 q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _
        (fare z p e) _ (fun i => Int.cast (q24 i) * Real.log (Nat.cast (q9 (q22.run i)).val) / Nat.cast (q2 (q7.run (q22.run i)))) (@Transfer.Prog.models_empty q22.stage) (Transfer.Prog.rep_read _ _ _ _ _ q29 _ q41) :); have q59 := (fun
        (q26 : ShelfModel.Sample → ℤ) (q27 : Rep q22.stage d q26) => have q45 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ d _ q26 (@Transfer.Prog.models_empty q22.stage) q27 :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hintCast._proof_1 ℝ Real.instIntCast d) _ q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (hintCast d) _ (fun i => Int.cast (q26 i)) (@Transfer.Prog.models_empty q22.stage) q46 :);
        have q48 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q19 _ (fun i => Real.log (Nat.cast (q9 (q22.run i)).val)) q47 q36 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (hintCast d * q19) _ (fun i => Int.cast
        (q26 i) * Real.log (Nat.cast (q9 (q22.run i)).val)) (@Transfer.Prog.models_empty q22.stage) (Transfer.Prog.rep_read _ _ _ _ _ q44 _ q48) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q28 _ (fun i => Nat.cast (q2
        (q7.run (q22.run i)))) q49 q40 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (fare z p d) _ (fun i => Int.cast (q26 i) * Real.log (Nat.cast (q9 (q22.run i)).val) / Nat.cast (q2 (q7.run (q22.run i)))) q42
        (Transfer.Prog.rep_read _ _ _ _ _ q43 _ q50) :); have q52 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ d _ q26 q31 q27 :);
        have q54 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q53 :); have q57 := (fun (q55 : ShelfModel.Sample) => q0 _ (q8 (q22.run q55)) _ (q23 q55) (q24 q55) (q26 q55) :); have q58 := (Transfer.finish _ _
        (Transfer.tr_iff _ _ _ _ q52 q54) q57 :); (Transfer.doneBase q22.stage _ q58 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22.stage Type ℤ) q59 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q22.stage Type ℤ) q61 :) :); (Transfer.dischargeProof _ _ _ g _ q21 q63 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage Type Nat.Primes) q64 :) :);
        (Transfer.dischargeProof _ _ _ h _ q6 q66 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q67 :)
      exact Transfer.doneClose _ _ q69); clear p e d h g; intro capture h p g e d)
  rw [div_le_div_iff_of_pos_right (by positivity), mul_le_mul_iff_left₀ g]
  exact_mod_cast Iff.rfl

theorem fare_nonneg (p : HPrime) (e : ℕˢ) : 0 ≤ z.fare p e := by
  have h : (0 : ℝˢ) ≤ ((e:ℤˢ):ℝˢ) := by (suffices q0 : ∀ (x4 : ℕ), @LE.le ℝ _ 0 (Int.cast (Nat.cast x4)) from (by
                                            set_option backward.isDefEq.respectTransparency false in
                                            have q5 := @hintCast._proof_1 ℝ Real.instIntCast (hnatCast e)
                                            have q15 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :);
                                              have q13 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 e q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ e _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                              have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt e) _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hnatCast e) _ (fun i => Nat.cast
                                              (q2 i)) (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hintCast (hnatCast e)) _ (fun i => Int.cast (Nat.cast (q2 i))) q4
                                              (Transfer.Prog.rep_read _ _ _ _ _ q5 _ q8) :); have q10 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q9 :); have q12 := (Transfer.finish _ _ q10 (fun (q11 : ShelfModel.Sample) =>
                                              q0 (q2 q11)) :); (Transfer.doneBase q1 _ q12 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q13 :)
                                            exact Transfer.doneClose _ _ q15); clear e; intro e); positivity
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q6 : (Obj.El (fixed ℝ)) := 1 / 2
   have q7 := Tropic.Op.scaleMul _ _ _ q6 _ _ (Tropic.Op.divRow q4 (Tropic.Step.one q4) 2) (Tropic.Op.oneRow q4)
   have q8 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q4 2)
   have q10 := fun (q2 : ¬Tropic.Good q4 true false q6) => Tropic.Op.scalePos q4 q6 1 0 (Tropic.Op.chain _ q6 _ 1 1 _ _ q7 q8) (Tropic.Step.sign_cover _ _ q2)
   have q11 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q6 (HPrime.log p)) (Tropic.fork q4 1 (fun h => HPrime.log p) fun h => q6) }) 2 q6 7 rfl rfl
   have q12 := Tropic.Lin.ofGood _ _ _ (HPrime.log p) _ _ _ q11 (Classical.byContradiction q10)
   have q13 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q6 (HPrime.log p)) (Tropic.fork q4 1 (fun h => HPrime.log p) fun h => q6) }) 0 (Tropic.Op.sub q4 q6 (HPrime.log p)) 7 rfl rfl
   have q14 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 q6 (HPrime.log p))) (Tropic.Op.leSub q4 q6 (HPrime.log p)) (And.left (HPrime.log_bounds p))
   have q15 := Tropic.Lin.ofGood _ _ _ (HPrime.log p) _ _ _ q13 q14
   have q16 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 2)) q12 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) q15
   have q17 := Tropic.Lin.ofZero _ _ true (HPrime.log p) _ (@Tropic.Lin.radd q4 _ _ _ q13 _ _ (@Tropic.spot_intro q4 _ 1 _ 7 rfl rfl) q6 _ q11 (@Tropic.Op.subRow q4 q6 _))
   let q19 := hintCast (hnatCast e) * HPrime.log p
   let q20 : (Hy ℝ) := hnatCast z.n
   let q23 := Tropic.Op.inv q4 q20
   have q25 := fun (q22 : ¬Tropic.Good q4 true false q23) => @Iff.mp (q20 > 0) (¬Tropic.Good q4 true true q20) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q20) (@And.left _ _ (@Settings.on_n _)) (@Iff.mp _ _
     (@Tropic.Step.inv_good q4 q20 q23 rfl _ _) (@Tropic.Step.sign_cover q4 q23 q22))
   have q29 := fun (q1 : ¬0 ≤ fare z p (hnatCast e)) => have q27 := (fun (q18 : Tropic.Good q4 true false (HPrime.log p)) => have q21 := (Tropic.Step.prod_sign q4 (hintCast (hnatCast e)) (HPrime.log p) q19 rfl false false h q18 :);
     have q26 := (Tropic.Step.prod_sign q4 q19 q23 (q19 / q20) (Tropic.Op.divRow q4 q19 q20) false false q21 (Classical.byContradiction q25) :); (q1 q26 :) :);
     (Tropic.Lin.finish q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q6 (HPrime.log p)) (Tropic.fork q4 1 (fun h => HPrime.log p) fun h => q6) }) true (HPrime.log p) false (Tropic.Pack.spot (Nat.pow 7 1))
        (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))) (Tropic.Lin.plus _ _ _ _ _ q17 _ q16) 0 (@Tropic.checked q4 _ _ 7 rfl rfl) q27 :)
   exact Classical.byContradiction q29)

theorem fare_step (p : HPrime) (x) :
    x ≤ z.fare p (z.step p x) ∧ z.fare p (z.step p x) ≤ max x 0 + p.log/z.n := by
  have h := z.n_pos; have g := p.log_pos
  (suffices q0 : ∀ (capture : ℕ), (@LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) capture) → ∀ (p : Nat.Primes), 0 < Real.log (Nat.cast p.val) → ∀ (x : ℝ), x ≤ Int.cast (Nat.cast ⌈x * Nat.cast capture / Real.log
     (Nat.cast p.val)⌉₊) * Real.log (Nat.cast p.val) / Nat.cast capture ∧ Int.cast (Nat.cast ⌈x * Nat.cast capture / Real.log (Nat.cast p.val)⌉₊) * Real.log (Nat.cast p.val) / Nat.cast capture ≤ max x 0 + Real.log
     (Nat.cast p.val) / Nat.cast capture from (by
      set_option backward.isDefEq.respectTransparency false in
      let q11 := fixed ℝ
      have q13 := @hnatCast._proof_1 ℝ Real.instNatCast (HPrime.nat p)
      let q26 : (Hy ℤ) := hnatCast (step z p x)
      let q27 : (Hy ℝ) := hintCast q26
      let q28 := q27 * HPrime.log p
      let q29 : (Hy ℝ) := hnatCast z.n
      have q30 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q28 q29
      have q31 := @instMulHy._proof_1 ℝ Real.instMul q27 (HPrime.log p)
      have q49 := fun (q32 : ShelfModel.Stage) => have q47 := (fun (q33 : ShelfModel.Sample → ℕ) (q34 : Rep q32 z.n q33) => have q45 := (fun (q35 : ShelfModel.Sample → Nat.Primes) (q36 : Rep q32 p q35) => have q43 := (fun
        (q37 : ShelfModel.Sample → ℝ) (q38 : Rep q32 x q37) => have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ x _ q37 (@Transfer.Prog.models_empty q32) q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ z.n _ q33 q39 q34 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q35 q40 q36 :); have q42 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ⌈ρ.1.1.2 * Nat.cast ρ.1.2 / Real.log
        (Nat.cast ρ.2.val)⌉₊) _ (fixed ℕ) _ q41 (@Transfer.tr_std q32 Type ℕ) :); (Transfer.doneBase q32 _ q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q32 Type ℝ) q43 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q32 Type Nat.Primes) q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q32 Type ℕ) q47 :)
      let q68 := HPrime.log p / q29
      have q72 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (HPrime.log p) q29
      have q90 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :); have q88 := (fun (q2 : ShelfModel.Sample → ℕ)
        (q3 : Rep q1 z.n q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q5 :); have q87 := (fun (q7 : Reidx q1)
        (q8 : ∀ (i : ShelfModel.Sample), 0 < q2 (q7.run i)) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q7.stage) (@Transfer.tr_std q7.stage ℝ 0) :); have q85 := (fun
        (q9 : ShelfModel.Sample → Nat.Primes) (q10 : Rep q7.stage p q9) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q9 (@Transfer.Prog.models_empty q7.stage) q10 :);
        have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (HPrime.nat._proof_1 p) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HPrime.nat p) _ (fun i => (q9 i).val) (@Transfer.Prog.models_empty q7.stage) q15 :);
        have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (HPrime.num p) _ (fun i => Nat.cast (q9 i).val) (@Transfer.Prog.models_empty q7.stage) (Transfer.Prog.rep_read _ _ _ _ _ q13 _ q16) :);
        have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (HPrime.num p)) _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (HPrime.log p) _ (fun i => Real.log (Nat.cast (q9 i).val)) q12 q18 :);
        have q20 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q19 :); have q84 := (fun (q21 : Reidx q7.stage) (q22 : ∀ (i : ShelfModel.Sample), 0 < Real.log (Nat.cast (q9 (q21.run i)).val)) =>
        have q58 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HPrime.nat p) _ (fun i => (q9 (q21.run i)).val) (@Transfer.Prog.models_empty q21.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (HPrime.nat._proof_1 p) _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q21.stage) (Rep.reidx q10 q21))) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (HPrime.num p) _ (fun i => Nat.cast (q9
        (q21.run i)).val) (@Transfer.Prog.models_empty q21.stage) (Transfer.Prog.rep_read _ _ _ _ _ q13 _ q58) :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (HPrime.num p)) _ q59 :);
        have q63 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q2 (q7.run (q21.run i))) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx (Rep.reidx q3 q7) q21) :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast z.n) _ q63 :); have q73 := (Transfer.Prog.rep_read _ _ _ _ _ q72 _ (@Transfer.Prog.models_push _ _ _ q11 _ q29 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q11 _ _ _ _
        (@Transfer.Prog.models_empty q21.stage) q60) q64) :); have q82 := (fun (q23 : ShelfModel.Sample → ℝ) (q24 : Rep q21.stage x q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ x _ q23
        (@Transfer.Prog.models_empty q21.stage) q24 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q2 (q7.run (q21.run i))) q25 (Rep.reidx (Rep.reidx q3 q7) q21) :);
        have q51 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q9 (q21.run i)) q50 (Rep.reidx q10 q21) :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q49) _ q51 :);
        have q53 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (step z p x) _ (fun i => ⌈q23 i * Nat.cast (q2 (q7.run (q21.run i))) / Real.log (Nat.cast (q9 (q21.run i)).val)⌉₊) (@Transfer.Prog.models_empty q21.stage) q52 :);
        have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt (step z p x)) _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q26 _ (fun i => Nat.cast ⌈q23 i * Nat.cast (q2 (q7.run
        (q21.run i))) / Real.log (Nat.cast (q9 (q21.run i)).val)⌉₊) (@Transfer.Prog.models_empty q21.stage) q54 :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast q26) _ q55 :);
        have q57 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q27 _ (fun i => Int.cast (Nat.cast ⌈q23 i * Nat.cast (q2 (q7.run (q21.run i))) / Real.log (Nat.cast (q9 (q21.run i)).val)⌉₊))
        (@Transfer.Prog.models_empty q21.stage) q56 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (HPrime.log p) _ (fun i => Real.log (Nat.cast (q9 (q21.run i)).val)) q57 q60 :); have q62 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q11 _ q28 _ (fun i => Int.cast (Nat.cast ⌈q23 i * Nat.cast (q2 (q7.run (q21.run i))) / Real.log (Nat.cast (q9 (q21.run i)).val)⌉₊) * Real.log (Nat.cast (q9 (q21.run i)).val)) (@Transfer.Prog.models_empty q21.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ q31 _ q61) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q29 _ (fun i => Nat.cast (q2 (q7.run (q21.run i)))) q62 q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _
        (fare z p q26) _ (fun i => Int.cast (Nat.cast ⌈q23 i * Nat.cast (q2 (q7.run (q21.run i))) / Real.log (Nat.cast (q9 (q21.run i)).val)⌉₊) * Real.log (Nat.cast (q9 (q21.run i)).val) / Nat.cast (q2 (q7.run (q21.run i)))) q25
        (Transfer.Prog.rep_read _ _ _ _ _ q30 _ q65) :); have q67 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q66 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ 0 _ (fun i => 0) q25
        (@Transfer.tr_std q21.stage ℝ 0) :); have q70 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMaxHy._proof_1 ℝ Real.instMax x 0) _ q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (max x 0) _ (fun i => max (q23 i) 0)
        (@Transfer.Prog.models_empty q21.stage) q70 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q68 _ (fun i => Real.log (Nat.cast (q9 (q21.run i)).val) / Nat.cast (q2 (q7.run (q21.run i)))) q71 q73 :);
        have q75 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd (max x 0) q68) _ q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (fare z p q26) _ (fun i => Int.cast (Nat.cast ⌈q23 i * Nat.cast
        (q2 (q7.run (q21.run i))) / Real.log (Nat.cast (q9 (q21.run i)).val)⌉₊) * Real.log (Nat.cast (q9 (q21.run i)).val) / Nat.cast (q2 (q7.run (q21.run i)))) (@Transfer.Prog.models_empty q21.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ q30 _ q65) :); have q77 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (max x 0 + q68) _ (fun i => max (q23 i) 0 + Real.log (Nat.cast (q9 (q21.run i)).val) / Nat.cast (q2 (q7.run
        (q21.run i)))) q76 q75 :); have q78 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q77 :); have q80 := (fun (q79 : ShelfModel.Sample) => q0 _ (q8 (q21.run q79)) _ (q22 q79) (q23 q79) :); have q81 := (Transfer.finish _ _
        (Transfer.tr_and _ _ _ _ q67 q78) q80 :); (Transfer.doneBase q21.stage _ q81 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21.stage Type ℝ) q82 :) :); (Transfer.dischargeProof _ _ _ g _ q20 q84 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage Type Nat.Primes) q85 :) :); (Transfer.dischargeProof _ _ _ h _ q6 q87 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q88 :)
      exact Transfer.doneClose _ _ q90); clear p x h g; intro capture h p g x)
  simp only [Int.cast_natCast]
  constructor
  · rw [le_div_iff₀ (by positivity), ← div_le_iff₀ g]
    exact Nat.le_ceil _

  · rw [div_le_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity),
      ← le_div_iff₀ g, add_div, div_self g.ne']
    apply le_trans _ (Nat.ceil_lt_add_one (by positivity)).le
    gcongr
    exact le_max_left _ _

theorem fare_step_trigger (p : HPrime) (x) :
    (0 : ℝˢ) ≤ ((z.step p x:ℤˢ):ℝˢ) ∧
    x ≤ z.fare p (z.step p x) ∧ z.fare p (z.step p x) ≤ max x 0 + p.log/z.n :=
  ⟨by (suffices q0 : ∀ (x4 : ℝ), ∀ (capture : ℕ), ∀ (x6 : Nat.Primes), @LE.le ℝ _ 0 (Int.cast (Nat.cast ⌈x4 * Nat.cast capture / Real.log (Nat.cast x6.val)⌉₊)) from (by
          set_option backward.isDefEq.respectTransparency false in
          let q9 : (Hy ℤ) := hnatCast (step z p x)
          have q27 := fun (q10 : ShelfModel.Stage) => have q25 := (fun (q11 : ShelfModel.Sample → ℕ) (q12 : Rep q10 z.n q11) => have q23 := (fun (q13 : ShelfModel.Sample → Nat.Primes) (q14 : Rep q10 p q13) => have q21 := (fun
            (q15 : ShelfModel.Sample → ℝ) (q16 : Rep q10 x q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q15 (@Transfer.Prog.models_empty q10) q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
            (fixed ℕ) _ z.n _ q11 q17 q12 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q13 q18 q14 :); have q20 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ⌈ρ.1.1.2 * Nat.cast ρ.1.2 / Real.log
            (Nat.cast ρ.2.val)⌉₊) _ (fixed ℕ) _ q19 (@Transfer.tr_std q10 Type ℕ) :); (Transfer.doneBase q10 _ q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 Type ℝ) q21 :) :); (Transfer.dischargeFixed _ _ _ _ _
            (@Transfer.tr_std q10 Type Nat.Primes) q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 Type ℕ) q25 :)
          have q47 := fun (q1 : ShelfModel.Stage) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q45 := (fun
            (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 x q2) => have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q43 := (fun (q4 : ShelfModel.Sample → ℕ)
            (q5 : Rep q1 z.n q4) => have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q4 q28 q5 :); have q41 := (fun (q6 : ShelfModel.Sample → Nat.Primes) (q7 : Rep q1 p q6) => have q30 := (Transfer.Prog.models_push _
            (fun ρ => Nat.Primes) hPrimes _ p _ q6 q29 q7 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q27) _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (step z p x) _ (fun i =>
            ⌈q2 i * Nat.cast (q4 i) / Real.log (Nat.cast (q6 i).val)⌉₊) (@Transfer.Prog.models_empty q1) q31 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt (step z p x)) _ q32 :);
            have q34 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q9 _ (fun i => Nat.cast ⌈q2 i * Nat.cast (q4 i) / Real.log (Nat.cast (q6 i).val)⌉₊) (@Transfer.Prog.models_empty q1) q33 :);
            have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast q9) _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hintCast q9) _ (fun i => Int.cast (Nat.cast ⌈q2 i * Nat.cast
            (q4 i) / Real.log (Nat.cast (q6 i).val)⌉₊)) q8 q35 :); have q37 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q36 :); have q39 := (fun (q38 : ShelfModel.Sample) => q0 (q2 q38) (q4 q38) (q6 q38) :);
            (Transfer.doneBase q1 _ (Transfer.finish _ _ q37 q39) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q41 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q43 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q45 :)
          exact Transfer.doneClose _ _ q47); clear p x; intro x capture p); positivity, z.fare_step p x⟩

theorem step_sharp {p} (hp : z.Has p) {x} (hx : 0 ≤ x) :
    z.fare p (z.step p x) =ₐ[z.sharp.v] x := by (set_option backward.isDefEq.respectTransparency false in
                                                 let q2 := z.toSettings
                                                 let q3 := Scale.v q2.sharp
                                                 let q4 := fare z p (hnatCast (step z p x))
                                                 have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                 let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                 let q7 : (Hy ℝ) := hnatCast q2.n
                                                 let q8 := hintCast (hnatCast (step z p x)) * HPrime.log p / q7
                                                 let q9 := Tropic.Op.sub q6 (max x 0) x
                                                 let q10 := HPrime.log p / q7
                                                 let q11 := max x 0 + q10
                                                 let q12 := Tropic.Op.sub q6 q8 q11
                                                 let q13 := Tropic.Step.one q6
                                                 let q14 := q4 - x
                                                 have q15 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                 let q16 := Tropic.Op.inv q6 2
                                                 let q17 : (Tropic.Basis q6) := { base := 33, env := Tropic.fork q6 11 (Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => Tropic.Op.sub q6 x q8) (Tropic.fork q6 1 (fun h => q8)
                                                                                    fun h => x)) (Tropic.fork q6 3 (fun h => q9) (Tropic.fork q6 4 (fun h => max x 0) fun h => q10))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => q11)
                                                                                    (Tropic.fork q6 7 (fun h => q12) fun h => Tropic.Op.sub q6 (max x 0) (Tropic.Step.zero q6))) (Tropic.fork q6 9 (fun h => Tropic.Step.zero q6)
                                                                                    (Tropic.fork q6 10 (fun h => hnatCast q2.T ^ 4) fun h => q7)))) (Tropic.fork q6 17 (Tropic.fork q6 14 (Tropic.fork q6 12 (fun h => q13) (Tropic.fork q6 13
                                                   (fun h => Tropic.Op.inv q6 q7) fun h => q14)) (Tropic.fork q6 15 (fun h => HPrime.log p) (Tropic.fork q6 16 (fun h => hnatCast q2.T) fun h => q2.bar))) (Tropic.fork q6 20 (Tropic.fork q6 18
                                                   (fun h => Scale.v q2.h) (Tropic.fork q6 19 (fun h => Tropic.Step.cost q6 (Scale.v q2.h)) fun h => Scale.v q2.G)) (Tropic.fork q6 21 (fun h => 1 / 2) (Tropic.fork q6 22 (fun h => q16)
                                                   fun h => Tropic.Op.sub q6 (1 / 2) (HPrime.log p))))) }
                                                 have q18 := Tropic.spot_intro q6 q17 0 (Tropic.Op.sub q6 x q8) 33 rfl rfl
                                                 have q19 := Tropic.Lin.radd _ _ _ _ q18 _ _ (Tropic.spot_intro q6 q17 1 q8 33 rfl rfl) _ _ (Tropic.spot_intro q6 q17 2 x 33 rfl rfl) (Tropic.Op.subRow q6 x q8)
                                                 have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q17 3 q9 33 rfl rfl) _ _ (Tropic.spot_intro q6 q17 2 x 33 rfl rfl) _ _ (Tropic.spot_intro q6 q17 4 (max x 0) 33 rfl rfl)
                                                   (Tropic.Op.subRow q6 (max x 0) x)
                                                 have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q17 4 (max x 0) 33 rfl rfl) _ _ (Tropic.spot_intro q6 q17 5 q10 33 rfl rfl) _ _ (Tropic.spot_intro q6 q17 6 q11 33 rfl rfl) rfl
                                                 have q22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q17 7 q12 33 rfl rfl) _ _ (Tropic.spot_intro q6 q17 6 q11 33 rfl rfl) _ _ (Tropic.spot_intro q6 q17 1 q8 33 rfl rfl)
                                                   (Tropic.Op.subRow q6 q8 q11)
                                                 have q23 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q19 _ q20) _ (Tropic.Lin.rzPlus _ _ _ q21 _ q22)
                                                 have q24 := @Iff.mp (x ≤ q4) (Tropic.Good q6 true true (Tropic.Op.sub q6 x q8)) (Tropic.Op.leSub q6 x q8) (@And.left _ _ (@And.right _ _ (@fare_step_trigger z p x)))
                                                 have q25 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q23) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q18 q24)
                                                 have q27 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzPlus q6 q17 _ (@Tropic.Lin.rzNeg q6 q17 _ q20) _ (@Tropic.Lin.radd q6 q17 _ _ (@Tropic.spot_intro q6 q17 8 _ 33 rfl rfl) _ _
                                                   (@Tropic.spot_intro q6 q17 9 _ 33 rfl rfl) _ _ (Tropic.spot_intro q6 q17 4 (max x 0) 33 rfl rfl) (@Tropic.Op.subRow q6 _ _)))
                                                 have q28 := Tropic.spot_intro q6 q17 9 (Tropic.Step.zero q6) 33 rfl rfl
                                                 have q29 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Step.zero q6)
                                                 have q30 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ q28 (Tropic.Step.of_zero _ _ true q29)
                                                 have q31 := Tropic.Lin.plus _ _ _ _ _ q27 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))) q30
                                                 have q32 := Tropic.Lin.ofGood _ _ true q9 false _ _ (Tropic.spot_intro q6 q17 2 x 33 rfl rfl) hx
                                                 have q33 := Tropic.spot_intro q6 q17 8 (Tropic.Op.sub q6 (max x 0) (Tropic.Step.zero q6)) 33 rfl rfl
                                                 have q40 := fun (q26 : ¬Tropic.Good q6 false false q9) => have q34 := (Tropic.Step.of_zero _ (Tropic.Op.sub q6 (max x 0) (Tropic.Step.zero q6)) true (Tropic.Op.maxComp q6 x
                                                   (Tropic.Step.zero q6) q26) :); have q35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 2)) q32 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8)))
                                                   (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q33 q34) :); have q38 := (fun (q36 : Tropic.Good q6 true true q9) => have q37 := (Tropic.Step.sign_zero _ q9 (Tropic.Op.maxX q6 x
                                                   (Tropic.Step.zero q6)) q36 :); (q26 q37 :) :); (Tropic.Lin.finish q6 q17 true q9 true (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.spot_intro q6 q17 3 q9 33 rfl rfl) (Tropic.Pack.plus
                                                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3))
                                                                                                     (Tropic.Pack.spot (Nat.pow 33 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                     (Tropic.Pack.spot (Nat.pow 33 8)) (Tropic.Pack.spot (Nat.pow 33 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4)))))
                                                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Pack.swap
                                                                                                     (Tropic.Pack.spot (Nat.pow 33 8))))) (Tropic.Lin.plus _ _ _ _ _ q31 _ q35) 0 (@Tropic.checked q6 q17 _ 33 rfl rfl) q38 :)
                                                 have q41 := Tropic.Step.of_zero _ _ true (Classical.byContradiction q40)
                                                 have q42 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q6 q17 3 q9 33 rfl rfl) q41
                                                 let q44 := Tropic.Step.two q6
                                                 have q46 := @Iff.mp _ (¬Tropic.Cmp q6 q3 (hnatCast q2.T) q13) (@Iff.refl _) (@And.left _ _ (@Settings.bounds q2))
                                                 have q48 := fun (q45 : (Tropic.Good q6 false false (hnatCast q2.T ^ 4) :)) => have q47 := (@Iff.mp (Tropic.Good q6 false false (hnatCast q2.T ^ 4) :) (Tropic.Good q6 false false
                                                   (hnatCast q2.T)) (@Tropic.Step.pow_zero_link q6 _ _ 3 rfl) q45 :); (Tropic.Step.cmp_z _ _ _ _ q46 q47 :)
                                                 have q49 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q17 12 q13 33 rfl rfl)
                                                 let q50 := Scale.v q2.r
                                                 let q51 := Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q3 (Scale.v q2.u)) q50) (Scale.v q2.h)
                                                 have q52 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q51 _ q49) 4
                                                 have q53 := @Iff.mp _ (¬Tropic.Cmp q6 q3 q7 (hnatCast q2.T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q2))
                                                 have q54 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q6 q17 11 q7 33 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 13 _ 33 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q53)
                                                 have q55 := Tropic.Mag.ofUnit _ _ q51 _ (Tropic.Mag.negUnit _ _ _ q54)
                                                 have q58 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) q2.bar q13) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                 have q59 := Tropic.Step.cmp_link q6 q50 q2.bar q13 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q58)
                                                 have q60 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q6 q51 _ q50 (@Tropic.Mag.leftMark q6 q51 _ _ (@Tropic.Mag.rootMark q6 q51)))
                                                 have q62 := Tropic.spot_intro q6 q17 15 (HPrime.log p) 33 rfl rfl
                                                 have q64 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q6 q13 2) (Tropic.Op.oneRow q6)
                                                 have q65 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q17 21 (1 / 2) 33 rfl rfl) _ _ (Tropic.spot_intro q6 q17 22 q16 33 rfl rfl) _ _ q64
                                                 have q66 := Tropic.Lin.rzPlus _ _ _ q65 _ (@Tropic.Lin.radd q6 q17 _ _ (@Tropic.spot_intro q6 q17 23 _ 33 rfl rfl) _ _ q62 _ _ (Tropic.spot_intro q6 q17 21 (1 / 2) 33 rfl rfl)
                                                   (@Tropic.Op.subRow q6 _ _))
                                                 have q67 := Tropic.spot_intro q6 q17 23 (Tropic.Op.sub q6 (1 / 2) (HPrime.log p)) 33 rfl rfl
                                                 have q68 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (1 / 2) (HPrime.log p))) (Tropic.Op.leSub q6 (1 / 2) (HPrime.log p)) (And.left (HPrime.log_bounds p))
                                                 have q71 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q6 2)
                                                 have q73 := fun (q63 : ¬Tropic.Promo q6 true q16 (HPrime.log p)) => have q69 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 15)))
                                                   (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q62 q63) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 23))) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q67 q68) :); have q70 := (Tropic.Lin.plus _ _ _ _ _
                                                   (Tropic.Lin.ofZero _ _ true q16 _ q66) _ q69 :); (Tropic.Lin.finish q6 q17 true q16 true (Tropic.Pack.spot (Nat.pow 33 22)) (Tropic.spot_intro q6 q17 22 q16 33 rfl rfl) (Tropic.Pack.plus
                                                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 21)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                       (Tropic.Pack.spot (Nat.pow 33 22)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 23)) (Tropic.Pack.spot
                                                                                                       (Nat.pow 33 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 21))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                       (Nat.pow 33 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 23))))) q70 0 (@Tropic.checked q6 q17 _ 33 rfl rfl)
                                                                                                       (Tropic.Op.scalePos _ _ _ _ q71) :)
                                                 have q74 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q73)
                                                 have q77 := fun (q75 : Tropic.Good q6 false false q16) => Tropic.Op.scalePos _ _ _ _ q71 (Tropic.Step.of_zero _ _ true q75)
                                                 have q80 := fun (q78 : Tropic.Good q6 false false (Tropic.Op.inv q6 q7)) => Tropic.Step.cmp_z _ _ _ _ q53 (@Iff.mp _ _ (@Tropic.Step.inv_good q6 q7 _ rfl _ _) q78)
                                                 have q81 := Tropic.Step.prod_nz q6 (HPrime.log p) (Tropic.Op.inv q6 q7) q10 (Tropic.Op.divRow q6 (HPrime.log p) q7) (Tropic.Step.cmp_link _ q44 _ _ q74 q77) q80
                                                 have q82 := Tropic.Mag.ofMul _ _ _ _ q62 _ _ (@Tropic.spot_intro q6 q17 13 _ 33 rfl rfl) _ _ (Tropic.spot_intro q6 q17 5 q10 33 rfl rfl) (Tropic.Op.divRow q6 (HPrime.log p) q7) q81
                                                 have q85 := Tropic.Mag.ofUnit _ _ q51 _ (@Tropic.Mag.negUnit q6 q17 _ (@Tropic.Mag.ofPow q6 q17 _ _ (@Tropic.spot_intro q6 q17 16 _ 33 rfl rfl) _ _
                                                   (@Tropic.spot_intro q6 q17 10 _ 33 rfl rfl) 4 rfl (@Tropic.Step.cmp_z q6 q3 _ q13 q46)))
                                                 have q86 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q6 q51 _ q50 (@Tropic.Mag.leftMark q6 q51 _ _ (@Tropic.Mag.rootMark q6 q51)))
                                                 have q87 := Tropic.Mag.weak _ _ _ _ _ _ q62 _ _ (Tropic.spot_intro q6 q17 12 q13 33 rfl rfl) (Tropic.Op.impApp _ _ (Settings.on_p q2 p) hp) (Tropic.Step.cmp_link _ q44 _ _ q74 q77) q86
                                                 have q89 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 q14 _ (Tropic.spot_intro q6 q17 14 q14 33 rfl rfl) x _ (Tropic.spot_intro q6 q17 2 x 33 rfl rfl) q8 _
                                                   (Tropic.spot_intro q6 q17 1 q8 33 rfl rfl) (@Tropic.Op.subRow q6 q8 x))) _ q20
                                                 have q90 := Tropic.Lin.rzPlus _ _ _ q89 _ (Tropic.Lin.rzPlus _ _ _ q21 _ q22)
                                                 have q102 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 17 q2.bar 33 rfl rfl) _ _ (Tropic.spot_intro q6 q17 12 q13 33 rfl rfl) (@And.right _ _ (@Settings.on_r q2))
                                                   (Tropic.Step.cmp_z _ _ _ _ q58) (@Tropic.Mag.rightMark q6 q51 _ q50 (@Tropic.Mag.leftMark q6 q51 _ _ (@Tropic.Mag.rootMark q6 q51)))
                                                 have q103 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 12 q13 33 rfl rfl) _ _ (Tropic.spot_intro q6 q17 17 q2.bar 33 rfl rfl) q58 q59 _ q102
                                                   (@Tropic.checked q6 q17 _ 33 rfl rfl)
                                                 have q104 := Tropic.spot_intro q6 q17 18 (Scale.v q2.h) 33 rfl rfl
                                                 have q105 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                 have q106 := @Iff.mp _ (¬Tropic.Cmp q6 q50 (Scale.v q2.h) q13) (@Iff.refl _) (And.left (And.right q105))
                                                 have q107 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q17 19 _ 33 rfl rfl) (@Tropic.Mag.rightMark q6 q51 _ _ (@Tropic.Mag.rootMark q6 q51))
                                                 have q108 := Tropic.Mag.plus _ _ _ _ q107 _ (@Tropic.Mag.weak q6 q17 q51 q44 _ _ q104 _ _ (@Tropic.spot_intro q6 q17 19 _ 33 rfl rfl) (@Tropic.Step.cost_lb q6 _)
                                                   (@Tropic.Step.cmp_z q6 q50 _ q13 q106) (Tropic.Mag.twoMark q6 q51))
                                                 have q109 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q51 _ q49) _ q108
                                                 have q110 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 12 q13 33 rfl rfl) _ _ q104 q106 q59 _ q109 (@Tropic.checked q6 q17 _ 33 rfl rfl)
                                                 have q112 := Tropic.spot_intro q6 q17 20 (Scale.v q2.G) 33 rfl rfl
                                                 have q113 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.h) (Scale.v q2.G) q13) (@Iff.refl _) (@And.right _ _ (And.right q105))
                                                 have q114 := Tropic.Mag.weak _ _ _ _ _ _ q112 _ _ (Tropic.spot_intro q6 q17 12 q13 33 rfl rfl) (@And.right _ _ (@And.right _ _ (@Settings.on_G q2))) (Tropic.Step.cmp_z _ _ _ _ q113) q60
                                                 have q115 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 12 q13 33 rfl rfl) _ _ q112 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (And.right q105))) q59 _ q114
                                                   (@Tropic.checked q6 q17 _ 33 rfl rfl)
                                                 have q135 := @Iff.mp (q4 ≤ q11) (Tropic.Good q6 true true q12) (Tropic.Op.leSub q6 q8 q11) (@And.right _ _ (@And.right _ _ (@fare_step_trigger z p x)))
                                                 have q139 := fun (q1 : ¬AlmostEq q3 q4 x) => have q57 := (fun (q56 : ¬Tropic.Cmp q6 q3 q13 q14) => q1 (@Iff.mpr _ _ (@Iff.refl _) q56) :); have q61 := (Tropic.Mag.weak _ _ _ _ _ _
                                                   (Tropic.spot_intro q6 q17 12 q13 33 rfl rfl) _ _ (Tropic.spot_intro q6 q17 14 q14 33 rfl rfl) (Classical.byContradiction q57) q59 q60 :); have q83 := (Tropic.Mag.plus _ _ _ _ q61 _
                                                   (Tropic.Mag.ofUnit _ _ q51 _ q82) :); have q84 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q52 _ q55) _ q83 :); have q92 := (Tropic.Step.cmp_link _ _ _ _
                                                   (Classical.byContradiction q57) q59 :); have q94 := (fun (q91 : Tropic.Cmp q6 q44 q14 q9) => Tropic.Step.cmp_link _ _ _ _ q91 q92 (Classical.byContradiction q40) :);
                                                   have q95 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q17 3 q9 33 rfl rfl) q94 :); have q96 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q14 _ q90)
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3))) q95 :); have q117 := (fun (q97 : Tropic.Cmp q6 q44 q14 q10) => have q98 := (Tropic.Mag.weak _ _ _ _ _ _
                                                   (Tropic.spot_intro q6 q17 14 q14 33 rfl rfl) _ _ (Tropic.spot_intro q6 q17 5 q10 33 rfl rfl) q97 q92 (Tropic.Mag.twoMark q6 q51) :); have q99 := (Tropic.Mag.plus _ _ _ _
                                                   (@Tropic.Mag.times q6 q17 q51 _ (@Tropic.Mag.strong q6 q17 q51 q3 q13 _ (Tropic.spot_intro q6 q17 12 q13 33 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 16 _ 33 rfl rfl) q46 q59) 4) _ q98 :);
                                                   have q100 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q85 _ q87) _ q99 :); have q101 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 q17 10 _ 33 rfl rfl) _ _
                                                   (Tropic.spot_intro q6 q17 11 q7 33 rfl rfl) q53 q48 _ (Tropic.Mag.plus _ _ _ _ q84 _ q100) (@Tropic.checked q6 q17 _ 33 rfl rfl) :); have q111 := (Tropic.Mag.joinOut _ _ _ _
                                                   (Tropic.Mag.joinOut _ _ _ _ q101 q103) q110 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q111 q115) :) :); have q118 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                   (Tropic.spot_intro q6 q17 5 q10 33 rfl rfl) q117 :); have q122 := (fun (q88 : ¬Tropic.Cmp q6 q44 q14 q12) => have q119 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                   (Tropic.spot_intro q6 q17 7 q12 33 rfl rfl) q88 :); have q120 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))) q118 (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 33 7))) q119 :); (Tropic.Lin.finish q6 q17 false q14 true (Tropic.Pack.spot (Nat.pow 33 14)) (Tropic.spot_intro q6 q17 14 q14 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 14)) (Tropic.Pack.spot (Nat.pow 33 2))) (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 33 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 33 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 33 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.Pack.spot (Nat.pow 33 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1))))))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7)))))
                                                   (Tropic.Lin.plus _ _ _ _ _ q96 _ q120) 0 (@Tropic.checked q6 q17 _ 33 rfl rfl) q92 :) :); have q123 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 14 q14 33 rfl rfl) _ _
                                                   (Tropic.spot_intro q6 q17 7 q12 33 rfl rfl) (Classical.byContradiction q122) q92 (Tropic.Mag.twoMark q6 q51) :); have q124 := (Tropic.Step.cmp_link _ _ _ _
                                                   (Classical.byContradiction q122) q92 :); have q131 := (fun (q43 : Tropic.Cmp q6 q44 q12 q10) => have q125 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 7 q12 33 rfl rfl) _ _
                                                   (Tropic.spot_intro q6 q17 5 q10 33 rfl rfl) q43 q124 (Tropic.Mag.twoMark q6 q51) :); have q126 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 q17 q51 _
                                                   (@Tropic.Mag.strong q6 q17 q51 q3 q13 _ (Tropic.spot_intro q6 q17 12 q13 33 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 16 _ 33 rfl rfl) q46 q59) 4) _ (Tropic.Mag.plus _ _ _ _ q123 _ q125) :);
                                                   have q127 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q85 _ q87) _ q126 :); have q128 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 q17 10 _ 33 rfl rfl) _ _
                                                   (Tropic.spot_intro q6 q17 11 q7 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.bounds q2))) q48 _ (Tropic.Mag.plus _ _ _ _ q84 _ q127)
                                                   (@Tropic.checked q6 q17 _ 33 rfl rfl) :); have q129 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q128 q103) q110 :); (Tropic.Mag.finish _ _
                                                   (Tropic.Mag.joinOut _ _ _ _ q129 q115) :) :); have q132 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q17 5 q10 33 rfl rfl) q131 :); have q133 := (Tropic.Lin.plus _ _ _ _
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3))) q42 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))) q132 :); have q137 := (fun (q134 : Tropic.Good q6 true false q12) =>
                                                   Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q122) q92 (Tropic.Step.sign_zero _ _ q134 q135) :);
                                                   (Tropic.Lin.finish q6 q17 true q12 false (Tropic.Pack.spot (Nat.pow 33 7)) (@Tropic.spot_intro _ _ 7 _ 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))) (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                      (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.Pack.spot (Nat.pow 33 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0))))
                                                      (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))))) (Tropic.Lin.plus _ _ _ _ _ q25 _ q133) 0
                                                      (@Tropic.checked q6 q17 _ 33 rfl rfl) q137 :)
                                                 exact Classical.byContradiction q139)

theorem step_approx {p} (hp : z.Has p) {x} (hx : 0 ≤ x) :
    z.fare p (z.step p x) =ₐ[z.G.v] x := by (set_option backward.isDefEq.respectTransparency false in
                                             let q2 := z.toSettings
                                             let q3 := Scale.v q2.G
                                             let q4 := fare z p (hnatCast (step z p x))
                                             have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                             let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                             let q7 : (Hy ℝ) := hnatCast q2.n
                                             let q8 := hintCast (hnatCast (step z p x)) * HPrime.log p / q7
                                             let q9 := Tropic.Op.sub q6 (max x 0) x
                                             let q10 := HPrime.log p / q7
                                             let q11 := max x 0 + q10
                                             let q12 := Tropic.Op.sub q6 q8 q11
                                             let q13 := Tropic.Step.one q6
                                             let q14 := q4 - x
                                             have q15 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                             let q16 := Tropic.Op.inv q6 2
                                             let q17 : (Tropic.Basis q6) := { base := 33, env := Tropic.fork q6 11 (Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => Tropic.Op.sub q6 x q8) (Tropic.fork q6 1 (fun h => q8)
                                                                                fun h => x)) (Tropic.fork q6 3 (fun h => q9) (Tropic.fork q6 4 (fun h => max x 0) fun h => q10))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => q11)
                                                                                (Tropic.fork q6 7 (fun h => q12) fun h => Tropic.Op.sub q6 (max x 0) (Tropic.Step.zero q6))) (Tropic.fork q6 9 (fun h => Tropic.Step.zero q6) (Tropic.fork q6 10
                                                                                (fun h => Tropic.Step.cost q6 q3) fun h => q13)))) (Tropic.fork q6 17 (Tropic.fork q6 14 (Tropic.fork q6 12 (fun h => q3) (Tropic.fork q6 13 (fun h =>
                                               hnatCast q2.T ^ 4) fun h => q7)) (Tropic.fork q6 15 (fun h => Tropic.Op.inv q6 q7) (Tropic.fork q6 16 (fun h => q14) fun h => HPrime.log p))) (Tropic.fork q6 20 (Tropic.fork q6 18 (fun h =>
                                               hnatCast q2.T) (Tropic.fork q6 19 (fun h => q2.bar) fun h => Scale.v q2.h)) (Tropic.fork q6 22 (Tropic.fork q6 21 (fun h => Tropic.Step.cost q6 (Scale.v q2.h)) fun h => 1 / 2)
                                               (Tropic.fork q6 23 (fun h => q16) fun h => Tropic.Op.sub q6 (1 / 2) (HPrime.log p))))) }
                                             have q18 := Tropic.spot_intro q6 q17 0 (Tropic.Op.sub q6 x q8) 33 rfl rfl
                                             have q19 := Tropic.Lin.radd _ _ _ _ q18 _ _ (Tropic.spot_intro q6 q17 1 q8 33 rfl rfl) _ _ (Tropic.spot_intro q6 q17 2 x 33 rfl rfl) (Tropic.Op.subRow q6 x q8)
                                             have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q17 3 q9 33 rfl rfl) _ _ (Tropic.spot_intro q6 q17 2 x 33 rfl rfl) _ _ (Tropic.spot_intro q6 q17 4 (max x 0) 33 rfl rfl)
                                               (Tropic.Op.subRow q6 (max x 0) x)
                                             have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q17 4 (max x 0) 33 rfl rfl) _ _ (Tropic.spot_intro q6 q17 5 q10 33 rfl rfl) _ _ (Tropic.spot_intro q6 q17 6 q11 33 rfl rfl) rfl
                                             have q22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q17 7 q12 33 rfl rfl) _ _ (Tropic.spot_intro q6 q17 6 q11 33 rfl rfl) _ _ (Tropic.spot_intro q6 q17 1 q8 33 rfl rfl)
                                               (Tropic.Op.subRow q6 q8 q11)
                                             have q23 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q19 _ q20) _ (Tropic.Lin.rzPlus _ _ _ q21 _ q22)
                                             have q24 := @Iff.mp (x ≤ q4) (Tropic.Good q6 true true (Tropic.Op.sub q6 x q8)) (Tropic.Op.leSub q6 x q8) (@And.left _ _ (@And.right _ _ (@fare_step_trigger z p x)))
                                             have q25 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q23) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q18 q24)
                                             have q27 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzPlus q6 q17 _ (@Tropic.Lin.rzNeg q6 q17 _ q20) _ (@Tropic.Lin.radd q6 q17 _ _ (@Tropic.spot_intro q6 q17 8 _ 33 rfl rfl) _ _
                                               (@Tropic.spot_intro q6 q17 9 _ 33 rfl rfl) _ _ (Tropic.spot_intro q6 q17 4 (max x 0) 33 rfl rfl) (@Tropic.Op.subRow q6 _ _)))
                                             have q28 := Tropic.spot_intro q6 q17 9 (Tropic.Step.zero q6) 33 rfl rfl
                                             have q29 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Step.zero q6)
                                             have q30 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ q28 (Tropic.Step.of_zero _ _ true q29)
                                             have q31 := Tropic.Lin.plus _ _ _ _ _ q27 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))) q30
                                             have q32 := Tropic.Lin.ofGood _ _ true q9 false _ _ (Tropic.spot_intro q6 q17 2 x 33 rfl rfl) hx
                                             have q33 := Tropic.spot_intro q6 q17 8 (Tropic.Op.sub q6 (max x 0) (Tropic.Step.zero q6)) 33 rfl rfl
                                             have q40 := fun (q26 : ¬Tropic.Good q6 false false q9) => have q34 := (Tropic.Step.of_zero _ (Tropic.Op.sub q6 (max x 0) (Tropic.Step.zero q6)) true (Tropic.Op.maxComp q6 x
                                               (Tropic.Step.zero q6) q26) :); have q35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 2)) q32 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8)))
                                               (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q33 q34) :); have q38 := (fun (q36 : Tropic.Good q6 true true q9) => have q37 := (Tropic.Step.sign_zero _ q9 (Tropic.Op.maxX q6 x
                                               (Tropic.Step.zero q6)) q36 :); (q26 q37 :) :); (Tropic.Lin.finish q6 q17 true q9 true (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.spot_intro q6 q17 3 q9 33 rfl rfl) (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot
                                                                                                 (Nat.pow 33 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 8))
                                                                                                 (Tropic.Pack.spot (Nat.pow 33 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))))
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8)))))
                                                                                                 (Tropic.Lin.plus _ _ _ _ _ q31 _ q35) 0 (@Tropic.checked q6 q17 _ 33 rfl rfl) q38 :)
                                             have q41 := Tropic.Step.of_zero _ _ true (Classical.byContradiction q40)
                                             have q42 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q6 q17 3 q9 33 rfl rfl) q41
                                             let q44 := Tropic.Step.two q6
                                             have q46 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.sharp) (hnatCast q2.T) q13) (@Iff.refl _) (@And.left _ _ (@Settings.bounds q2))
                                             have q48 := fun (q45 : (Tropic.Good q6 false false (hnatCast q2.T ^ 4) :)) => have q47 := (@Iff.mp (Tropic.Good q6 false false (hnatCast q2.T ^ 4) :) (Tropic.Good q6 false false (hnatCast q2.T))
                                               (@Tropic.Step.pow_zero_link q6 _ _ 3 rfl) q45 :); (Tropic.Step.cmp_z _ _ _ _ q46 q47 :)
                                             have q49 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q17 11 q13 33 rfl rfl)
                                             let q50 := Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v q2.sharp) (Scale.v q2.u)) (Scale.v q2.r)) (Scale.v q2.h)
                                             have q51 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q50 _ q49) 4
                                             have q52 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.sharp) q7 (hnatCast q2.T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q2))
                                             have q53 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q6 q17 14 q7 33 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 15 _ 33 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q52)
                                             have q54 := Tropic.Mag.ofUnit _ _ q50 _ (Tropic.Mag.negUnit _ _ _ q53)
                                             have q57 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                             have q58 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) q2.bar q13) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                             have q59 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q2.bar q13 (And.left q57) (Tropic.Step.cmp_z _ _ _ _ q58)
                                             have q60 := Tropic.Mag.ofUnit _ _ q50 _ (Tropic.Mag.negUnit _ _ _ q49)
                                             have q62 := Tropic.Mag.ofUnit _ _ q44 _ (Tropic.Mag.negUnit _ _ _ q49)
                                             have q63 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.h) q3 q13) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q57))
                                             have q64 := Tropic.Step.cmp_link _ q44 _ _ (Tropic.Step.cost_lb q6 q3) (Tropic.Step.cmp_z _ _ _ _ q63)
                                             have q70 := @Iff.mp _ (¬Tropic.Cmp q6 q44 q3 q13) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q2))
                                             have q71 := Tropic.checked q6 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 11)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                               (Nat.pow 33 11)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 10)) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 33 12))))))) 33 rfl rfl
                                             have q73 := fun (q61 : Tropic.Cmp q6 q44 (Tropic.Step.cost q6 q3) q13) => have q65 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 q17 10 _ 33 rfl rfl) _ _
                                               (Tropic.spot_intro q6 q17 11 q13 33 rfl rfl) q61 q64 (Tropic.Mag.rootMark q6 q44) :); have q66 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 q17 10 _ 33 rfl rfl) _
                                               (Tropic.Mag.plus _ _ _ _ q62 _ q65) (@Tropic.checked q6 q17 _ 33 rfl rfl) :); have q67 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q17 10 _ 33 rfl rfl) q66 :);
                                               have q68 := (Tropic.Mag.plus _ _ _ _ q67 _ (@Tropic.Mag.weak q6 q17 q44 q44 q3 _ (Tropic.spot_intro q6 q17 12 q3 33 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 10 _ 33 rfl rfl)
                                               (Tropic.Step.cost_lb q6 q3) (Tropic.Step.cmp_z _ _ _ _ q63) (Tropic.Mag.rootMark q6 q44)) :); have q69 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q44 _ q49) _ q68 :);
                                               have q72 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 11 q13 33 rfl rfl) _ _ (Tropic.spot_intro q6 q17 12 q3 33 rfl rfl) q70 q59 _ q69 q71 :); (Tropic.Mag.finish _ _ q72 :)
                                             have q74 := Tropic.Mag.weak _ _ _ q44 _ _ (@Tropic.spot_intro q6 q17 10 _ 33 rfl rfl) _ _ (Tropic.spot_intro q6 q17 12 q3 33 rfl rfl) (Tropic.Step.cost_ub _ _ q73) q64 (Tropic.Mag.twoMark q6 q50)
                                             have q75 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q6 q50 _ _ (@Tropic.Mag.leftMark q6 q50 _ _ (@Tropic.Mag.rootMark q6 q50)))
                                             have q76 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 12 q3 33 rfl rfl) _ _ (Tropic.spot_intro q6 q17 11 q13 33 rfl rfl) (@And.right _ _ (@Settings.on_sharp q2))
                                               (Tropic.Step.cmp_z _ _ _ _ q63) q75
                                             have q77 := Tropic.Mag.plus _ _ _ _ q60 _ (Tropic.Mag.plus _ _ _ _ q74 _ q76)
                                             have q78 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 q17 10 _ 33 rfl rfl) _ q77 (@Tropic.checked q6 q17 _ 33 rfl rfl)
                                             have q80 := Tropic.spot_intro q6 q17 17 (HPrime.log p) 33 rfl rfl
                                             have q82 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q6 q13 2) (Tropic.Op.oneRow q6)
                                             have q83 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q17 22 (1 / 2) 33 rfl rfl) _ _ (Tropic.spot_intro q6 q17 23 q16 33 rfl rfl) _ _ q82
                                             have q84 := Tropic.Lin.rzPlus _ _ _ q83 _ (@Tropic.Lin.radd q6 q17 _ _ (@Tropic.spot_intro q6 q17 24 _ 33 rfl rfl) _ _ q80 _ _ (Tropic.spot_intro q6 q17 22 (1 / 2) 33 rfl rfl)
                                               (@Tropic.Op.subRow q6 _ _))
                                             have q85 := Tropic.spot_intro q6 q17 24 (Tropic.Op.sub q6 (1 / 2) (HPrime.log p)) 33 rfl rfl
                                             have q86 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (1 / 2) (HPrime.log p))) (Tropic.Op.leSub q6 (1 / 2) (HPrime.log p)) (And.left (HPrime.log_bounds p))
                                             have q89 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q6 2)
                                             have q91 := fun (q81 : ¬Tropic.Promo q6 true q16 (HPrime.log p)) => have q87 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 17)))
                                               (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q80 q81) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 24))) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q85 q86) :); have q88 := (Tropic.Lin.plus _ _ _ _ _
                                               (Tropic.Lin.ofZero _ _ true q16 _ q84) _ q87 :); (Tropic.Lin.finish q6 q17 true q16 true (Tropic.Pack.spot (Nat.pow 33 23)) (Tropic.spot_intro q6 q17 23 q16 33 rfl rfl) (Tropic.Pack.plus
                                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 22)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                   (Tropic.Pack.spot (Nat.pow 33 23)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 24)) (Tropic.Pack.spot
                                                                                                   (Nat.pow 33 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 22))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                   (Nat.pow 33 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 24))))) q88 0 (@Tropic.checked q6 q17 _ 33 rfl rfl)
                                                                                                   (Tropic.Op.scalePos _ _ _ _ q89) :)
                                             have q92 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q91)
                                             have q95 := fun (q93 : Tropic.Good q6 false false q16) => Tropic.Op.scalePos _ _ _ _ q89 (Tropic.Step.of_zero _ _ true q93)
                                             have q98 := fun (q96 : Tropic.Good q6 false false (Tropic.Op.inv q6 q7)) => Tropic.Step.cmp_z _ _ _ _ q52 (@Iff.mp _ _ (@Tropic.Step.inv_good q6 q7 _ rfl _ _) q96)
                                             have q99 := Tropic.Step.prod_nz q6 (HPrime.log p) (Tropic.Op.inv q6 q7) q10 (Tropic.Op.divRow q6 (HPrime.log p) q7) (Tropic.Step.cmp_link _ q44 _ _ q92 q95) q98
                                             have q100 := Tropic.Mag.ofMul _ _ _ _ q80 _ _ (@Tropic.spot_intro q6 q17 15 _ 33 rfl rfl) _ _ (Tropic.spot_intro q6 q17 5 q10 33 rfl rfl) (Tropic.Op.divRow q6 (HPrime.log p) q7) q99
                                             have q103 := Tropic.Mag.ofUnit _ _ q50 _ (@Tropic.Mag.negUnit q6 q17 _ (@Tropic.Mag.ofPow q6 q17 _ _ (@Tropic.spot_intro q6 q17 18 _ 33 rfl rfl) _ _
                                               (@Tropic.spot_intro q6 q17 13 _ 33 rfl rfl) 4 rfl (@Tropic.Step.cmp_z q6 _ _ q13 q46)))
                                             have q104 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q6 q50 _ _ (@Tropic.Mag.leftMark q6 q50 _ _ (@Tropic.Mag.rootMark q6 q50)))
                                             have q105 := Tropic.Mag.weak _ _ _ _ _ _ q80 _ _ (Tropic.spot_intro q6 q17 11 q13 33 rfl rfl) (Tropic.Op.impApp _ _ (Settings.on_p q2 p) hp) (Tropic.Step.cmp_link _ q44 _ _ q92 q95) q104
                                             have q107 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 q14 _ (Tropic.spot_intro q6 q17 16 q14 33 rfl rfl) x _ (Tropic.spot_intro q6 q17 2 x 33 rfl rfl) q8 _
                                               (Tropic.spot_intro q6 q17 1 q8 33 rfl rfl) (@Tropic.Op.subRow q6 q8 x))) _ q20
                                             have q108 := Tropic.Lin.rzPlus _ _ _ q107 _ (Tropic.Lin.rzPlus _ _ _ q21 _ q22)
                                             have q120 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 19 q2.bar 33 rfl rfl) _ _ (Tropic.spot_intro q6 q17 11 q13 33 rfl rfl) (And.left q57) (Tropic.Step.cmp_z _ _ _ _ q58)
                                               (@Tropic.Mag.rightMark q6 q50 _ _ (@Tropic.Mag.leftMark q6 q50 _ _ (@Tropic.Mag.rootMark q6 q50)))
                                             have q121 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 11 q13 33 rfl rfl) _ _ (Tropic.spot_intro q6 q17 19 q2.bar 33 rfl rfl) q58 q59 _ q120 (@Tropic.checked q6 q17 _ 33 rfl rfl)
                                             have q122 := Tropic.spot_intro q6 q17 20 (Scale.v q2.h) 33 rfl rfl
                                             have q123 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q17 21 _ 33 rfl rfl) (@Tropic.Mag.rightMark q6 q50 _ _ (@Tropic.Mag.rootMark q6 q50))
                                             have q124 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.r) (Scale.v q2.h) q13) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q57))
                                             have q125 := Tropic.Mag.weak _ _ _ q44 _ _ q122 _ _ (@Tropic.spot_intro q6 q17 21 _ 33 rfl rfl) (Tropic.Step.cost_lb q6 (Scale.v q2.h)) (Tropic.Step.cmp_z _ _ _ _ q124)
                                               (Tropic.Mag.twoMark q6 q50)
                                             have q126 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q50 _ q49) _ (Tropic.Mag.plus _ _ _ _ q123 _ q125)
                                             have q127 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 11 q13 33 rfl rfl) _ _ q122 (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ q57))) q59 _ q126
                                               (@Tropic.checked q6 q17 _ 33 rfl rfl)
                                             have q129 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q50 _ q49) _ (@Tropic.Mag.plus q6 q17 q50 _ (@Tropic.Mag.marked q6 q17 q50 q3 _ (@Tropic.spot_intro q6 q17 10 _ 33 rfl rfl) q78) _
                                               (@Tropic.Mag.weak q6 q17 q50 q44 q3 _ (Tropic.spot_intro q6 q17 12 q3 33 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 10 _ 33 rfl rfl) (Tropic.Step.cost_lb q6 q3) (Tropic.Step.cmp_z _ _ _ _ q63)
                                               (Tropic.Mag.twoMark q6 q50)))
                                             have q130 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 11 q13 33 rfl rfl) _ _ (Tropic.spot_intro q6 q17 12 q3 33 rfl rfl) q63 q59 _ q129 q71
                                             have q150 := @Iff.mp (q4 ≤ q11) (Tropic.Good q6 true true q12) (Tropic.Op.leSub q6 q8 q11) (@And.right _ _ (@And.right _ _ (@fare_step_trigger z p x)))
                                             have q154 := fun (q1 : ¬AlmostEq q3 q4 x) => have q56 := (fun (q55 : ¬Tropic.Cmp q6 q3 q13 q14) => q1 (@Iff.mpr _ _ (@Iff.refl _) q55) :); have q79 := (Tropic.Mag.weak _ _ _ _ _ _
                                               (Tropic.spot_intro q6 q17 11 q13 33 rfl rfl) _ _ (Tropic.spot_intro q6 q17 16 q14 33 rfl rfl) (Classical.byContradiction q56) q59 q78 :); have q101 := (Tropic.Mag.plus _ _ _ _ q79 _
                                               (Tropic.Mag.ofUnit _ _ q50 _ q100) :); have q102 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q51 _ q54) _ q101 :); have q110 := (Tropic.Step.cmp_link _ _ _ _
                                               (Classical.byContradiction q56) q59 :); have q112 := (fun (q109 : Tropic.Cmp q6 q44 q14 q9) => Tropic.Step.cmp_link _ _ _ _ q109 q110 (Classical.byContradiction q40) :);
                                               have q113 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q17 3 q9 33 rfl rfl) q112 :); have q114 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q14 _ q108)
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3))) q113 :); have q132 := (fun (q115 : Tropic.Cmp q6 q44 q14 q10) => have q116 := (Tropic.Mag.weak _ _ _ _ _ _
                                               (Tropic.spot_intro q6 q17 16 q14 33 rfl rfl) _ _ (Tropic.spot_intro q6 q17 5 q10 33 rfl rfl) q115 q110 (Tropic.Mag.twoMark q6 q50) :); have q117 := (Tropic.Mag.plus _ _ _ _
                                               (@Tropic.Mag.times q6 q17 q50 _ (@Tropic.Mag.strong q6 q17 q50 _ q13 _ (Tropic.spot_intro q6 q17 11 q13 33 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 18 _ 33 rfl rfl) q46 q59) 4) _ q116 :);
                                               have q118 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q103 _ q105) _ q117 :); have q119 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 q17 13 _ 33 rfl rfl) _ _
                                               (Tropic.spot_intro q6 q17 14 q7 33 rfl rfl) q52 q48 _ (Tropic.Mag.plus _ _ _ _ q102 _ q118) (@Tropic.checked q6 q17 _ 33 rfl rfl) :); have q128 := (Tropic.Mag.joinOut _ _ _ _
                                               (Tropic.Mag.joinOut _ _ _ _ q119 q121) q127 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q128 q130) :) :); have q133 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                               (Tropic.spot_intro q6 q17 5 q10 33 rfl rfl) q132 :); have q137 := (fun (q106 : ¬Tropic.Cmp q6 q44 q14 q12) => have q134 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                               (Tropic.spot_intro q6 q17 7 q12 33 rfl rfl) q106 :); have q135 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))) q133 (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 33 7))) q134 :); (Tropic.Lin.finish q6 q17 false q14 true (Tropic.Pack.spot (Nat.pow 33 16)) (Tropic.spot_intro q6 q17 16 q14 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 16)) (Tropic.Pack.spot (Nat.pow 33 2))) (Tropic.Pack.swap
                                               (Tropic.Pack.spot (Nat.pow 33 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 33 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 33 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.Pack.spot (Nat.pow 33 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1))))))
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7)))))
                                               (Tropic.Lin.plus _ _ _ _ _ q114 _ q135) 0 (@Tropic.checked q6 q17 _ 33 rfl rfl) q110 :) :); have q138 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 16 q14 33 rfl rfl) _ _
                                               (Tropic.spot_intro q6 q17 7 q12 33 rfl rfl) (Classical.byContradiction q137) q110 (Tropic.Mag.twoMark q6 q50) :); have q139 := (Tropic.Step.cmp_link _ _ _ _
                                               (Classical.byContradiction q137) q110 :); have q146 := (fun (q43 : Tropic.Cmp q6 q44 q12 q10) => have q140 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 7 q12 33 rfl rfl) _ _
                                               (Tropic.spot_intro q6 q17 5 q10 33 rfl rfl) q43 q139 (Tropic.Mag.twoMark q6 q50) :); have q141 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 q17 q50 _ (@Tropic.Mag.strong q6 q17 q50 _ q13 _
                                               (Tropic.spot_intro q6 q17 11 q13 33 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 18 _ 33 rfl rfl) q46 q59) 4) _ (Tropic.Mag.plus _ _ _ _ q138 _ q140) :); have q142 := (Tropic.Mag.plus _ _ _ _
                                               (Tropic.Mag.plus _ _ _ _ q103 _ q105) _ q141 :); have q143 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 q17 13 _ 33 rfl rfl) _ _ (Tropic.spot_intro q6 q17 14 q7 33 rfl rfl)
                                               (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.bounds q2))) q48 _ (Tropic.Mag.plus _ _ _ _ q102 _ q142) (@Tropic.checked q6 q17 _ 33 rfl rfl) :); have q144 := (Tropic.Mag.joinOut _ _ _ _
                                               (Tropic.Mag.joinOut _ _ _ _ q143 q121) q127 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q144 q130) :) :); have q147 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                               (Tropic.spot_intro q6 q17 5 q10 33 rfl rfl) q146 :); have q148 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3))) q42 (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 33 5))) q147 :); have q152 := (fun (q149 : Tropic.Good q6 true false q12) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q137) q110
                                               (Tropic.Step.sign_zero _ _ q149 q150) :); (Tropic.Lin.finish q6 q17 true q12 false (Tropic.Pack.spot (Nat.pow 33 7)) (@Tropic.spot_intro _ _ 7 _ 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 1)))
                                                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot
                                                                                            (Nat.pow 33 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                            (Nat.pow 33 4)) (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                            (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.Pack.spot (Nat.pow 33 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1)))))) (Tropic.Pack.swap
                                                                                            (Tropic.Pack.spot (Nat.pow 33 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                            (Nat.pow 33 5))))) (Tropic.Lin.plus _ _ _ _ _ q25 _ q148) 0 (@Tropic.checked q6 q17 _ 33 rfl rfl) q152 :)
                                             exact Classical.byContradiction q154)

end Params
end OAI.NumberTheory.RankCircuits.Square
