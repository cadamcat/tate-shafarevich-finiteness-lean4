-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Initial.RiseRange
public import OAI.NumberTheory.RankCircuits.Prism
import OAI.NumberTheory.RankCircuits.Spindle.Prism

/-!
# Separation lag
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Init.Play
open Filter OAI.NumberTheory.RankCircuits NSA Growth Square HX

set_option synthInstance.maxSize 4096

variable (u : Play) (s : Stamp) (p : Nat.Primes)

theorem ram_lb (h : ¬ Unram u.d.K p) :
    Real.log p.val / 2 ≤ diffLog u.d.K p := by
  let := prismAPI
  obtain ⟨P,_⟩ := PrismAPI.fine (Classical.ofNonempty : FinEmb u.d.K p) 0 1 zero_lt_one
  exact P.ram_lb h

def chip (u : Play) (p : Nat.Primes) : ℕ := ⌈diffLog u.d.K p / Real.log p.val⌉₊

theorem sepBill_eq :
    u.z.sepBill (lip s) (std p) = 2 * (lip s).m u.z.n * std (u.chip p) := by
  (suffices q0 : ∀ (capture : ℕ), @Eq ℕ (@HMul.hMul ℕ ℕ ℕ _ (Nat.cast (nat_lit 2) * Stamp.m s capture) (@Nat.ceil ℝ _ _ _ (@HDiv.hDiv ℝ ℝ ℝ _ (@diffLog ((field u.d).K) ((field u.d).field) (Params.sepBill._proof_1
     ⟨⟨PUnit.unit, field u.d⟩, p⟩) p) (Real.log (Nat.cast p.val))))) (Nat.cast (nat_lit 2) * Stamp.m s capture * chip u p) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := (z u).toParams
      let q5 := q4.n
      let q6 := Slot.m (lip s) q5
      let q7 := 2 * q6
      have q8 := Params.sepBill._proof_2 q4 (std p)
      let q9 := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fun ρ => ⌈diffLog ρ.1.2.K ρ.2 / Real.log (Nat.cast ρ.2.val)⌉₊) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ =>
        Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty q4.k) (std p)) (fixed ℕ) q8
      have q16 := Params.sepBill._proof_1 (⟨⟨PUnit.unit, field u.d⟩, p⟩)
      have q19 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let q20 := 2 * q6
      have q21 := @instMulHy._proof_1 ℕ instMulNat q20 (std (chip u p))
      have q30 := fun (q1 : ShelfModel.Stage) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ (Nat.cast 2)) :);
        have q15 := (Transfer.Prog.rep_read _ _ _ _ _ q8 _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 _ _))
        (@Transfer.tr_std q1 _ p)) :); have q28 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 u.d.n q2) => have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.m._proof_1 (lip s) q5) _ (@Transfer.Prog.models_push q1 _ _ _ _ q5 _ q2
        (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 _ s)) q3) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q6 _ (fun i => Stamp.m s
        (q2 i)) q10 q11 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 q6) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ (fun i => Nat.cast 2 * Stamp.m s (q2 i))
        (@Transfer.Prog.models_empty q1) q13 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ (fun i => ⌈diffLog (field u.d).K p / Real.log (Nat.cast p.val)⌉₊) q14 q15 :);
        have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat q7 q9) _ q17 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 q6) _ (@Transfer.Prog.models_push q1 _ _ _ _ q6 _ _
        (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ (Nat.cast 2))) q11) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q20 _ (fun i =>
        Nat.cast 2 * Stamp.m s (q2 i)) (@Transfer.Prog.models_empty q1) q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (std (chip u p)) _ (fun i => chip u p) q23 (@Transfer.tr_std q1 ℕ (chip u p)) :);
        have q25 := (Transfer.tr_eq _ _ (Params.sepBill q4 (lip s) (std p)) _ _ _ q18 (Transfer.Prog.rep_read _ _ _ _ _ q21 _ q24) :); have q27 := (Transfer.finish _ _ q25 (fun (q26 : ShelfModel.Sample) => q0 (q2 q26)) :);
        (Transfer.doneBase q1 _ q27 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q28 :)
      exact Transfer.doneClose _ _ q30); intro capture); rfl

theorem sub_unram (h : Unram u.d.K p) :
    u.z.Sub (lip s) (std p) .sep .canon := by
  have a := u.z.sub_sep (lip s) (std p)
  rw [u.sepBill_eq, chip, h.diffLog_eq, zero_div, Nat.ceil_zero] at a
  rwa [show ((2 * (lip s).m u.z.n * std 0 : ℕˢ) : ℤˢ) = 0 by (suffices q0 : ∀ (capture : ℕ), @Eq ℤ (Nat.cast (Nat.cast (nat_lit 2) * Stamp.m s capture * OfNat.ofNat (nat_lit 0))) (@OfNat.ofNat ℤ (nat_lit 0) Zero.toOfNat0) from (by
                                                                 set_option backward.isDefEq.respectTransparency false in
                                                                 have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                 let q5 := (z u).n
                                                                 let q6 := Slot.m (lip s) q5
                                                                 let q7 := 2 * q6
                                                                 let q8 := q7 * std 0
                                                                 have q23 := fun (q1 : ShelfModel.Stage) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1)
                                                                   (@Transfer.tr_std q1 ℕ (Nat.cast 2)) :); have q21 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 u.d.n q2) => have q10 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                   (Slot.m._proof_1 (lip s) q5) _ (@Transfer.Prog.models_push q1 _ _ _ _ q5 _ q2 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1)
                                                                   (@Transfer.tr_std q1 _ s)) q3) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q6 _ (fun i => Stamp.m s (q2 i)) q9 q10 :);
                                                                   have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 q6) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _
                                                                   (fun i => Nat.cast 2 * Stamp.m s (q2 i)) (@Transfer.Prog.models_empty q1) q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (std 0) _ (fun i =>
                                                                   0) q13 (@Transfer.tr_std q1 ℕ 0) :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat q7 (std 0)) _ q14 :);
                                                                   have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q8 _ (fun i => Nat.cast 2 * Stamp.m s (q2 i) * 0) (@Transfer.Prog.models_empty q1) q15 :);
                                                                   have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt q8) _ q16 :); have q18 := (Transfer.tr_eq _ _ (hnatCast q8) _ _ _ q17
                                                                   (@Transfer.tr_std q1 ℤ 0) :); have q20 := (Transfer.finish _ _ q18 (fun (q19 : ShelfModel.Sample) => q0 (q2 q19)) :); (Transfer.doneBase q1 _ q20 :) :);
                                                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q21 :)
                                                                 exact Transfer.doneClose _ _ q23); intro capture); simp,
    Mode.twist_zero] at a

theorem m_hasSt : HasSt (((lip s).m u.z.n : ℝˢ) / u.z.n) s.t := by
  apply (HasSt.of_std s.t).of_approx
  have a : (lip s).t * u.z.n ≤ ((lip s).m u.z.n : ℝˢ) ∧
      ((lip s).m u.z.n : ℝˢ) < (lip s).t * u.z.n + 1 := by
    (suffices q0 : ∀ (capture : ℕ), s.t * Nat.cast capture ≤ Nat.cast (Stamp.m s capture) ∧ Nat.cast (Stamp.m s capture) < s.t * Nat.cast capture + 1 from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := (z u).n
        let q5 : (Hy ℝ) := hnatCast q4
        have q6 := @instMulHy._proof_1 ℝ Real.instMul (Slot.t (lip s)) q5
        let q13 := Slot.t (lip s) * q5
        let q15 := Slot.m (lip s) q4
        have q29 := fun (q1 : ShelfModel.Stage) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ (lip s) _ (fun i => s) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Stamp s) :);
          have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.t._proof_1 (lip s)) _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Slot.t (lip s)) _ (fun i => s.t) (@Transfer.Prog.models_empty q1) q8 :);
          have q27 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 u.d.n q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q4) _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q5 _ (fun i => Nat.cast (q2 i)) q9 q11 :);
          have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q13 _ (fun i => s.t * Nat.cast (q2 i)) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q6 _ q12) :);
          have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.m._proof_1 (lip s) q4) _ (@Transfer.Prog.models_push q1 _ _ _ _ q4 _ q2 q7 q3) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q15 _ (fun i => Stamp.m s
          (q2 i)) (@Transfer.Prog.models_empty q1) q16 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q15) _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
          (hnatCast q15) _ (fun i => Nat.cast (Stamp.m s (q2 i))) q14 q18 :); have q20 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q19 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instAddHy._proof_1 ℝ Real.instAdd q13 1) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ q14 (@Transfer.tr_std q1 ℝ _)) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast q15) _ (fun i => Nat.cast
          (Stamp.m s (q2 i))) (@Transfer.Prog.models_empty q1) q18 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (q13 + 1) _ (fun i => s.t * Nat.cast (q2 i) + 1) q22 q21 :); have q24 := (Transfer.Prog.tr_readProp _
          (fun ρ => ρ.1.2 < ρ.2) _ _ q23 :); have q26 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q20 q24) (fun (q25 : ShelfModel.Sample) => q0 (q2 q25)) :); (Transfer.doneBase q1 _ q26 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q27 :)
        exact Transfer.doneClose _ _ q29); intro capture)
    rw [mul_comm s.t]
    exact ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (mul_nonneg (by positivity) s.t_pos.le)⟩
  rw [←lip_t]
  have hn : (u.z.n : ℝˢ) ≠ 0 := by (set_option backward.isDefEq.respectTransparency false in
                                    let q2 : (Hy ℝ) := hnatCast (z u).n
                                    have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                    have q4 := @Iff.mp _ (¬Tropic.Cmp { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 } (Scale.v (z u).sharp) q2 (hnatCast (z u).T ^ 4) :) (@Iff.refl _) (@And.right _ _
                                      (@Settings.bounds _))
                                    have q5 := @Iff.mpr _ (¬Tropic.Good { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 } false false q2) (Iff.refl (¬q2 = 0)) (Tropic.Step.cmp_z _ _ _ _ q4)
                                    exact Classical.byContradiction (fun (q1 : ¬q2 ≠ 0) => q1 q5))
  rw [show (lip s).t = (lip s).t * u.z.n / (u.z.n : ℝˢ) by rw [mul_div_cancel_right₀ _ hn]]
  rw [AlmostEq, ←sub_div]
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 := (z u).toSettings
   let q4 := q3.n
   let q5 : (Hy ℝ) := hnatCast (Slot.m (lip s) q4)
   let q6 : (Hy ℝ) := hnatCast q4
   let q7 := Slot.t (lip s) * q6
   let q8 := q5 - q7
   let q9 := q8 / q6
   have q11 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q12 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q11 }
   let q13 := Scale.v q3.sharp
   let q14 := Tropic.Step.one q12
   have q15 := @Iff.mp _ (¬Tropic.Cmp q12 q13 (hnatCast q3.T) q14) (@Iff.refl _) (@And.left _ _ (@Settings.bounds q3))
   have q17 := fun (q10 : (Tropic.Good q12 false false (hnatCast q3.T ^ 4) :)) => have q16 := (@Iff.mp (Tropic.Good q12 false false (hnatCast q3.T ^ 4) :) (Tropic.Good q12 false false (hnatCast q3.T))
     (@Tropic.Step.pow_zero_link q12 _ _ 3 rfl) q10 :); (Tropic.Step.cmp_z _ _ _ _ q15 q16 :)
   let q18 := Tropic.Op.sub q12 (q7 + 1) q5
   let q19 : (Tropic.Basis q12) := { base := 31, env := Tropic.fork q12 5 (Tropic.fork q12 2 (Tropic.fork q12 0 (fun h => hnatCast q3.T ^ 4) (Tropic.fork q12 1 (fun h => q6) fun h => q14)) (Tropic.fork q12 3 (fun h => Tropic.Op.inv q12 q6)
                                       (Tropic.fork q12 4 (fun h => q8) fun h => q9))) (Tropic.fork q12 8 (Tropic.fork q12 6 (fun h => hnatCast q3.T) (Tropic.fork q12 7 (fun h => q18) fun h => q7)) (Tropic.fork q12 9 (fun h => q5)
     (Tropic.fork q12 10 (fun h => q7 + 1) fun h => Tropic.Op.sub q12 q7 q5))) }
   have q20 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q12 q19 2 q14 31 rfl rfl)
   have q21 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q13 _ q20) 4
   have q22 := @Iff.mp _ (¬Tropic.Cmp q12 q13 q6 (hnatCast q3.T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q3))
   have q23 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q12 q19 1 q6 31 rfl rfl) _ _ (@Tropic.spot_intro q12 q19 3 _ 31 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q22)
   have q24 := Tropic.Mag.ofUnit _ _ q13 _ (Tropic.Mag.negUnit _ _ _ q23)
   let q26 := Tropic.Step.two q12
   let q29 := ScaleSeq.Slack 600000000
   have q31 := fun (q28 : Tropic.Good q12 false false q29) => @Iff.mp (0 < q29) (¬Tropic.Good q12 true true q29) (Tropic.Op.ltNot q12 (Tropic.Step.zero q12) q29) (@And.left _ _ (@ScaleSeq.Slack_growth _))
     (Tropic.Step.of_zero q12 q29 true q28)
   have q32 := Tropic.Step.cmp_link q12 (Scale.v q3.G) q29 q14 (@And.right _ _ (@ScaleSeq.SlackS_cmp _)) q31
   have q38 := Tropic.Mag.ofUnit _ _ q13 _ (@Tropic.Mag.negUnit q12 q19 _ (@Tropic.Mag.ofPow q12 q19 _ _ (@Tropic.spot_intro q12 q19 6 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q12 q19 0 _ 31 rfl rfl) 4 rfl
     (@Tropic.Step.cmp_z q12 q13 _ q14 q15)))
   have q39 := Tropic.Mag.plus _ _ _ _ q38 _ (@Tropic.Mag.times q12 q19 q13 _ (@Tropic.Mag.strong q12 q19 q13 q13 q14 _ (Tropic.spot_intro q12 q19 2 q14 31 rfl rfl) _ _ (@Tropic.spot_intro q12 q19 6 _ 31 rfl rfl) q15 q32) 4)
   have q41 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q12 q19 q7 _ (@Tropic.spot_intro q12 q19 8 q7 31 rfl rfl) q14 _ (Tropic.spot_intro q12 q19 2 q14 31 rfl rfl) _ _ (@Tropic.spot_intro q12 q19 10 _ 31 rfl rfl) rfl) _
     (@Tropic.Lin.rzNeg q12 q19 _ (@Tropic.Lin.radd q12 q19 q18 _ (Tropic.spot_intro q12 q19 7 q18 31 rfl rfl) q5 _ (@Tropic.spot_intro q12 q19 9 q5 31 rfl rfl) _ _ (@Tropic.spot_intro q12 q19 10 _ 31 rfl rfl) (@Tropic.Op.subRow q12 _ q5)))
   have q42 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q19 _ (@Tropic.Lin.radd q12 q19 q8 _ (Tropic.spot_intro q12 q19 4 q8 31 rfl rfl) q7 _ (@Tropic.spot_intro q12 q19 8 q7 31 rfl rfl) q5 _
     (@Tropic.spot_intro q12 q19 9 q5 31 rfl rfl) (@Tropic.Op.subRow q12 q5 q7))) _ q41
   have q61 := Tropic.Lin.ofZero _ _ true q18 _ (@Tropic.Lin.rzPlus q12 q19 _ (@Tropic.Lin.radd q12 q19 _ _ (@Tropic.spot_intro q12 q19 11 _ 31 rfl rfl) q5 _ (@Tropic.spot_intro q12 q19 9 q5 31 rfl rfl) q7 _
     (@Tropic.spot_intro q12 q19 8 q7 31 rfl rfl) (@Tropic.Op.subRow q12 q7 q5)) _ q41)
   have q63 := Tropic.spot_intro q12 q19 11 (Tropic.Op.sub q12 q7 q5) 31 rfl rfl
   have q64 := @Iff.mp _ (Tropic.Good q12 true true (Tropic.Op.sub q12 q7 q5)) (Tropic.Op.leSub q12 q7 q5) (@And.left _ _ a)
   have q68 := fun (q66 : Tropic.Good q12 true true q18) => Iff.mp (@Tropic.Op.ltNot q12 q5 _) (@And.right _ _ a) (@Iff.mpr _ _ (@Tropic.Op.leSub q12 _ q5) q66)
   have q70 := fun (q60 : ¬Tropic.Cmp q12 q26 q18 q14) => have q62 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q19 2 q14 31 rfl rfl) q60 :); have q65 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 2))) q62 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q63 q64) :);
     (Tropic.Lin.finish q12 q19 true q18 true (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.spot_intro q12 q19 7 q18 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 11))
        (Tropic.Pack.spot (Nat.pow 31 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.Pack.spot (Nat.pow 31 2))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 31 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.spot (Nat.pow 31 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10)))))))
        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11))))) (Tropic.Lin.plus _ _ _ _ _ q61 _ q65) 0 (@Tropic.checked q12 q19 _ 31 rfl rfl) q68 :)
   have q74 := fun (q71 : Tropic.Good q12 false false q18) => have q72 := (@Iff.mpr _ (Tropic.Good q12 true true q18) (@Tropic.Op.leSub q12 _ q5) (Tropic.Step.of_zero _ _ true q71) :);
     (Iff.mp (Tropic.Op.ltNot q12 q5 (q7 + 1)) (And.right a) q72 :)
   have q75 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q19 7 q18 31 rfl rfl) _ _ (Tropic.spot_intro q12 q19 2 q14 31 rfl rfl) (Classical.byContradiction q70) q74 (Tropic.Mag.twoMark q12 q13)
   have q77 := Tropic.spot_intro q12 q19 0 ((hnatCast q3.T ^ 4 : (NSA.Obj.El (fixed ℝ))) :) 31 rfl rfl
   have q78 := Tropic.checked q12 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 31 2)) 4) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.spot (Nat.pow 31 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4))
     (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 6)) 4) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 31 2)))) 4)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 31 7)))))))) 31 rfl rfl
   have q80 := fun (q1 : ¬Much 2 q9 1) => have q27 := (fun (q25 : ¬Tropic.Cmp q12 q26 q14 q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q25) :); have q33 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q27) q32 :);
     have q34 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q12 q19 4 q8 31 rfl rfl) _ _ (@Tropic.spot_intro q12 q19 3 _ 31 rfl rfl) _ _ (Tropic.spot_intro q12 q19 5 q9 31 rfl rfl) (Tropic.Op.divRow q12 q8 q6) q33 :);
     have q35 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q19 2 q14 31 rfl rfl) _ _ (Tropic.spot_intro q12 q19 5 q9 31 rfl rfl) (Classical.byContradiction q27) q32 (Tropic.Mag.twoMark q12 q13) :);
     have q36 := (Tropic.Mag.ofUnit _ _ q13 _ q34 :); have q37 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q21 _ q24) _ (Tropic.Mag.plus _ _ _ _ q36 _ q35) :); have q46 := (fun (q44 : Tropic.Good q12 false false q8) =>
     Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q27) q32 (@Tropic.Step.prod_left q12 q8 _ q9 (Tropic.Op.divRow q12 q8 q6) q44) :); have q52 := (fun (q43 : Tropic.Cmp q12 q26 q8 q14) => have q47 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q12 q19 4 q8 31 rfl rfl) _ _ (Tropic.spot_intro q12 q19 2 q14 31 rfl rfl) q43 q46 (Tropic.Mag.twoMark q12 q13) :); have q48 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q12 q19 q13 _
     (@Tropic.Mag.strong q12 q19 q13 q13 q14 _ (Tropic.spot_intro q12 q19 2 q14 31 rfl rfl) _ _ (@Tropic.spot_intro q12 q19 6 _ 31 rfl rfl) q15 q32) 4) _ q47 :); have q49 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q12 q19 q13 _ q35 _ q38) _ q48 :); have q50 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q19 q13 _ q21 _ (@Tropic.Mag.plus q12 q19 q13 _ q24 _ q36)) _ q49 :); have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q12 q19 0 _ 31 rfl rfl) _ _ (Tropic.spot_intro q12 q19 1 q6 31 rfl rfl) q22 q17 _ q50 (@Tropic.checked q12 q19 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q51 :) :); have q53 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q12 q19 2 q14 31 rfl rfl) q52 :); have q58 := (fun (q40 : ¬Tropic.Cmp q12 q26 q8 q18) => have q54 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q12 q19 7 q18 31 rfl rfl) q40 :);
     have q55 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))) q53 (Tropic.Pack.spot (Nat.pow 31 7)) q54 :); have q56 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q8 _ q42) _ q55 :);
     (Tropic.Lin.finish q12 q19 false q8 true (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.spot_intro q12 q19 4 q8 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 31 4)) (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.Pack.spot (Nat.pow 31 2)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.spot (Nat.pow 31 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10)))))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))) (Tropic.Pack.spot (Nat.pow 31 7)))) q56 0 (@Tropic.checked q12 q19 _ 31 rfl rfl) q46 :) :); have q59 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q12 q19 4 q8 31 rfl rfl) _ _ (Tropic.spot_intro q12 q19 7 q18 31 rfl rfl) (Classical.byContradiction q58) q46 (Tropic.Mag.twoMark q12 q13) :); have q76 := (Tropic.Mag.plus _ _ _ _ q39 _
     (Tropic.Mag.plus _ _ _ _ q59 _ q75) :); have q79 := (Tropic.Mag.forceOut _ _ _ _ _ _ q77 _ _ (Tropic.spot_intro q12 q19 1 q6 31 rfl rfl) q22 q17 _ (Tropic.Mag.plus _ _ _ _ q37 _ q76) q78 :); (Tropic.Mag.finish _ _ q79 :)
   exact Classical.byContradiction q80)

theorem sepBill_hasSt :
    HasSt (u.z.fare (std p) (u.z.sepBill (lip s) (std p)))
      (s.t * (2 * u.chip p * Real.log p.val)) := by
  convert (u.m_hasSt s).mul (HasSt.of_std (2 * u.chip p * Real.log p.val)) using 1
  rw [u.sepBill_eq]
  (suffices q0 : ∀ (capture : ℕ), @Eq ℝ (Int.cast (Nat.cast (Nat.cast (nat_lit 2) * Stamp.m s capture * chip u p)) * Real.log (Nat.cast p.val) / Nat.cast capture) (@HMul.hMul ℝ ℝ ℝ
     (@instHMul ℝ Real.instField.toDivisionRing.toMonoidWithZero.toMulOneClass.toMul) (Nat.cast (Stamp.m s capture) / Nat.cast capture) (2 * Nat.cast (chip u p) * Real.log (Nat.cast p.val))) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed ℝ
      have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let q6 := (z u).toParams
      let q7 := q6.n
      let q8 := Slot.m (lip s) q7
      let q9 := 2 * q8
      let q10 := q9 * std (chip u p)
      let q11 : (Hy ℤ) := hnatCast q10
      let q12 : (Hy ℝ) := hintCast q11
      let q13 := q12 * HPrime.log (std p)
      let q14 : (Hy ℝ) := hnatCast q7
      have q15 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q13 q14
      have q16 := @instMulHy._proof_1 ℝ Real.instMul q12 (HPrime.log (std p))
      have q17 := @instMulHy._proof_1 ℕ instMulNat q9 (std (chip u p))
      have q29 := @hnatCast._proof_1 ℝ Real.instNatCast (HPrime.nat (std p))
      let q40 : (Hy ℝ) := hnatCast q8
      let q41 := q40 / q14
      let q42 := std (2 * Nat.cast (chip u p) * Real.log (Nat.cast p.val))
      have q43 := @instMulHy._proof_1 ℝ Real.instField.toDivisionRing.toMonoidWithZero.toMulOneClass.toMul q41 q42
      have q44 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q40 q14
      have q56 := fun (q1 : ShelfModel.Stage) => have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ (Nat.cast 2)) :);
        have q30 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ (std p) _ (fun i => p) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Nat.Primes p) :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _
        (HPrime.nat._proof_1 (std p)) _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HPrime.nat (std p)) _ (fun i => p.val) (@Transfer.Prog.models_empty q1) q31 :); have q33 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q4 _ (HPrime.num (std p)) _ (fun i => Nat.cast p.val) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q29 _ q32) :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (HPrime.num
        (std p))) _ q33 :); have q54 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 u.d.n q2) => have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.m._proof_1 (lip s) q7) _ (@Transfer.Prog.models_push q1 _ _ _ _ q7 _ q2
        (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 _ s)) q3) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q8 _ (fun i => Stamp.m s
        (q2 i)) q18 q19 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 q8) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ (fun i => Nat.cast 2 * Stamp.m s (q2 i))
        (@Transfer.Prog.models_empty q1) q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (std (chip u p)) _ (fun i => chip u p) q22 (@Transfer.tr_std q1 ℕ (chip u p)) :); have q24 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ q10 _ (fun i => Nat.cast 2 * Stamp.m s (q2 i) * chip u p) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q17 _ q23) :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℤ instNatCastInt q10) _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q11 _ (fun i => Nat.cast (Nat.cast 2 * Stamp.m s (q2 i) * chip u p)) (@Transfer.Prog.models_empty q1) q25 :);
        have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast q11) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q12 _ (fun i => Int.cast (Nat.cast (Nat.cast 2 * Stamp.m s
        (q2 i) * chip u p))) (@Transfer.Prog.models_empty q1) q27 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (HPrime.log (std p)) _ (fun i => Real.log (Nat.cast p.val)) q28 q34 :);
        have q36 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q13 _ (fun i => Int.cast (Nat.cast (Nat.cast 2 * Stamp.m s (q2 i) * chip u p)) * Real.log (Nat.cast p.val)) (@Transfer.Prog.models_empty q1)
        (Transfer.Prog.rep_read _ _ _ _ _ q16 _ q35) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast q7) _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q14 _ (fun i => Nat.cast (q2 i)) q36 q38 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q8 _
        (fun i => Stamp.m s (q2 i)) (@Transfer.Prog.models_empty q1) q19 :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q8) _ q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q40 _
        (fun i => Nat.cast (Stamp.m s (q2 i))) (@Transfer.Prog.models_empty q1) q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q14 _ (fun i => Nat.cast (q2 i)) q47 q38 :); have q49 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q4 _ q41 _ (fun i => Nat.cast (Stamp.m s (q2 i)) / Nat.cast (q2 i)) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q44 _ q48) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q42 _
        (fun i => 2 * Nat.cast (chip u p) * Real.log (Nat.cast p.val)) q49 (@Transfer.tr_std q1 ℝ _) :); have q51 := (Transfer.tr_eq _ _ (Params.fare q6 (std p) q11) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q15 _ q39)
        (Transfer.Prog.rep_read _ _ _ _ _ q43 _ q50) :); have q53 := (Transfer.finish _ _ q51 (fun (q52 : ShelfModel.Sample) => q0 (q2 q52)) :); (Transfer.doneBase q1 _ q53 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q54 :)
      exact Transfer.doneClose _ _ q56); intro capture); push_cast; ring

theorem chip_le (h : ¬ Unram u.d.K p) :
    (u.chip p : ℝ) * Real.log p.val ≤ 2 * diffLog u.d.K p := by
  rw [←le_div_iff₀ (prime_log_pos p), chip, mul_div_assoc]
  have a : 1/2 ≤ diffLog u.d.K p / Real.log p.val := by
    rw [le_div_iff₀ (prime_log_pos p)]; linarith [u.ram_lb p h]
  generalize diffLog u.d.K p / Real.log p.val = x at *
  by_cases hx : x ≤ 1
  · have : ⌈x⌉₊ ≤ 1 := Nat.ceil_le.mpr (by simpa)
    exact le_trans (show (⌈x⌉₊ : ℝ) ≤ 1 by exact_mod_cast this) (by linarith)
  linarith [Nat.ceil_lt_add_one (show 0 ≤ x by linarith)]

theorem roll_sepBill (h : ¬ Unram u.d.K p) {w} (hw : s.ram u.d p < w) :
    (u.z.Y (lip s) (std p) .sep).rollIm (u.z.G.res (std w)) ≤
      (u.z.powY (lip s) (std p) .sep (u.z.sepBill (lip s) (std p))).range := by
  apply u.z.le_powY_range (u.lip_live s) (u.has p) u.z.valid_sep (by (set_option backward.isDefEq.respectTransparency false in
                                                                      let q2 := (z u).toSettings
                                                                      have q3 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                                      have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                      let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                      let q6 := Scale.v q2.r
                                                                      let q7 := Tropic.Step.one q5
                                                                      have q8 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.u) q6 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                                      have q9 := Tropic.Step.cmp_link q5 q6 q6 q7 (And.left q3) (Tropic.Step.cmp_z _ _ _ _ q8)
                                                                      have q10 := Tropic.spot_intro q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => q7) fun h => std w }) 0 q7 5 rfl rfl
                                                                      have q11 := Tropic.spot_intro q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => q7) fun h => std w }) 1 (std w) 5 rfl rfl
                                                                      have q14 := Tropic.checked q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => q7) fun h => std w }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 1))
                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 1))))) 5 rfl rfl
                                                                      have q16 := fun (q1 : ¬Scale.Mod q2.G (std w)) => have q12 := (Tropic.Step.cmp_z q5 (Scale.v q2.G) (std w) q7 q1 :); have q13 := (Tropic.Mag.weak _ _ _
                                                                        (Tropic.Step.two q5) _ _ q11 _ _ q10 (And.left (trop_std w)) q12 (Tropic.Mag.twoMark q5 (Scale.v q2.G)) :);
                                                                        have q15 := (Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ q11 q1 q9 _ q13 q14 :); (Tropic.Mag.finish _ _ q15 :)
                                                                      exact Classical.byContradiction q16))
  rw [lip_a]
  refine .of_le (hasSt_lt ((u.sepBill_hasSt s p).add (lip_flag s p (.inr rfl)))
    ((HasSt.of_std w).mul (HasSt.of_std s.a)) ?_).le
  rw [Stamp.ram, div_lt_iff₀ s.pos] at hw
  apply lt_of_le_of_lt _ hw
  rw [←mul_add]
  exact (mul_le_mul_of_nonneg_left
    (show _ ≤ 6 * diffLog u.d.K p by linarith [u.ram_lb p h, u.chip_le p h]) s.t_pos.le).trans
    (by apply le_of_eq; ring)

theorem range_changeY {w} (hw : s.ram u.d p < w) :
    (u.z.Y (lip s) (std p) .sep).rollIm (u.z.G.res (std w)) ≤
      (u.z.changeY (lip s) (std p) .canon .sep).range := by
  have a : _ = u.z.powY (lip s) (std p) .sep (u.z.sepBill (lip s) (std p)) :=
    u.z.changeY_fly (u.lip_live s) (u.has p) u.z.valid_sep u.z.valid_canon u.z.valid_sep
      (u.sub _ _ (.inl rfl)) (u.z.flies_to_sub (u.z.sub_sep _ _) (u.z.flies_twist ..))
  apply le_trans (b := (u.z.powY (lip s) (std p) .sep (u.z.sepBill (lip s) (std p))).range)
  · by_cases h : Unram u.d.K p
    · rw [u.sepBill_eq, chip, h.diffLog_eq, zero_div, Nat.ceil_zero,
        show 2 * (lip s).m u.z.n * std 0 = 0 by (suffices q0 : ∀ (capture : ℕ), @Eq ℕ (Nat.cast (nat_lit 2) * Stamp.m s capture * OfNat.ofNat (nat_lit 0)) (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) from (by
                                                    set_option backward.isDefEq.respectTransparency false in
                                                    have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                    let q5 := (z u).n
                                                    let q6 := Slot.m (lip s) q5
                                                    let q7 := 2 * q6
                                                    have q20 := fun (q1 : ShelfModel.Stage) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1)
                                                      (@Transfer.tr_std q1 ℕ (Nat.cast 2)) :); have q18 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 u.d.n q2) => have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.m._proof_1
                                                      (lip s) q5) _ (@Transfer.Prog.models_push q1 _ _ _ _ q5 _ q2 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 _ s)) q3) :);
                                                      have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q6 _ (fun i => Stamp.m s (q2 i)) q8 q9 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _
                                                      (@instMulHy._proof_1 ℕ instMulNat 2 q6) _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ (fun i => Nat.cast 2 * Stamp.m s (q2 i))
                                                      (@Transfer.Prog.models_empty q1) q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (std 0) _ (fun i => 0) q12 (@Transfer.tr_std q1 ℕ 0) :);
                                                      have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat q7 (std 0)) _ q13 :); have q15 := (Transfer.tr_eq _ _ _ _ _ _ q14 (@Transfer.tr_std q1 ℕ 0) :);
                                                      have q17 := (Transfer.finish _ _ q15 (fun (q16 : ShelfModel.Sample) => q0 (q2 q16)) :); (Transfer.doneBase q1 _ q17 :) :);
                                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q18 :)
                                                    exact Transfer.doneClose _ _ q20); intro capture); simp,
        u.z.powY_zero (u.lip_live s) (u.has p) u.z.valid_sep]
      intro _ x _
      simp [_root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relImage, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_rollIm, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_hull, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_roll, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_roll, _root_.OAI.NumberTheory.RankCircuits.HX.Descends.mem_push, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_join, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relPreimage, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_after, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_dom]
    exact u.roll_sepBill s p h hw
  rw [←a, Hom.range, Hom.image_comp]
  exact Hom.image_mono _ le_top

end OAI.NumberTheory.ShaFiniteness.Init.Play
