-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Dense.Marquee

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX Obj Dense
set_option synthInstance.maxSize 4096

namespace Params
variable (z : Params) {x y : ℝˢ}

/-- Approximate dyadic height x. -/
def cursor (x : ℝˢ) : ℕˢ := @Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℝ) × ℕ) (fun ρ => ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℕ) => @HPow.hPow ℕ ℕ ℕ _ 2 (@Nat.floor ℝ _ _ _ (@HDiv.hDiv ℝ ℝ ℝ _ ((delta% (delta% ρ.1).2) * Nat.cast
  (delta% ρ.2)) (@Real.log (@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) _ (by
                                (set_option backward.isDefEq.respectTransparency false in
                                 exact @Nat.instAtLeastTwoHAddOfNat _
                                   (@Nat.instNeZeroSucc 0))))))))) (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty x) (delta% z.toSettings.9)) (fixed ℕ) (by
                                (set_option backward.isDefEq.respectTransparency false in
                                 have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                 have q14 := fun (q1 : ShelfModel.Stage) => have q12 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 z.n q2) => have q10 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 x q4) =>
                                   have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q2 q6 q3 :);
                                   have q9 := (Transfer.Prog.fits _ (fun ρ => ℕ) ((fun ρ => 2 ^ ⌊ρ.1.2 * Nat.cast ρ.2 / Real.log 2⌋₊ : ((_ : (_ : PUnit.{1}) × ℝ) × ℕ → ℕ)) :) _ (fixed ℕ) _ q7 (@Transfer.tr_std q1 Type ℕ) :);
                                   (Transfer.doneBase q1 _ q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q12 :)
                                 exact Transfer.doneClose _ _ q14))

lemma cursor_pos (x) : 0 < z.cursor x := by (suffices q0 : ∀ (x : ℝ) (capture : ℕ), 0 < 2 ^ ⌊x * Nat.cast capture / Real.log 2⌋₊ from (by
                                                set_option backward.isDefEq.respectTransparency false in
                                                have q14 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                have q20 := fun (q7 : ShelfModel.Stage) => have q18 := (fun (q8 : ShelfModel.Sample → ℕ) (q9 : Rep q7 z.n q8) => have q16 := (fun (q10 : ShelfModel.Sample → ℝ) (q11 : Rep q7 x q10) =>
                                                  have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q10 (@Transfer.Prog.models_empty q7) q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                  (fixed ℕ) _ z.n _ q8 q12 q9 :); have q15 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => 2 ^ ⌊ρ.1.2 * Nat.cast ρ.2 / Real.log 2⌋₊) _ (fixed ℕ) _ q13 (@Transfer.tr_std q7 Type ℕ) :);
                                                  (Transfer.doneBase q7 _ q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 Type ℝ) q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 Type ℕ) q18 :)
                                                have q33 := fun (q1 : ShelfModel.Stage) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :);
                                                  have q31 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 x q2) => have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                                  have q29 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 z.n q4) => have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q4 q21 q5 :);
                                                  have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q20) _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (cursor z x) _ (fun i =>
                                                  2 ^ ⌊q2 i * Nat.cast (q4 i) / Real.log 2⌋₊) q6 q23 :); have q25 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q24 :); have q27 := (fun (q26 : ShelfModel.Sample) => q0 (q2 q26)
                                                  (q4 q26) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q25 q27) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q29 :) :);
                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q31 :)
                                                exact Transfer.doneClose _ _ q33); clear x; intro x capture); positivity

lemma cursor_one : z.cursor 1 = base z.n := by (suffices q0 : ∀ (capture : ℕ), 2 ^ ⌊1 * Nat.cast capture / Real.log 2⌋₊ = Nat.cast 2 ^ ⌊Nat.cast capture / Real.log 2⌋₊ from (by
                                                   set_option backward.isDefEq.respectTransparency false in
                                                   let q4 := z.n
                                                   have q10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                   have q18 := fun (q5 : ShelfModel.Stage) => have q16 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q5 q4 q6) => have q14 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : @Rep q5 (fixed ℝ)
                                                     (fun i => ℝ) 1 q8) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ q8 (@Transfer.Prog.models_empty q5) q9 :); have q12 := (Transfer.Prog.models_push _ (fun ρ =>
                                                     ℕ) (fixed ℕ) _ z.n _ q6 q11 q7 :); have q13 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => 2 ^ ⌊ρ.1.2 * Nat.cast ρ.2 / Real.log 2⌋₊) _ (fixed ℕ) _ q12 (@Transfer.tr_std q5 Type ℕ) :);
                                                     (Transfer.doneBase q5 _ q13 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5 Type ℝ) q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5 Type ℕ) q16 :)
                                                   have q20 := @instPowHy._proof_1 ℕ ℕ NPow.toPow 2 (logUnit q4)
                                                   have q30 := fun (q1 : ShelfModel.Stage) => have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1)
                                                     (@Transfer.tr_std q1 ℕ (Nat.cast 2)) :); have q28 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q18) _
                                                     (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q2 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ _)) q3) :);
                                                     have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _
                                                     (logUnit._proof_2 q4) _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (logUnit q4) _ (fun i => ⌊Nat.cast (q2 i) / Real.log 2⌋₊) q21 q23 :);
                                                     have q25 := (Transfer.tr_eq _ _ (cursor z 1) (base q4) _ _ q19 (Transfer.Prog.rep_read _ _ _ _ _ q20 _ q24) :); have q27 := (Transfer.finish _ _ q25 (fun (q26 : ShelfModel.Sample) => q0
                                                     (q2 q26)) :); (Transfer.doneBase q1 _ q27 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q28 :)
                                                   exact Transfer.doneClose _ _ q30); intro capture); simp

lemma cursor_error {x} (hx : 0 ≤ x) :
    x - 1/z.n ≤ z.logSize (z.cursor x) ∧ z.logSize (z.cursor x) ≤ x := by
  have n : 0 < (z.n:ℝˢ) := by (set_option backward.isDefEq.respectTransparency false in
                               let q2 : (Hy ℝ) := hnatCast z.n
                               have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                               let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                               have q5 := @Iff.mpr (0 < q2) (¬Tropic.Good q4 true true q2) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q2) (@Iff.mp _ _ (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q2) (@And.left _ _ (@Settings.on_n _)))
                               exact Classical.byContradiction (fun (q1 : ¬0 < q2) => q1 q5))
  (suffices q0 : ∀ {x : Real}, @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) x → ∀ (capture : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))
     (@Nat.cast Real Real.instNatCast capture) → And (@LE.le Real Real.instLE (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) x (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid))
     (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast capture))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log
     (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
     (@Nat.floor Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring Real Real.instRing Real.linearOrder Real.instFloorRing) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid))
     (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) x (@Nat.cast Real Real.instNatCast capture)) (Real.log (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast cursor._proof_1))))))))
     (@Nat.cast Real Real.instNatCast capture))) (@LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (Real.log (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat
     (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.floor Real Real.semiring Real.partialOrder
     (@FloorRing.toFloorSemiring Real Real.instRing Real.linearOrder Real.instFloorRing) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) x
     (@Nat.cast Real Real.instNatCast capture)) (Real.log (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast cursor._proof_1)))))))) (@Nat.cast Real Real.instNatCast capture)) x) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed ℝ
      let q15 : (Hy ℝ) := hnatCast z.n
      let q20 := 1 / q15
      have q22 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv 1 q15
      let q28 := cursor z x
      let q29 : (Hy ℝ) := hnatCast q28
      have q30 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (hlog q29) q15
      have q38 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q44 := fun (q31 : ShelfModel.Stage) => have q42 := (fun (q32 : ShelfModel.Sample → ℕ) (q33 : Rep q31 z.n q32) => have q40 := (fun (q34 : ShelfModel.Sample → ℝ) (q35 : Rep q31 x q34) => have q36 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q4 _ x _ q34 (@Transfer.Prog.models_empty q31) q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q32 q36 q33 :); have q39 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ =>
        2 ^ ⌊ρ.1.2 * Nat.cast ρ.2 / Real.log 2⌋₊) _ (fixed ℕ) _ q37 (@Transfer.tr_std q31 Type ℕ) :); (Transfer.doneBase q31 _ q39 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type ℝ) q40 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type ℕ) q42 :)
      have q66 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q64 := (fun (q2 : ShelfModel.Sample → ℝ)
        (q3 : Rep q1 x q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ x _ q2 q5 q3 :); have q7 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q6 :); have q63 := (fun (q8 : Reidx q1)
        (q9 : ∀ (i : ShelfModel.Sample), 0 ≤ q2 (q8.run i)) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q8.stage) (@Transfer.tr_std q8.stage ℝ 0) :); have q61 := (fun
        (q10 : ShelfModel.Sample → ℕ) (q11 : Rep q8.stage z.n q10) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q10 (@Transfer.Prog.models_empty q8.stage) q11 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast z.n) _ q13 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q15 _ (fun i => Nat.cast (q10 i)) q12 q14 :); have q17 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 < ρ.2) _ _ q16 :); have q60 := (fun (q18 : Reidx q8.stage) (q19 : ∀ (i : ShelfModel.Sample), @LT.lt ℝ _ 0 (Nat.cast (q10 (q18.run i)))) => have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ x _ (fun i => q2 (q8.run
        (q18.run i))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx q3 q8) q18) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q18.stage)
        (@Transfer.tr_std q18.stage ℝ 1) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q15 _ (fun i => Nat.cast (q10 (q18.run i))) q23 (@Transfer.Prog.rep_read _ _ _ _ _ q4 (@hnatCast._proof_1 ℝ Real.instNatCast z.n) _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q18.stage) (@Rep.reidx _ _ _ _ q10 q11 q18))) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q20 _ (fun i => 1 / Nat.cast (q10
        (q18.run i))) q21 (Transfer.Prog.rep_read _ _ _ _ _ q22 _ q24) :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℝ Real.instSub x q20) _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _
        (x - q20) _ (fun i => q2 (q8.run (q18.run i)) - 1 / Nat.cast (q10 (q18.run i))) (@Transfer.Prog.models_empty q18.stage) q26 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q44) _
        (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q21 (@Rep.reidx _ _ _ _ q10 q11 q18)) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q28 _ (fun i => 2 ^ ⌊q2 (q8.run (q18.run i)) * Nat.cast (q10
        (q18.run i)) / Real.log 2⌋₊) (@Transfer.Prog.models_empty q18.stage) q45 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q28) _ q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q4 _ q29 _ (fun i => Nat.cast (2 ^ ⌊q2 (q8.run (q18.run i)) * Nat.cast (q10 (q18.run i)) / Real.log 2⌋₊)) (@Transfer.Prog.models_empty q18.stage) q47 :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 q29) _ q48 :);
        have q50 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hlog q29) _ (fun i => Real.log (Nat.cast (2 ^ ⌊q2 (q8.run (q18.run i)) * Nat.cast (q10 (q18.run i)) / Real.log 2⌋₊))) (@Transfer.Prog.models_empty q18.stage) q49 :);
        have q51 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q15 _ (fun i => Nat.cast (q10 (q18.run i))) q50 (@Transfer.Prog.rep_read _ _ _ _ _ q4 (@hnatCast._proof_1 ℝ Real.instNatCast z.n) _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q18.stage) (@Rep.reidx _ _ _ _ q10 q11 q18))) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (logSize z q28) _ (fun i => Real.log (Nat.cast (2 ^ ⌊q2 (q8.run
        (q18.run i)) * Nat.cast (q10 (q18.run i)) / Real.log 2⌋₊)) / Nat.cast (q10 (q18.run i))) q27 (Transfer.Prog.rep_read _ _ _ _ _ q30 _ q51) :); have q53 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q52 :);
        have q54 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (logSize z q28) _ (fun i => Real.log (Nat.cast (2 ^ ⌊q2 (q8.run (q18.run i)) * Nat.cast (q10 (q18.run i)) / Real.log 2⌋₊)) / Nat.cast (q10 (q18.run i)))
        (@Transfer.Prog.models_empty q18.stage) (Transfer.Prog.rep_read _ _ _ _ _ q30 _ q51) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ x _ (fun i => q2 (q8.run (q18.run i))) q54 (Rep.reidx (Rep.reidx q3 q8) q18) :);
        have q56 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q55 :); have q58 := (fun (q57 : ShelfModel.Sample) => q0 (q9 (q18.run q57)) _ (q19 q57) :); have q59 := (Transfer.finish _ _
        (Transfer.tr_and _ _ _ _ q53 q56) q58 :); (Transfer.doneBase q18.stage _ q59 :) :); (Transfer.dischargeProof _ _ _ n _ q17 q60 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8.stage Type ℕ) q61 :) :);
        (Transfer.dischargeProof _ _ _ hx _ q7 q63 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q64 :)
      exact Transfer.doneClose _ _ q66); clear x hx n; intro x hx capture n)
  push_cast
  have p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.log_pow,le_div_iff₀ n,div_le_iff₀ n,sub_mul,div_mul_cancel₀ _ n.ne']
  refine ⟨?_,(le_div_iff₀ p).mp (Nat.floor_le (by positivity))⟩
  have h : ∀ a : ℝ, a < (⌊a/Real.log 2⌋₊ + 1 : ℝ)*Real.log 2 :=
    fun a => (div_lt_iff₀ p).mp (Nat.lt_floor_add_one _)
  have g : ∀ a : ℝ, a-1 ≤ (⌊a/Real.log 2⌋₊:ℝ)*Real.log 2 := by
    intro a
    linarith [h a,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  exact g _

lemma cursor_size (hx : 0 ≤ x) : z.logSize (z.cursor x) =ₐ[z.sharp.v] x := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := z.toSettings
   let q3 := Scale.v q2.sharp
   let q4 := logSize z (cursor z x)
   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
   let q8 : (Hy ℝ) := hnatCast q2.T
   let q9 := q8 ^ 4
   let q10 := Tropic.Step.one q7
   have q11 := @Iff.mp _ (¬Tropic.Cmp q7 q3 q8 q10) (@Iff.refl _) (@And.left _ _ (@Settings.bounds q2))
   have q13 := fun (q5 : Tropic.Good q7 false false q9) => have q12 := (@Iff.mp (Tropic.Good q7 false false q9) (Tropic.Good q7 false false q8) (Tropic.Step.pow_zero_link q7 q8 q9 3 rfl) q5 :); (Tropic.Step.cmp_z _ _ _ _ q11 q12 :)
   let q14 : (Hy ℝ) := hnatCast q2.n
   let q15 := Tropic.Op.inv q7 q14
   let q16 := q4 - x
   let q17 := x - 1 / q14
   let q18 := Tropic.Op.sub q7 q17 (hlog (hnatCast (cursor z x)) / q14)
   let q19 : (Tropic.Basis q7) := { base := 27, env := Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q9) fun h => q14) (Tropic.fork q7 2 (fun h => q10) (Tropic.fork q7 3 (fun h => q15) fun h => q16))) (Tropic.fork q7 7
     (Tropic.fork q7 5 (fun h => q8) (Tropic.fork q7 6 (fun h => x) fun h => hlog (hnatCast (cursor z x)) / q14)) (Tropic.fork q7 8 (fun h => 1 / q14) (Tropic.fork q7 9 (fun h => q17) fun h => q18))) }
   have q20 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q19 2 q10 27 rfl rfl)
   have q21 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q3 _ q20) 5
   have q22 := @Iff.mp _ (¬Tropic.Cmp q7 q3 q14 q9) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q2))
   have q23 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q7 q19 1 q14 27 rfl rfl) _ _ (Tropic.spot_intro q7 q19 3 q15 27 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q15) (Tropic.Step.cmp_z _ _ _ _ q22)
   have q24 := Tropic.Mag.ofUnit _ _ q3 _ (Tropic.Mag.negUnit _ _ _ q23)
   have q27 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.h) (Scale.v q2.G) q10) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))
   have q28 := Tropic.Step.cmp_link q7 q3 (Scale.v q2.G) q10 (@And.right _ _ (@And.right _ _ (@Settings.on_G q2))) (Tropic.Step.cmp_z _ _ _ _ q27)
   have q31 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q7 q19 5 q8 27 rfl rfl) _ _ (Tropic.spot_intro q7 q19 0 q9 27 rfl rfl) _ (@Eq.refl (NSA.Obj.El (fixed ℝ)) q9) (Tropic.Step.cmp_z _ _ _ _ q11)
   have q32 := Tropic.Mag.negUnit q7 q19 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 5)) 4) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))) q31
   have q34 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q7 q19 _ _ (@Tropic.spot_intro q7 q19 8 _ 27 rfl rfl) q15 _ (Tropic.spot_intro q7 q19 3 q15 27 rfl rfl) 1 1 (@Tropic.Op.scaleMul q7 q10 q15 _ 1 1 (@Tropic.Op.divRow q7 q10 q14)
     (@Tropic.Op.oneRow q7)))
   have q35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q19 q16 _ (Tropic.spot_intro q7 q19 4 q16 27 rfl rfl) x _ (@Tropic.spot_intro q7 q19 6 x 27 rfl rfl) _ _ (@Tropic.spot_intro q7 q19 7 _ 27 rfl rfl)
     (@Tropic.Op.subRow q7 _ x)) _ q34
   have q36 := Tropic.Lin.rzPlus _ _ _ q35 _ (@Tropic.Lin.rzPlus q7 q19 _ (@Tropic.Lin.radd q7 q19 q17 _ (@Tropic.spot_intro q7 q19 9 q17 27 rfl rfl) _ _ (@Tropic.spot_intro q7 q19 8 _ 27 rfl rfl) x _
     (@Tropic.spot_intro q7 q19 6 x 27 rfl rfl) (@Tropic.Op.subRow q7 x _)) _ (@Tropic.Lin.radd q7 q19 q18 _ (@Tropic.spot_intro q7 q19 10 q18 27 rfl rfl) _ _ (@Tropic.spot_intro q7 q19 7 _ 27 rfl rfl) q17 _
     (@Tropic.spot_intro q7 q19 9 q17 27 rfl rfl) (@Tropic.Op.subRow q7 q17 _)))
   have q38 := @Iff.mp (q17 ≤ q4) (Tropic.Good q7 true true q18) (@Tropic.Op.leSub q7 q17 _) (@And.left _ _ (@cursor_error z x hx))
   have q39 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q7 q19 10 q18 27 rfl rfl) q38
   have q51 := Tropic.Mag.ofUnit q7 q19 q3 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 5)) 4) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))))) q32
   have q53 := Tropic.checked q7 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 27 2)) 5) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.spot (Nat.pow 27 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 5)) 4) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))))) (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) 4) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))))))) 27 rfl rfl
   have q55 := fun (q1 : ¬AlmostEq q3 q4 x) => have q26 := (fun (q25 : ¬Tropic.Cmp q7 q3 q10 q16) => q1 (@Iff.mpr _ _ (@Iff.refl _) q25) :); have q29 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 2 q10 27 rfl rfl) _ _
     (Tropic.spot_intro q7 q19 4 q16 27 rfl rfl) (Classical.byContradiction q26) q28 (Tropic.Mag.rootMark q7 q3) :); have q30 := (Tropic.Mag.plus _ _ _ _ q21 _ (Tropic.Mag.plus _ _ _ _ q24 _ q29) :); have q45 := (fun
     (q42 : Tropic.Good q7 true false q16) => have q43 := (Tropic.Step.sign_zero _ _ q42 (@Iff.mp _ _ (@Tropic.Op.leSub q7 _ x) (@And.right _ _ (@cursor_error z x hx))) :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q26) q28 q43 :) :); have q47 := (fun (q33 : ¬Tropic.Cmp q7 (Tropic.Step.two q7) q16 q15) => have q37 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q19 3 q15 27 rfl rfl) q33 :);
     have q40 := (Tropic.Lin.plus q7 q19 true q16 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))) q37 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))) q39 :); have q41 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q16 _ q36) _ q40 :); (Tropic.Lin.finish q7 q19 true q16 false (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.spot_intro q7 q19 4 q16 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 27 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 3)) 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 8)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9)))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))))) q41 0 (@Tropic.checked q7 q19 _ 27 rfl rfl) q45 :) :); have q48 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q26) q28 :); have q49 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 4 q16 27 rfl rfl) _ _ (Tropic.spot_intro q7 q19 3 q15 27 rfl rfl) (Classical.byContradiction q47) q48
     (Tropic.Mag.twoMark q7 q3) :); have q50 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 q19 q3 _ (@Tropic.Mag.strong q7 q19 q3 q3 q10 _ (Tropic.spot_intro q7 q19 2 q10 27 rfl rfl) q8 _
     (Tropic.spot_intro q7 q19 5 q8 27 rfl rfl) q11 q28) 4) _ q49 :); have q52 := (Tropic.Mag.plus _ _ _ _ q30 _ (Tropic.Mag.plus _ _ _ _ q51 _ q50) :); have q54 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q7 q19 0 q9 27 rfl rfl) _ _ (Tropic.spot_intro q7 q19 1 q14 27 rfl rfl) q22 q13 _ q52 q53 :); (Tropic.Mag.finish _ _ q54 :)
   exact Classical.byContradiction q55)

lemma base_pos : 0 < base z.n := by rw [← cursor_one]; exact z.cursor_pos _

lemma base_size : z.logSize (base z.n) =ₐ[z.sharp.v] 1 := by
  rw [← cursor_one]; exact z.cursor_size zero_le_one

lemma base_pow_le (i : ℕˢ) : z.logSize (base z.n ^ i) ≤ i := by
  have a : z.logSize (base z.n) ≤ 1 := by rw [← cursor_one]; exact (z.cursor_error zero_le_one).2
  have e : z.logSize (base z.n ^ i) = i * z.logSize (base z.n) := by
    (suffices q0 : ∀ (capture i : ℕ), Real.log (Nat.cast ((Nat.cast 2 ^ ⌊Nat.cast capture / Real.log 2⌋₊) ^ i)) / Nat.cast capture = Nat.cast i * (Real.log (Nat.cast (Nat.cast 2 ^ ⌊Nat.cast capture / Real.log 2⌋₊)) / Nat.cast capture) from
       (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := z.n
        let q7 := base q4
        let q8 := q7 ^ i
        let q9 : (Hy ℝ) := hnatCast q8
        let q10 := hlog q9
        let q11 : (Hy ℝ) := hnatCast q4
        have q12 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q10 q11
        have q13 := @instPowHy._proof_1 ℕ ℕ NPow.toPow 2 (logUnit q4)
        let q23 := fixed ℝ
        have q29 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast i) (logSize z q7)
        let q33 : (Hy ℝ) := hnatCast q7
        have q34 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (hlog q33) q11
        have q49 := fun (q1 : ShelfModel.Stage) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ (Nat.cast 2)) :); have q47 := (fun
          (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _
          (logUnit._proof_2 q4) _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (logUnit q4) _ (fun i => ⌊Nat.cast (q2 i) / Real.log 2⌋₊) q14 q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ q7 _ (fun i => Nat.cast 2 ^ ⌊Nat.cast (q2 i) / Real.log 2⌋₊) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q13 _ q17) :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _
          (@hnatCast._proof_1 ℝ Real.instNatCast q4) _ q15 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q7) _ q18 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q23 _ q33 _ (fun i =>
          Nat.cast (Nat.cast 2 ^ ⌊Nat.cast (q2 i) / Real.log 2⌋₊)) (@Transfer.Prog.models_empty q1) q35 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 q33) _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q23 _ (hlog q33) _ (fun i => Real.log (Nat.cast (Nat.cast 2 ^ ⌊Nat.cast (q2 i) / Real.log 2⌋₊))) (@Transfer.Prog.models_empty q1) q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q23 _ q11 _ (fun i => Nat.cast
          (q2 i)) q38 q27 :); have q45 := (fun (q5 : ShelfModel.Sample → ℕ) (q6 : Rep q1 i q5) => have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q5 q18 q6 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instPowHy._proof_1 ℕ ℕ NPow.toPow q7 i) _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q8 _ (fun i => (Nat.cast 2 ^ ⌊Nat.cast (q2 i) / Real.log 2⌋₊) ^ q5 i) (@Transfer.Prog.models_empty q1) q20 :);
          have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q8) _ q21 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q23 _ q9 _ (fun i => Nat.cast ((Nat.cast 2 ^ ⌊Nat.cast
          (q2 i) / Real.log 2⌋₊) ^ q5 i)) (@Transfer.Prog.models_empty q1) q22 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 q9) _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q23 _ q10 _ (fun i =>
          Real.log (Nat.cast ((Nat.cast 2 ^ ⌊Nat.cast (q2 i) / Real.log 2⌋₊) ^ q5 i))) (@Transfer.Prog.models_empty q1) q25 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q23 _ q11 _ (fun i => Nat.cast (q2 i)) q26 q27 :);
          have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast i) _ q30 :);
          have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q23 _ (hnatCast i) _ (fun i => Nat.cast (q5 i)) (@Transfer.Prog.models_empty q1) q31 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q23 _ (logSize z q7) _ (fun i =>
          Real.log (Nat.cast (Nat.cast 2 ^ ⌊Nat.cast (q2 i) / Real.log 2⌋₊)) / Nat.cast (q2 i)) q32 (Transfer.Prog.rep_read _ _ _ _ _ q34 _ q39) :); have q41 := (Transfer.tr_eq _ _ (logSize z q8) _ _ _
          (Transfer.Prog.rep_read _ _ _ _ _ q12 _ q28) (Transfer.Prog.rep_read _ _ _ _ _ q29 _ q40) :); have q43 := (fun (q42 : ShelfModel.Sample) => q0 (q2 q42) (q5 q42) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q41 q43) :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q47 :)
        exact Transfer.doneClose _ _ q49); clear i; intro capture i); rw [Nat.cast_pow,Real.log_pow]; ring
  rw [e]
  exact mul_le_of_le_one_right (by (set_option backward.isDefEq.respectTransparency false in
                                    have q2 := fun (q1 : @Not (@LE.le (NSA.Obj.El (fixed ℝ)) _ 0 (hnatCast i))) => q1 (trop_hnatCast i)
                                    exact Classical.byContradiction q2)) a

set_option maxHeartbeats 4000000 in
/-- Exact multiplicative complement to `cursor x`. -/
lemma heel (hx : 0 ≤ x) (hy : x ≤ 1) :
    ∃ a, a * z.cursor x = base z.n ∧ z.logSize a =ₐ[z.sharp.v] 1-x := by
  obtain ⟨a,e⟩ : ∃ a, a * z.cursor x = base z.n := by
    rw [← z.cursor_one]
    (suffices q0 : ∀ {x : ℝ}, x ≤ 1 → ∀ (capture : ℕ), ∃ a, a * 2 ^ ⌊x * Nat.cast capture / Real.log 2⌋₊ = 2 ^ ⌊1 * Nat.cast capture / Real.log 2⌋₊ from (by
        set_option backward.isDefEq.respectTransparency false in
        have q24 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        have q30 := fun (q17 : ShelfModel.Stage) => have q28 := (fun (q18 : ShelfModel.Sample → ℕ) (q19 : Rep q17 z.n q18) => have q26 := (fun (q20 : ShelfModel.Sample → ℝ) (q21 : Rep q17 x q20) => have q22 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) (fixed ℝ) _ x _ q20 (@Transfer.Prog.models_empty q17) q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q18 q22 q19 :); have q25 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ =>
          2 ^ ⌊ρ.1.2 * Nat.cast ρ.2 / Real.log 2⌋₊) _ (fixed ℕ) _ q23 (@Transfer.tr_std q17 Type ℕ) :); (Transfer.doneBase q17 _ q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17 Type ℝ) q26 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17 Type ℕ) q28 :)
        have q47 := fun (q35 : ShelfModel.Stage) => have q45 := (fun (q36 : ShelfModel.Sample → ℕ) (q37 : Rep q35 z.n q36) => have q43 := (fun (q38 : ShelfModel.Sample → ℝ) (q39 : @Rep q35 (fixed ℝ) (fun i => ℝ) 1 q38) =>
          have q40 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ q38 (@Transfer.Prog.models_empty q35) q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q36 q40 q37 :);
          have q42 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => 2 ^ ⌊ρ.1.2 * Nat.cast ρ.2 / Real.log 2⌋₊) _ (fixed ℕ) _ q41 (@Transfer.tr_std q35 Type ℕ) :); (Transfer.doneBase q35 _ q42 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q35 Type ℝ) q43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q35 Type ℕ) q45 :)
        have q60 := fun (q1 : ShelfModel.Stage) => have q58 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) q4 (@Transfer.tr_std q1 ℝ 1) :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q5 :); have q57 := (fun (q7 : Reidx q1)
          (q8 : ∀ (i : ShelfModel.Sample), q2 (q7.run i) ≤ 1) => have q55 := (fun (q9 : ShelfModel.Sample → ℕ) (q10 : Rep q7.stage z.n q9) => have q50 := (fun (q11 : NSA.Obj.El (fixed ℕ)) (q12 : Reidx q7.stage) (q13 : ShelfModel.Sample → ℕ)
          (q14 : Rep q12.stage q11 q13) => have q15 := (@instMulHy._proof_1 ℕ instMulNat q11 (cursor z x) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q11 _ q13 (@Transfer.Prog.models_empty q12.stage) q14 :);
          have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ (fun i => q2 (q7.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q7) q12) :); have q32 := (Transfer.Prog.models_push _
          (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q9 (q12.run i)) q31 (Rep.reidx q10 q12) :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q30) _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ (cursor z x) _ (fun i => 2 ^ ⌊q2 (q7.run (q12.run i)) * Nat.cast (q9 (q12.run i)) / Real.log 2⌋₊) q16 q33 :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q47) _
          (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q12.stage) (@Transfer.tr_std _ ℝ _)) (Rep.reidx q10 q12)) :); (Transfer.tr_eq _ _ _ (cursor z 1) _ _
          (Transfer.Prog.rep_read _ _ _ _ _ q15 _ q34) q48 :) :); have q51 := (@Transfer.tr_ex q7.stage (fixed ℕ) (fun i => ℕ) (fun a => a * cursor z x = cursor z 1) (fun i a => a * 2 ^ ⌊q2 (q7.run i) * Nat.cast
          (q9 i) / Real.log 2⌋₊ = 2 ^ ⌊1 * Nat.cast (q9 i) / Real.log 2⌋₊) (@Transfer.tr_std q7.stage Type ℕ) q50 :); have q53 := (fun (q52 : ShelfModel.Sample) => q0 (q8 q52) (q9 q52) :); (Transfer.doneBase q7.stage _
          (Transfer.finish _ _ q51 q53) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage Type ℕ) q55 :) :); (Transfer.dischargeProof _ _ _ hy _ q6 q57 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q58 :)
        exact Transfer.doneClose _ _ q60); clear x heel hx hy; intro x hy capture)
    obtain ⟨a,e⟩ := pow_dvd_pow (2:ℕ) (Nat.floor_mono
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hy (Nat.cast_nonneg _))
        (Real.log_nonneg (by norm_num : (1:ℝ)≤2))))
    exact ⟨a,(mul_comm ..).trans e.symm⟩
  refine ⟨a,e,?_⟩

  have h : z.logSize a + z.logSize (z.cursor x) = z.logSize (base z.n) := by
    have p := z.base_pos
    rw [← e] at p ⊢
    (suffices q0 : ∀ (a : ℕ) {x : ℝ} (capture : ℕ), 0 < a * 2 ^ ⌊x * Nat.cast capture / Real.log 2⌋₊ → Real.log (Nat.cast a) / Nat.cast capture + Real.log (Nat.cast (2 ^ ⌊x * Nat.cast capture / Real.log 2⌋₊)) / Nat.cast capture = Real.log
       (Nat.cast (a * 2 ^ ⌊x * Nat.cast capture / Real.log 2⌋₊)) / Nat.cast capture from (by
        set_option backward.isDefEq.respectTransparency false in
        let q6 := fixed ℝ
        let q10 := cursor z x
        have q19 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        have q25 := fun (q12 : ShelfModel.Stage) => have q23 := (fun (q13 : ShelfModel.Sample → ℕ) (q14 : Rep q12 z.n q13) => have q21 := (fun (q15 : ShelfModel.Sample → ℝ) (q16 : Rep q12 x q15) => have q17 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) q6 _ x _ q15 (@Transfer.Prog.models_empty q12) q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q13 q17 q14 :); have q20 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ =>
          2 ^ ⌊ρ.1.2 * Nat.cast ρ.2 / Real.log 2⌋₊) _ (fixed ℕ) _ q18 (@Transfer.tr_std q12 Type ℕ) :); (Transfer.doneBase q12 _ q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 Type ℝ) q21 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 Type ℕ) q23 :)
        let q31 := a * q10
        have q36 := @instAddHy._proof_1 ℝ Real.instAdd (logSize z a) (logSize z q10)
        let q37 : (Hy ℝ) := hnatCast z.n
        have q38 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (hlog (hnatCast a)) q37
        let q48 : (Hy ℝ) := hnatCast q10
        have q49 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (hlog q48) q37
        let q60 : (Hy ℝ) := hnatCast q31
        have q61 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (hlog q60) q37
        have q78 := fun (q1 : ShelfModel.Stage) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :); have q76 := (fun
          (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 a q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ a _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q74 := (fun (q4 : ShelfModel.Sample → ℝ)
          (q5 : Rep q1 x q4) => have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ x _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q72 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q1 z.n q7) =>
          have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q7 q26 q8 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q25) _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ q10 _ (fun i => 2 ^ ⌊q4 i * Nat.cast (q7 i) / Real.log 2⌋₊) q11 q28 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat a q10) _ q29 :); have q32 := (Transfer.Prog.models_push _
          (fun ρ => ℕ) (fixed ℕ) _ q31 _ (fun i => q2 i * 2 ^ ⌊q4 i * Nat.cast (q7 i) / Real.log 2⌋₊) q9 q30 :); have q33 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q32 :); have q71 := (fun (q34 : Reidx q1)
          (q35 : ∀ (i : ShelfModel.Sample), 0 < q2 (q34.run i) * 2 ^ ⌊q4 (q34.run i) * Nat.cast (q7 (q34.run i)) / Real.log 2⌋₊) => have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ a _ (fun i => q2 (q34.run i))
          (@Transfer.Prog.models_empty q34.stage) (Rep.reidx q3 q34) :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast a) _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _
          (hnatCast a) _ (fun i => Nat.cast (q2 (q34.run i))) (@Transfer.Prog.models_empty q34.stage) q40 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (hnatCast a)) _ q41 :); have q43 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) q6 _ (hlog (hnatCast a)) _ (fun i => Real.log (Nat.cast (q2 (q34.run i)))) (@Transfer.Prog.models_empty q34.stage) q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q7
          (q34.run i)) (@Transfer.Prog.models_empty q34.stage) (Rep.reidx q8 q34) :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast z.n) _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q6 _ q37 _ (fun i => Nat.cast (q7 (q34.run i))) q43 q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (logSize z a) _ (fun i => Real.log (Nat.cast (q2 (q34.run i))) / Nat.cast (q7 (q34.run i)))
          (@Transfer.Prog.models_empty q34.stage) (Transfer.Prog.rep_read _ _ _ _ _ q38 _ q46) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ x _ (fun i => q4 (q34.run i)) (@Transfer.Prog.models_empty q34.stage)
          (Rep.reidx q5 q34) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q7 (q34.run i)) q50 (Rep.reidx q8 q34) :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q25) _ q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q10 _ (fun i => 2 ^ ⌊q4 (q34.run i) * Nat.cast (q7 (q34.run i)) / Real.log 2⌋₊)
          (@Transfer.Prog.models_empty q34.stage) q52 :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q10) _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q48 _ (fun i =>
          Nat.cast (2 ^ ⌊q4 (q34.run i) * Nat.cast (q7 (q34.run i)) / Real.log 2⌋₊)) (@Transfer.Prog.models_empty q34.stage) q54 :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 q48) _ q55 :);
          have q57 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (hlog q48) _ (fun i => Real.log (Nat.cast (2 ^ ⌊q4 (q34.run i) * Nat.cast (q7 (q34.run i)) / Real.log 2⌋₊))) (@Transfer.Prog.models_empty q34.stage) q56 :);
          have q58 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q37 _ (fun i => Nat.cast (q7 (q34.run i))) q57 q45 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (logSize z q10) _ (fun i => Real.log (Nat.cast (2 ^ ⌊q4
          (q34.run i) * Nat.cast (q7 (q34.run i)) / Real.log 2⌋₊)) / Nat.cast (q7 (q34.run i))) q47 (Transfer.Prog.rep_read _ _ _ _ _ q49 _ q58) :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q31) _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q31 _ _ (@Transfer.Prog.models_empty q34.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat a q10) _
          (@Transfer.Prog.models_push _ _ _ _ _ q10 _ _ q39 q52))) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q60 _ (fun i => Nat.cast (q2 (q34.run i) * 2 ^ ⌊q4 (q34.run i) * Nat.cast (q7 (q34.run i)) / Real.log 2⌋₊))
          (@Transfer.Prog.models_empty q34.stage) q62 :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 q60) _ q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (hlog q60) _ (fun i => Real.log (Nat.cast (q2
          (q34.run i) * 2 ^ ⌊q4 (q34.run i) * Nat.cast (q7 (q34.run i)) / Real.log 2⌋₊))) (@Transfer.Prog.models_empty q34.stage) q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q37 _ (fun i => Nat.cast (q7
          (q34.run i))) q65 q45 :); have q67 := (Transfer.tr_eq _ _ _ (logSize z q31) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q36 _ q59) (Transfer.Prog.rep_read _ _ _ _ _ q61 _ q66) :); have q69 := (fun (q68 : ShelfModel.Sample) => q0 _ _
          (q35 q68) :); (Transfer.doneBase q34.stage _ (Transfer.finish _ _ q67 q69) :) :); (Transfer.dischargeProof _ _ _ p _ q33 q71 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q72 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q74 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q76 :)
        exact Transfer.doneClose _ _ q78); clear x heel hx hy a e p; intro a x capture p)
    have aa := Nat.pos_of_mul_pos_left p; have bb := Nat.pos_of_mul_pos_right p
    rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity),add_div]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := z.toSettings
   let q3 := Scale.v q2.sharp
   let q4 := 1 - x
   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
   let q8 := Tropic.Step.two q7
   let q9 := logSize z a - q4
   let q10 := logSize z (cursor z x) - x
   let q11 := Tropic.Step.one q7
   let q12 := hlog (hnatCast a) / hnatCast q2.n
   let q13 := base q2.n
   let q14 := logSize z q13 - 1
   let q15 := hlog (hnatCast q13) / hnatCast q2.n
   let q16 := logSize z a + logSize z (cursor z x)
   let q17 := Tropic.Op.sub q7 q16 q15
   let q18 : (Tropic.Basis q7) := { base := 23, env := Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q10) fun h => q11) (Tropic.fork q7 2 (fun h => q9) (Tropic.fork q7 3 (fun h => q4) fun h => x))) (Tropic.fork q7 7
     (Tropic.fork q7 5 (fun h => q12) (Tropic.fork q7 6 (fun h => q14) fun h => q15)) (Tropic.fork q7 8 (fun h => hlog (hnatCast (cursor z x)) / hnatCast q2.n) (Tropic.fork q7 9 (fun h => q16) fun h => q17))) }
   have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q18 2 q9 23 rfl rfl) _ _ (Tropic.spot_intro q7 q18 3 q4 23 rfl rfl) _ _ (Tropic.spot_intro q7 q18 5 q12 23 rfl rfl) (Tropic.Op.subRow q7 q12 q4)
   have q20 := Tropic.Lin.radd q7 q18 q14 (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.spot_intro q7 q18 6 q14 23 rfl rfl) q11 (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.spot_intro q7 q18 1 q11 23 rfl rfl) q15 (Tropic.Pack.spot (Nat.pow 23 7))
     (Tropic.spot_intro q7 q18 7 q15 23 rfl rfl) (Tropic.Op.subRow q7 q15 q11)
   have q21 := Tropic.Lin.rzNeg q7 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) q20
   have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 _ _ (@Tropic.Lin.radd q7 _ q4 _ (@Tropic.spot_intro q7 _ 3 q4 23 rfl rfl) x _ (@Tropic.spot_intro q7 _ 4 x 23 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 1 _ 23 rfl rfl)
     (@Tropic.Op.subRow q7 _ x))) _ (Tropic.Lin.rzPlus _ _ _ q19 _ q21)
   have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q18 q12 _ (Tropic.spot_intro q7 q18 5 q12 23 rfl rfl) _ _ (@Tropic.spot_intro q7 q18 8 _ 23 rfl rfl) q16 _ (@Tropic.spot_intro q7 q18 9 q16 23 rfl rfl) rfl) _
     (@Tropic.Lin.rzNeg q7 q18 _ (@Tropic.Lin.radd q7 q18 q17 _ (@Tropic.spot_intro q7 q18 10 q17 23 rfl rfl) q15 _ (Tropic.spot_intro q7 q18 7 q15 23 rfl rfl) q16 _ (@Tropic.spot_intro q7 q18 9 q16 23 rfl rfl)
     (@Tropic.Op.subRow q7 q16 q15)))
   have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q18 q10 _ (@Tropic.spot_intro q7 q18 0 q10 23 rfl rfl) x _ (@Tropic.spot_intro q7 q18 4 x 23 rfl rfl) _ _ (@Tropic.spot_intro q7 q18 8 _ 23 rfl rfl)
     (@Tropic.Op.subRow q7 _ x)) _ q23
   have q25 := Tropic.Lin.ofZero _ _ false q9 _ (Tropic.Lin.rzPlus _ _ _ q22 _ q24)
   have q29 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.h) (Scale.v q2.G) q11) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))
   have q30 := Tropic.Step.cmp_link q7 q3 (Scale.v q2.G) q11 (@And.right _ _ (@And.right _ _ (@Settings.on_G q2))) (Tropic.Step.cmp_z _ _ _ _ q29)
   have q37 := @Iff.mp (q16 = logSize z q13) (Tropic.Good q7 false false q17) (Tropic.Op.eqSub q7 q16 q15) h
   have q38 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q7 q18 10 q17 23 rfl rfl) q37
   have q43 := @Iff.mp _ (¬Tropic.Cmp q7 q3 q11 q10) (@Iff.refl _) (cursor_size z hx)
   have q46 := Tropic.checked q7 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))))) 23 rfl rfl
   have q48 := fun (q1 : ¬AlmostEq q3 (logSize z a) q4) => have q28 := (fun (q27 : ¬Tropic.Cmp q7 q3 q11 q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q27) :); have q31 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q28) q30 :);
     have q33 := (fun (q26 : Tropic.Cmp q7 q8 q9 q14) => have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q18 6 q14 23 rfl rfl) _ _ (Tropic.spot_intro q7 q18 1 q11 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@base_size z))
     (Tropic.Step.cmp_link _ _ _ _ q26 q31) _ (@Tropic.Mag.plus q7 q18 q3 _ (@Tropic.Mag.weak q7 q18 q3 q3 q11 _ (Tropic.spot_intro q7 q18 1 q11 23 rfl rfl) q9 _ (Tropic.spot_intro q7 q18 2 q9 23 rfl rfl) (Classical.byContradiction q28) q30
     (@Tropic.Mag.rootMark q7 q3)) _ (@Tropic.Mag.weak q7 q18 q3 q8 q9 _ (Tropic.spot_intro q7 q18 2 q9 23 rfl rfl) q14 _ (Tropic.spot_intro q7 q18 6 q14 23 rfl rfl) q26 q31 (@Tropic.Mag.twoMark q7 q3)))
     (@Tropic.checked q7 q18 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q32 :) :); have q34 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q18 6 q14 23 rfl rfl) q33 :); have q35 := (Tropic.Lin.plus _ _ _ _ _ q25
     (Tropic.Pack.spot (Nat.pow 23 6)) q34 :); have q41 := (fun (q5 : ¬Tropic.Cmp q7 q8 q9 q10) => have q36 := (Tropic.Lin.ofSmall q7 q18 false q9 true q10 (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.spot_intro q7 q18 0 q10 23 rfl rfl) q5 :);
     have q39 := (Tropic.Lin.plus q7 q18 false q9 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) q36 (Tropic.Pack.spot (Nat.pow 23 10)) q38 :); (Tropic.Lin.finish q7 q18 false q9 false (Tropic.Pack.spot (Nat.pow 23 2))
     (@Tropic.spot_intro q7 _ 2 q9 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot
     (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5))
     (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 9)))))))) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Lin.plus _ _ _ _ _ q35 _ q39) 0
     (@Tropic.checked q7 q18 _ 23 rfl rfl) q31 :) :); have q42 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q41) q31 :); have q44 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q18 1 q11 23 rfl rfl) _ _
     (Tropic.spot_intro q7 q18 2 q9 23 rfl rfl) (Classical.byContradiction q28) q30 (Tropic.Mag.rootMark q7 q3) :); have q45 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q18 2 q9 23 rfl rfl) _ _
     (Tropic.spot_intro q7 q18 0 q10 23 rfl rfl) (Classical.byContradiction q41) q31 (Tropic.Mag.twoMark q7 q3) :); have q47 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q18 0 q10 23 rfl rfl) _ _
     (Tropic.spot_intro q7 q18 1 q11 23 rfl rfl) q43 q42 _ (Tropic.Mag.plus _ _ _ _ q44 _ q45) q46 :); (Tropic.Mag.finish _ _ q47 :)
   exact Classical.byContradiction q48)

set_option maxHeartbeats 4000000 in
lemma pass_nat {x y} (hx : z.Width x) (hy : z.Width y) {i}
    (h : x + z.logSize i ≤ₐ[z.sharp.v] y) : z.Pass x y (z.natMat i) :=
  ⟨hx,hy,z.ok_natMat _,by (set_option backward.isDefEq.respectTransparency false in
                           let q2 := z.toSettings
                           let q3 := Scale.v q2.sharp
                           let q4 := ht z (natMat z i)
                           let q5 := x + q4
                           have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                           let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                           let q9 := max (q5 - y) 0
                           let q10 := Tropic.Step.zero q8
                           let q11 := Tropic.Op.sub q8 q9 q10
                           let q12 := x + logSize z i
                           let q13 := q12 - y
                           let q14 := max q13 0
                           let q15 := Tropic.Step.one q8
                           let q16 := Tropic.Op.sub q8 q4 (hlog (hnatCast i) / hnatCast q2.n)
                           let q17 : (Tropic.Basis q8) := { base := 31, env := Tropic.fork q8 7 (Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q14) fun h => q15) (Tropic.fork q8 2 (fun h => q9) fun h => q11))
                                                              (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => x) fun h => q4) (Tropic.fork q8 6 (fun h => q5) fun h => q5 - y))) (Tropic.fork q8 11 (Tropic.fork q8 9 (Tropic.fork q8 8 (fun h =>
                             y) fun h => Tropic.Op.sub q8 q9 (q5 - y)) (Tropic.fork q8 10 (fun h => q10) fun h => hlog (hnatCast i) / hnatCast q2.n)) (Tropic.fork q8 13 (Tropic.fork q8 12 (fun h => q12) fun h => q13) (Tropic.fork q8 14
                             (fun h => Tropic.Op.sub q8 q14 q13) fun h => q16))) }
                           have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q17 4 x 31 rfl rfl) _ _ (Tropic.spot_intro q8 q17 5 q4 31 rfl rfl) _ _ (Tropic.spot_intro q8 q17 6 q5 31 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q5)
                           have q19 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q8 q17 _ _ (@Tropic.spot_intro q8 q17 7 _ 31 rfl rfl) y _ (@Tropic.spot_intro q8 q17 8 y 31 rfl rfl) q5 _ (Tropic.spot_intro q8 q17 6 q5 31 rfl rfl)
                             (@Tropic.Op.subRow q8 q5 y))
                           have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q17 _ _ (@Tropic.spot_intro q8 q17 9 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q8 q17 7 _ 31 rfl rfl) q9 _ (@Tropic.spot_intro q8 q17 2 q9 31 rfl rfl)
                             (@Tropic.Op.subRow q8 q9 _)) _ (@Tropic.Lin.rzNeg q8 q17 _ (@Tropic.Lin.radd q8 q17 q11 _ (@Tropic.spot_intro q8 q17 3 q11 31 rfl rfl) q10 _ (@Tropic.spot_intro q8 q17 10 q10 31 rfl rfl) q9 _
                             (@Tropic.spot_intro q8 q17 2 q9 31 rfl rfl) (@Tropic.Op.subRow q8 q9 q10)))
                           have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q18 _ q19) _ q20
                           have q22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q17 13 q13 31 rfl rfl) _ _ (Tropic.spot_intro q8 q17 8 y 31 rfl rfl) _ _ (Tropic.spot_intro q8 q17 12 q12 31 rfl rfl) (Tropic.Op.subRow q8 q12 y)
                           have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q17 _ (@Tropic.Lin.radd q8 q17 x _ (Tropic.spot_intro q8 q17 4 x 31 rfl rfl) _ _ (@Tropic.spot_intro q8 q17 11 _ 31 rfl rfl) q12 _
                             (@Tropic.spot_intro q8 q17 12 q12 31 rfl rfl) rfl)) _ q22
                           have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q17 _ (@Tropic.Lin.radd q8 q17 _ _ (@Tropic.spot_intro q8 q17 14 _ 31 rfl rfl) q13 _ (Tropic.spot_intro q8 q17 13 q13 31 rfl rfl) q14 _
                             (@Tropic.spot_intro q8 q17 0 q14 31 rfl rfl) (@Tropic.Op.subRow q8 q14 q13))) _ (@Tropic.Lin.radd q8 q17 q16 _ (@Tropic.spot_intro q8 q17 15 q16 31 rfl rfl) _ _ (@Tropic.spot_intro q8 q17 11 _ 31 rfl rfl) q4 _
                             (Tropic.spot_intro q8 q17 5 q4 31 rfl rfl) (@Tropic.Op.subRow q8 q4 _))
                           have q25 := Tropic.Lin.rzPlus _ _ _ q21 _ (Tropic.Lin.rzPlus _ _ _ q23 _ q24)
                           have q26 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q10)
                           have q27 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q8 q17 10 q10 31 rfl rfl) q26
                           have q29 := Tropic.Lin.ofZero _ _ false q9 _ (@Tropic.Lin.rzNeg q8 q17 _ (@Tropic.Lin.radd q8 q17 q11 _ (@Tropic.spot_intro q8 q17 3 q11 31 rfl rfl) q10 _ (Tropic.spot_intro q8 q17 10 q10 31 rfl rfl) q9 _
                             (Tropic.spot_intro q8 q17 2 q9 31 rfl rfl) (@Tropic.Op.subRow q8 q9 q10)))
                           have q30 := Tropic.Lin.ofGood _ _ false q9 false _ _ (Tropic.spot_intro q8 q17 10 q10 31 rfl rfl) rfl
                           have q35 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q2.u) q2.bar q15) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                           have q36 := Tropic.Step.cmp_link q8 (Scale.v q2.r) q2.bar q15 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q35)
                           have q45 := @Iff.mp (q4 ≤ logSize z i) (Tropic.Good q8 true true q16) (@Tropic.Op.leSub q8 q4 _) (ht_natMat z i)
                           have q46 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q8 q17 15 q16 31 rfl rfl) q45
                           have q47 := Tropic.Lin.ofGood _ _ true q11 false _ _ (@Tropic.spot_intro q8 q17 14 _ 31 rfl rfl) (Tropic.Op.maxX q8 q13 q10)
                           have q48 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 14)) q47 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15))) q46
                           let q62 := Tropic.Step.two q8
                           have q68 := Tropic.checked q8 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                             (Nat.pow 31 2)) 1))) 31 rfl rfl
                           have q73 := @Iff.mp _ (¬Tropic.Cmp q8 q3 q15 q14) (@Iff.refl _) h
                           have q74 := Tropic.checked q8 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                             (Nat.pow 31 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3)))) (Tropic.Pack.plus
                             (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))))) 31 rfl rfl
                           have q76 := fun (q1 : ¬AlmostLE q3 q5 y) => have q34 := (fun (q33 : ¬Tropic.Cmp q8 q3 q15 q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q33) :); have q37 := (Tropic.Step.cmp_link _ _ _ _
                             (Classical.byContradiction q34) q36 :); have q39 := (fun (q28 : ¬Tropic.Good q8 false false (Tropic.Op.sub q8 q9 (q5 - y))) => have q31 := (Tropic.Lin.ofGood _ _ false q9 false _ _
                             (Tropic.spot_intro q8 q17 3 q11 31 rfl rfl) (@Tropic.Op.maxComp q8 _ q10 q28) :); have q32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 10)) q30 (Tropic.Pack.spot (Nat.pow 31 3)) q31 :);
                             (Tropic.Lin.finish q8 q17 false q9 false (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.spot_intro q8 q17 2 q9 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                             (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 3))))
                             (Tropic.Lin.plus _ _ _ _ _ q29 _ q32) 0 (@Tropic.checked q8 q17 _ 31 rfl rfl) q37 :) :); have q40 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q39) :);
                             have q41 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _ (@Tropic.spot_intro q8 q17 9 _ 31 rfl rfl) q40 :); have q42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 10)) q27 (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 31 9))) q41 :); have q43 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q25) _ q42 :); have q55 := (fun (q50 : Tropic.Good q8 true true q11) => have q51 := (Tropic.Step.sign_zero _ q11
                             (@Tropic.Op.maxY q8 _ q10) q50 :); have q52 := (Tropic.Lin.ofGood _ _ false q9 false _ _ (Tropic.spot_intro q8 q17 3 q11 31 rfl rfl) q51 :); have q53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                             (Nat.pow 31 10)) q30 (Tropic.Pack.spot (Nat.pow 31 3)) q52 :); (Tropic.Lin.finish q8 q17 false q9 false (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.spot_intro q8 q17 2 q9 31 rfl rfl) (Tropic.Pack.plus
                             (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus
                             (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 3)))) (Tropic.Lin.plus _ _ _ _ _ q29 _ q53) 0 (@Tropic.checked q8 q17 _ 31 rfl rfl) q37 :) :); have q57 := (fun
                             (q6 : ¬Tropic.Promo q8 true q11 q14) => have q44 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q17 0 q14 31 rfl rfl) q6 :); have q49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 31 0))) q44 _ q48 :); (Tropic.Lin.finish q8 q17 true q11 true (Tropic.Pack.spot (Nat.pow 31 3)) (@Tropic.spot_intro q8 _ 3 q11 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))))
                             (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6)))))) (Tropic.Pack.plus
                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))) (Tropic.Pack.swap (Tropic.Pack.plus
                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))))) (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.spot (Nat.pow 31 14)) (Tropic.Pack.spot (Nat.pow 31 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 15))
                             (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9)))))
                             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15))))))
                             (Tropic.Lin.plus _ _ _ _ _ q43 _ q49) 0 (@Tropic.checked q8 q17 _ 31 rfl rfl) q55 :) :); have q58 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q57) :); have q61 := (fun
                             (q59 : Tropic.Good q8 false false q11) => Tropic.Lin.finish q8 q17 false q9 false (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.spot_intro q8 q17 2 q9 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.spot
                             (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 3)))) (@Tropic.Lin.plus q8 q17 _ q9 _ q29 _ (@Tropic.Lin.plus q8 q17 _ q9 _ q30 _ (@Tropic.Lin.ofGood q8 q17 _ q9 _ q11 _
                             (Tropic.spot_intro q8 q17 3 q11 31 rfl rfl) q59))) 0 (@Tropic.checked q8 q17 _ 31 rfl rfl) q37 :); have q63 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q17 1 q15 31 rfl rfl) _ _
                             (Tropic.spot_intro q8 q17 2 q9 31 rfl rfl) (Classical.byContradiction q34) q36 (Tropic.Mag.rootMark q8 q3) :); have q64 := (Tropic.Mag.weak _ _ _ q62 _ _ (Tropic.spot_intro q8 q17 3 q11 31 rfl rfl) _ _
                             (Tropic.spot_intro q8 q17 0 q14 31 rfl rfl) q58 q61 (Tropic.Mag.twoMark q8 q3) :); have q70 := (fun (q65 : ¬Tropic.Cmp q8 q62 q9 q11) => have q66 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                             (Tropic.spot_intro q8 q17 3 q11 31 rfl rfl) q65 :); have q67 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 10)) q30 (Tropic.Pack.spot (Nat.pow 31 3)) q66 :); (Tropic.Lin.finish q8 q17 false q9 false
                             (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.spot_intro q8 q17 2 q9 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot
                             (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 3))))
                             (Tropic.Lin.plus _ _ _ _ _ q29 _ q67) 0 q68 q37 :) :); have q71 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q17 2 q9 31 rfl rfl) _ _ (Tropic.spot_intro q8 q17 3 q11 31 rfl rfl)
                             (Classical.byContradiction q70) q37 (Tropic.Mag.twoMark q8 q3) :); have q72 := (Tropic.Mag.plus _ _ _ _ q63 _ (Tropic.Mag.plus _ _ _ _ q64 _ q71) :); have q75 := (Tropic.Mag.forceOut _ _ _ _ _ _
                             (Tropic.spot_intro q8 q17 0 q14 31 rfl rfl) _ _ (Tropic.spot_intro q8 q17 1 q15 31 rfl rfl) q73 (Tropic.Step.cmp_link _ q62 _ _ q58 q61) _ q72 q74 :); (Tropic.Mag.finish _ _ q75 :)
                           exact Classical.byContradiction q76)⟩

set_option maxHeartbeats 4000000 in
lemma pass_cursor {x y w} (hx : 0 ≤ x) (hy : z.Width y) (hw : z.Width w)
    (h : x + y ≤ₐ[z.sharp.v] w) : z.Pass y w (z.natMat (z.cursor x)) :=
  z.pass_nat hy hw (by (set_option backward.isDefEq.respectTransparency false in
                        let q2 := z.toSettings
                        let q3 := Scale.v q2.sharp
                        let q4 := logSize z (cursor z x)
                        let q5 := y + q4
                        have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                        let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                        let q9 := q5 - w
                        let q10 := max q9 0
                        let q11 := Tropic.Step.zero q8
                        let q12 := Tropic.Op.sub q8 q10 q11
                        let q13 := max (x + y - w) 0
                        let q14 := Tropic.Step.one q8
                        let q15 : (Tropic.Basis q8) := { base := 31, env := Tropic.fork q8 7 (Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q13) fun h => q14) (Tropic.fork q8 2 (fun h => q10) fun h => q12))
                                                           (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => y) fun h => hlog (hnatCast (cursor z x)) / hnatCast q2.n) (Tropic.fork q8 6 (fun h => q5) fun h => q9))) (Tropic.fork q8 11
                          (Tropic.fork q8 9 (Tropic.fork q8 8 (fun h => w) fun h => Tropic.Op.sub q8 q10 q9) (Tropic.fork q8 10 (fun h => q11) fun h => q4 - x)) (Tropic.fork q8 13 (Tropic.fork q8 12 (fun h => x) fun h => x + y)
                          (Tropic.fork q8 14 (fun h => x + y - w) fun h => Tropic.Op.sub q8 q13 (x + y - w)))) }
                        have q16 := Tropic.spot_intro q8 q15 5 (hlog (hnatCast (cursor z x)) / hnatCast q2.n) 31 rfl rfl
                        have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q15 4 y 31 rfl rfl) _ _ q16 _ _ (Tropic.spot_intro q8 q15 6 q5 31 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q5)
                        have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q15 7 q9 31 rfl rfl) _ _ (Tropic.spot_intro q8 q15 8 w 31 rfl rfl) _ _ (Tropic.spot_intro q8 q15 6 q5 31 rfl rfl) (Tropic.Op.subRow q8 q5 w)
                        have q19 := Tropic.Lin.rzPlus _ _ _ q17 _ (Tropic.Lin.rzNeg _ _ _ q18)
                        have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q15 _ _ (@Tropic.spot_intro q8 q15 9 _ 31 rfl rfl) q9 _ (Tropic.spot_intro q8 q15 7 q9 31 rfl rfl) q10 _ (@Tropic.spot_intro q8 q15 2 q10 31 rfl rfl)
                          (@Tropic.Op.subRow q8 q10 q9)) _ (@Tropic.Lin.rzNeg q8 q15 _ (@Tropic.Lin.radd q8 q15 q12 _ (@Tropic.spot_intro q8 q15 3 q12 31 rfl rfl) q11 _ (@Tropic.spot_intro q8 q15 10 q11 31 rfl rfl) q10 _
                          (@Tropic.spot_intro q8 q15 2 q10 31 rfl rfl) (@Tropic.Op.subRow q8 q10 q11)))
                        have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q15 _ _ (@Tropic.spot_intro q8 q15 11 _ 31 rfl rfl) x _ (@Tropic.spot_intro q8 q15 12 x 31 rfl rfl) _ _ q16 (@Tropic.Op.subRow q8 _ x)) _
                          (@Tropic.Lin.rzNeg q8 q15 _ (@Tropic.Lin.radd q8 q15 x _ (@Tropic.spot_intro q8 q15 12 x 31 rfl rfl) y _ (Tropic.spot_intro q8 q15 4 y 31 rfl rfl) _ _ (@Tropic.spot_intro q8 q15 13 _ 31 rfl rfl) rfl))
                        have q22 := Tropic.spot_intro q8 q15 14 (x + y - w) 31 rfl rfl
                        have q23 := Tropic.Lin.radd _ _ _ _ q22 _ _ (Tropic.spot_intro q8 q15 8 w 31 rfl rfl) _ _ (Tropic.spot_intro q8 q15 13 (x + y) 31 rfl rfl) (Tropic.Op.subRow q8 (x + y) w)
                        have q24 := Tropic.Lin.rzPlus _ _ _ q23 _ (@Tropic.Lin.rzNeg q8 q15 _ (@Tropic.Lin.radd q8 q15 _ _ (@Tropic.spot_intro q8 q15 15 _ 31 rfl rfl) _ _ q22 q13 _ (@Tropic.spot_intro q8 q15 0 q13 31 rfl rfl)
                          (@Tropic.Op.subRow q8 q13 _)))
                        have q25 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q19 _ q20) _ (Tropic.Lin.rzPlus _ _ _ q21 _ q24)
                        have q26 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q11)
                        have q27 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q8 q15 10 q11 31 rfl rfl) q26
                        have q29 := Tropic.Lin.ofZero _ _ false q10 _ (@Tropic.Lin.rzNeg q8 q15 _ (@Tropic.Lin.radd q8 q15 q12 _ (@Tropic.spot_intro q8 q15 3 q12 31 rfl rfl) q11 _ (Tropic.spot_intro q8 q15 10 q11 31 rfl rfl) q10 _
                          (Tropic.spot_intro q8 q15 2 q10 31 rfl rfl) (@Tropic.Op.subRow q8 q10 q11)))
                        have q30 := Tropic.Lin.ofGood _ _ false q10 false _ _ (Tropic.spot_intro q8 q15 10 q11 31 rfl rfl) rfl
                        have q35 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q2.u) q2.bar q14) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                        have q36 := Tropic.Step.cmp_link q8 (Scale.v q2.r) q2.bar q14 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q35)
                        let q48 := Tropic.Step.two q8
                        have q55 := Tropic.checked q8 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap
                          (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 2)) 1))) 31 rfl rfl
                        have q64 := Tropic.Lin.ofGood _ _ true q12 false _ _ (@Tropic.spot_intro q8 q15 15 _ 31 rfl rfl) (Tropic.Op.maxX q8 (x + y - w) q11)
                        have q76 := @Iff.mp _ (¬Tropic.Cmp q8 q3 q14 q13) (@Iff.refl _) h
                        have q78 := Tropic.checked q8 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                          (Nat.pow 31 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3)))) (Tropic.Pack.plus
                          (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))))) 31 rfl rfl
                        have q80 := fun (q1 : ¬AlmostLE q3 q5 w) => have q34 := (fun (q33 : ¬Tropic.Cmp q8 q3 q14 q10) => q1 (@Iff.mpr _ _ (@Iff.refl _) q33) :); have q37 := (Tropic.Step.cmp_link _ _ _ _
                          (Classical.byContradiction q34) q36 :); have q39 := (fun (q28 : ¬Tropic.Good q8 false false (Tropic.Op.sub q8 q10 q9)) => have q31 := (Tropic.Lin.ofGood _ _ false q10 false _ _
                          (Tropic.spot_intro q8 q15 3 q12 31 rfl rfl) (Tropic.Op.maxComp q8 q9 q11 q28) :); have q32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 10)) q30 (Tropic.Pack.spot (Nat.pow 31 3)) q31 :);
                          (Tropic.Lin.finish q8 q15 false q10 false (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.spot_intro q8 q15 2 q10 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                          (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 3))))
                          (Tropic.Lin.plus _ _ _ _ _ q29 _ q32) 0 (@Tropic.checked q8 q15 _ 31 rfl rfl) q37 :) :); have q40 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q39) :); have q41 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _
                          (@Tropic.spot_intro q8 q15 9 _ 31 rfl rfl) q40 :); have q42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 10)) q27 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))) q41 :);
                          have q43 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q25) _ q42 :); have q47 := (fun (q45 : Tropic.Good q8 false false q12) => Tropic.Lin.finish q8 q15 false q10 false (Tropic.Pack.spot
                          (Nat.pow 31 2)) (Tropic.spot_intro q8 q15 2 q10 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 10)))
                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 3)))) (@Tropic.Lin.plus q8 q15 _ q10 _ q29 _
                          (@Tropic.Lin.plus q8 q15 _ q10 _ q30 _ (@Tropic.Lin.ofGood q8 q15 _ q10 _ q12 _ (Tropic.spot_intro q8 q15 3 q12 31 rfl rfl) q45))) 0 (@Tropic.checked q8 q15 _ 31 rfl rfl) q37 :);
                          have q50 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q15 1 q14 31 rfl rfl) _ _ (Tropic.spot_intro q8 q15 2 q10 31 rfl rfl) (Classical.byContradiction q34) q36 (Tropic.Mag.rootMark q8 q3) :);
                          have q57 := (fun (q52 : ¬Tropic.Cmp q8 q48 q10 q12) => have q53 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q15 3 q12 31 rfl rfl) q52 :); have q54 := (Tropic.Lin.plus _ _ _ _
                          (Tropic.Pack.spot (Nat.pow 31 10)) q30 (Tropic.Pack.spot (Nat.pow 31 3)) q53 :); (Tropic.Lin.finish q8 q15 false q10 false (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.spot_intro q8 q15 2 q10 31 rfl rfl)
                          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus
                          (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 3)))) (Tropic.Lin.plus _ _ _ _ _ q29 _ q54) 0 q55 q37 :) :); have q58 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q15 2 q10 31 rfl rfl) _ _
                          (Tropic.spot_intro q8 q15 3 q12 31 rfl rfl) (Classical.byContradiction q57) q37 (Tropic.Mag.twoMark q8 q3) :); have q61 := (fun (q44 : Tropic.Promo q8 true q12 (q4 - x)) =>
                          have q49 := (Tropic.Step.cmp_link _ q48 _ _ (Tropic.Step.promo_cmp _ _ _ _ q44) q47 :); have q51 := (Tropic.Mag.weak _ _ _ q48 _ _ (Tropic.spot_intro q8 q15 3 q12 31 rfl rfl) _ _ (Tropic.spot_intro q8 q15 11
                          (q4 - x) 31 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q44) q47 (Tropic.Mag.twoMark q8 q3) :); have q59 := (Tropic.Mag.plus _ _ _ _ q50 _ (Tropic.Mag.plus _ _ _ _ q51 _ q58) :);
                          have q60 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q15 11 (q4 - x) 31 rfl rfl) _ _ (Tropic.spot_intro q8 q15 1 q14 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@cursor_size z x hx)) q49 _ q59
                          (@Tropic.checked q8 q15 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q60 :) :); have q62 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q15 11 (q4 - x) 31 rfl rfl) q61 :); have q72 := (fun
                          (q67 : Tropic.Good q8 true true q12) => have q68 := (Tropic.Step.sign_zero _ q12 (Tropic.Op.maxY q8 q9 q11) q67 :); have q69 := (Tropic.Lin.ofGood _ _ false q10 false _ _
                          (Tropic.spot_intro q8 q15 3 q12 31 rfl rfl) q68 :); have q70 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 10)) q30 (Tropic.Pack.spot (Nat.pow 31 3)) q69 :); (Tropic.Lin.finish q8 q15 false q10 false
                          (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.spot_intro q8 q15 2 q10 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot
                          (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 3))))
                          (Tropic.Lin.plus _ _ _ _ _ q29 _ q70) 0 q55 q37 :) :); have q74 := (fun (q6 : ¬Tropic.Promo q8 true q12 q13) => have q63 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q15 0 q13 31 rfl rfl) q6 :);
                          have q65 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))) q63 (Tropic.Pack.spot (Nat.pow 31 15)) q64 :); have q66 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                          (Nat.pow 31 11))) q62 _ q65 :); (Tropic.Lin.finish q8 q15 true q12 true (Tropic.Pack.spot (Nat.pow 31 3)) (@Tropic.spot_intro q8 _ 3 q12 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6)))) (Tropic.Pack.swap
                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                          (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3))
                          (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 11))
                          (Tropic.Pack.spot (Nat.pow 31 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.spot (Nat.pow 31 4)))
                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 14)) (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap
                          (Tropic.Pack.spot (Nat.pow 31 13)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 15)) (Tropic.Pack.spot (Nat.pow 31 14))) (Tropic.Pack.swap (Tropic.Pack.spot
                          (Nat.pow 31 0)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11)))
                          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))) (Tropic.Pack.spot (Nat.pow 31 15))))) (Tropic.Lin.plus _ _ _ _ _ q43 _ q66) 0 (@Tropic.checked q8 q15 _ 31 rfl rfl) q72 :) :);
                          have q75 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q74) :); have q77 := (Tropic.Mag.plus _ _ _ _ q50 _ (@Tropic.Mag.plus q8 q15 q3 _ (@Tropic.Mag.weak q8 q15 q3 q48 q12 _
                          (Tropic.spot_intro q8 q15 3 q12 31 rfl rfl) q13 _ (Tropic.spot_intro q8 q15 0 q13 31 rfl rfl) q75 q47 (Tropic.Mag.twoMark q8 q3)) _ q58) :); have q79 := (Tropic.Mag.forceOut _ _ _ _ _ _
                          (Tropic.spot_intro q8 q15 0 q13 31 rfl rfl) _ _ (Tropic.spot_intro q8 q15 1 q14 31 rfl rfl) q76 (Tropic.Step.cmp_link _ q48 _ _ q75 q47) _ q77 q78 :); (Tropic.Mag.finish _ _ q79 :)
                        exact Classical.byContradiction q80))

lemma logSize_small {a} (ha : z.G.Mod (a:ℕˢ)) : z.logSize a =ₐ[z.sharp.v] 0 := by
  have : 0 ≤ hlog (a:ℝˢ) ∧ hlog (a:ℝˢ) ≤ a := by
    (suffices q0 : ∀ {a : ℕ}, 0 ≤ Real.log (Nat.cast a) ∧ Real.log (Nat.cast a) ≤ Nat.cast a from (by
        set_option backward.isDefEq.respectTransparency false in
        have q18 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q16 := (fun
          (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 a q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ a _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _
          (@hnatCast._proof_1 ℝ Real.instNatCast a) _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast a) _ (fun i => Nat.cast (q2 i)) (@Transfer.Prog.models_empty q1) q6 :);
          have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (hnatCast a)) _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hlog (hnatCast a)) _ (fun i => Real.log (Nat.cast (q2 i))) q4 q8 :);
          have q10 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hlog (hnatCast a)) _ (fun i => Real.log (Nat.cast (q2 i)))
          (@Transfer.Prog.models_empty q1) q8 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast a) _ (fun i => Nat.cast (q2 i)) q11 q6 :); have q13 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 ≤ ρ.2) _ _ q12 :); have q15 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q10 q13) (fun (q14 : ShelfModel.Sample) => @q0 (q2 q14)) :); (Transfer.doneBase q1 _ q15 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q16 :)
        exact Transfer.doneClose _ _ q18); clear a ha; intro a)
    cases a with
    | zero => simp
    | succ _ =>
      constructor
      · exact Real.log_nonneg (by simp)
      · exact Real.log_le_self (by positivity)
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := z.toSettings
   let q3 := Scale.v q2.sharp
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 : (Hy ℝ) := hnatCast q2.T
   let q8 := q7 ^ 4
   let q9 := Tropic.Step.one q6
   have q10 := @Iff.mp _ (¬Tropic.Cmp q6 q3 q7 q9) (@Iff.refl _) (@And.left _ _ (@Settings.bounds q2))
   have q12 := fun (q4 : Tropic.Good q6 false false q8) => have q11 := (@Iff.mp (Tropic.Good q6 false false q8) (Tropic.Good q6 false false q7) (Tropic.Step.pow_zero_link q6 q7 q8 3 rfl) q4 :); (Tropic.Step.cmp_z _ _ _ _ q10 q11 :)
   let q13 := Scale.v q2.G
   let q14 : (Hy ℝ) := hnatCast q2.n
   let q15 := hlog (hnatCast a)
   let q16 := logSize z a - 0
   let q17 := Tropic.Op.sub q6 q15 (hnatCast a)
   let q18 : (Tropic.Basis q6) := { base := 33, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => Tropic.Step.cost q6 q13) (Tropic.fork q6 1 (fun h => q9) fun h => q13)) (Tropic.fork q6 3 (fun h => q8) (Tropic.fork q6 4
                                      (fun h => q14) fun h => Tropic.Op.inv q6 q14))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => q15) (Tropic.fork q6 7 (fun h => q15 / q14) fun h => q16)) (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h =>
     hnatCast a) fun h => q7) (Tropic.fork q6 11 (fun h => Tropic.Step.zero q6) fun h => q17))) }
   have q19 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q18 1 q9 33 rfl rfl)
   have q20 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q3 _ q19) 4
   have q21 := @Iff.mp _ (¬Tropic.Cmp q6 q3 q14 q8) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q2))
   have q22 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q6 q18 4 q14 33 rfl rfl) _ _ (@Tropic.spot_intro q6 q18 5 _ 33 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q21)
   have q23 := Tropic.Mag.ofUnit _ _ q3 _ (Tropic.Mag.negUnit _ _ _ q22)
   let q25 := Tropic.Step.two q6
   have q26 := Tropic.Lin.ofZero _ _ false q16 _ (@Tropic.Lin.rzNeg q6 q18 _ (@Tropic.Lin.radd q6 q18 q16 _ (Tropic.spot_intro q6 q18 8 q16 33 rfl rfl) _ _ (@Tropic.spot_intro q6 q18 11 _ 33 rfl rfl) _ _
     (@Tropic.spot_intro q6 q18 7 _ 33 rfl rfl) (@Tropic.Op.subRow q6 _ _)))
   have q27 := Tropic.spot_intro q6 q18 11 (Tropic.Step.zero q6) 33 rfl rfl
   have q28 := Tropic.Lin.ofGood _ _ false q16 false _ _ q27 rfl
   have q33 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
   have q34 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) q2.bar q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
   have q35 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q2.bar q9 (And.left q33) (Tropic.Step.cmp_z _ _ _ _ q34)
   have q44 := Tropic.spot_intro q6 q18 9 (hnatCast a) 33 rfl rfl
   have q46 := @Iff.mp _ (Tropic.Good q6 true true q17) (Tropic.Op.leSub q6 q15 (hnatCast a)) (And.right this)
   have q47 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q6 q18 12 q17 33 rfl rfl) q46
   have q59 := Tropic.Mag.ofUnit _ _ q3 _ (Tropic.Mag.negUnit _ _ _ q19)
   have q60 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.h) q13 q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q33))
   have q61 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 2 q13 33 rfl rfl) _ _ (Tropic.spot_intro q6 q18 1 q9 33 rfl rfl) (@And.right _ _ (@And.right _ _ (@Settings.on_G q2))) (Tropic.Step.cmp_z _ _ _ _ q60)
     (Tropic.Mag.rootMark q6 q3)
   have q66 := Tropic.Mag.ofUnit _ _ q3 _ (@Tropic.Mag.negUnit q6 q18 _ (@Tropic.Mag.ofPow q6 q18 q7 _ (@Tropic.spot_intro q6 q18 10 q7 33 rfl rfl) q8 _ (Tropic.spot_intro q6 q18 3 q8 33 rfl rfl) 4 rfl (@Tropic.Step.cmp_z q6 q3 q7 q9 q10)))
   have q76 := Tropic.checked q6 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 33 1)) 4) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.Pack.spot (Nat.pow 33 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6))
     (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 10)) 4) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 33 3)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1)))) 4) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 33 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6))))))))) 33 rfl rfl
   have q78 := fun (q1 : ¬AlmostEq q3 (logSize z a) 0) => have q32 := (fun (q31 : ¬Tropic.Cmp q6 q3 q9 q16) => q1 (@Iff.mpr _ _ (@Iff.refl _) q31) :); have q36 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q32) q35 :);
     have q38 := (fun (q24 : ¬Tropic.Cmp q6 q25 q16 (q15 / q14)) => have q29 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (@Tropic.spot_intro q6 q18 7 _ 33 rfl rfl) q24 :); have q30 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 33 11)) q28 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7))) q29 :); (Tropic.Lin.finish q6 q18 false q16 true (Tropic.Pack.spot (Nat.pow 33 8)) (Tropic.spot_intro q6 q18 8 q16 33 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 8)) (Tropic.Pack.spot (Nat.pow 33 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 11))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7))))) (Tropic.Lin.plus _ _ _ _ _ q26 _ q30) 0 (@Tropic.checked q6 q18 _ 33 rfl rfl) q36 :) :); have q39 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38) q36 :);
     have q40 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q18 6 q15 33 rfl rfl) _ _ (@Tropic.spot_intro q6 q18 5 _ 33 rfl rfl) _ _ (@Tropic.spot_intro q6 q18 7 _ 33 rfl rfl) (Tropic.Op.divRow q6 q15 q14) q39 :);
     have q41 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 1 q9 33 rfl rfl) _ _ (Tropic.spot_intro q6 q18 8 q16 33 rfl rfl) (Classical.byContradiction q32) q35 (Tropic.Mag.rootMark q6 q3) :);
     have q42 := (Tropic.Mag.ofUnit _ _ q3 _ q40 :); have q43 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q20 _ q23) _ (Tropic.Mag.plus _ _ _ _ q42 _ q41) :); have q52 := (fun (q50 : Tropic.Good q6 true true q15) =>
     Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38) q36 (@Tropic.Step.prod_left q6 q15 _ _ (Tropic.Op.divRow q6 q15 q14) (@Tropic.Step.sign_zero q6 q15 (@And.left _ _ this) q50)) :); have q54 := (fun
     (q45 : ¬Tropic.Cmp q6 q25 q15 (hnatCast a)) => have q48 := (Tropic.Lin.plus q6 q18 true q15 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q44 q45) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 33 12))) q47 :); have q49 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q18 _ q15 _ (@Tropic.Lin.radd q6 q18 q17 _ (@Tropic.spot_intro q6 q18 12 q17 33 rfl rfl) _ _ q44 q15 _ (Tropic.spot_intro q6 q18 6 q15 33 rfl rfl)
     (@Tropic.Op.subRow q6 q15 _))) _ q48 :); (Tropic.Lin.finish q6 q18 true q15 true (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.spot_intro q6 q18 6 q15 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 33 12)) (Tropic.Pack.spot (Nat.pow 33 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 33 12))))) q49 0 (@Tropic.checked q6 q18 _ 33 rfl rfl) q52 :) :); have q57 := (fun (q55 : Tropic.Good q6 false false q15) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38) q36 (@Tropic.Step.prod_left q6 q15 _ _
     (Tropic.Op.divRow q6 q15 q14) q55) :); have q58 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q54) q57 :); have q67 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 q18 q3 _ (@Tropic.Mag.strong q6 q18 q3 q3 q9 _
     (Tropic.spot_intro q6 q18 1 q9 33 rfl rfl) q7 _ (@Tropic.spot_intro q6 q18 10 q7 33 rfl rfl) q10 q35) 4) _ (@Tropic.Mag.plus q6 q18 q3 _ (@Tropic.Mag.weak q6 q18 q3 q25 q16 _ (Tropic.spot_intro q6 q18 8 q16 33 rfl rfl) _ _
     (@Tropic.spot_intro q6 q18 7 _ 33 rfl rfl) (Classical.byContradiction q38) q36 (@Tropic.Mag.twoMark q6 q3)) _ (@Tropic.Mag.weak q6 q18 q3 q25 q15 _ (Tropic.spot_intro q6 q18 6 q15 33 rfl rfl) _ _ q44 (Classical.byContradiction q54) q57
     (@Tropic.Mag.twoMark q6 q3))) :); have q70 := (fun (q62 : Tropic.Cmp q6 q25 (Tropic.Step.cost q6 q13) q9) => have q63 := (Tropic.Mag.plus _ _ _ _ q59 _ (@Tropic.Mag.weak q6 q18 q3 q25 _ _ (@Tropic.spot_intro q6 q18 0 _ 33 rfl rfl) q9 _
     (Tropic.spot_intro q6 q18 1 q9 33 rfl rfl) q62 (@Tropic.Step.cmp_link q6 q25 q13 _ (@Tropic.Step.cost_lb q6 q13) (Tropic.Step.cmp_z _ _ _ _ q60)) (@Tropic.Mag.twoMark q6 q3)) :); have q64 := (Tropic.Mag.forceMark _ _ _ _ _
     (@Tropic.spot_intro q6 q18 0 _ 33 rfl rfl) _ q63 (@Tropic.checked q6 q18 _ 33 rfl rfl) :); have q65 := (Tropic.Mag.weak _ _ _ _ _ _ q44 _ _ (Tropic.spot_intro q6 q18 1 q9 33 rfl rfl) ha q58 q64 :); have q68 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q65 _ q66) _ q67 :); have q69 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 3 q8 33 rfl rfl) _ _ (Tropic.spot_intro q6 q18 4 q14 33 rfl rfl) q21 q12 _ (Tropic.Mag.plus _ _ _ _ q43 _ q68)
     (@Tropic.checked q6 q18 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q69 :) :); have q71 := (Tropic.Mag.weak _ _ _ q25 _ _ (@Tropic.spot_intro q6 q18 0 _ 33 rfl rfl) _ _ (Tropic.spot_intro q6 q18 2 q13 33 rfl rfl)
     (Tropic.Step.cost_ub _ _ q70) (@Tropic.Step.cmp_link q6 q25 q13 _ (@Tropic.Step.cost_lb q6 q13) (Tropic.Step.cmp_z _ _ _ _ q60)) (Tropic.Mag.twoMark q6 q3) :); have q72 := (Tropic.Mag.plus _ _ _ _ q59 _
     (Tropic.Mag.plus _ _ _ _ q61 _ q71) :); have q73 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 q18 0 _ 33 rfl rfl) _ q72 (@Tropic.checked q6 q18 _ 33 rfl rfl) :); have q74 := (Tropic.Mag.weak _ _ _ _ _ _ q44 _ _
     (Tropic.spot_intro q6 q18 1 q9 33 rfl rfl) ha q58 q73 :); have q75 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q74 _ q66) _ q67 :); have q77 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 3 q8 33 rfl rfl) _ _
     (Tropic.spot_intro q6 q18 4 q14 33 rfl rfl) q21 q12 _ (Tropic.Mag.plus _ _ _ _ q43 _ q75) q76 :); (Tropic.Mag.finish _ _ q77 :)
   exact Classical.byContradiction q78)

end Params

namespace Plates
variable {plain : Bool} (z : Plates plain)

/-- Default section concatenation. -/
def linkUp (x y w : ℝˢ) : z.V x ×ₕ z.V y ⟶ₕ z.V w :=
  (z.vx x w 1).copair (z.vx y w (z.natMat (z.cursor x)))

lemma legal_linkUp : Legal z.linkUp := by unfold linkUp; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_copair J_2) (Plot.app
                                            (Sheets.legal_V z.toSheets J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))) (Plot.app
                                            (Sheets.legal_V z.toSheets J_2) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Sheets.legal_V z.toSheets J_2) ‹Plot x_2›)) (Plot.app
                                            (Plot.app (Plot.app (legal_vx z J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) ‹Plot x_2›)
                                            (legal_auto 1 J_2))) (Plot.app (Plot.app (Plot.app (legal_vx z J_2) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹Plot x_2›)
  (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) × ρ.1.1.2.K) × Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ρ.1.1.1.1.2.K) (fun ρ => ρ.1.2 • ρ.2)
  (Transfer.Prog.plot_push ((ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) × ρ.1.1.2.K) (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) (Transfer.Prog.plot_push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type)
  (fun ρ => ρ.1.1.2.K) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type) (GermKit.U.standard Type)
  (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) z.L) z.L) J_2) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × StationField) × ℕ) (fun ρ => ρ.1.2.K) (fun ρ => ↑ρ.2)
  (Transfer.Prog.plot_push ((_ : PUnit.{1}) × StationField) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) J_2) (Transfer.Prog.plot_read
  ((_ : (_ : PUnit.{1}) × ℝ) × ℕ) (fun ρ => ℕ) (fun ρ => 2 ^ ⌊ρ.1.2 * ↑ρ.2 / Real.log 2⌋₊) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_2)
  (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (legal_auto z.n J_2)))))) (legal_auto 1 J_2))))

lemma bij_linkUp [SectionPage z] {x y w} (hx : z.Width x) (hy : z.Width y) (hw : z.Width w)
    (e : x+y =ₐ[z.sharp.v] w) : (z.linkUp x y w).Bijective :=
  z.vx_radix hx hy hw (z.cursor_pos _) e (z.cursor_size hx.1)

end Plates

namespace Marquee
variable {z : Plates true} (m : Marquee z) {s : Obs z.G} {x y : ℝˢ}

variable [SectionPage z]

lemma enter_vx {A} (h : z.Pass x y A) (a : (z.V x).El s) :
    m.enter _ (z.vx x y A a) = m.paddle.act (z.table A) (m.enter _ a) := by
  rw [← El.raw_inj, raw_enter,raw_act,raw_enter,m.table,(z.vx_desc h).choose_spec,El.raw_hom]

lemma enter_nat {i} (h : z.Pass x y (z.natMat i)) (a : (z.V x).El s) :
    m.enter _ (z.vx x y (z.natMat i) a) = m.wheel i (m.enter _ a) := by
  rw [m.enter_vx h,z.table_natMat]; rfl

lemma enter_inc (h : z.Pass x y 1) (a : (z.V x).El s) :
    m.enter _ (z.vx x y 1 a) = m.enter _ a := by
  rw [m.enter_vx h,z.table_one,m.paddle.one]; simp

include m in
set_option maxHeartbeats 4000000 in
/-- Flatness of sections: squared scalar invertible by the radix law. -/
lemma flat (hx : z.Width x) : Flat (z.V x) where
  inj {a} ha := by
    rw [Hom.injective_iff]
    intro b hb
    change a • b = 0 at hb
    obtain ⟨c,cp,ce⟩ : ∃ c : ℕˢ, 0 < c ∧ (c:ℤˢ) = ((a*a:z.G.Integer):ℤˢ) := by
      have p : 0 < ((a*a:z.G.Integer):ℤˢ) := mul_self_pos.mpr
        (fun e => ha (Subtype.ext e))
      (suffices q0 : ∀ (capture : ℤ), 0 < capture * capture → ∃ c, 0 < c ∧ Nat.cast c = capture * capture from (by
          set_option backward.isDefEq.respectTransparency false in
          have q5 := @instMulHy._proof_1 ℤ Int.instCommSemiring.toMonoidWithZero.toMulOneClass.toMul a.val a.val
          have q7 := @Subring.instSubringClass (NSA.Obj.El (fixed ℤ)) CommRing.toNonAssocCommRing.toNonAssocRing
          have q8 := @SubringClass.toSubsemiringClass _ _ _ _ q7
          have q32 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℤ 0) :); have q30 := (fun
            (q2 : ShelfModel.Sample → ℤ) (q3 : Rep q1 a.val q2) => have q6 := (Transfer.Prog.rep_read _ _ _ _ _ q5 _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q2 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2
            (@Transfer.Prog.models_empty q1) q3) q3) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ ((a * a).val) _ (fun i => q2 i * q2 i) q4 q6 :); have q10 := (Transfer.Prog.tr_readProp _ (fun ρ =>
            ρ.1.2 < ρ.2) _ _ q9 :); have q29 := (fun (q11 : Reidx q1) (q12 : ∀ (i : ShelfModel.Sample), 0 < q2 (q11.run i) * q2 (q11.run i)) => have q25 := (fun (q13 : NSA.Obj.El (fixed ℕ)) (q14 : Reidx q11.stage)
            (q15 : ShelfModel.Sample → ℕ) (q16 : Rep q14.stage q13 q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q14.stage) (@Transfer.tr_std q14.stage ℕ 0) :);
            have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ q15 q17 q16 :); have q19 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
            (fixed ℕ) _ q13 _ q15 (@Transfer.Prog.models_empty q14.stage) q16 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt q13) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℤ)
            (fixed ℤ) _ a.val _ (fun i => q2 (q11.run (q14.run i))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx q3 q11) q14) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ a.val _ (fun i => q2
            (q11.run (q14.run i))) q22 (Rep.reidx (Rep.reidx q3 q11) q14) :); have q24 := (Transfer.tr_eq _ _ (hnatCast q13) _ _ _ q21 (Transfer.Prog.rep_read _ _ _ _ _ q5 _ q23) :); (Transfer.tr_and _ _ _ _ q19 q24 :) :);
            have q26 := (Transfer.tr_ex _ _ (fun c => 0 < c ∧ hnatCast c = (a * a).val) (fun i c => 0 < c ∧ Nat.cast c = q2 (q11.run i) * q2 (q11.run i)) (@Transfer.tr_std q11.stage Type ℕ) q25 :); have q28 := (Transfer.finish _ _ q26 (fun
            (q27 : ShelfModel.Sample) => q0 _ (q12 q27)) :); (Transfer.doneBase q11.stage _ q28 :) :); (Transfer.dischargeProof _ _ _ p _ q10 q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q30 :)
          exact Transfer.doneClose _ _ q32); clear p; intro capture p)
      refine ⟨_,?_, Int.toNat_of_nonneg p.le⟩; omega
    have cm : z.G.Mod c := by
      have t := Scale.Integer.mod (a*a)
      rw [← ce] at t
      simpa using t
    have cs := z.logSize_small cm
    have e : z.vx x x (z.natMat c) b = 0 := by
      apply m.enter_inj
      rw [m.enter_nat (z.pass_nat hx hx (by (set_option backward.isDefEq.respectTransparency false in
                                             let q2 := z.toSettings
                                             let q3 := Scale.v q2.sharp
                                             let q4 := Params.logSize z.toParams c
                                             let q5 := x + q4
                                             have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                             let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                             let q9 := Tropic.Step.two q8
                                             let q10 := q5 - x
                                             let q11 := max q10 0
                                             let q12 := q4 - 0
                                             let q13 := Tropic.Step.one q8
                                             let q14 := Tropic.Op.sub q8 q11 q10
                                             let q15 := Tropic.Step.zero q8
                                             let q16 : (Tropic.Basis q8) := { base := 17, env := Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q12) fun h => q13) (Tropic.fork q8 2 (fun h => q11) (Tropic.fork q8 3 (fun h =>
                                                                                x) fun h => hlog (hnatCast c) / hnatCast q2.n))) (Tropic.fork q8 6 (Tropic.fork q8 5 (fun h => q5) fun h => q10) (Tropic.fork q8 7 (fun h => q14)
                                               (Tropic.fork q8 8 (fun h => q15) fun h => Tropic.Op.sub q8 q11 q15))) }
                                             have q17 := Tropic.spot_intro q8 q16 4 (hlog (hnatCast c) / hnatCast q2.n) 17 rfl rfl
                                             have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q16 3 x 17 rfl rfl) _ _ q17 _ _ (Tropic.spot_intro q8 q16 5 q5 17 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q5)
                                             have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q16 6 q10 17 rfl rfl) _ _ (Tropic.spot_intro q8 q16 3 x 17 rfl rfl) _ _ (Tropic.spot_intro q8 q16 5 q5 17 rfl rfl)
                                               (Tropic.Op.subRow q8 q5 x)
                                             have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q18) _ q19
                                             have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q16 _ (@Tropic.Lin.radd q8 q16 q14 _ (@Tropic.spot_intro q8 q16 7 q14 17 rfl rfl) q10 _ (Tropic.spot_intro q8 q16 6 q10 17 rfl rfl) q11 _
                                               (@Tropic.spot_intro q8 q16 2 q11 17 rfl rfl) (@Tropic.Op.subRow q8 q11 q10))) _ (@Tropic.Lin.rzNeg q8 q16 _ (@Tropic.Lin.radd q8 q16 q12 _ (@Tropic.spot_intro q8 q16 0 q12 17 rfl rfl) q15 _
                                               (@Tropic.spot_intro q8 q16 8 q15 17 rfl rfl) _ _ q17 (@Tropic.Op.subRow q8 _ q15)))
                                             have q22 := Tropic.Lin.ofZero _ _ false q11 _ (Tropic.Lin.rzPlus _ _ _ q20 _ q21)
                                             have q23 := Tropic.Lin.ofGood _ _ false q11 false _ _ (Tropic.spot_intro q8 q16 8 q15 17 rfl rfl) rfl
                                             have q24 := Tropic.Lin.plus _ _ _ _ _ q22 (Tropic.Pack.spot (Nat.pow 17 8)) q23
                                             let q28 := q2.bar
                                             have q29 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q2.u) q28 q13) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                             have q30 := Tropic.Step.cmp_link q8 (Scale.v q2.r) q28 q13 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q29)
                                             have q33 := Tropic.Lin.ofZero _ _ false q11 _ (@Tropic.Lin.rzNeg q8 q16 _ (@Tropic.Lin.radd q8 q16 _ _ (@Tropic.spot_intro q8 q16 9 _ 17 rfl rfl) q15 _
                                               (Tropic.spot_intro q8 q16 8 q15 17 rfl rfl) q11 _ (Tropic.spot_intro q8 q16 2 q11 17 rfl rfl) (@Tropic.Op.subRow q8 q11 q15)))
                                             have q46 := @Iff.mp _ (¬Tropic.Cmp q8 q3 q13 q12) (@Iff.refl _) cs
                                             have q49 := Tropic.checked q8 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 17 2)))))) 17 rfl rfl
                                             have q51 := fun (q1 : ¬AlmostLE q3 q5 x) => have q27 := (fun (q26 : ¬Tropic.Cmp q8 q3 q13 q11) => q1 (@Iff.mpr _ _ (@Iff.refl _) q26) :); have q31 := (Tropic.Step.cmp_link _ _ _ _
                                               (Classical.byContradiction q27) q30 :); have q37 := (fun (q32 : ¬Tropic.Good q8 false false q14) => have q34 := (Tropic.Lin.ofGood _ _ false q11 false _ _
                                               (@Tropic.spot_intro q8 q16 9 _ 17 rfl rfl) (Tropic.Op.maxComp q8 q10 q15 q32) :); have q35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 8)) q23 (Tropic.Pack.spot
                                               (Nat.pow 17 9)) q34 :); (Tropic.Lin.finish q8 q16 false q11 false (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.spot_intro q8 q16 2 q11 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 9)) (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.plus
                                               (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.spot (Nat.pow 17 9)))) (Tropic.Lin.plus _ _ _ _ _ q33 _ q35) 0 (@Tropic.checked q8 q16 _ 17 rfl rfl) q31 :) :); have q39 := (fun
                                               (q25 : Tropic.Cmp q8 q9 q11 q14) => Tropic.Step.cmp_link _ _ _ _ q25 q31 (Classical.byContradiction q37) :); have q40 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                               (Tropic.spot_intro q8 q16 7 q14 17 rfl rfl) q39 :); have q44 := (fun (q6 : ¬Tropic.Cmp q8 q9 q11 q12) => have q41 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                               (Tropic.spot_intro q8 q16 0 q12 17 rfl rfl) q6 :); have q42 := (Tropic.Lin.plus q8 q16 false q11 (Tropic.Pack.spot (Nat.pow 17 7)) q40 (Tropic.Pack.spot (Nat.pow 17 0)) q41 :);
                                               (Tropic.Lin.finish q8 q16 false q11 false (Tropic.Pack.spot (Nat.pow 17 2)) (@Tropic.spot_intro q8 _ 2 q11 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))))
                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))) (Tropic.Pack.plus
                                               (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))))
                                               (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))))))
                                               (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Lin.plus _ _ _ _ _ q24 _ q42) 0
                                               (@Tropic.checked q8 q16 _ 17 rfl rfl) q31 :) :); have q45 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q44) q31 :); have q47 := (Tropic.Mag.weak _ _ _ _ _ _
                                               (Tropic.spot_intro q8 q16 1 q13 17 rfl rfl) _ _ (Tropic.spot_intro q8 q16 2 q11 17 rfl rfl) (Classical.byContradiction q27) q30 (Tropic.Mag.rootMark q8 q3) :);
                                               have q48 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q16 2 q11 17 rfl rfl) _ _ (Tropic.spot_intro q8 q16 0 q12 17 rfl rfl) (Classical.byContradiction q44) q31
                                               (Tropic.Mag.twoMark q8 q3) :); have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q16 0 q12 17 rfl rfl) _ _ (Tropic.spot_intro q8 q16 1 q13 17 rfl rfl) q46 q45 _
                                               (Tropic.Mag.plus _ _ _ _ q47 _ q48) q49 :); (Tropic.Mag.finish _ _ q50 :)
                                             exact Classical.byContradiction q51))), ← wheel_nat,ce,m.paddle.wheel.small,
        ← smul_el,← Dense.map_smul,mul_smul,hb,smul_zero]
    have j := (z.vx_radix (x := 0) (by (set_option backward.isDefEq.respectTransparency false in
                                        let q2 := z.toParams
                                        have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                        let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                        have q5 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q4)
                                        have q7 := fun (q6 : ¬Tropic.Cmp q4 (Scale.v (Params.d q2)) (Tropic.Step.zero q4) (Tropic.Step.one q4)) => Tropic.Step.cmp_z _ _ _ _ q6 rfl
                                        have q8 := @And.intro (@LE.le (NSA.Obj.El (fixed ℝ)) _ 0 0) (Scale.Mod (Params.d q2) 0) (Tropic.Step.of_zero _ _ true q5) (Classical.byContradiction q7)
                                        exact Classical.byContradiction (fun (q1 : ¬Params.Width q2 0) => q1 q8))) hx hx cp (by 
                                                          (set_option backward.isDefEq.respectTransparency false in
                                                           let q2 := z.toSettings
                                                           let q3 := Scale.v q2.sharp
                                                           have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                           let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                           let q6 := 0 + x - x
                                                           have q7 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.zero q5) fun h => x) (Tropic.fork q5 2 (fun h => 0 + x) fun h =>
                                                             q6) }) 0 (Tropic.Step.zero q5) 9 rfl rfl
                                                           have q8 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.zero q5) fun h => x) (Tropic.fork q5 2 (fun h => 0 + x) fun h =>
                                                             q6) }) 1 x 9 rfl rfl
                                                           have q9 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.zero q5) fun h => x) (Tropic.fork q5 2 (fun h => 0 + x) fun h =>
                                                             q6) }) 2 (0 + x) 9 rfl rfl
                                                           have q10 := Tropic.Lin.radd _ _ _ _ q7 _ _ q8 _ _ q9 (@Eq.refl (NSA.Obj.El (fixed ℝ)) (0 + x))
                                                           have q11 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q5 _ q6 _ (@Tropic.spot_intro q5 _ 3 q6 9 rfl rfl) x _ q8 _ _ q9 (@Tropic.Op.subRow q5 _ x))
                                                           have q12 := Tropic.Lin.ofZero _ _ false q6 _ (Tropic.Lin.rzPlus _ _ _ q10 _ q11)
                                                           have q13 := Tropic.Lin.plus _ _ _ _ _ q12 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))) (Tropic.Lin.ofGood _ _ false q6 true _ _ q7 rfl)
                                                           let q15 := Tropic.Step.one q5
                                                           let q17 := q2.bar
                                                           have q18 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.u) q17 q15) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                           have q19 := Tropic.Step.cmp_link q5 (Scale.v q2.r) q17 q15 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q18)
                                                           have q22 := fun (q1 : ¬AlmostEq q3 (0 + x) x) => have q16 := (fun (q14 : ¬Tropic.Cmp q5 q3 q15 q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q14) :);
                                                             have q20 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q16) q19 :);
                                                             (Tropic.Lin.finish q5 ({ base := 9, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.zero q5) fun h => x) (Tropic.fork q5 2 (fun h => 0 + x) fun h =>
                                                                q6) }) false q6 true (Tropic.Pack.spot (Nat.pow 9 3)) (@Tropic.spot_intro _ _ 3 _ 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                (Nat.pow 9 0)))) q13 0 (@Tropic.checked q5 _ _ 9 rfl rfl) q20 :)
                                                           exact Classical.byContradiction q22)) cs).1
    have h0 : El.pair (X := z.V 0) 0 b = 0 := j (by simp [e])
    simpa using congrArg El.snd h0

instance : Flat m.hub where
  inj {a} ha := by
    rw [Hom.injective_iff]
    intro x hx
    obtain ⟨x,rfl⟩ := m.digits_fill.2 x
    have := m.flat (x:=1) (by (set_option backward.isDefEq.respectTransparency false in
                               let q2 := z.toParams
                               have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                               let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                               let q5 := Tropic.Step.one q4
                               have q6 := Tropic.spot_intro q4 ({ base := 3, env := fun h => q5 }) 0 q5 3 rfl rfl
                               have q10 := fun (q8 : ¬Tropic.Good q4 true false q5) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q8)
                               let q13 := q2.toSettings
                               have q14 := @Iff.mp _ (¬Tropic.Cmp q4 (Tropic.Step.two q4) (Scale.v q13.G) q5) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                               have q15 := Tropic.Step.cmp_link q4 (Scale.v q13.sharp) (Scale.v q13.G) q5 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q14)
                               have q16 := Tropic.Mag.zero q4 ({ base := 3, env := fun h => q5 }) (Scale.v (Params.d q2))
                               have q17 := Tropic.checked q4 ({ base := 3, env := fun h => q5 }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 3 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                 (Nat.pow 3 0)))) Tropic.Pack.zero) 3 rfl rfl
                               have q19 := fun (q1 : ¬Params.Width q2 1) => have q12 := (fun (q7 : Tropic.Cmp q4 (Scale.v (Params.d q2)) q5 q5) => have q11 := (@And.intro (@LE.le (NSA.Obj.El (fixed ℝ)) _ 0 1) (Scale.Mod (Params.d q2) 1)
                                 (Classical.byContradiction q10) q7 :); (q1 q11 :) :); have q18 := (Tropic.Mag.forceOut _ _ _ _ _ _ q6 _ _ q6 q12 q15 _ q16 q17 :); (Tropic.Mag.finish _ _ q18 :)
                               exact Classical.byContradiction q19))

    have x0 : x = 0 := Flat.smul_inj ha (m.digits_inj (by simpa [← smul_el] using hx))
    rw [x0]; simp

end Marquee
end OAI.NumberTheory.RankCircuits.Square
