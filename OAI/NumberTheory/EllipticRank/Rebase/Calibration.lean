-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Rebase.Invoice

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

namespace Params
variable (z : Params)

theorem mod_load_neg (e) : z.d.Mod (z.load (-e)) ↔ z.d.Mod (z.load e) := by
  rw [show z.load (-e) = -(z.load e) by unfold load; (suffices q0 : ∀ (e : ℤ) (capture : ℕ), HDiv.hDiv (α := ℝ) (Int.cast (-e)) (Nat.cast capture) = -HDiv.hDiv (α := ℝ) (Int.cast e) (Nat.cast capture) from (by
                                                         set_option backward.isDefEq.respectTransparency false in
                                                         let q6 : (Hy ℝ) := hnatCast z.n
                                                         have q7 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (hintCast (-e)) q6
                                                         let q16 := hintCast e / q6
                                                         have q17 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (hintCast e) q6
                                                         have q31 := fun (q1 : ShelfModel.Stage) => have q29 := (fun (q2 : ShelfModel.Sample → ℤ) (q3 : Rep q1 e q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ e _ q2
                                                           (@Transfer.Prog.models_empty q1) q3 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@instNegHy._proof_1 ℤ Int.instNegInt e) _ q8 :); have q10 := (Transfer.Prog.models_push _
                                                           (fun ρ => ℤ) (fixed ℤ) _ (-e) _ (fun i => -q2 i) (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast
                                                           (-e)) _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hintCast (-e)) _ (fun i => Int.cast (-q2 i)) (@Transfer.Prog.models_empty q1) q11 :);
                                                           have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast e) _ q8 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hintCast e) _
                                                           (fun i => Int.cast (q2 i)) (@Transfer.Prog.models_empty q1) q18 :); have q27 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 z.n q4) => have q13 := (Transfer.Prog.models_push _
                                                           (fun ρ => ℕ) (fixed ℕ) _ z.n _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast z.n) _ q13 :);
                                                           have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q6 _ (fun i => Nat.cast (q4 i)) q12 q14 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q6 _
                                                           (fun i => Nat.cast (q4 i)) q19 q14 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q16 _ (fun i => Int.cast (q2 i) / Nat.cast (q4 i))
                                                           (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q17 _ q20) :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@instNegHy._proof_1 ℝ Real.instNeg q16) _ q21 :);
                                                           have q23 := (Transfer.tr_eq _ _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q7 _ q15) q22 :); have q25 := (fun (q24 : ShelfModel.Sample) => q0 (q2 q24) (q4 q24) :);
                                                           (Transfer.doneBase q1 _ (Transfer.finish _ _ q23 q25) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q27 :) :);
                                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q29 :)
                                                         exact Transfer.doneClose _ _ q31); clear e; intro e capture); simp [neg_div]]
  constructor <;> intro h <;> (first
                               | (set_option backward.isDefEq.respectTransparency false in
                                  have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                  let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                  have q4 := @Iff.mp _ (¬Tropic.Cmp q3 (Tropic.Step.two q3) (Scale.v z.G) (Tropic.Step.one q3)) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                  have q5 := Tropic.Step.cmp_link q3 (Scale.v z.sharp) (Scale.v z.G) (Tropic.Step.one q3) (@And.right _ _ (@And.right _ _ (@Settings.on_G _))) (Tropic.Step.cmp_z _ _ _ _ q4)
                                  let q7 : (Hy ℝ) := hintCast e / hnatCast z.n
                                  have q8 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) fun h => q7) (Tropic.fork q3 2 (fun h => -load z e) fun h => Tropic.Step.zero q3) }) 2
                                    (-load z e) 7 rfl rfl
                                  have q9 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) fun h => q7) (Tropic.fork q3 2 (fun h => -load z e) fun h =>
                                    Tropic.Step.zero q3) }) 1 q7 7 rfl rfl
                                  have q10 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) fun h => q7) (Tropic.fork q3 2 (fun h => -load z e) fun h => Tropic.Step.zero q3) }) 3
                                    (Tropic.Step.zero q3) 7 rfl rfl
                                  have q11 := Tropic.Lin.radd _ _ _ _ q8 _ _ q9 _ _ q10 (Tropic.Op.negRow q3 q7)
                                  have q12 := Tropic.Lin.ofZero _ _ false q7 _ (Tropic.Lin.rzNeg _ _ _ q11)
                                  have q18 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) fun h => q7) (Tropic.fork q3 2 (fun h => -load z e) fun h => Tropic.Step.zero q3) }) 0
                                    (Tropic.Step.one q3) 7 rfl rfl
                                  have q21 := Tropic.checked q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) fun h => q7) (Tropic.fork q3 2 (fun h => -load z e) fun h => Tropic.Step.zero q3) })
                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                  have q23 := fun (q1 : ¬Scale.Mod (d z) (load z e)) => have q14 := (Tropic.Step.cmp_z q3 (Scale.v (d z)) q7 (Tropic.Step.one q3) q1 :); have q16 := (fun (q6 : ¬Tropic.Cmp q3 (Tropic.Step.two q3) q7
                                    (-load z e)) => have q13 := (Tropic.Lin.plus q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) fun h => q7) (Tropic.fork q3 2 (fun h => -load z e) fun h =>
                                    Tropic.Step.zero q3) }) false q7 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Lin.ofGood _ _ false q7 true _ _ q10 rfl) (Tropic.Pack.spot (Nat.pow 7 2))
                                    (Tropic.Lin.ofSmall _ _ false _ false _ _ q8 q6) :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q3 _ 1 q7 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q12 _ q13) 0
                                    (@Tropic.checked q3 _ _ 7 rfl rfl) q14 :) :); have q17 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q16) q14 :); have q19 := (Tropic.Mag.weak _ _ _ _ _ _ q8 _ _ q18 h q17
                                    (Tropic.Mag.rootMark q3 (Scale.v (d z))) :); have q20 := (Tropic.Mag.plus _ _ _ _ q19 _ (@Tropic.Mag.weak q3 _ _ _ q7 _ q9 _ _ q8 (Classical.byContradiction q16) q14 (@Tropic.Mag.twoMark q3 _)) :);
                                    have q22 := (Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ q9 q1 q5 _ q20 q21 :); (Tropic.Mag.finish _ _ q22 :)
                                  exact Classical.byContradiction q23)
                               | (set_option backward.isDefEq.respectTransparency false in
                                  let q2 := -load z e
                                  have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                  let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                  let q5 := Tropic.Step.one q4
                                  have q6 := @Iff.mp _ (¬Tropic.Cmp q4 (Tropic.Step.two q4) (Scale.v z.G) q5) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                  have q7 := Tropic.Step.cmp_link q4 (Scale.v z.sharp) (Scale.v z.G) q5 (@And.right _ _ (@And.right _ _ (@Settings.on_G _))) (Tropic.Step.cmp_z _ _ _ _ q6)
                                  have q9 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => hintCast e / hnatCast z.n) fun h =>
                                    Tropic.Step.zero q4) }) 1 q2 7 rfl rfl
                                  have q10 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => hintCast e / hnatCast z.n) fun h => Tropic.Step.zero q4) }) 2
                                    (hintCast e / hnatCast z.n) 7 rfl rfl
                                  have q11 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => hintCast e / hnatCast z.n) fun h => Tropic.Step.zero q4) }) 3
                                    (Tropic.Step.zero q4) 7 rfl rfl
                                  have q12 := Tropic.Lin.radd _ _ _ _ q9 _ _ q10 _ _ q11 (Tropic.Op.negRow q4 (hintCast e / hnatCast z.n))
                                  have q13 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzNeg _ _ _ q12)
                                  have q18 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => hintCast e / hnatCast z.n) fun h =>
                                    Tropic.Step.zero q4) }) 0 q5 7 rfl rfl
                                  have q21 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => hintCast e / hnatCast z.n) fun h => Tropic.Step.zero q4) })
                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                  have q23 := fun (q1 : ¬Scale.Mod (d z) q2) => have q16 := (fun (q8 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) q2 (hintCast e / hnatCast z.n)) => have q14 := (Tropic.Lin.plus q4
                                    ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => hintCast e / hnatCast z.n) fun h => Tropic.Step.zero q4) }) false q2 (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Lin.ofGood _ _ false q2 true _ _ q11 rfl) (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q10 q8) :); (Tropic.Lin.finish _ _ _ _ true _
                                    (@Tropic.spot_intro q4 _ 1 q2 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q13 _ q14) 0 (@Tropic.checked q4 _ _ 7 rfl rfl) (Tropic.Step.cmp_z q4 (Scale.v (d z)) q2 q5 q1) :) :);
                                    have q17 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q16) (Tropic.Step.cmp_z q4 (Scale.v (d z)) q2 q5 q1) :); have q19 := (Tropic.Mag.weak _ _ _ _ _ _ q10 _ _ q18 h q17
                                    (Tropic.Mag.rootMark q4 (Scale.v (d z))) :); have q20 := (Tropic.Mag.plus _ _ _ _ q19 _ (@Tropic.Mag.weak q4 _ _ _ q2 _ q9 _ _ q10 (Classical.byContradiction q16) (Tropic.Step.cmp_z q4 (Scale.v
                                    (d z)) q2 q5 q1) (@Tropic.Mag.twoMark q4 _)) :); have q22 := (Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ q9 q1 q7 _ q20 q21 :); (Tropic.Mag.finish _ _ q22 :)
                                  exact Classical.byContradiction q23))

theorem neg_fare (p e) : z.fare p (-e) = -(z.fare p e) := by
  unfold fare; (suffices q0 : ∀ (e : ℤ) (p : Nat.Primes) (capture : ℕ), Int.cast (-e) * Real.log (Nat.cast p.val) / Nat.cast capture = -(Int.cast e * Real.log (Nat.cast p.val) / Nat.cast capture) from (by
                   set_option backward.isDefEq.respectTransparency false in
                   let q8 := fixed ℝ
                   let q9 : (Hy ℝ) := hnatCast z.n
                   have q10 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (hintCast (-e) * HPrime.log p) q9
                   have q11 := @instMulHy._proof_1 ℝ Real.instMul (hintCast (-e)) (HPrime.log p)
                   have q17 := @hnatCast._proof_1 ℝ Real.instNatCast (HPrime.nat p)
                   let q28 := hintCast e * HPrime.log p
                   let q29 := q28 / q9
                   have q30 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q28 q9
                   have q31 := @instMulHy._proof_1 ℝ Real.instMul (hintCast e) (HPrime.log p)
                   have q49 := fun (q1 : ShelfModel.Stage) => have q47 := (fun (q2 : ShelfModel.Sample → ℤ) (q3 : Rep q1 e q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ e _ q2
                     (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@instNegHy._proof_1 ℤ Int.instNegInt e) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (-e) _ (fun i =>
                     -q2 i) (@Transfer.Prog.models_empty q1) q13 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast (-e)) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ (hintCast
                     (-e)) _ (fun i => Int.cast (-q2 i)) (@Transfer.Prog.models_empty q1) q15 :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast e) _ q12 :); have q33 := (Transfer.Prog.models_push _
                     (fun ρ => ℝ) q8 _ (hintCast e) _ (fun i => Int.cast (q2 i)) (@Transfer.Prog.models_empty q1) q32 :); have q45 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q18 := (Transfer.Prog.models_push _
                     (fun ρ => Nat.Primes) hPrimes _ p _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (HPrime.nat._proof_1 p) _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                     (fixed ℕ) _ (HPrime.nat p) _ (fun i => (q4 i).val) (@Transfer.Prog.models_empty q1) q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ (HPrime.num p) _ (fun i => Nat.cast (q4 i).val)
                     (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q17 _ q20) :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (HPrime.num p)) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ =>
                     ℝ) q8 _ (HPrime.log p) _ (fun i => Real.log (Nat.cast (q4 i).val)) q16 q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ (hintCast (-e) * HPrime.log p) _ (fun i => Int.cast (-q2 i) * Real.log (Nat.cast
                     (q4 i).val)) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q11 _ q23) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ (HPrime.log p) _ (fun i => Real.log (Nat.cast
                     (q4 i).val)) q33 q22 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ q28 _ (fun i => Int.cast (q2 i) * Real.log (Nat.cast (q4 i).val)) (@Transfer.Prog.models_empty q1)
                     (Transfer.Prog.rep_read _ _ _ _ _ q31 _ q34) :); have q43 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 z.n q6) => have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q6
                     (@Transfer.Prog.models_empty q1) q7 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast z.n) _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ q9 _ (fun i =>
                     Nat.cast (q6 i)) q24 q26 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ q9 _ (fun i => Nat.cast (q6 i)) q35 q26 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ q29 _ (fun i => Int.cast
                     (q2 i) * Real.log (Nat.cast (q4 i).val) / Nat.cast (q6 i)) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q30 _ q36) :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _
                     (@instNegHy._proof_1 ℝ Real.instNeg q29) _ q37 :); have q39 := (Transfer.tr_eq _ _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q10 _ q27) q38 :); have q41 := (fun (q40 : ShelfModel.Sample) => q0 (q2 q40) (q4 q40)
                     (q6 q40) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q39 q41) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q43 :) :); (Transfer.dischargeFixed _ _ _ _ _
                     (@Transfer.tr_std q1 Type Nat.Primes) q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q47 :)
                   exact Transfer.doneClose _ _ q49); clear p e; intro e p capture); simp [neg_div]

theorem safe_unwind (p) {q} (hq : z.Seat q) : z.Valid (z.unwind p q .canon) := by
  rw [unwind]; split
  · exact z.valid_canon.twist ((z.mod_load_neg _).mpr hq)
  · exact z.valid_canon

end Params

open HX.Obj
namespace Span
attribute [local implicit_reducible] sheets
variable {z : Plates true} [Rooted z] (b : Span z)

variable {s p} (hs : z.Live s) (hp : z.Has p)
include hs hp

theorem positive {m e} (hm : b.paper.Valid m) (he : b.paper.Seat e) :
    b.paper.cost s p m - b.paper.cost s p (m.twist e) =
      b.amount * z.G.res (z.fare p e * s.nu) := by
  have j := z.sub_twist s p m e
  rw [← b.invoice hs hp (hm.twist he) hm j,b.change_range hs hp (hm.twist he) hm j,
    ← z.range_powY hs hp (b.valid hm) (b.valid (hm.twist he))]
  exact ((b.fy hs hp m).cost _).trans (by
    rw [b.syncU.pow_cost hs hp (b.valid hm) (b.seat he),
      b.syncL.pow_cost hs hp (b.valid hm) (b.seat he), ← sub_mul]; rfl)

theorem negative {m e} (hm : b.paper.Valid m) (he : b.paper.Seat e) :
    b.paper.cost s p (m.twist (-(e:ℤˢ))) =
      b.paper.cost s p m + (show b.paper.G.R from b.amount * z.G.res (z.fare p e * s.nu)) := by
  have i := b.positive hs hp (hm.twist ((b.paper.mod_load_neg _).mpr he)) he
  rw [← Mode.twist_add,neg_add_cancel,Mode.twist_zero] at i
  linarith only [i]

theorem twist_rate {m e} (hm : b.paper.Valid m) (he : b.paper.d.Mod (b.paper.load e)) :
    b.paper.cost s p (m.twist e) =
      b.paper.cost s p m - (show b.paper.G.R from b.amount * z.G.res (z.fare p e * s.nu)) := by
  rcases le_total 0 e with l | l
  · obtain ⟨a,rfl⟩ : ∃ a : ℕˢ, e = a := by revert l; (suffices q0 : ∀ {x12 : ℤ}, (@LE.le ℤ instDistribLatticeOfLinearOrder.toSemilatticeInf.toLE (@OfNat.ofNat ℤ (nat_lit 0) Zero.toOfNat0) x12) → ∃ a, x12 = Nat.cast a from (by
                                                         set_option backward.isDefEq.respectTransparency false in
                                                         have q20 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1)
                                                           (@Transfer.tr_std q1 ℤ 0) :); have q18 := (fun (q2 : ShelfModel.Sample → ℤ) (q3 : Rep q1 e q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ e _ q2 q4 q3 :);
                                                           have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q5 :); have q14 := (fun (q7 : NSA.Obj.El (fixed ℕ)) (q8 : Reidx q1) (q9 : ShelfModel.Sample → ℕ)
                                                           (q10 : Rep q8.stage q7 q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ q9 (@Transfer.Prog.models_empty q8.stage) q10 :);
                                                           have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt q7) _ q11 :); (Transfer.tr_eq _ _ _ (hnatCast q7) _ _ (Rep.reidx q3 q8) q12 :) :);
                                                           have q15 := (@Transfer.tr_ex q1 (fixed ℕ) (fun i => ℕ) (fun a => e = hnatCast a) (fun i a => q2 i = Nat.cast a) (@Transfer.tr_std q1 Type ℕ) q14 :); have q17 := (Transfer.finish _ _
                                                           (Transfer.tr_arrow _ _ _ _ q6 q15) (fun (q16 : ShelfModel.Sample) => @q0 (q2 q16)) :); (Transfer.doneBase q1 _ q17 :) :);
                                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q18 :)
                                                         exact Transfer.doneClose _ _ q20); clear e he; intro e); intro h; use Int.toNat e; omega
    linarith only [b.positive hs hp hm (show b.paper.Seat a from he)]
  · obtain ⟨a,rfl⟩ : ∃ a : ℕˢ, e = -(a:ℤˢ) := by revert l; (suffices q0 : ∀ {x12 : ℤ}, (@LE.le ℤ instDistribLatticeOfLinearOrder.toSemilatticeInf.toLE x12 (@OfNat.ofNat ℤ (nat_lit 0) Zero.toOfNat0)) → ∃ a, x12 = -Nat.cast a from (by
                                                               set_option backward.isDefEq.respectTransparency false in
                                                               have q22 := fun (q1 : ShelfModel.Stage) => have q20 := (fun (q2 : ShelfModel.Sample → ℤ) (q3 : Rep q1 e q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℤ)
                                                                 (fixed ℤ) _ e _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ 0 _ (fun i => 0) q4 (@Transfer.tr_std q1 ℤ 0) :);
                                                                 have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q5 :); have q16 := (fun (q7 : NSA.Obj.El (fixed ℕ)) (q8 : Reidx q1) (q9 : ShelfModel.Sample → ℕ)
                                                                 (q10 : Rep q8.stage q7 q9) => have q11 := (@instNegHy._proof_1 ℤ Int.instNegInt (hnatCast q7) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ q9
                                                                 (@Transfer.Prog.models_empty q8.stage) q10 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt q7) _ q12 :);
                                                                 have q14 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hnatCast q7) _ (fun i => Nat.cast (q9 i)) (@Transfer.Prog.models_empty q8.stage) q13 :);
                                                                 (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx q3 q8) (Transfer.Prog.rep_read _ _ _ _ _ q11 _ q14) :) :); have q17 := (@Transfer.tr_ex q1 (fixed ℕ) (fun i => ℕ) (fun a =>
                                                                 e = -hnatCast a) (fun i a => q2 i = -Nat.cast a) (@Transfer.tr_std q1 Type ℕ) q16 :); have q19 := (Transfer.finish _ _ (Transfer.tr_arrow _ _ _ _ q6 q17) (fun
                                                                 (q18 : ShelfModel.Sample) => @q0 (q2 q18)) :); (Transfer.doneBase q1 _ q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q20 :)
                                                               exact Transfer.doneClose _ _ q22); clear e he; intro e); intro h; use Int.toNat (-e); omega
    have t : b.paper.Seat a := (b.paper.mod_load_neg _).mp he
    rw [b.negative hs hp hm t,z.neg_fare,neg_mul,Scale.res_neg]
    · ring

variable {q} (hq : b.paper.Seat q)
include hq

theorem loose :
    b.paper.tray s p q (z.unwind p q .canon) = (b.paper.Y₂ s p).rollIm (show b.paper.G.R from (z.B / 2 : z.G.R)) := by
  refine (b.port hs hp hq (show b.paper.Valid (z.unwind p q .canon) from
    b.paper.safe_unwind p hq)).tray.symm.trans ?_
  rw [z.tray_unwind hs hp (b.seat hq)]
  exact (b.fy₂ hs hp).roll_down
    ((b.syncU.free_knot₂ hs hp).inf_rollIm (z.free_Y₂_mass hs hp) _)

theorem loose_dim :
    (b.paper.tray s p q (z.unwind p q .canon)).dim =
      (show b.paper.G.R from (3 * z.B / 2 * (b.amount * z.G.res s.mu) : z.G.R)) := by
  rw [b.loose hs hp hq]
  have bp := z.B_pos
  exact ((b.double_free hs hp).dim_rollIm _).trans (by
    rw [max_eq_left (show 0 ≤ z.B/2 by linarith),max_eq_left (by linarith)]; ring)

omit hq in
theorem cost_zero : b.paper.cost s p .canon = 0 := by
  have i := b.loose_dim hs hp b.paper.zero_seat
  rw [z.unwind_seat_zero] at i
  rw [b.ledger hs hp,i,sub_self]

open Classical in
theorem basin_dim {m} (hm : b.paper.Valid m) :
    (b.paper.tray s p q m).dim =
      (show b.paper.G.R from (3 * z.B / 2 * (b.amount * z.G.res s.mu) : z.G.R)) + b.paper.cost s p m -
        (if p = z.q then (show b.paper.G.R from b.amount * z.G.res (z.fare z.q q * s.nu)) else 0) := by
  have d := b.tray_diff hs hp hq
    (show b.paper.Valid (z.unwind p q .canon) from b.paper.safe_unwind p hq) hm
  rw [b.loose_dim hs hp hq,Params.unwind] at d
  by_cases e : p = z.q
  · subst p
    rw [if_pos rfl,b.negative hs hp b.paper.valid_canon hq,b.cost_zero hs hp] at d
    rw [if_pos rfl]
    linarith only [d]
  · rw [if_neg e,b.cost_zero hs hp] at d
    rw [if_neg e]
    linarith only [d]

end Span

end OAI.NumberTheory.RankCircuits.Square
