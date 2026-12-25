-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Initial.Cart.Bench

/-!
# Row version of dyadic mask pole

The argument of OAI.NumberTheory.RankCircuits.Square.STA.MaskPole, applied to a rectangular row.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj Yard Curve Curve.Bundle SaleRow
set_option synthInstance.maxSize 4096

open scoped CastFees
namespace Station.Ticket
open Params Chassis Sheets Plates Trial Factory

variable {z : Station} {s : Slot} {x y : ℝˢ} {n : ℕ} {i : ℕˢ}
    (a : z.Ticket s x i) (b : z.Ticket s y i)
    (A : Fin (n+1) → z.branch)

theorem bench : z.Bench (a.deck (z.untwist i .canon)) (z.perron s x i) :=
  .mk _ a.straight

include a in
private theorem pull_MMN (ha : ∀ j, z.CheapB (A j)) :
    (((block n (z.perron s x i)).prod (z.perron s y i)).preimage
      (stripe (fun j => z.br s (A j))).graph).zone = z.MMN s x y A := by
  let row := stripe (fun j => z.column s x (A j))
  let g := z.ver s (z.powMat z.q (-i))
  have e : (stripe (fun j => z.br s (A j))).comp (block n (z.perron s x i)) =
      g.comp (-row) := by
    unfold row column
    rw [stripe_neg, neg_neg, comp_stripe, stripe_block]
    congr 1; funext j
    have h : (z.br s (A j)).comp g = g.comp (z.br s (A j)) :=
      z.br_scalar_comm a.live a.seat.cheapNeg (ha j)
    rw [perron, ← Hom.comp_assoc,h,Hom.comp_assoc]
  unfold MMN
  congr 1; ext v
  simp [rowN]
  rw [← Hom.comp_apply,e,Hom.comp_apply,perron,Hom.comp_apply,Hom.neg_apply]
  exact ⟨fun h => neg_eq_iff_add_eq_zero.mp (a.turnBack.1 h), fun h =>
    congrArg g.apply (neg_eq_iff_add_eq_zero.mpr h)⟩

private theorem credit_bound {P H B : z.G.R} {v : ℝˢ}
    (h : (P+B : z.G.R) ≤ₐ[z.h.v] (H:ℝˢ)) (k : H ≤ z.G.res v) (m : z.G.Mod v) :
    (P:ℝˢ) ≤ₐ[z.r.v] v - B := by (set_option backward.isDefEq.respectTransparency false in
                                  let q2 := z.toSettings
                                  let q3 := Scale.v q2.r
                                  let q4 := q2.G
                                  have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                  let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                  let q8 := Scale.R.val P - (v - Scale.R.val B)
                                  let q9 := max q8 0
                                  let q10 := Tropic.Step.zero q7
                                  let q11 := Tropic.Op.sub q7 q9 q10
                                  let q12 := Scale.R.val (Scale.res q4 v)
                                  let q13 := v - q12
                                  let q14 := Tropic.Step.one q7
                                  let q15 := Scale.v q2.h
                                  let q16 := Scale.v q4
                                  let q17 := Scale.R.val (P + B) - Scale.R.val H
                                  let q18 := Tropic.Op.sub q7 (Scale.R.val H) q12
                                  let q19 : (Tropic.Basis q7) := { base := 35, env := Tropic.fork q7 10 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q13) fun h => q14) (Tropic.fork q7 2 (fun h => q9) (Tropic.fork q7 3
                                                                     (fun h => q11) fun h => q15))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => Tropic.Step.cost q7 q15) (Tropic.fork q7 6 (fun h => q16) fun h => Tropic.Step.cost q7 q16))
                                                                     (Tropic.fork q7 8 (fun h => v - Scale.R.val B) (Tropic.fork q7 9 (fun h => Scale.R.val B) fun h => v)))) (Tropic.fork q7 15 (Tropic.fork q7 12 (Tropic.fork q7 11 (fun h =>
                                    q8) fun h => Scale.R.val P) (Tropic.fork q7 13 (fun h => Tropic.Op.sub q7 q9 q8) (Tropic.fork q7 14 (fun h => q10) fun h => Scale.R.val P + Scale.R.val B))) (Tropic.fork q7 18 (Tropic.fork q7 16 (fun h =>
                                    q17) (Tropic.fork q7 17 (fun h => Scale.R.val H) fun h => Tropic.Op.sub q7 (max q17 0) q17)) (Tropic.fork q7 19 (fun h => max q17 0) (Tropic.fork q7 20 (fun h => q18) fun h => q12)))) }
                                  have q20 := Tropic.spot_intro q7 q19 8 (v - Scale.R.val B) 35 rfl rfl
                                  have q21 := Tropic.spot_intro q7 q19 9 (Scale.R.val B) 35 rfl rfl
                                  have q22 := Tropic.Lin.radd _ _ _ _ q20 _ _ q21 _ _ (Tropic.spot_intro q7 q19 10 v 35 rfl rfl) (Tropic.Op.subRow q7 v (Scale.R.val B))
                                  have q23 := Tropic.spot_intro q7 q19 12 (Scale.R.val P) 35 rfl rfl
                                  have q24 := Tropic.Op.subRow q7 (Scale.R.val P) (v - Scale.R.val B)
                                  have q25 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q19 11 q8 35 rfl rfl) _ _ q20 _ _ q23 q24
                                  have q26 := Tropic.Lin.rzPlus _ _ _ q22 _ (Tropic.Lin.rzNeg _ _ _ q25)
                                  have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q19 _ _ (@Tropic.spot_intro q7 q19 13 _ 35 rfl rfl) q8 _ (Tropic.spot_intro q7 q19 11 q8 35 rfl rfl) q9 _ (@Tropic.spot_intro q7 q19 2 q9 35 rfl rfl)
                                    (@Tropic.Op.subRow q7 q9 q8)) _ (@Tropic.Lin.rzNeg q7 q19 _ (@Tropic.Lin.radd q7 q19 q11 _ (@Tropic.spot_intro q7 q19 3 q11 35 rfl rfl) q10 _ (@Tropic.spot_intro q7 q19 14 q10 35 rfl rfl) q9 _
                                    (@Tropic.spot_intro q7 q19 2 q9 35 rfl rfl) (@Tropic.Op.subRow q7 q9 q10)))
                                  have q28 := Tropic.spot_intro q7 q19 17 (Scale.R.val H) 35 rfl rfl
                                  have q29 := Tropic.spot_intro q7 q19 15 (Scale.R.val P + Scale.R.val B) 35 rfl rfl
                                  have q30 := Tropic.Op.subRow q7 (Scale.R.val P + Scale.R.val B) (Scale.R.val H)
                                  have q31 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q19 16 q17 35 rfl rfl) _ _ q28 _ _ q29 q30
                                  have q32 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q19 _ (@Tropic.Lin.radd q7 q19 _ _ q23 _ _ q21 _ _ (@Tropic.spot_intro q7 q19 15 _ 35 rfl rfl) rfl)) _ q31
                                  have q33 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q19 20 q18 35 rfl rfl) _ _ (Tropic.spot_intro q7 q19 21 q12 35 rfl rfl) _ _ q28 (Tropic.Op.subRow q7 (Scale.R.val H) q12)
                                  have q34 := Tropic.Lin.rzPlus _ _ _ q33 _ (@Tropic.Lin.rzNeg q7 q19 _ (@Tropic.Lin.radd q7 q19 q13 _ (@Tropic.spot_intro q7 q19 0 q13 35 rfl rfl) q12 _ (Tropic.spot_intro q7 q19 21 q12 35 rfl rfl) v _
                                    (Tropic.spot_intro q7 q19 10 v 35 rfl rfl) (@Tropic.Op.subRow q7 v q12)))
                                  have q35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q19 _ (@Tropic.Lin.radd q7 q19 _ _ (@Tropic.spot_intro q7 q19 18 _ 35 rfl rfl) q17 _ (Tropic.spot_intro q7 q19 16 q17 35 rfl rfl) _ _
                                    (@Tropic.spot_intro q7 q19 19 _ 35 rfl rfl) (@Tropic.Op.subRow q7 _ q17))) _ q34
                                  have q36 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q26 _ q27) _ (Tropic.Lin.rzPlus _ _ _ q32 _ q35)
                                  have q37 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q10)
                                  have q38 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q7 q19 14 q10 35 rfl rfl) q37
                                  have q40 := Tropic.Lin.ofGood _ _ false q9 true _ _ (Tropic.spot_intro q7 q19 14 q10 35 rfl rfl) rfl
                                  let q46 := Tropic.Step.two q7
                                  have q47 := @Iff.mp _ (¬Tropic.Cmp q7 q46 q16 q14) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q2))
                                  have q48 := Tropic.Step.cmp_link q7 (Scale.v q2.sharp) q16 q14 (@And.right _ _ (@Settings.on_sharp q2)) (Tropic.Step.cmp_z _ _ _ _ q47)
                                  have q70 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 q15 q3)
                                  have q75 := @Iff.mp _ (¬Tropic.Cmp q7 q3 q15 q14) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))
                                  have q76 := Tropic.Mag.weak _ _ _ q46 _ _ (Tropic.spot_intro q7 q19 4 q15 35 rfl rfl) _ _ (@Tropic.spot_intro q7 q19 5 _ 35 rfl rfl) (Tropic.Step.cost_lb q7 q15) (Tropic.Step.cmp_z _ _ _ _ q75) q70
                                  have q77 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q19 _ q15 _ (@Tropic.spot_intro q7 q19 5 _ 35 rfl rfl) (@Tropic.Mag.leftMark q7 _ q15 q3 (@Tropic.Mag.rootMark q7 _))) _ q76
                                  have q78 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q19 _ _ (@Tropic.Mag.ofOne q7 q19 _ (Tropic.spot_intro q7 q19 1 q14 35 rfl rfl))) _ q77
                                  have q79 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 1 q14 35 rfl rfl) _ _ (Tropic.spot_intro q7 q19 4 q15 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                    (@Settings.on_h q2))) q48 _ q78 (@Tropic.checked q7 q19 _ 35 rfl rfl)
                                  have q83 := Tropic.Lin.ofGood _ _ true q11 false _ _ (@Tropic.spot_intro q7 q19 18 _ 35 rfl rfl) (Tropic.Op.maxX q7 q17 q10)
                                  have q85 := @Iff.mp _ (Tropic.Good q7 true true q18) (Tropic.Op.leSub q7 (Scale.R.val H) q12) (@Iff.mp _ _ (@RTrop.le q4 H _) k)
                                  have q86 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q7 q19 20 q18 35 rfl rfl) q85
                                  have q100 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q16 q3) q15)
                                  have q101 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q100)
                                  have q104 := @Iff.mp _ (¬Tropic.Cmp q7 q16 q14 q13) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx q4 v) m)
                                  have q105 := Tropic.checked q7 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 35 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))))) 35 rfl rfl
                                  have q107 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q19 _ _ (@Tropic.Mag.ofOne q7 q19 _ (Tropic.spot_intro q7 q19 1 q14 35 rfl rfl))) _ (@Tropic.Mag.plus q7 q19 _ _
                                    (@Tropic.Mag.marked q7 q19 _ q15 _ (@Tropic.spot_intro q7 q19 5 _ 35 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ q15 q100)) _ (@Tropic.Mag.weak q7 q19 _ q46 q15 _
                                    (Tropic.spot_intro q7 q19 4 q15 35 rfl rfl) _ _ (@Tropic.spot_intro q7 q19 5 _ 35 rfl rfl) (Tropic.Step.cost_lb q7 q15) (Tropic.Step.cmp_z _ _ _ _ q75) (@Tropic.Mag.twoMark q7 _)))
                                  have q108 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 1 q14 35 rfl rfl) _ _ (Tropic.spot_intro q7 q19 4 q15 35 rfl rfl) q75 q48 _ q107 (@Tropic.checked q7 q19 _ 35 rfl rfl)
                                  have q109 := @Iff.mp _ (¬Tropic.Cmp q7 q15 q16 q14) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.on_G q2)))
                                  have q110 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q19 _ _ (@Tropic.Mag.ofOne q7 q19 _ (Tropic.spot_intro q7 q19 1 q14 35 rfl rfl))) _ (@Tropic.Mag.plus q7 q19 _ _
                                    (@Tropic.Mag.marked q7 q19 _ q16 _ (@Tropic.spot_intro q7 q19 7 _ 35 rfl rfl) (@Tropic.Mag.leftMark q7 _ q16 q3 (Tropic.Mag.leftMark _ _ _ _ q100))) _ (@Tropic.Mag.weak q7 q19 _ q46 q16 _
                                    (Tropic.spot_intro q7 q19 6 q16 35 rfl rfl) _ _ (@Tropic.spot_intro q7 q19 7 _ 35 rfl rfl) (@Tropic.Step.cost_lb q7 q16) (Tropic.Step.cmp_z _ _ _ _ q47) (@Tropic.Mag.twoMark q7 _)))
                                  have q111 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 1 q14 35 rfl rfl) _ _ (Tropic.spot_intro q7 q19 6 q16 35 rfl rfl) q109 q48 _ q110 (@Tropic.checked q7 q19 _ 35 rfl rfl)
                                  have q113 := fun (q1 : ¬AlmostLE q3 (Scale.R.val P) (v - Scale.R.val B)) => have q45 := (fun (q44 : ¬Tropic.Cmp q7 q3 q14 q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q44) :);
                                    have q49 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q45) q48 :); have q51 := (fun (q39 : ¬Tropic.Good q7 false false (Tropic.Op.sub q7 q9 q8)) =>
                                    have q41 := (Tropic.Lin.ofGood _ _ false q9 true _ _ (Tropic.spot_intro q7 q19 3 q11 35 rfl rfl) (Tropic.Op.maxComp q7 q8 q10 q39) :); have q42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 35 14))) q40 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))) q41 :); have q43 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q19 _ q9 _ (@Tropic.Lin.radd q7 q19 q11 _
                                    (@Tropic.spot_intro q7 q19 3 q11 35 rfl rfl) q10 _ (Tropic.spot_intro q7 q19 14 q10 35 rfl rfl) q9 _ (Tropic.spot_intro q7 q19 2 q9 35 rfl rfl) (@Tropic.Op.subRow q7 q9 q10))) _ q42 :);
                                    (Tropic.Lin.finish q7 q19 false q9 true (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.spot_intro q7 q19 2 q9 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3))
                                    (Tropic.Pack.spot (Nat.pow 35 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 14))) (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 35 3))))) q43 0 (@Tropic.checked q7 q19 _ 35 rfl rfl) q49 :) :); have q52 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q51) :); have q53 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _
                                    (@Tropic.spot_intro q7 q19 13 _ 35 rfl rfl) q52 :); have q54 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 14)) q38 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13))) q53 :);
                                    have q55 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q36) _ q54 :); have q62 := (fun (q57 : Tropic.Good q7 false false q11) => have q58 := (Tropic.Lin.ofGood _ _ false q9 true _ _
                                    (Tropic.spot_intro q7 q19 3 q11 35 rfl rfl) q57 :); have q59 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 14))) q40 (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 35 3))) q58 :); have q60 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q19 _ q9 _ (@Tropic.Lin.radd q7 q19 q11 _ (Tropic.spot_intro q7 q19 3 q11 35 rfl rfl) q10 _
                                    (Tropic.spot_intro q7 q19 14 q10 35 rfl rfl) q9 _ (Tropic.spot_intro q7 q19 2 q9 35 rfl rfl) (@Tropic.Op.subRow q7 q9 q10))) _ q59 :); (Tropic.Lin.finish q7 q19 false q9 true (Tropic.Pack.spot
                                    (Nat.pow 35 2)) (Tropic.spot_intro q7 q19 2 q9 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.spot (Nat.pow 35 14))) (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 35 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))))) q60 0
                                    (@Tropic.checked q7 q19 _ 35 rfl rfl) q49 :) :); have q69 := (fun (q64 : ¬Tropic.Cmp q7 q46 q9 q11) => have q65 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                    (Tropic.spot_intro q7 q19 3 q11 35 rfl rfl) q64 :); have q66 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 14))) q40 (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 35 3))) q65 :); have q67 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q19 _ q9 _ (@Tropic.Lin.radd q7 q19 q11 _ (Tropic.spot_intro q7 q19 3 q11 35 rfl rfl) q10 _
                                    (Tropic.spot_intro q7 q19 14 q10 35 rfl rfl) q9 _ (Tropic.spot_intro q7 q19 2 q9 35 rfl rfl) (@Tropic.Op.subRow q7 q9 q10))) _ q66 :); (Tropic.Lin.finish q7 q19 false q9 true (Tropic.Pack.spot
                                    (Nat.pow 35 2)) (Tropic.spot_intro q7 q19 2 q9 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.spot (Nat.pow 35 14))) (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 35 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))))) q67 0
                                    (@Tropic.checked q7 q19 _ 35 rfl rfl) q49 :) :); have q71 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 2 q9 35 rfl rfl) _ _ (Tropic.spot_intro q7 q19 3 q11 35 rfl rfl)
                                    (Classical.byContradiction q69) q49 q70 :); have q81 := (fun (q56 : Tropic.Promo q7 true q11 (max q17 0)) => have q63 := (Tropic.Step.cmp_link _ q46 _ _ (@Tropic.Step.promo_cmp q7 q11 _ _ q56) q62 :);
                                    have q72 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 q19 _ q46 q11 _ (Tropic.spot_intro q7 q19 3 q11 35 rfl rfl) _ _ (@Tropic.spot_intro q7 q19 19 _ 35 rfl rfl)
                                    (@Tropic.Step.promo_cmp q7 q11 _ _ q56) q62 (@Tropic.Mag.twoMark q7 _)) _ q71 :); have q73 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 q19 _ q3 q14 _ (Tropic.spot_intro q7 q19 1 q14 35 rfl rfl) q9 _
                                    (Tropic.spot_intro q7 q19 2 q9 35 rfl rfl) (Classical.byContradiction q45) q48 (@Tropic.Mag.rightMark q7 _ q15 q3 (@Tropic.Mag.rootMark q7 _))) _ q72 :); have q74 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                    (@Tropic.spot_intro q7 q19 19 _ 35 rfl rfl) _ _ (Tropic.spot_intro q7 q19 1 q14 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) h) q63 _ q73 (@Tropic.checked q7 q19 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _
                                    (Tropic.Mag.joinOut _ _ _ _ q74 q79) :) :); have q82 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q7 q19 19 _ 35 rfl rfl) q81 :); have q84 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 35 19))) q82 (Tropic.Pack.spot (Nat.pow 35 18)) q83 :); have q96 := (fun (q90 : Tropic.Good q7 true true q11) => have q91 := (Tropic.Step.sign_zero _ q11
                                    (Tropic.Op.maxY q7 q8 q10) q90 :); have q92 := (Tropic.Lin.ofGood _ _ false q9 true _ _ (Tropic.spot_intro q7 q19 3 q11 35 rfl rfl) q91 :); have q93 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 35 14))) q40 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))) q92 :); have q94 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q19 _ q9 _ (@Tropic.Lin.radd q7 q19 q11 _
                                    (Tropic.spot_intro q7 q19 3 q11 35 rfl rfl) q10 _ (Tropic.spot_intro q7 q19 14 q10 35 rfl rfl) q9 _ (Tropic.spot_intro q7 q19 2 q9 35 rfl rfl) (@Tropic.Op.subRow q7 q9 q10))) _ q93 :);
                                    (Tropic.Lin.finish q7 q19 false q9 true (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.spot_intro q7 q19 2 q9 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3))
                                    (Tropic.Pack.spot (Nat.pow 35 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 14))) (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 35 3))))) q94 0 (@Tropic.checked q7 q19 _ 35 rfl rfl) q49 :) :); have q98 := (fun (q5 : ¬Tropic.Promo q7 false q11 q13) => have q87 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                    (Tropic.spot_intro q7 q19 0 q13 35 rfl rfl) q5 :); have q88 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 20))) q86 (Tropic.Pack.spot (Nat.pow 35 0)) q87 :);
                                    have q89 := (Tropic.Lin.plus _ _ _ _ _ q55 _ (Tropic.Lin.plus _ _ _ _ _ q84 _ q88) :); (Tropic.Lin.finish q7 q19 true q11 true (Tropic.Pack.spot (Nat.pow 35 3)) (@Tropic.spot_intro q7 _ 3 q11 35 rfl rfl)
                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 8)) (Tropic.Pack.spot (Nat.pow 35 9)))
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 35 12)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.Pack.spot (Nat.pow 35 11))) (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 35 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.spot (Nat.pow 35 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2)))))))
                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 12)) (Tropic.Pack.spot (Nat.pow 35 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 35 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 16)) (Tropic.Pack.spot (Nat.pow 35 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 15))))) (Tropic.Pack.plus
                                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 18)) (Tropic.Pack.spot (Nat.pow 35 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 19))))) (Tropic.Pack.plus
                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 20)) (Tropic.Pack.spot (Nat.pow 35 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 17)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.spot (Nat.pow 35 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10))))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 14))
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 19))) (Tropic.Pack.spot (Nat.pow 35 18))) (Tropic.Pack.plus
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 20))) (Tropic.Pack.spot (Nat.pow 35 0))))) q89 0 (@Tropic.checked q7 q19 _ 35 rfl rfl) q96 :) :); have q99 := (Tropic.Step.promo_cmp _ _ _ _
                                    (Classical.byContradiction q98) :); have q102 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 1 q14 35 rfl rfl) _ _ (Tropic.spot_intro q7 q19 2 q9 35 rfl rfl)
                                    (Classical.byContradiction q45) q48 q101 :); have q103 := (Tropic.Mag.plus _ _ _ _ q102 _ (@Tropic.Mag.plus q7 q19 _ _ (@Tropic.Mag.weak q7 q19 _ q46 q11 _
                                    (Tropic.spot_intro q7 q19 3 q11 35 rfl rfl) q13 _ (Tropic.spot_intro q7 q19 0 q13 35 rfl rfl) q99 q62 (@Tropic.Mag.twoMark q7 _)) _ (@Tropic.Mag.weak q7 q19 _ q46 q9 _
                                    (Tropic.spot_intro q7 q19 2 q9 35 rfl rfl) q11 _ (Tropic.spot_intro q7 q19 3 q11 35 rfl rfl) (Classical.byContradiction q69) q49 (@Tropic.Mag.twoMark q7 _))) :);
                                    have q106 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 0 q13 35 rfl rfl) _ _ (Tropic.spot_intro q7 q19 1 q14 35 rfl rfl) q104 (Tropic.Step.cmp_link _ q46 _ _ q99 q62) _ q103 q105 :);
                                    have q112 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q106 q108) q111 :); (Tropic.Mag.finish _ _ q112 :)
                                  exact Classical.byContradiction q113)

variable (price : PriceN z.toPlates n)
    (app : 1 ≼ₐ[z.G.v] s.mu) (hd : z.Dyad s)
    (ha : ∀ j, z.OkB (A j)) (hc : ∀ j, z.CheapB (A j)) (ht : ∀ j, z.htB (A j) ≤ 0)

include price app hd ha hc ht

set_option maxHeartbeats 4000000 in
private theorem booked_row (hw : x + z.credit ≤ₐ[z.sharp.v] y) :
    ((a.deck (z.untwist i .canon)).rack n).Budget z.r (b.deck (z.untwist i .canon))
      ((z.ver s z.bank).comp (stripe (fun j => z.br s (A j))))
      (y*s.nu + z.K0*s.self - b.base) := by
  have cv : z.CheapB (z.vert z.bank) := by simpa using z.bank_cheap
  have cb (j) : z.CheapB (z.booked (A j)) := by
    change z.CheapB (z.vert z.bank * A j)
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := z.toParams
     let q3 := q2.toSettings
     have q4 := Settings.finite q3
     let q5 := vert q2 (bank q2)
     let q6 := q5 * A j
     have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
     let q9 := q3.bar
     let q10 := Tropic.Step.one q8
     have q11 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q3.u) q9 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
     have q12 := Tropic.Step.cmp_link q8 (Scale.v q3.r) q9 q10 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q11)
     let q14 := Tropic.Step.two q8
     let q15 := priceB q2 q6
     let q16 := priceB q2 q5
     let q17 := priceB q2 (A j)
     let q18 := q16 + q17
     let q19 := Tropic.Op.sub q8 q15 q18
     let q20 : (Tropic.Basis q8) := { base := 11, env := Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q10) (Tropic.fork q8 1 (fun h => q15) fun h => q16)) (Tropic.fork q8 3 (fun h => q17) (Tropic.fork q8 4 (fun h => q18) fun h => q19)) }
     have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q20 2 q16 11 rfl rfl) _ _ (Tropic.spot_intro q8 q20 3 q17 11 rfl rfl) _ _ (Tropic.spot_intro q8 q20 4 q18 11 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q18)
     have q22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q20 5 q19 11 rfl rfl) _ _ (Tropic.spot_intro q8 q20 4 q18 11 rfl rfl) _ _ (Tropic.spot_intro q8 q20 1 q15 11 rfl rfl) (Tropic.Op.subRow q8 q15 q18)
     have q23 := Tropic.Lin.ofZero _ _ true q15 _ (Tropic.Lin.rzPlus _ _ _ q21 _ q22)
     have q33 := @Iff.mp _ (Tropic.Good q8 true true q19) (Tropic.Op.leSub q8 q15 q18) (priceB_mul q2 q5 (A j))
     have q34 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q8 q20 5 q19 11 rfl rfl) q33
     let q38 := Scale.v (Params.d q2)
     have q45 := Tropic.checked q8 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))) 11 rfl rfl
     have q47 := fun (q1 : ¬CheapB q2 q6) => have q29 := (fun (q24 : Tropic.Cmp q8 q14 q15 q17) => have q25 := (Tropic.Step.cmp_link _ _ _ _ q24 (@Tropic.Step.cmp_z q8 _ q15 q10 q1) :); have q26 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q8 q20 3 q17 11 rfl rfl) _ _ (Tropic.spot_intro q8 q20 0 q10 11 rfl rfl) (hc j) q25 (@Tropic.Mag.rootMark q8 _) :); have q27 := (Tropic.Mag.plus _ _ _ _ q26 _ (@Tropic.Mag.weak q8 q20 _ q14 q15 _
       (Tropic.spot_intro q8 q20 1 q15 11 rfl rfl) q17 _ (Tropic.spot_intro q8 q20 3 q17 11 rfl rfl) q24 (@Tropic.Step.cmp_z q8 _ q15 q10 q1) (@Tropic.Mag.twoMark q8 _)) :); have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q8 q20 0 q10 11 rfl rfl) _ _ (Tropic.spot_intro q8 q20 1 q15 11 rfl rfl) q1 q12 _ q27 (@Tropic.checked q8 q20 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q28 :) :); have q30 := (Tropic.Lin.ofSmall _ _ true _ true _ _
       (Tropic.spot_intro q8 q20 3 q17 11 rfl rfl) q29 :); have q31 := (Tropic.Lin.plus q8 q20 true q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) q23
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q30 :); have q39 := (fun (q36 : Tropic.Good q8 true true q15) => have q37 := (Tropic.Step.sign_zero q8 q15 (priceB_nonneg q2 q6) q36 :);
       (Tropic.Step.cmp_z q8 q38 q15 q10 q1 q37 :) :); have q41 := (fun (q13 : ¬Tropic.Cmp q8 q14 q15 q16) => have q32 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q20 2 q16 11 rfl rfl) q13 :);
       have q35 := (Tropic.Lin.plus q8 q20 true q15 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q32 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) q34 :); (Tropic.Lin.finish q8 q20 true q15 true (Tropic.Pack.spot
       (Nat.pow 11 1)) (@Tropic.spot_intro q8 _ 1 q15 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Lin.plus _ _ _ _ _ q31 _ q35) 0
       (@Tropic.checked q8 q20 _ 11 rfl rfl) q39 :) :); have q42 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q41) (Tropic.Step.cmp_z q8 q38 q15 q10 q1) :); have q43 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q8 q20 2 q16 11 rfl rfl) _ _ (Tropic.spot_intro q8 q20 0 q10 11 rfl rfl) cv q42 (Tropic.Mag.rootMark q8 q38) :); have q44 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q20 1 q15 11 rfl rfl) _ _
       (Tropic.spot_intro q8 q20 2 q16 11 rfl rfl) (Classical.byContradiction q41) (Tropic.Step.cmp_z q8 q38 q15 q10 q1) (Tropic.Mag.twoMark q8 q38) :); have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q8 q20 0 q10 11 rfl rfl) _ _ (Tropic.spot_intro q8 q20 1 q15 11 rfl rfl) q1 q12 _ (Tropic.Mag.plus _ _ _ _ q43 _ q44) q45 :); (Tropic.Mag.finish _ _ q46 :)
     exact Classical.byContradiction q47)
  rw [comp_stripe, show (fun j => (z.ver s z.bank).comp (z.br s (A j))) =
      (fun j => z.br s (z.booked (A j))) from funext fun j =>
        (z.br_mul a.live cv (hc j)).symm]
  have h := (a.bench.rack n).pole_le b.bench (stripe (fun j => z.br s (z.booked (A j))))
  rw [← base,pull_MMN a _ cb] at h
  refine ⟨le_rfl,?_⟩
  have k : z.height (z.MMN s x y (fun j => z.booked (A j))) ≤ z.G.res (y*s.nu + z.K0*s.self) :=
    price A a.live app a.wide b.wide hd ha ht hw
  exact credit_bound h k (by (set_option backward.isDefEq.respectTransparency false in
                              let q2 := z.toParams
                              let q3 := q2.toSettings
                              let q4 := q3.G
                              let q5 := q2.K0
                              let q6 := q5 * Slot.self s
                              let q7 := y * Slot.nu s + q6
                              have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                              let q9 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                              let q10 := Scale.v q3.u
                              let q11 := q3.bar
                              let q12 := Tropic.Step.one q9
                              have q13 := @Iff.mp _ (¬Tropic.Cmp q9 q10 q11 q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                              let q14 := Scale.v q3.r
                              have q15 := Tropic.Step.cmp_link q9 q14 q11 q12 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q13)
                              let q16 := Scale.v q4
                              let q17 := Scale.v (Params.d q2)
                              let q18 := Scale.v q3.h
                              let q19 := slotCap q2
                              let q20 := floorWide q2
                              let q21 := Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 q16 q17) q14) q18) q19) q20
                              let q22 := HB.ell (Slot.I s)
                              let q23 := Slot.t s * Slot.ell s
                              let q24 := HB.a (Slot.I s)
                              let q25 := Tropic.Op.inv q9 q24
                              let q26 := Slot.mu s / Slot.a s
                              let q27 := Tropic.Op.sub q9 (Slot.nu s) q26
                              let q28 := HB.b (Slot.I s)
                              let q29 := Slot.t s * Slot.nu s
                              have q30 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                              let q31 := Tropic.Op.sub q9 (q29 / 2) (Slot.self s)
                              let q32 := Slot.t s * 2
                              let q33 : (Tropic.Basis q9) := { base := 45, env := Tropic.fork q9 19 (Tropic.fork q9 9 (Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q12) fun h => q7) (Tropic.fork q9 2 (fun h => y)
                                                                 (Tropic.fork q9 3 (fun h => Slot.nu s) fun h => y * Slot.nu s))) (Tropic.fork q9 6 (Tropic.fork q9 5 (fun h => Slot.t s) fun h => q22) (Tropic.fork q9 7 (fun h => q23)
                                                                 (Tropic.fork q9 8 (fun h => q25) fun h => q26)))) (Tropic.fork q9 14 (Tropic.fork q9 11 (Tropic.fork q9 10 (fun h => q5) fun h => Tropic.Step.cost q9 q19) (Tropic.fork q9 12
                                                                 (fun h => q19) (Tropic.fork q9 13 (fun h => q11) fun h => q18))) (Tropic.fork q9 16 (Tropic.fork q9 15 (fun h => Tropic.Step.cost q9 q18) fun h => q16) (Tropic.fork q9 17
                                                                 (fun h => Tropic.Step.cost q9 q16) (Tropic.fork q9 18 (fun h => q20) fun h => Tropic.Step.cost q9 q20))))) (Tropic.fork q9 29 (Tropic.fork q9 24 (Tropic.fork q9 21
                                (Tropic.fork q9 20 (fun h => q17) fun h => Tropic.Step.cost q9 q17) (Tropic.fork q9 22 (fun h => Tropic.Op.sub q9 q12 q5) (Tropic.fork q9 23 (fun h => Tropic.Op.sub q9 q12 q22) fun h =>
                                Tropic.Op.sub q9 q25 q19))) (Tropic.fork q9 26 (Tropic.fork q9 25 (fun h => Tropic.Op.sub q9 (Slot.t s) q19) fun h => q27) (Tropic.fork q9 27 (fun h => Tropic.Op.sub q9 (Slot.mu s / Slot.b s) (Slot.nu s))
                                (Tropic.fork q9 28 (fun h => Slot.mu s / Slot.b s) fun h => Tropic.Op.sub q9 q28 q24)))) (Tropic.fork q9 34 (Tropic.fork q9 31 (Tropic.fork q9 30 (fun h => q24) fun h => q28) (Tropic.fork q9 32 (fun h => q6)
                                (Tropic.fork q9 33 (fun h => Slot.self s) fun h => q29))) (Tropic.fork q9 37 (Tropic.fork q9 35 (fun h => q29 / 2) (Tropic.fork q9 36 (fun h => q31) fun h => Tropic.Op.sub q9 (Slot.self s)
                                (Slot.t s * (q32 / Slot.a s)))) (Tropic.fork q9 38 (fun h => Slot.t s * (q32 / Slot.a s)) (Tropic.fork q9 39 (fun h => q32) fun h => q32 / Slot.a s))))) }
                              have q34 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q9 q33 0 q12 45 rfl rfl)
                              have q35 := Tropic.Mag.ofUnit _ _ q21 _ (Tropic.Mag.negUnit _ _ _ q34)
                              have q36 := Tropic.spot_intro q9 q33 3 (Slot.nu s) 45 rfl rfl
                              have q37 := Tropic.spot_intro q9 q33 4 (y * Slot.nu s) 45 rfl rfl
                              let q39 := Tropic.Step.two q9
                              have q40 := Tropic.Lin.ofZero _ _ false q7 _ (@Tropic.Lin.rzNeg q9 q33 _ (@Tropic.Lin.radd q9 q33 _ _ q37 q6 _ (@Tropic.spot_intro q9 q33 32 q6 45 rfl rfl) q7 _ (Tropic.spot_intro q9 q33 1 q7 45 rfl rfl) rfl))
                              have q42 := Tropic.spot_intro q9 q33 33 (Slot.self s) 45 rfl rfl
                              let q45 := Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 q16 q19) q20) q17) q14) q18
                              have q47 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q9 q33 _ _ (@Tropic.spot_intro q9 q33 22 _ 45 rfl rfl) q5 _ (Tropic.spot_intro q9 q33 10 q5 45 rfl rfl) q12 _ (Tropic.spot_intro q9 q33 0 q12 45 rfl rfl)
                                (@Tropic.Op.subRow q9 q12 q5)) _ (@Tropic.Lin.rzNeg q9 q33 _ (@Tropic.Lin.radd q9 q33 _ _ (@Tropic.spot_intro q9 q33 23 _ 45 rfl rfl) q22 _ (Tropic.spot_intro q9 q33 6 q22 45 rfl rfl) q12 _
                                (Tropic.spot_intro q9 q33 0 q12 45 rfl rfl) (@Tropic.Op.subRow q9 q12 q22)))
                              have q50 := Tropic.spot_intro q9 q33 22 (Tropic.Op.sub q9 q12 q5) 45 rfl rfl
                              have q51 := @Iff.mp (1 ≤ q5) (Tropic.Good q9 true true (Tropic.Op.sub q9 q12 q5)) (Tropic.Op.leSub q9 q12 q5) (@And.left _ _ (@Ambient.bound_K0 _))
                              have q54 := fun (q52 : ¬Tropic.Good q9 true false (Tropic.Op.sub q9 q12 q22)) => @Iff.mp (q22 < 1) _ (Tropic.Op.ltNot q9 q22 q12) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q9 q12 q22)
                                (@Tropic.Step.sign_cover q9 _ q52))
                              have q55 := Tropic.Lin.ofGood _ _ _ q22 _ _ _ (@Tropic.spot_intro q9 q33 23 _ 45 rfl rfl) (Classical.byContradiction q54)
                              have q56 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22))) (Tropic.Lin.ofGood _ _ _ q22 _ _ _ q50 q51) (Tropic.Pack.spot (Nat.pow 45 23)) q55
                              have q58 := fun (q46 : ¬Tropic.Promo q9 true q22 q5) => have q48 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q33 10 q5 45 rfl rfl) q46 :); have q49 := (Tropic.Lin.plus _ _ _ _ _
                                (Tropic.Lin.ofZero _ _ true q22 _ q47) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 10))) q48 :);
                                (Tropic.Lin.finish q9 q33 true q22 true (Tropic.Pack.spot (Nat.pow 45 6)) (Tropic.spot_intro q9 q33 6 q22 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 45 22)) (Tropic.Pack.spot (Nat.pow 45 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 0)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                   (Nat.pow 45 23)) (Tropic.Pack.spot (Nat.pow 45 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 0)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 10)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                   (Tropic.Pack.spot (Nat.pow 45 22))) (Tropic.Pack.spot (Nat.pow 45 23)))) (Tropic.Lin.plus _ _ _ _ _ q49 _ q56) 0 (@Tropic.checked q9 q33 _ 45 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q9 _ q22)
                                (@HB.ell_pos _)) :)
                              have q59 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q58)
                              let q61 := Tropic.Step.zero q9
                              have q63 := fun (q60 : Tropic.Good q9 false false q22) => @Iff.mp (0 < q22) (¬Tropic.Good q9 true true q22) (Tropic.Op.ltNot q9 q61 q22) (HB.ell_pos (Slot.I s)) (Tropic.Step.of_zero q9 q22 true q60)
                              have q64 := Tropic.Mag.weak _ _ _ q39 _ _ (Tropic.spot_intro q9 q33 10 q5 45 rfl rfl) _ _ (Tropic.spot_intro q9 q33 0 q12 45 rfl rfl) (@And.right _ _ (@Ambient.bound_K0 _))
                                (Tropic.Step.cmp_link _ q39 _ _ q59 q63) (Tropic.Mag.twoMark q9 q45)
                              have q65 := Tropic.spot_intro q9 q33 40 (q32 / Slot.a s) 45 rfl rfl
                              have q68 := Tropic.Op.flipMul q9 q29 (Tropic.Op.inv q9 2) (q29 / 2) (Tropic.Op.divRow q9 q29 2)
                              have q69 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q9 2)
                              have q70 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q9 q33 35 (q29 / 2) 45 rfl rfl) _ _ (Tropic.spot_intro q9 q33 34 q29 45 rfl rfl) _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q68 q69)
                              have q71 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q9 q33 _ (@Tropic.Lin.radd q9 q33 q31 _ (Tropic.spot_intro q9 q33 36 q31 45 rfl rfl) _ _ q42 _ _ (Tropic.spot_intro q9 q33 35 (q29 / 2) 45 rfl rfl)
                                (@Tropic.Op.subRow q9 _ _)) 2) _ (@Tropic.Lin.rzTimes q9 q33 _ (@Tropic.Lin.radd q9 q33 _ _ (@Tropic.spot_intro q9 q33 37 _ 45 rfl rfl) _ _ (@Tropic.spot_intro q9 q33 38 _ 45 rfl rfl) _ _ q42
                                (@Tropic.Op.subRow q9 _ _)) 2)
                              have q72 := Tropic.Lin.ofZero _ _ true q31 _ (Tropic.Lin.rzPlus _ _ _ q70 _ q71)
                              have q75 := Tropic.Mag.ofUnit _ _ q45 _ (Tropic.Mag.negUnit _ _ _ q34)
                              have q78 := fun (q76 : Tropic.Good q9 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q9 true true (Slot.t s)) (Tropic.Op.ltNot q9 q61 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q9
                                (Slot.t s) true q76)
                              have q79 := Tropic.Step.prod_nz q9 (Slot.t s) q22 q23 rfl q78 q63
                              have q80 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q9 q33 5 (Slot.t s) 45 rfl rfl) _ _ (Tropic.spot_intro q9 q33 6 q22 45 rfl rfl) _ _ (Tropic.spot_intro q9 q33 7 q23 45 rfl rfl) rfl q79
                              have q84 := fun (q82 : Tropic.Good q9 false false q25) => @Iff.mp (0 < q24) (¬Tropic.Good q9 true true q24) (Tropic.Op.ltNot q9 q61 q24) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                (@Tropic.Step.inv_good q9 q24 q25 rfl _ _) (@Tropic.Step.of_zero q9 q25 _ q82))
                              have q85 := Tropic.Step.prod_nz _ q23 _ q26 (Tropic.Op.divRow q9 q23 q24) q79 q84
                              have q86 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q9 q33 7 q23 45 rfl rfl) _ _ (Tropic.spot_intro q9 q33 8 q25 45 rfl rfl) _ _ (Tropic.spot_intro q9 q33 9 q26 45 rfl rfl) (Tropic.Op.divRow q9 q23 q24) q85
                              have q87 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q45 _ q86) _ (@Tropic.Mag.times q9 q33 q45 _ q64 2)
                              have q93 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q9 q45 _ q14 (@Tropic.Mag.leftMark q9 q45 _ q18 (@Tropic.Mag.rootMark q9 q45)))
                              have q94 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q93)
                              have q95 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q33 11 _ 45 rfl rfl) q94
                              have q98 := @Iff.mp _ (¬Tropic.Cmp q9 q10 q19 q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap q2)))
                              have q99 := Tropic.Mag.weak _ _ _ q39 _ _ (Tropic.spot_intro q9 q33 12 q19 45 rfl rfl) _ _ (@Tropic.spot_intro q9 q33 11 _ 45 rfl rfl) (Tropic.Step.cost_lb q9 q19) (Tropic.Step.cmp_z _ _ _ _ q98)
                                (Tropic.Mag.twoMark q9 q45)
                              have q100 := Tropic.Mag.weak _ _ _ q39 _ _ (Tropic.spot_intro q9 q33 6 q22 45 rfl rfl) _ _ (Tropic.spot_intro q9 q33 10 q5 45 rfl rfl) q59 q63 (Tropic.Mag.twoMark q9 q45)
                              have q101 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q99 3) _ q100
                              have q104 := Tropic.Lin.ofZero _ _ false (Slot.nu s) _ (@Tropic.Lin.rzNeg q9 q33 _ (@Tropic.Lin.radd q9 q33 q27 _ (Tropic.spot_intro q9 q33 26 q27 45 rfl rfl) q26 _
                                (Tropic.spot_intro q9 q33 9 q26 45 rfl rfl) _ _ q36 (@Tropic.Op.subRow q9 _ q26)))
                              have q112 := And.left (@And.right _ _ (@Tropic.Op.impApp _ _ (@live z s y i) b))
                              have q113 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 q25 q19)) (Tropic.Op.leSub q9 q25 q19) q112
                              have q114 := Tropic.Lin.ofGood _ _ _ q25 _ _ _ (@Tropic.spot_intro q9 q33 24 _ 45 rfl rfl) q113
                              have q119 := fun (q117 : Tropic.Good q9 true true q25) => @Iff.mp (0 < q24) (¬Tropic.Good q9 true true q24) (Tropic.Op.ltNot q9 q61 q24) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                (@Tropic.Step.inv_good q9 q24 q25 rfl _ _) q117)
                              have q121 := fun (q110 : ¬Tropic.Promo q9 true q25 q19) => have q111 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q33 12 q19 45 rfl rfl) q110 :); have q115 := (Tropic.Lin.plus _ _ _ _
                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 12))) q111 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 24))) q114 :); have q116 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q33 _ q25 _
                                (@Tropic.Lin.radd q9 q33 _ _ (@Tropic.spot_intro q9 q33 24 _ 45 rfl rfl) q19 _ (Tropic.spot_intro q9 q33 12 q19 45 rfl rfl) q25 _ (Tropic.spot_intro q9 q33 8 q25 45 rfl rfl)
                                (@Tropic.Op.subRow q9 q25 q19))) _ q115 :); (Tropic.Lin.finish q9 q33 true q25 true (Tropic.Pack.spot (Nat.pow 45 8)) (Tropic.spot_intro q9 q33 8 q25 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 24)) (Tropic.Pack.spot (Nat.pow 45 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 8)))) (Tropic.Pack.plus
                                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 24))))) q116 0
                                                                               (@Tropic.checked q9 q33 _ 45 rfl rfl) q119 :)
                              have q122 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q121)
                              have q123 := Tropic.Mag.weak _ _ _ q39 _ _ (Tropic.spot_intro q9 q33 8 q25 45 rfl rfl) _ _ (Tropic.spot_intro q9 q33 12 q19 45 rfl rfl) q122 q84 (Tropic.Mag.twoMark q9 q45)
                              have q126 := And.right (@And.right _ _ (@Tropic.Op.impApp _ _ (@live z s y i) b))
                              have q127 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 (Slot.t s) q19)) (Tropic.Op.leSub q9 (Slot.t s) q19) q126
                              have q128 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ (@Tropic.spot_intro q9 q33 25 _ 45 rfl rfl) q127
                              have q132 := fun (q124 : ¬Tropic.Cmp q9 q39 (Slot.t s) q19) => have q125 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q33 12 q19 45 rfl rfl) q124 :); have q129 := (Tropic.Lin.plus _ _ _ _
                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 12))) q125 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25))) q128 :); have q130 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q33 _ _ _
                                (@Tropic.Lin.radd q9 q33 _ _ (@Tropic.spot_intro q9 q33 25 _ 45 rfl rfl) q19 _ (Tropic.spot_intro q9 q33 12 q19 45 rfl rfl) _ _ (Tropic.spot_intro q9 q33 5 (Slot.t s) 45 rfl rfl)
                                (@Tropic.Op.subRow q9 _ q19))) _ q129 :); (Tropic.Lin.finish q9 q33 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 45 5)) (Tropic.spot_intro q9 q33 5 (Slot.t s) 45 rfl rfl) (Tropic.Pack.plus
                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 25)) (Tropic.Pack.spot (Nat.pow 45 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 5))))
                                                                             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25))))) q130 0
                                                                             (@Tropic.checked q9 q33 _ 45 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q9 q61 (Slot.t s)) (Slot.t_pos s)) :)
                              have q133 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q33 5 (Slot.t s) 45 rfl rfl) _ _ (Tropic.spot_intro q9 q33 12 q19 45 rfl rfl) (Classical.byContradiction q132) q78 (Tropic.Mag.twoMark q9 q45)
                              have q139 := @Iff.mp _ (¬Tropic.Cmp q9 q19 q20 q12) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap q2)))
                              have q140 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q33 19 _ 45 rfl rfl) (@Tropic.Mag.rightMark q9 q45 _ q20 q93)
                              have q141 := @Iff.mp _ (¬Tropic.Cmp q9 q10 q20 q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide q2)))
                              have q142 := Tropic.Mag.weak _ _ _ q39 _ _ (Tropic.spot_intro q9 q33 18 q20 45 rfl rfl) _ _ (@Tropic.spot_intro q9 q33 19 _ 45 rfl rfl) (Tropic.Step.cost_lb q9 q20) (Tropic.Step.cmp_z _ _ _ _ q141)
                                (Tropic.Mag.twoMark q9 q45)
                              have q143 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q45 _ q34) _ (Tropic.Mag.plus _ _ _ _ q140 _ q142)
                              have q144 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q33 0 q12 45 rfl rfl) _ _ (Tropic.spot_intro q9 q33 18 q20 45 rfl rfl) q139 q15 _ q143 (@Tropic.checked q9 q33 _ 45 rfl rfl)
                              have q145 := @Iff.mp _ (¬Tropic.Cmp q9 q20 q17 q12) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide q2)))
                              have q146 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q9 q45 _ q14 (@Tropic.Mag.leftMark q9 q45 _ q18 (@Tropic.Mag.rootMark q9 q45)))
                              have q147 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q33 21 _ 45 rfl rfl) q146
                              have q148 := Tropic.Mag.plus _ _ _ _ q147 _ (@Tropic.Mag.weak q9 q33 q45 q39 q17 _ (Tropic.spot_intro q9 q33 20 q17 45 rfl rfl) _ _ (@Tropic.spot_intro q9 q33 21 _ 45 rfl rfl) (@Tropic.Step.cost_lb q9 q17)
                                (@Tropic.Step.cmp_z q9 q20 q17 q12 q145) (Tropic.Mag.twoMark q9 q45))
                              have q149 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q45 _ q34) _ q148
                              have q150 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q33 0 q12 45 rfl rfl) _ _ (Tropic.spot_intro q9 q33 20 q17 45 rfl rfl) q145 q15 _ q149 (@Tropic.checked q9 q33 _ 45 rfl rfl)
                              have q152 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q33 13 q11 45 rfl rfl) _ _ (Tropic.spot_intro q9 q33 0 q12 45 rfl rfl) (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q13)
                                (@Tropic.Mag.rightMark q9 q45 _ q14 (@Tropic.Mag.leftMark q9 q45 _ q18 (@Tropic.Mag.rootMark q9 q45)))
                              have q153 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q33 0 q12 45 rfl rfl) _ _ (Tropic.spot_intro q9 q33 13 q11 45 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@gaps_d q2))) q15 _ q152
                                (@Tropic.checked q9 q33 _ 45 rfl rfl)
                              have q154 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                              have q155 := @Iff.mp _ (¬Tropic.Cmp q9 q14 q18 q12) (@Iff.refl _) (And.left (And.right q154))
                              have q156 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q33 15 _ 45 rfl rfl) (@Tropic.Mag.rightMark q9 q45 _ q18 (@Tropic.Mag.rootMark q9 q45))
                              have q157 := Tropic.Mag.plus _ _ _ _ q156 _ (@Tropic.Mag.weak q9 q33 q45 q39 q18 _ (Tropic.spot_intro q9 q33 14 q18 45 rfl rfl) _ _ (@Tropic.spot_intro q9 q33 15 _ 45 rfl rfl) (@Tropic.Step.cost_lb q9 q18)
                                (@Tropic.Step.cmp_z q9 q14 q18 q12 q155) (Tropic.Mag.twoMark q9 q45))
                              have q158 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q45 _ q34) _ q157
                              have q159 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q33 0 q12 45 rfl rfl) _ _ (Tropic.spot_intro q9 q33 14 q18 45 rfl rfl) q155 q15 _ q158 (@Tropic.checked q9 q33 _ 45 rfl rfl)
                              have q161 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q93)
                              have q162 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q33 17 _ 45 rfl rfl) q161
                              have q163 := @Iff.mp _ (¬Tropic.Cmp q9 q18 q16 q12) (@Iff.refl _) (@And.right _ _ (And.right q154))
                              have q164 := Tropic.Mag.weak _ _ _ q39 _ _ (Tropic.spot_intro q9 q33 16 q16 45 rfl rfl) _ _ (@Tropic.spot_intro q9 q33 17 _ 45 rfl rfl) (Tropic.Step.cost_lb q9 q16) (Tropic.Step.cmp_z _ _ _ _ q163)
                                (Tropic.Mag.twoMark q9 q45)
                              have q165 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q45 _ q34) _ (Tropic.Mag.plus _ _ _ _ q162 _ q164)
                              have q166 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q33 0 q12 45 rfl rfl) _ _ (Tropic.spot_intro q9 q33 16 q16 45 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (And.right q154))) q15 _ q165
                                (@Tropic.checked q9 q33 _ 45 rfl rfl)
                              have q177 := Tropic.Lin.ofZero _ _ true q27 _ (@Tropic.Lin.rzPlus q9 q33 _ (@Tropic.Lin.radd q9 q33 _ _ (@Tropic.spot_intro q9 q33 27 _ 45 rfl rfl) _ _ q36 _ _ (@Tropic.spot_intro q9 q33 28 _ 45 rfl rfl)
                                (@Tropic.Op.subRow q9 _ _)) _ (@Tropic.Lin.radd q9 q33 q27 _ (Tropic.spot_intro q9 q33 26 q27 45 rfl rfl) q26 _ (Tropic.spot_intro q9 q33 9 q26 45 rfl rfl) _ _ q36 (@Tropic.Op.subRow q9 _ q26)))
                              have q178 := Tropic.spot_intro q9 q33 28 (Slot.mu s / Slot.b s) 45 rfl rfl
                              have q182 := fun (q180 : ¬Tropic.Good q9 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q9 true true (Slot.t s)) (Tropic.Op.ltNot q9 q61 (Slot.t s)) (Slot.t_pos s)
                                (Tropic.Step.sign_cover _ _ q180)
                              have q185 := fun (q183 : ¬Tropic.Good q9 true false q22) => @Iff.mp (0 < q22) (¬Tropic.Good q9 true true q22) (Tropic.Op.ltNot q9 q61 q22) (HB.ell_pos (Slot.I s)) (Tropic.Step.sign_cover _ _ q183)
                              have q186 := Tropic.Step.prod_sign q9 (Slot.t s) q22 q23 rfl false false (Classical.byContradiction q182) (Classical.byContradiction q185)
                              let q187 := Tropic.Op.inv q9 q28
                              have q189 := Tropic.Lin.ofZero _ _ true q28 _ (@Tropic.Lin.rzNeg q9 q33 _ (@Tropic.Lin.radd q9 q33 _ _ (@Tropic.spot_intro q9 q33 29 _ 45 rfl rfl) q24 _ (@Tropic.spot_intro q9 q33 30 q24 45 rfl rfl) q28 _
                                (Tropic.spot_intro q9 q33 31 q28 45 rfl rfl) (@Tropic.Op.subRow q9 q28 q24)))
                              have q192 := fun (q190 : ¬Tropic.Good q9 true false q25) => @Iff.mp (0 < q24) (¬Tropic.Good q9 true true q24) (Tropic.Op.ltNot q9 q61 q24) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                (@Tropic.Step.inv_good q9 q24 q25 rfl _ _) (@Tropic.Step.sign_cover q9 q25 q190))
                              have q193 := Iff.mp (Tropic.Step.inv_good q9 q24 q25 rfl true false) (Classical.byContradiction q192)
                              have q194 := Tropic.Lin.ofGood _ _ _ q28 _ _ _ (Tropic.spot_intro q9 q33 30 q24 45 rfl rfl) q193
                              have q197 := fun (q195 : ¬Tropic.Good q9 true false (Tropic.Op.sub q9 q28 q24)) => Iff.mp (Tropic.Op.ltNot q9 q24 q28) (HB.lt (Slot.I s)) (@Iff.mpr _ _ (@Tropic.Op.leSub q9 q28 q24)
                                (@Tropic.Step.sign_cover q9 _ q195))
                              have q198 := Tropic.Lin.ofGood _ _ _ q28 _ _ _ (@Tropic.spot_intro q9 q33 29 _ 45 rfl rfl) (Classical.byContradiction q197)
                              have q199 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 30)) q194 (Tropic.Pack.spot (Nat.pow 45 29)) q198
                              have q201 := fun (q188 : ¬Tropic.Good q9 true false q28) => Tropic.Lin.finish q9 q33 true q28 false (Tropic.Pack.spot (Nat.pow 45 31)) (Tropic.spot_intro q9 q33 31 q28 45 rfl rfl) (Tropic.Pack.plus
                                (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 29)) (Tropic.Pack.spot (Nat.pow 45 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 31))))) (Tropic.Pack.plus
                                (Tropic.Pack.spot (Nat.pow 45 30)) (Tropic.Pack.spot (Nat.pow 45 29)))) (Tropic.Lin.plus _ _ _ _ _ q189 _ q199) 0 (@Tropic.checked q9 q33 _ 45 rfl rfl) q188
                              have q202 := Iff.mpr (Tropic.Step.inv_good q9 q28 q187 rfl true false) (Classical.byContradiction q201)
                              have q203 := Tropic.Step.prod_sign q9 q23 q187 (Slot.mu s / Slot.b s) (Tropic.Op.divRow q9 q23 q28) false false q186 q202
                              have q204 := fun (q179 : Tropic.Promo q9 false q27 (Slot.mu s / Slot.b s)) => Tropic.Step.promo_sign _ _ _ _ q179 q203
                              have q205 := Tropic.Lin.plus _ _ _ _ _ q177 (Tropic.Pack.spot (Nat.pow 45 28)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q178 q204)
                              have q206 := Tropic.spot_intro q9 q33 27 (Tropic.Op.sub q9 (Slot.mu s / Slot.b s) (Slot.nu s)) 45 rfl rfl
                              have q207 := Tropic.Op.leSub q9 (Slot.mu s / Slot.b s) (Slot.nu s)
                              have q208 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 (Slot.mu s / Slot.b s) (Slot.nu s))) q207 (And.left (Slot.nu_bounds s))
                              have q227 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q9 q33 _ (@Tropic.Lin.radd q9 q33 q31 _ (Tropic.spot_intro q9 q33 36 q31 45 rfl rfl) _ _ q42 _ _ (Tropic.spot_intro q9 q33 35 (q29 / 2) 45 rfl rfl)
                                (@Tropic.Op.subRow q9 _ _))) 2
                              have q228 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q33 _ q70) _ q227
                              have q243 := Tropic.spot_intro q9 q33 37 (Tropic.Op.sub q9 (Slot.self s) (Slot.t s * (q32 / Slot.a s))) 45 rfl rfl
                              have q244 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 (Slot.self s) (Slot.t s * (q32 / Slot.a s)))) (@Tropic.Op.leSub q9 _ _) (@And.right _ _ (@Slot.self_bounds s))
                              have q245 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 37))) (Tropic.Lin.ofGood _ _ _ q31 _ _ _ q243 q244) 2
                              have q262 := Tropic.Op.scaleMul _ _ _ _ _ _ (Tropic.Op.flipMul q9 (Slot.t s) 2 q32 rfl) (Tropic.Op.castRow q9 2)
                              have q263 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q9 q33 39 q32 45 rfl rfl) _ _ (Tropic.spot_intro q9 q33 5 (Slot.t s) 45 rfl rfl) _ _ q262
                              have q264 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q263) _ (@Tropic.Lin.rzTimes q9 q33 _ (@Tropic.Lin.radd q9 q33 _ _ (@Tropic.spot_intro q9 q33 25 _ 45 rfl rfl) q19 _
                                (Tropic.spot_intro q9 q33 12 q19 45 rfl rfl) _ _ (Tropic.spot_intro q9 q33 5 (Slot.t s) 45 rfl rfl) (@Tropic.Op.subRow q9 _ q19)) 2)
                              have q267 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25))) (@Tropic.Lin.ofGood q9 q33 _ q32 _ _ _ (@Tropic.spot_intro q9 q33 25 _ 45 rfl rfl) q127) 2
                              have q293 := Tropic.Mag.weak _ _ _ q39 _ _ (Tropic.spot_intro q9 q33 10 q5 45 rfl rfl) _ _ (Tropic.spot_intro q9 q33 0 q12 45 rfl rfl) (@And.right _ _ (@Ambient.bound_K0 _))
                                (Tropic.Step.cmp_link _ q39 _ _ q59 q63) (Tropic.Mag.twoMark q9 q21)
                              have q294 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q33 q21 _ q86) _ q293
                              have q295 := And.right (@And.left _ _ (@Tropic.Op.impApp _ _ (@wide z s y i) b))
                              have q300 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q9 q21 _ q19 (@Tropic.Mag.leftMark q9 q21 _ q20 (@Tropic.Mag.rootMark q9 q21)))
                              have q301 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q300)
                              have q303 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q33 11 _ 45 rfl rfl) (@Tropic.Mag.rightMark q9 q21 _ q19 (@Tropic.Mag.leftMark q9 q21 _ q20 (@Tropic.Mag.rootMark q9 q21)))
                              have q309 := Tropic.Mag.weak _ _ _ q39 _ _ (Tropic.spot_intro q9 q33 6 q22 45 rfl rfl) _ _ (Tropic.spot_intro q9 q33 10 q5 45 rfl rfl) q59 q63 (Tropic.Mag.twoMark q9 q21)
                              have q310 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q9 q33 q21 _ (@Tropic.Mag.weak q9 q33 q21 q39 q19 _ (Tropic.spot_intro q9 q33 12 q19 45 rfl rfl) _ _ (@Tropic.spot_intro q9 q33 11 _ 45 rfl rfl)
                                (Tropic.Step.cost_lb q9 q19) (Tropic.Step.cmp_z _ _ _ _ q98) (Tropic.Mag.twoMark q9 q21)) 2) _ q309
                              have q311 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q303 2) _ q310
                              have q321 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q33 13 q11 45 rfl rfl) _ _ (Tropic.spot_intro q9 q33 0 q12 45 rfl rfl) (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q13)
                                (@Tropic.Mag.rightMark q9 q21 _ q14 q300)
                              have q322 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q33 0 q12 45 rfl rfl) _ _ (Tropic.spot_intro q9 q33 13 q11 45 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@gaps_d q2))) q15 _ q321
                                (@Tropic.checked q9 q33 _ 45 rfl rfl)
                              have q323 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q9 q21 _ q19 (@Tropic.Mag.leftMark q9 q21 _ q20 (@Tropic.Mag.rootMark q9 q21)))
                              have q324 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q33 15 _ 45 rfl rfl) q323
                              have q325 := Tropic.Mag.plus _ _ _ _ q324 _ (@Tropic.Mag.weak q9 q33 q21 q39 q18 _ (Tropic.spot_intro q9 q33 14 q18 45 rfl rfl) _ _ (@Tropic.spot_intro q9 q33 15 _ 45 rfl rfl) (@Tropic.Step.cost_lb q9 q18)
                                (@Tropic.Step.cmp_z q9 q14 q18 q12 q155) (Tropic.Mag.twoMark q9 q21))
                              have q326 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q21 _ q34) _ q325
                              have q327 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q33 0 q12 45 rfl rfl) _ _ (Tropic.spot_intro q9 q33 14 q18 45 rfl rfl) q155 q15 _ q326 (@Tropic.checked q9 q33 _ 45 rfl rfl)
                              have q329 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q21 _ q34) _ (@Tropic.Mag.plus q9 q33 q21 _ (@Tropic.Mag.marked q9 q33 q21 q16 _ (@Tropic.spot_intro q9 q33 17 _ 45 rfl rfl)
                                (@Tropic.Mag.leftMark q9 q21 q16 q17 (Tropic.Mag.leftMark _ _ _ _ q300))) _ (@Tropic.Mag.weak q9 q33 q21 q39 q16 _ (Tropic.spot_intro q9 q33 16 q16 45 rfl rfl) _ _ (@Tropic.spot_intro q9 q33 17 _ 45 rfl rfl)
                                (Tropic.Step.cost_lb q9 q16) (Tropic.Step.cmp_z _ _ _ _ q163) (Tropic.Mag.twoMark q9 q21)))
                              have q330 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q33 0 q12 45 rfl rfl) _ _ (Tropic.spot_intro q9 q33 16 q16 45 rfl rfl) q163 q15 _ q329 (@Tropic.checked q9 q33 _ 45 rfl rfl)
                              have q331 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q33 19 _ 45 rfl rfl) (@Tropic.Mag.rightMark q9 q21 _ q20 (@Tropic.Mag.rootMark q9 q21))
                              have q332 := Tropic.Mag.plus _ _ _ _ q331 _ (@Tropic.Mag.weak q9 q33 q21 q39 q20 _ (Tropic.spot_intro q9 q33 18 q20 45 rfl rfl) _ _ (@Tropic.spot_intro q9 q33 19 _ 45 rfl rfl) (Tropic.Step.cost_lb q9 q20)
                                (Tropic.Step.cmp_z _ _ _ _ q141) (Tropic.Mag.twoMark q9 q21))
                              have q333 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q21 _ q34) _ q332
                              have q334 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q33 0 q12 45 rfl rfl) _ _ (Tropic.spot_intro q9 q33 18 q20 45 rfl rfl) q139 q15 _ q333 (@Tropic.checked q9 q33 _ 45 rfl rfl)
                              have q336 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q21 _ q34) _ (@Tropic.Mag.plus q9 q33 q21 _ (@Tropic.Mag.marked q9 q33 q21 q17 _ (@Tropic.spot_intro q9 q33 21 _ 45 rfl rfl) q301) _
                                (@Tropic.Mag.weak q9 q33 q21 q39 q17 _ (Tropic.spot_intro q9 q33 20 q17 45 rfl rfl) _ _ (@Tropic.spot_intro q9 q33 21 _ 45 rfl rfl) (@Tropic.Step.cost_lb q9 q17) (@Tropic.Step.cmp_z q9 q20 q17 q12 q145)
                                (Tropic.Mag.twoMark q9 q21)))
                              have q337 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q33 0 q12 45 rfl rfl) _ _ (Tropic.spot_intro q9 q33 20 q17 45 rfl rfl) q145 q15 _ q336 (@Tropic.checked q9 q33 _ 45 rfl rfl)
                              have q346 := Tropic.Mag.weak _ _ _ q39 _ _ (Tropic.spot_intro q9 q33 8 q25 45 rfl rfl) _ _ (Tropic.spot_intro q9 q33 12 q19 45 rfl rfl) q122 q84 (Tropic.Mag.twoMark q9 q21)
                              have q347 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q33 5 (Slot.t s) 45 rfl rfl) _ _ (Tropic.spot_intro q9 q33 12 q19 45 rfl rfl) (Classical.byContradiction q132) q78 (Tropic.Mag.twoMark q9 q21)
                              have q355 := Tropic.checked q9 q33 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 27)) (Tropic.Pack.spot
                                (Nat.pow 45 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 28)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 26)) (Tropic.Pack.spot (Nat.pow 45 9))) (Tropic.Pack.swap
                                (Tropic.Pack.spot (Nat.pow 45 3))))) (Tropic.Pack.spot (Nat.pow 45 28))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 9)))))
                                (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 26)) 1))) 45 rfl rfl
                              have q362 := Tropic.checked q9 q33 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 0))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 2)) (Tropic.Pack.spot (Nat.pow 45 3)))
                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 5)) (Tropic.Pack.spot (Nat.pow 45 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                (Nat.pow 45 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 7)) (Tropic.Pack.spot (Nat.pow 45 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                (Nat.pow 45 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 0))
                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 11))) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
                                (Tropic.Pack.spot (Nat.pow 45 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 12)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 10)) (Tropic.Pack.swap (Tropic.Pack.spot
                                (Nat.pow 45 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                (Nat.pow 45 26)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 8))))) (Tropic.Pack.plus
                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 9)) (Tropic.Pack.swap (Tropic.Pack.spot
                                (Nat.pow 45 26))))))))) 45 rfl rfl
                              have q367 := fun (q1 : ¬Scale.Mod q4 q7) => have q285 := (fun (q41 : Tropic.Cmp q9 q39 q7 q6) => have q43 := (Tropic.Step.cmp_link _ _ _ _ q41 (Tropic.Step.cmp_z q9 q16 q7 q12 q1) :);
                                have q44 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q9 q33 10 q5 45 rfl rfl) _ _ q42 _ _ (Tropic.spot_intro q9 q33 32 q6 45 rfl rfl) rfl q43 :); have q81 := (Tropic.Mag.plus _ _ _ _
                                (Tropic.Mag.ofUnit _ _ q45 _ q44) _ (Tropic.Mag.ofUnit _ _ q45 _ q80) :); have q91 := (fun (q88 : Tropic.Good q9 false false (Slot.self s)) => have q89 := (Tropic.Step.prod_right q9 q5
                                (Slot.self s) q6 rfl q88 :); (Tropic.Step.cmp_link _ _ _ _ q41 (Tropic.Step.cmp_z q9 q16 q7 q12 q1) q89 :) :); have q102 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q33 1 q7 45 rfl rfl) _ _
                                (Tropic.spot_intro q9 q33 32 q6 45 rfl rfl) q41 (Tropic.Step.cmp_z q9 q16 q7 q12 q1) (Tropic.Mag.twoMark q9 q45) :); have q225 := (fun (q74 : Tropic.Cmp q9 q39 (Slot.self s) q29) =>
                                have q92 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q9 q33 5 (Slot.t s) 45 rfl rfl) _ _ q36 _ _ (Tropic.spot_intro q9 q33 34 q29 45 rfl rfl) rfl (Tropic.Step.cmp_link _ _ _ _ q74 q91) :);
                                have q96 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q45 _ q92) _ (Tropic.Mag.times _ _ _ _ q95 3) :); have q97 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q75 _ q81) _
                                (Tropic.Mag.plus _ _ _ _ q87 _ q96) :); have q108 := (fun (q106 : Tropic.Good q9 false false (Slot.nu s)) => have q107 := (Tropic.Step.prod_right q9 (Slot.t s) (Slot.nu s) q29 rfl q106 :);
                                (Tropic.Step.cmp_link _ _ _ _ q74 q91 q107 :) :); have q134 := (Tropic.Mag.weak _ _ _ _ _ _ q42 _ _ (Tropic.spot_intro q9 q33 34 q29 45 rfl rfl) q74 q91 (Tropic.Mag.twoMark q9 q45) :);
                                have q135 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q133 2) _ q134 :); have q168 := (fun (q105 : Tropic.Cmp q9 q39 (Slot.nu s) q26) => have q109 := (Tropic.Mag.weak _ _ _ _ _ _ q36 _ _
                                (Tropic.spot_intro q9 q33 9 q26 45 rfl rfl) q105 q108 (Tropic.Mag.twoMark q9 q45) :); have q136 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q109 _ q123) _ q135 :);
                                have q137 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q33 q45 _ (Tropic.Mag.times _ _ _ _ q99 3) _ (@Tropic.Mag.plus q9 q33 q45 _ q100 _ q102)) _ q136 :); have q138 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                (Tropic.spot_intro q9 q33 0 q12 45 rfl rfl) _ _ (Tropic.spot_intro q9 q33 1 q7 45 rfl rfl) q1 q15 _ (Tropic.Mag.plus _ _ _ _ q97 _ q137) (@Tropic.checked q9 q33 _ 45 rfl rfl) :);
                                have q151 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q138 q144) q150 :); have q160 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q151 q153) q159 :); (Tropic.Mag.finish _ _
                                (Tropic.Mag.joinOut _ _ _ _ q160 q166) :) :); have q169 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q33 9 q26 45 rfl rfl) q168 :); have q173 := (fun (q103 : ¬Tropic.Cmp q9 q39
                                (Slot.nu s) q27) => have q170 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q33 26 q27 45 rfl rfl) q103 :); have q171 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 9)) q169
                                (Tropic.Pack.spot (Nat.pow 45 26)) q170 :); (Tropic.Lin.finish q9 q33 false (Slot.nu s) false (Tropic.Pack.spot (Nat.pow 45 3)) q36 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                (Tropic.Pack.spot (Nat.pow 45 26)) (Tropic.Pack.spot (Nat.pow 45 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 9)) (Tropic.Pack.spot
                                (Nat.pow 45 26)))) (Tropic.Lin.plus _ _ _ _ _ q104 _ q171) 0 (@Tropic.checked q9 q33 _ 45 rfl rfl) q108 :) :); have q174 := (Tropic.Mag.weak _ _ _ _ _ _ q36 _ _ (Tropic.spot_intro q9 q33 26 q27 45 rfl rfl)
                                (Classical.byContradiction q173) q108 (Tropic.Mag.twoMark q9 q45) :); have q175 := (Tropic.Mag.plus _ _ _ _ q101 _ (Tropic.Mag.plus _ _ _ _ q102 _ q174) :); have q214 := (fun
                                (q211 : Tropic.Good q9 true false q27) => have q212 := (Tropic.Step.sign_zero _ _ q211 (@Iff.mp _ _ (@Tropic.Op.leSub q9 _ q26) (@And.right _ _ (Slot.nu_bounds s))) :); (Tropic.Step.cmp_link _ _ _ _
                                (Classical.byContradiction q173) q108 q212 :) :); have q216 := (fun (q176 : ¬Tropic.Cmp q9 q39 q27 q26) => have q209 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                (Tropic.spot_intro q9 q33 9 q26 45 rfl rfl) q176 :); have q210 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 27))) (Tropic.Lin.ofGood _ _ _ q27 _ _ _ q206 q208) (Tropic.Pack.swap
                                (Tropic.Pack.spot (Nat.pow 45 9))) q209 :); (Tropic.Lin.finish q9 q33 true q27 false (Tropic.Pack.spot (Nat.pow 45 26)) (Tropic.spot_intro q9 q33 26 q27 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 27)) (Tropic.Pack.spot (Nat.pow 45 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 28)))) (Tropic.Pack.plus
                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 26)) (Tropic.Pack.spot (Nat.pow 45 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 3))))) (Tropic.Pack.spot (Nat.pow 45 28))) (Tropic.Pack.plus
                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 9))))) (Tropic.Lin.plus _ _ _ _ _ q205 _ q210) 0 (@Tropic.checked q9 q33 _ 45 rfl rfl) q214 :) :);
                                have q217 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q173) q108 :); have q218 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q33 26 q27 45 rfl rfl) _ _
                                (Tropic.spot_intro q9 q33 9 q26 45 rfl rfl) (Classical.byContradiction q216) q217 (Tropic.Mag.twoMark q9 q45) :); have q219 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q33 q45 _ q123 _
                                (Tropic.Mag.times _ _ _ _ q133 2)) _ (Tropic.Mag.plus _ _ _ _ q218 _ q134) :); have q220 := (Tropic.Mag.plus _ _ _ _ q97 _ (Tropic.Mag.plus _ _ _ _ q175 _ q219) :);
                                have q221 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q33 0 q12 45 rfl rfl) _ _ (Tropic.spot_intro q9 q33 1 q7 45 rfl rfl) q1 q15 _ q220 (@Tropic.checked q9 q33 _ 45 rfl rfl) :);
                                have q222 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q221 q144) q150 :); have q223 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q222 q153) q159 :); (Tropic.Mag.finish _ _
                                (Tropic.Mag.joinOut _ _ _ _ q223 q166) :) :); have q229 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q9 q33 34 q29 45 rfl rfl) q225 :); have q235 := (fun (q226 : ¬Tropic.Cmp q9 q39
                                (Slot.self s) q31) => have q230 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q33 36 q31 45 rfl rfl) q226 :); have q231 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot
                                (Nat.pow 45 36)) q230 2 :); have q232 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 34))) q229 _ q231 :); have q233 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false
                                (Slot.self s) _ q228) _ q232 :); (Tropic.Lin.finish q9 q33 false (Slot.self s) true (Tropic.Pack.spot (Nat.pow 45 33)) q42 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 35)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 34)) 1)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                (Tropic.Pack.spot (Nat.pow 45 36)) (Tropic.Pack.spot (Nat.pow 45 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 35))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 34)))
                                (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 36)) 2))) q233 1 (@Tropic.checked q9 q33 _ 45 rfl rfl) q91 :) :); have q236 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q235) q91 :);
                                have q239 := (fun (q73 : Tropic.Promo q9 false q31 q29) => have q237 := (Tropic.Step.cmp_link _ q39 _ _ (Tropic.Step.promo_cmp _ _ _ _ q73) q236 :); have q238 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                (Tropic.spot_intro q9 q33 34 q29 45 rfl rfl) _ _ q42 q225 q237 _ (@Tropic.Mag.plus q9 q33 q39 _ (@Tropic.Mag.weak q9 q33 q39 q39 _ _ q42 q31 _ (Tropic.spot_intro q9 q33 36 q31 45 rfl rfl)
                                (Classical.byContradiction q235) q91 (@Tropic.Mag.rootMark q9 q39)) _ (@Tropic.Mag.weak q9 q33 q39 q39 q31 _ (Tropic.spot_intro q9 q33 36 q31 45 rfl rfl) q29 _ (Tropic.spot_intro q9 q33 34 q29 45 rfl rfl)
                                (Tropic.Step.promo_cmp _ _ _ _ q73) q236 (@Tropic.Mag.rootMark q9 q39))) (@Tropic.checked q9 q33 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _ q238 :) :); have q240 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                (Tropic.spot_intro q9 q33 34 q29 45 rfl rfl) q239 :); have q241 := (Tropic.Lin.plus _ _ _ _ _ q72 (Tropic.Pack.spot (Nat.pow 45 34)) q240 :); have q250 := (fun (q247 : Tropic.Good q9 true false q31) =>
                                have q248 := (Tropic.Step.sign_zero _ _ q247 (@Iff.mp _ _ (@Tropic.Op.leSub q9 _ _) (@And.left _ _ (@Slot.self_bounds s))) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q235) q91 q248 :) :);
                                have q252 := (fun (q67 : ¬Tropic.Promo q9 true q31 (Slot.t s * (q32 / Slot.a s))) => have q242 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 38)))
                                (@Tropic.Lin.ofNotPromo q9 q33 q31 _ _ _ (@Tropic.spot_intro q9 q33 38 _ 45 rfl rfl) q67) 2 :); have q246 := (Tropic.Lin.plus _ _ _ _ _ q241 _ (Tropic.Lin.plus _ _ _ _ _ q242 _ q245) :);
                                (Tropic.Lin.finish q9 q33 true q31 false (Tropic.Pack.spot (Nat.pow 45 36)) (Tropic.spot_intro q9 q33 36 q31 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 35)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 34)) 1))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
                                (Tropic.Pack.spot (Nat.pow 45 36)) (Tropic.Pack.spot (Nat.pow 45 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 35)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                (Nat.pow 45 37)) (Tropic.Pack.spot (Nat.pow 45 38))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 33)))) 2))) (Tropic.Pack.spot (Nat.pow 45 34))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                                (Tropic.Pack.spot (Nat.pow 45 38))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 37))) 2))) q246 1 (@Tropic.checked q9 q33 _ 45 rfl rfl) q250 :) :);
                                have q253 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q252) :); have q255 := (fun (q66 : Tropic.Good q9 false false (q32 / Slot.a s)) => Tropic.Step.cmp_link _ q39 _ _ q253 q236
                                (@Tropic.Step.prod_right q9 _ _ _ rfl q66) :); have q256 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q9 q33 39 q32 45 rfl rfl) _ _ (Tropic.spot_intro q9 q33 8 q25 45 rfl rfl) _ _ q65
                                (Tropic.Op.divRow q9 q32 q24) q255 :); have q257 := (Tropic.Mag.plus _ _ _ _ q64 _ (Tropic.Mag.ofUnit _ _ q45 _ q256) :); have q258 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q45 _ q44) _ q257 :);
                                have q259 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q33 q45 _ (@Tropic.Mag.ofMul q9 q33 _ _ (Tropic.spot_intro q9 q33 5 (Slot.t s) 45 rfl rfl) _ _ q65 _ _
                                (@Tropic.spot_intro q9 q33 38 _ 45 rfl rfl) rfl (@Tropic.Step.cmp_link q9 q39 q31 _ q253 q236))) _ (@Tropic.Mag.plus q9 q33 q45 _ (Tropic.Mag.times _ _ _ _ q95 3) _ (Tropic.Mag.times _ _ _ _ q99 3)) :);
                                have q260 := (Tropic.Mag.weak _ _ _ _ _ _ q42 _ _ (Tropic.spot_intro q9 q33 36 q31 45 rfl rfl) (Classical.byContradiction q235) q91 (Tropic.Mag.twoMark q9 q45) :); have q271 := (fun
                                (q269 : Tropic.Good q9 true true q32) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q252) (@Tropic.Step.prod_sign q9 _ _ _ rfl _ _ (Classical.byContradiction q182)
                                (@Tropic.Step.prod_sign q9 q32 q25 _ (Tropic.Op.divRow q9 q32 q24) _ _ q269 (Classical.byContradiction q192))) :); have q273 := (fun (q261 : ¬Tropic.Cmp q9 q39 q32 q19) =>
                                have q265 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q33 12 q19 45 rfl rfl) q261 :); have q266 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                (Nat.pow 45 12))) q265 2 :); have q268 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q32 _ q264) _ (Tropic.Lin.plus _ _ _ _ _ q266 _ q267) :); (Tropic.Lin.finish q9 q33 true q32 true
                                (Tropic.Pack.spot (Nat.pow 45 39)) (Tropic.spot_intro q9 q33 39 q32 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 39)) 1)
                                (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 5)) 2)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 25)) (Tropic.Pack.spot (Nat.pow 45 12)))
                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 5)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 12))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                (Nat.pow 45 25))) 2))) q268 0 (@Tropic.checked q9 q33 _ 45 rfl rfl) q271 :) :); have q276 := (fun (q274 : Tropic.Good q9 false false q32) => Tropic.Step.cmp_link _ q39 _ _ q253 q236
                                (@Tropic.Step.prod_right q9 _ _ _ rfl (@Tropic.Step.prod_left q9 q32 q25 _ (Tropic.Op.divRow q9 q32 q24) q274)) :); have q277 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q33 39 q32 45 rfl rfl) _ _
                                (Tropic.spot_intro q9 q33 12 q19 45 rfl rfl) (Classical.byContradiction q273) q276 (Tropic.Mag.twoMark q9 q45) :); have q278 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q9 q33 q45 q39 q31 _
                                (Tropic.spot_intro q9 q33 36 q31 45 rfl rfl) _ _ (@Tropic.spot_intro q9 q33 38 _ 45 rfl rfl) q253 q236 (Tropic.Mag.twoMark q9 q45)) _ q277 :); have q279 := (Tropic.Mag.plus _ _ _ _
                                (@Tropic.Mag.plus q9 q33 q45 _ q102 _ (@Tropic.Mag.plus q9 q33 q45 _ q123 _ q133)) _ (Tropic.Mag.plus _ _ _ _ q260 _ q278) :); have q280 := (Tropic.Mag.plus _ _ _ _
                                (Tropic.Mag.plus _ _ _ _ q258 _ q259) _ q279 :); have q281 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q33 0 q12 45 rfl rfl) _ _ (Tropic.spot_intro q9 q33 1 q7 45 rfl rfl) q1 q15 _ q280
                                (@Tropic.checked q9 q33 _ 45 rfl rfl) :); have q282 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q281 q144) q150 :); have q283 := (Tropic.Mag.joinOut _ _ _ _
                                (Tropic.Mag.joinOut _ _ _ _ q282 q153) q159 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q283 q166) :) :); have q286 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                (Tropic.spot_intro q9 q33 32 q6 45 rfl rfl) q285 :); have q289 := (fun (q38 : ¬Tropic.Cmp q9 q39 q7 (y * Slot.nu s)) => have q287 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 4))
                                (Tropic.Lin.ofSmall _ _ false _ false _ _ q37 q38) (Tropic.Pack.spot (Nat.pow 45 32)) q286 :); (Tropic.Lin.finish q9 q33 false q7 false (Tropic.Pack.spot (Nat.pow 45 1))
                                (Tropic.spot_intro q9 q33 1 q7 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 4)) (Tropic.Pack.spot (Nat.pow 45 32))) (Tropic.Pack.swap
                                (Tropic.Pack.spot (Nat.pow 45 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 4)) (Tropic.Pack.spot (Nat.pow 45 32)))) (Tropic.Lin.plus _ _ _ _ _ q40 _ q287) 0 (@Tropic.checked q9 q33 _ 45 rfl rfl)
                                (Tropic.Step.cmp_z q9 q16 q7 q12 q1) :) :); have q290 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q289) (Tropic.Step.cmp_z q9 q16 q7 q12 q1) :); have q291 := (Tropic.Mag.ofMul _ _ _ _
                                (Tropic.spot_intro q9 q33 2 y 45 rfl rfl) _ _ q36 _ _ q37 rfl q290 :); have q292 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q21 _ q291) _ (@Tropic.Mag.ofUnit q9 q33 q21 _ q80) :); have q299 := (fun
                                (q296 : Tropic.Good q9 false false y) => have q297 := (Tropic.Step.prod_left q9 y (Slot.nu s) (y * Slot.nu s) rfl q296 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q289)
                                (Tropic.Step.cmp_z q9 q16 q7 q12 q1) q297 :) :); have q302 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q33 2 y 45 rfl rfl) _ _ (Tropic.spot_intro q9 q33 0 q12 45 rfl rfl) q295 q299 q301 :);
                                have q304 := (Tropic.Mag.plus _ _ _ _ q302 _ (Tropic.Mag.times _ _ _ _ q303 2) :); have q305 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q35 _ q292) _ (Tropic.Mag.plus _ _ _ _ q294 _ q304) :);
                                have q306 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q9 q33 q21 _ (@Tropic.Mag.weak q9 q33 q21 q39 q19 _ (Tropic.spot_intro q9 q33 12 q19 45 rfl rfl) _ _ (@Tropic.spot_intro q9 q33 11 _ 45 rfl rfl)
                                (Tropic.Step.cost_lb q9 q19) (Tropic.Step.cmp_z _ _ _ _ q98) (Tropic.Mag.twoMark q9 q21)) 2) _ (@Tropic.Mag.plus q9 q33 q21 _ (@Tropic.Mag.weak q9 q33 q21 q39 q22 _
                                (Tropic.spot_intro q9 q33 6 q22 45 rfl rfl) q5 _ (Tropic.spot_intro q9 q33 10 q5 45 rfl rfl) q59 q63 (Tropic.Mag.twoMark q9 q21)) _ (@Tropic.Mag.weak q9 q33 q21 q39 q7 _
                                (Tropic.spot_intro q9 q33 1 q7 45 rfl rfl) _ _ q37 (Classical.byContradiction q289) (Tropic.Step.cmp_z q9 q16 q7 q12 q1) (Tropic.Mag.twoMark q9 q21))) :); have q312 := (Tropic.Mag.weak _ _ _ _ _ _
                                (Tropic.spot_intro q9 q33 1 q7 45 rfl rfl) _ _ q37 (Classical.byContradiction q289) (Tropic.Step.cmp_z q9 q16 q7 q12 q1) (Tropic.Mag.twoMark q9 q21) :); have q316 := (fun (q313 : Tropic.Good q9 false false
                                (Slot.nu s)) => have q314 := (Tropic.Step.prod_right q9 y (Slot.nu s) (y * Slot.nu s) rfl q313 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q289)
                                (Tropic.Step.cmp_z q9 q16 q7 q12 q1) q314 :) :); have q339 := (fun (q308 : Tropic.Cmp q9 q39 (Slot.nu s) q26) => have q317 := (Tropic.Mag.weak _ _ _ _ _ _ q36 _ _
                                (Tropic.spot_intro q9 q33 9 q26 45 rfl rfl) q308 q316 (Tropic.Mag.twoMark q9 q21) :); have q318 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q312 _ q317) _ (@Tropic.Mag.plus q9 q33 q21 _
                                (@Tropic.Mag.weak q9 q33 q21 q39 q25 _ (Tropic.spot_intro q9 q33 8 q25 45 rfl rfl) q19 _ (Tropic.spot_intro q9 q33 12 q19 45 rfl rfl) q122 q84 (Tropic.Mag.twoMark q9 q21)) _
                                (@Tropic.Mag.weak q9 q33 q21 q39 _ _ (Tropic.spot_intro q9 q33 5 (Slot.t s) 45 rfl rfl) q19 _ (Tropic.spot_intro q9 q33 12 q19 45 rfl rfl) (Classical.byContradiction q132) q78
                                (Tropic.Mag.twoMark q9 q21))) :); have q319 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q33 q21 _ (Tropic.Mag.plus _ _ _ _ q35 _ q292) _ (@Tropic.Mag.plus q9 q33 q21 _
                                (@Tropic.Mag.ofUnit q9 q33 q21 _ q86) _ (@Tropic.Mag.plus q9 q33 q21 _ q293 _ q302))) _ (Tropic.Mag.plus _ _ _ _ q311 _ q318) :); have q320 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                (Tropic.spot_intro q9 q33 0 q12 45 rfl rfl) _ _ (Tropic.spot_intro q9 q33 1 q7 45 rfl rfl) q1 q15 _ q319 (@Tropic.checked q9 q33 _ 45 rfl rfl) :); have q328 := (Tropic.Mag.joinOut _ _ _ _
                                (Tropic.Mag.joinOut _ _ _ _ q320 q322) q327 :); have q335 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q328 q330) q334 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q335 q337) :) :);
                                have q340 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q33 9 q26 45 rfl rfl) q339 :); have q344 := (fun (q307 : ¬Tropic.Cmp q9 q39 (Slot.nu s) q27) =>
                                have q341 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q33 26 q27 45 rfl rfl) q307 :); have q342 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 9)) q340 (Tropic.Pack.spot
                                (Nat.pow 45 26)) q341 :); (Tropic.Lin.finish q9 q33 false (Slot.nu s) false (Tropic.Pack.spot (Nat.pow 45 3)) q36 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                (Nat.pow 45 26)) (Tropic.Pack.spot (Nat.pow 45 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 9)) (Tropic.Pack.spot (Nat.pow 45 26))))
                                (Tropic.Lin.plus _ _ _ _ _ q104 _ q342) 0 (@Tropic.checked q9 q33 _ 45 rfl rfl) q316 :) :); have q345 := (Tropic.Mag.weak _ _ _ _ _ _ q36 _ _ (Tropic.spot_intro q9 q33 26 q27 45 rfl rfl)
                                (Classical.byContradiction q344) q316 (Tropic.Mag.twoMark q9 q21) :); have q352 := (fun (q349 : Tropic.Good q9 true false q27) => have q350 := (Tropic.Step.sign_zero _ _ q349 (@Iff.mp _ _
                                (@Tropic.Op.leSub q9 _ q26) (@And.right _ _ (Slot.nu_bounds s))) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q344) q316 q350 :) :); have q357 := (fun (q348 : ¬Tropic.Cmp q9 q39 q27 q26) =>
                                have q353 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q33 9 q26 45 rfl rfl) q348 :); have q354 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 27)))
                                (Tropic.Lin.ofGood _ _ _ q27 _ _ _ q206 q208) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 9))) q353 :); (Tropic.Lin.finish q9 q33 true q27 false (Tropic.Pack.spot (Nat.pow 45 26))
                                (Tropic.spot_intro q9 q33 26 q27 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 27)) (Tropic.Pack.spot (Nat.pow 45 3)))
                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 28)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 26)) (Tropic.Pack.spot (Nat.pow 45 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                                (Nat.pow 45 3))))) (Tropic.Pack.spot (Nat.pow 45 28))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 9)))))
                                (Tropic.Lin.plus _ _ _ _ _ q205 _ q354) 0 q355 q352 :) :); have q358 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q344) q316 :); have q359 := (Tropic.Mag.weak _ _ _ _ _ _
                                (Tropic.spot_intro q9 q33 26 q27 45 rfl rfl) _ _ (Tropic.spot_intro q9 q33 9 q26 45 rfl rfl) (Classical.byContradiction q357) q358 (Tropic.Mag.twoMark q9 q21) :); have q360 := (Tropic.Mag.plus _ _ _ _
                                (Tropic.Mag.plus _ _ _ _ q345 _ q346) _ (Tropic.Mag.plus _ _ _ _ q347 _ q359) :); have q361 := (Tropic.Mag.plus _ _ _ _ q305 _ (Tropic.Mag.plus _ _ _ _ q306 _ q360) :);
                                have q363 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q33 0 q12 45 rfl rfl) _ _ (Tropic.spot_intro q9 q33 1 q7 45 rfl rfl) q1 q15 _ q361 q362 :); have q364 := (Tropic.Mag.joinOut _ _ _ _
                                (Tropic.Mag.joinOut _ _ _ _ q363 q322) q327 :); have q365 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q364 q330) q334 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q365 q337) :)
                              exact Classical.byContradiction q367))

set_option maxHeartbeats 4000000 in
theorem dyad_row :
    ((a.deck (z.untwist i .canon)).rack n).Budget z.r
      (a.deck (z.advance (z.untwist i .canon))) (stripe (fun j => z.br s (A j))) (z.tax s) := by
  have c : z.Ticket s (x + z.credit) i := ⟨a.live, by (set_option backward.isDefEq.respectTransparency false in
                                                       let q2 := z.toParams
                                                       let q3 := credit q2
                                                       let q4 := x + q3
                                                       have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                       let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                       let q7 := floorWide q2
                                                       let q8 := Tropic.Op.sub q6 q7 q4
                                                       let q9 := Tropic.Step.one q6
                                                       let q10 := HB.ell (Slot.I s)
                                                       let q11 : (Tropic.Basis q6) := { base := 15, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => x) fun h => q3) (Tropic.fork q6 2 (fun h => q4) (Tropic.fork q6 3
                                                                                          (fun h => q8) fun h => q7))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => Tropic.Op.sub q6 q7 x) fun h => Tropic.Op.sub q6 q7 q9) (Tropic.fork q6 7
                                                         (fun h => q9) (Tropic.fork q6 8 (fun h => Tropic.Op.sub q6 q9 q10) fun h => q10))) }
                                                       have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q11 3 q8 15 rfl rfl) _ _ (Tropic.spot_intro q6 q11 2 q4 15 rfl rfl) _ _ (Tropic.spot_intro q6 q11 4 q7 15 rfl rfl)
                                                         (Tropic.Op.subRow q6 q7 q4)
                                                       have q13 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q6 q11 5 _ 15 rfl rfl) _ _ (Tropic.spot_intro q6 q11 0 x 15 rfl rfl) _ _ (Tropic.spot_intro q6 q11 4 q7 15 rfl rfl)
                                                         (Tropic.Op.subRow q6 q7 x)
                                                       have q14 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q12) _ q13
                                                       have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q11 0 x 15 rfl rfl) _ _ (Tropic.spot_intro q6 q11 1 q3 15 rfl rfl) _ _ (Tropic.spot_intro q6 q11 2 q4 15 rfl rfl) rfl
                                                       have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q15) _ q14
                                                       have q17 := Tropic.Lin.ofGood _ _ true q8 false _ _ (Tropic.spot_intro q6 q11 1 q3 15 rfl rfl) (@And.left _ _ (@credit_ok q2))
                                                       have q18 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q7 x)) (Tropic.Op.leSub q6 q7 x) (@And.right _ _ (@Tropic.Op.impApp _ _ (@wide z s x i) a))
                                                       have q19 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (@Tropic.spot_intro q6 q11 5 _ 15 rfl rfl) q18
                                                       have q20 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 1)) q17 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) q19
                                                       have q21 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q16) _ q20
                                                       have q25 := Tropic.Lin.ofGood _ _ true x false _ _ (Tropic.spot_intro q6 q11 1 q3 15 rfl rfl) (@And.left _ _ (@credit_ok q2))
                                                       let q31 := Tropic.Step.two q6
                                                       have q32 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q11 _ (@Tropic.Lin.radd q6 q11 _ _ (@Tropic.spot_intro q6 q11 6 _ 15 rfl rfl) q9 _
                                                         (@Tropic.spot_intro q6 q11 7 q9 15 rfl rfl) q7 _ (Tropic.spot_intro q6 q11 4 q7 15 rfl rfl) (@Tropic.Op.subRow q6 q7 q9))) _ (@Tropic.Lin.rzNeg q6 q11 _ (@Tropic.Lin.radd q6 q11 _ _
                                                         (@Tropic.spot_intro q6 q11 8 _ 15 rfl rfl) q10 _ (Tropic.spot_intro q6 q11 9 q10 15 rfl rfl) q9 _ (@Tropic.spot_intro q6 q11 7 q9 15 rfl rfl) (@Tropic.Op.subRow q6 q9 q10)))
                                                       have q33 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzPlus _ _ _ q13 _ q32)
                                                       have q38 := fun (q36 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q7 q9)) => @Iff.mp (1 < q7) _ (Tropic.Op.ltNot q6 q9 q7) (@And.left _ _ (@gaps_floorWide q2)) (@Iff.mpr _ _
                                                         (@Tropic.Op.leSub q6 q7 q9) (@Tropic.Step.sign_cover q6 _ q36))
                                                       have q39 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (@Tropic.spot_intro q6 q11 6 _ 15 rfl rfl) (Classical.byContradiction q38)
                                                       have q42 := fun (q40 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q9 q10)) => @Iff.mp (q10 < 1) _ (Tropic.Op.ltNot q6 q10 q9) (Slot.ell_lt s) (@Iff.mpr _ _
                                                         (@Tropic.Op.leSub q6 q9 q10) (@Tropic.Step.sign_cover q6 _ q40))
                                                       have q43 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (@Tropic.spot_intro q6 q11 8 _ 15 rfl rfl) (Classical.byContradiction q42)
                                                       have q44 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 6)) q39 (Tropic.Pack.spot (Nat.pow 15 8)) q43
                                                       have q45 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) (@Tropic.Lin.ofGood q6 q11 _ q10 _ _ _ (@Tropic.spot_intro q6 q11 5 _ 15 rfl rfl) q18) _ q44
                                                       have q47 := fun (q30 : ¬Tropic.Cmp q6 q31 q10 x) => have q34 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q11 0 x 15 rfl rfl) q30 :);
                                                         have q35 := (Tropic.Lin.plus _ _ _ _ _ q33 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q34 :);
                                                         (Tropic.Lin.finish q6 q11 true q10 true (Tropic.Pack.spot (Nat.pow 15 9)) (Tropic.spot_intro q6 q11 9 q10 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.plus
                                                            (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))))
                                                            (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Pack.spot (Nat.pow 15 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))))))
                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6))
                                                            (Tropic.Pack.spot (Nat.pow 15 8))))) (Tropic.Lin.plus _ _ _ _ _ q35 _ q45) 0 (@Tropic.checked q6 q11 _ 15 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q6 _ q10) (@HB.ell_pos _)) :)
                                                       have q50 := fun (q48 : Tropic.Good q6 false false q10) => @Iff.mp (0 < q10) (¬Tropic.Good q6 true true q10) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q10) (HB.ell_pos (Slot.I s))
                                                         (Tropic.Step.of_zero q6 q10 true q48)
                                                       have q51 := And.left (@And.left _ _ (@Tropic.Op.impApp _ _ (@wide z s x i) a))
                                                       have q53 := fun (q29 : Tropic.Good q6 true true x) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q47) q50 (Tropic.Step.sign_zero q6 x q51 q29)
                                                       have q55 := fun (q24 : ¬Tropic.Promo q6 true x q4) => have q26 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q11 2 q4 15 rfl rfl) q24 :);
                                                         have q27 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 1)) q25 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) q26 :); have q28 := (Tropic.Lin.plus _ _ _ _ _
                                                         (@Tropic.Lin.ofZero q6 q11 _ x _ (Tropic.Lin.rzNeg _ _ _ q15)) _ q27 :);
                                                         (Tropic.Lin.finish q6 q11 true x true (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.spot_intro q6 q11 0 x 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                            (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) q28 0 (@Tropic.checked q6 q11 _ 15 rfl rfl) q53 :)
                                                       have q57 := fun (q23 : ¬Tropic.Good q6 true false q4) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q55) (Tropic.Step.sign_cover _ _ q23)
                                                       let q59 := Params.d q2
                                                       let q60 := q2.toSettings
                                                       have q61 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q60.h) (Scale.v q60.G) q9) (@Iff.refl _) (@And.left _ _ (@Settings.on_h _))
                                                       have q62 := Tropic.Step.cmp_link q6 (Scale.v q60.sharp) (Scale.v q60.G) q9 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q61)
                                                       have q65 := And.right (@And.left _ _ (@Tropic.Op.impApp _ _ (@wide z s x i) a))
                                                       have q66 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q47) q50
                                                       have q67 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q11 0 x 15 rfl rfl) _ _ (Tropic.spot_intro q6 q11 7 q9 15 rfl rfl) q65 q66 (@Tropic.Mag.rootMark q6 _)
                                                       have q75 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q55)
                                                       have q78 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q55)
                                                       have q83 := fun (q58 : ¬Tropic.Cmp q6 (Scale.v q59) q4 q9) => have q70 := (fun (q64 : Tropic.Cmp q6 q31 q4 x) => have q68 := (Tropic.Mag.plus _ _ _ _ q67 _
                                                         (@Tropic.Mag.weak q6 q11 _ q31 q4 _ (Tropic.spot_intro q6 q11 2 q4 15 rfl rfl) x _ (Tropic.spot_intro q6 q11 0 x 15 rfl rfl) q64 (@Tropic.Step.cmp_link q6 q31 x q4
                                                         (@Tropic.Step.promo_cmp q6 x q4 _ (Classical.byContradiction q55)) q66) (@Tropic.Mag.twoMark q6 _)) :); have q69 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                         (Tropic.spot_intro q6 q11 7 q9 15 rfl rfl) _ _ (Tropic.spot_intro q6 q11 2 q4 15 rfl rfl) q58 q62 _ q68 (@Tropic.checked q6 q11 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q69 :) :);
                                                         have q71 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q11 0 x 15 rfl rfl) q70 :); have q77 := (fun (q63 : ¬Tropic.Cmp q6 q31 q4 q3) =>
                                                         have q72 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q11 1 q3 15 rfl rfl) q63 :); have q73 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 15 0))) q71 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) q72 :); have q74 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q11 _ q4 _ q15) _ q73 :);
                                                         (Tropic.Lin.finish q6 q11 true q4 true (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.spot_intro q6 q11 2 q4 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                         (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) q74 0 (@Tropic.checked q6 q11 _ 15 rfl rfl) q75 :) :); have q79 := (Tropic.Step.cmp_link _ _ _ _
                                                         (Classical.byContradiction q77) (Tropic.Step.cmp_link _ q31 _ _ q78 q66) :); have q80 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q11 1 q3 15 rfl rfl) _ _
                                                         (Tropic.spot_intro q6 q11 7 q9 15 rfl rfl) (@And.right _ _ (@credit_ok q2)) q79 (@Tropic.Mag.rootMark q6 _) :); have q81 := (Tropic.Mag.plus _ _ _ _ q80 _
                                                         (@Tropic.Mag.weak q6 q11 _ q31 q4 _ (Tropic.spot_intro q6 q11 2 q4 15 rfl rfl) q3 _ (Tropic.spot_intro q6 q11 1 q3 15 rfl rfl) (Classical.byContradiction q77)
                                                         (Tropic.Step.cmp_link _ q31 _ _ q78 q66) (@Tropic.Mag.twoMark q6 _)) :); have q82 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q11 7 q9 15 rfl rfl) _ _
                                                         (Tropic.spot_intro q6 q11 2 q4 15 rfl rfl) q58 q62 _ q81 (@Tropic.checked q6 q11 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q82 :)
                                                       have q84 := @And.intro (0 ≤ q4) (Scale.Mod q59 q4) (Classical.byContradiction q57) (Classical.byContradiction q83)
                                                       have q88 := fun (q1 : ¬Wide q2 q4) => have q86 := (fun (q22 : Tropic.Good q6 true true q8) => have q85 := (@And.intro (Width q2 q4) _ q84 (@Iff.mpr _ _
                                                         (@Tropic.Op.leSub q6 q7 q4) q22) :); (q1 q85 :) :); (Tropic.Lin.finish q6 q11 true q8 true (Tropic.Pack.spot (Nat.pow 15 3)) (@Tropic.spot_intro _ _ 3 _ 15 rfl rfl) (Tropic.Pack.plus
                                                                                                                (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot
                                                                                                                (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                (Nat.pow 15 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 0)))
                                                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap
                                                                                                                (Tropic.Pack.spot (Nat.pow 15 5))))) q21 0 (@Tropic.checked q6 q11 _ 15 rfl rfl) q86 :)
                                                       exact Classical.byContradiction q88),a.seat⟩
  have hm := z.worn_canon.untwist a.seat
  have g := a.arrow_ver c (z.worn_advance hm) hm
    (show z.OK z.bank from z.ok_natMat _) (by (set_option backward.isDefEq.respectTransparency false in
                                               let q2 := z.toParams
                                               let q3 := q2.toSettings
                                               let q4 := Scale.v q3.sharp
                                               let q5 := x + Params.ht q2 (bank q2)
                                               let q6 := x + credit q2
                                               have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                               let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                               let q9 := q5 - q6
                                               let q10 := max q9 0
                                               let q11 := Tropic.Op.sub q8 q10 (Tropic.Step.zero q8)
                                               let q12 : (Tropic.Basis q8) := { base := 23, env := Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => x) fun h => Params.ht q2 (bank q2)) (Tropic.fork q8 2 (fun h => q5)
                                                                                  (Tropic.fork q8 3 (fun h => credit q2) fun h => q6))) (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => q9) (Tropic.fork q8 6 (fun h => Tropic.Op.sub q8 q10 q9)
                                                 fun h => q10)) (Tropic.fork q8 8 (fun h => q11) (Tropic.fork q8 9 (fun h => Tropic.Step.zero q8) fun h => Tropic.Op.sub q8 (Params.ht q2 (bank q2)) (credit q2)))) }
                                               have q13 := Tropic.spot_intro q8 q12 3 (credit q2) 23 rfl rfl
                                               have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q12 0 x 23 rfl rfl) _ _ q13 _ _ (Tropic.spot_intro q8 q12 4 q6 23 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q6)
                                               have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q12 5 q9 23 rfl rfl) _ _ (Tropic.spot_intro q8 q12 4 q6 23 rfl rfl) _ _ (Tropic.spot_intro q8 q12 2 q5 23 rfl rfl)
                                                 (Tropic.Op.subRow q8 q5 q6)
                                               have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ (Tropic.Lin.rzNeg _ _ _ q15)
                                               have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q12 0 x 23 rfl rfl) _ _ (@Tropic.spot_intro q8 q12 1 _ 23 rfl rfl) _ _ (Tropic.spot_intro q8 q12 2 q5 23 rfl rfl) rfl
                                               have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q12 _ (@Tropic.Lin.radd q8 q12 q11 _ (@Tropic.spot_intro q8 q12 8 q11 23 rfl rfl) _ _ (@Tropic.spot_intro q8 q12 9 _ 23 rfl rfl) q10 _
                                                 (@Tropic.spot_intro q8 q12 7 q10 23 rfl rfl) (@Tropic.Op.subRow q8 q10 _))) _ (@Tropic.Lin.radd q8 q12 _ _ (@Tropic.spot_intro q8 q12 10 _ 23 rfl rfl) _ _ q13 _ _
                                                 (@Tropic.spot_intro q8 q12 1 _ 23 rfl rfl) (@Tropic.Op.subRow q8 _ _))
                                               have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q12 _ _ (@Tropic.spot_intro q8 q12 6 _ 23 rfl rfl) q9 _ (Tropic.spot_intro q8 q12 5 q9 23 rfl rfl) q10 _
                                                 (@Tropic.spot_intro q8 q12 7 q10 23 rfl rfl) (@Tropic.Op.subRow q8 q10 q9)) _ q18
                                               have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q17 _ q16) _ q19
                                               have q21 := Tropic.spot_intro q8 q12 9 (Tropic.Step.zero q8) 23 rfl rfl
                                               have q22 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q8)
                                               have q23 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ q21 (Tropic.Step.of_zero _ _ false q22)
                                               have q24 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q20) (Tropic.Pack.spot (Nat.pow 23 9)) q23
                                               let q31 := Tropic.Step.one q8
                                               let q33 := q3.bar
                                               have q34 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q3.u) q33 q31) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                               have q35 := Tropic.Step.cmp_link q8 (Scale.v q3.r) q33 q31 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q34)
                                               have q41 := Tropic.spot_intro q8 q12 10 (Tropic.Op.sub q8 (Params.ht q2 (bank q2)) (credit q2)) 23 rfl rfl
                                               have q42 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 (Params.ht q2 (bank q2)) (credit q2))) (@Tropic.Op.leSub q8 _ _) (bank_ht q2)
                                               have q52 := fun (q1 : ¬AlmostLE q4 q5 q6) => have q32 := (fun (q30 : ¬Tropic.Cmp q8 q4 q31 q10) => q1 (@Iff.mpr _ _ (@Iff.refl _) q30) :); have q36 := (Tropic.Step.cmp_link _ _ _ _
                                                 (Classical.byContradiction q32) q35 :); have q38 := (fun (q25 : ¬Tropic.Good q8 false false (Tropic.Op.sub q8 q10 q9)) => have q26 := (Tropic.Op.maxComp q8 q9 (Tropic.Step.zero q8) q25 :);
                                                 have q27 := (Tropic.Lin.ofGood _ _ false q10 true _ _ (Tropic.spot_intro q8 q12 8 q11 23 rfl rfl) q26 :); have q28 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 23 9))) (Tropic.Lin.ofGood _ _ false q10 true _ _ q21 rfl) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) q27 :); have q29 := (Tropic.Lin.plus _ _ _ _ _
                                                 (@Tropic.Lin.ofZero q8 q12 _ q10 _ (@Tropic.Lin.radd q8 q12 q11 _ (@Tropic.spot_intro q8 q12 8 q11 23 rfl rfl) _ _ q21 q10 _ (Tropic.spot_intro q8 q12 7 q10 23 rfl rfl)
                                                 (@Tropic.Op.subRow q8 q10 _))) _ q28 :); (Tropic.Lin.finish q8 q12 false q10 true (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.spot_intro q8 q12 7 q10 23 rfl rfl) (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.plus
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))))) q29 0 (@Tropic.checked q8 q12 _ 23 rfl rfl) q36 :) :);
                                                 have q39 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q38) :); have q40 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _ (@Tropic.spot_intro q8 q12 6 _ 23 rfl rfl) q39 :);
                                                 have q43 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) q40 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))
                                                 (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q41 q42) :); have q50 := (fun (q44 : Tropic.Good q8 true true q11) => have q45 := (Tropic.Step.sign_zero _ q11 (Tropic.Op.maxY q8 q9
                                                 (Tropic.Step.zero q8)) q44 :); have q46 := (Tropic.Lin.ofGood _ _ false q10 true _ _ (Tropic.spot_intro q8 q12 8 q11 23 rfl rfl) q45 :); have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Lin.ofGood _ _ false q10 true _ _ q21 rfl) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) q46 :); have q48 := (Tropic.Lin.plus _ _ _ _ _
                                                 (@Tropic.Lin.ofZero q8 q12 _ q10 _ (@Tropic.Lin.radd q8 q12 q11 _ (Tropic.spot_intro q8 q12 8 q11 23 rfl rfl) _ _ q21 q10 _ (Tropic.spot_intro q8 q12 7 q10 23 rfl rfl)
                                                 (@Tropic.Op.subRow q8 q10 _))) _ q47 :); (Tropic.Lin.finish q8 q12 false q10 true (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.spot_intro q8 q12 7 q10 23 rfl rfl) (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.plus
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))))) q48 0 (@Tropic.checked q8 q12 _ 23 rfl rfl) q36 :) :);
                                                 (Tropic.Lin.finish q8 q12 true q11 true (Tropic.Pack.spot (Nat.pow 23 8)) (@Tropic.spot_intro _ _ 8 _ 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus
                                                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))))
                                                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))))))
                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))
                                                    (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 23 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))))))
                                                    (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))))
                                                    (Tropic.Lin.plus _ _ _ _ _ q24 _ q43) 0 (@Tropic.checked q8 q12 _ 23 rfl rfl) q50 :)
                                               exact Classical.byContradiction q52))
    (fun p hp => z.bank_flies _ _ _ hp)
  have full := z.ver_full a.live z.bank_cheap z.bank_full
  have left : ((z.ver s z.bank).inv full).comp (z.ver s z.bank) = Hom.id _ := by
    ext; simp
  have h := ((g.budget le_rfl).inverse _ (by ext; simp) left).comp
    (a.booked_row c A price app hd ha hc ht (by (set_option backward.isDefEq.respectTransparency false in
                                                 let q2 := z.toParams
                                                 let q3 := q2.toSettings
                                                 let q4 := Scale.v q3.sharp
                                                 let q5 := x + credit q2
                                                 have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                 let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                 let q8 := q5 - q5
                                                 let q9 := max q8 0
                                                 let q10 := Tropic.Op.sub q7 q9 q8
                                                 let q11 := Tropic.Step.zero q7
                                                 let q12 := Tropic.Op.sub q7 q9 q11
                                                 let q13 : (Tropic.Basis q7) := { base := 13, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q8) (Tropic.fork q7 1 (fun h => q5) fun h => q10)) (Tropic.fork q7 3 (fun h => q9)
                                                   (Tropic.fork q7 4 (fun h => q12) fun h => q11)) }
                                                 have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q13 0 q8 13 rfl rfl) _ _ (Tropic.spot_intro q7 q13 1 q5 13 rfl rfl) _ _ (Tropic.spot_intro q7 q13 1 q5 13 rfl rfl)
                                                   (Tropic.Op.subRow q7 q5 q5)
                                                 have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q13 2 q10 13 rfl rfl) _ _ (Tropic.spot_intro q7 q13 0 q8 13 rfl rfl) _ _ (Tropic.spot_intro q7 q13 3 q9 13 rfl rfl)
                                                   (Tropic.Op.subRow q7 q9 q8)
                                                 have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ q15
                                                 let q19 := Tropic.Step.one q7
                                                 let q21 := q3.bar
                                                 have q22 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q3.u) q21 q19) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                 have q23 := Tropic.Step.cmp_link q7 (Scale.v q3.r) q21 q19 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q22)
                                                 have q26 := Tropic.Lin.rzPlus _ _ _ q14 _ (@Tropic.Lin.rzPlus q7 q13 _ (@Tropic.Lin.rzNeg q7 q13 _ q15) _ (@Tropic.Lin.radd q7 q13 q12 _ (@Tropic.spot_intro q7 q13 4 q12 13 rfl rfl) q11 _
                                                   (@Tropic.spot_intro q7 q13 5 q11 13 rfl rfl) q9 _ (Tropic.spot_intro q7 q13 3 q9 13 rfl rfl) (@Tropic.Op.subRow q7 q9 q11)))
                                                 have q27 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q11)
                                                 have q28 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q7 q13 5 q11 13 rfl rfl) q27
                                                 have q37 := fun (q25 : ¬Tropic.Good q7 false false q10) => have q29 := (Tropic.Step.of_zero _ q12 true (Tropic.Op.maxComp q7 q8 q11 q25) :);
                                                   have q30 := (Tropic.Lin.ofGood q7 q13 true q10 true q12 (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.spot_intro q7 q13 4 q12 13 rfl rfl) q29 :); have q31 := (Tropic.Lin.plus q7 q13 true q10
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q28 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) q30 :); have q32 := (Tropic.Lin.plus _ _ _ _ _
                                                   (Tropic.Lin.ofZero _ _ true q10 _ q26) _ q31 :); have q35 := (fun (q33 : Tropic.Good q7 true true q10) => have q34 := (Tropic.Step.sign_zero _ q10 (Tropic.Op.maxX q7 q8 q11) q33 :);
                                                   (q25 q34 :) :); (Tropic.Lin.finish q7 q13 true q10 true (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q7 q13 2 q10 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus
                                                                      (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                      (Nat.pow 13 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                      (Nat.pow 13 3)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) q32 0
                                                                      (@Tropic.checked q7 q13 _ 13 rfl rfl) q35 :)
                                                 have q43 := fun (q1 : ¬AlmostLE q4 q5 q5) => have q20 := (fun (q18 : ¬Tropic.Cmp q7 q4 q19 q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q18) :); have q24 := (Tropic.Step.cmp_link _ _ _ _
                                                   (Classical.byContradiction q20) q23 :); have q39 := (fun (q17 : Tropic.Cmp q7 (Tropic.Step.two q7) q9 q10) => Tropic.Step.cmp_link _ _ _ _ q17 q24 (Classical.byContradiction q37) :);
                                                   have q40 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q13 2 q10 13 rfl rfl) q39 :); have q41 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q9 _ q16)
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) q40 :); (Tropic.Lin.finish q7 q13 false q9 true (Tropic.Pack.spot (Nat.pow 13 3)) (@Tropic.spot_intro _ _ 3 _ 13 rfl rfl)
                                                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0))
                                                                                                                   (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                   (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))))
                                                                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) q41 0 (@Tropic.checked q7 q13 _ 13 rfl rfl) q24 :)
                                                 exact Classical.byContradiction q43)))
  rw [← Hom.comp_assoc,left,Hom.id_comp,← base,add_mul,mul_comm z.credit] at h
  have e := a.shift (z.worn_advance hm) hm
  rw [← base,← a.rent_add] at e
  exact h.relax (by (set_option backward.isDefEq.respectTransparency false in
                     let q2 := z.toParams
                     let q3 := q2.toSettings
                     let q4 := q3.G
                     let q5 := Settings.roof q3
                     let q6 := Scale.v q5.r
                     let q7 := x * Slot.nu s
                     let q8 := credit q2
                     let q9 := q2.K0
                     let q10 := q9 * Slot.self s
                     let q11 := untwist z i Swatch.canon
                     let q12 := Scale.R.val (Bundle.vol (deck a (advance z q11)))
                     let q13 := q7 + Slot.nu s * q8 + q10 - Scale.R.val (base c) + (0 + (Scale.R.val (base c) - q12))
                     have q15 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                     let q16 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q15 }
                     let q17 := Scale.v q4
                     let q18 := Tropic.Step.one q16
                     let q19 := Scale.v q5.h
                     have q20 := @Iff.mp _ (¬Tropic.Cmp q16 q19 q17 q18) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q3))
                     have q21 := Tropic.Step.cmp_link q16 (Scale.v q3.sharp) q17 q18 (@And.right _ _ (@Settings.on_sharp q3)) (Tropic.Step.cmp_z _ _ _ _ q20)
                     let q23 := Tropic.Step.two q16
                     let q24 := HB.ell (Slot.I s)
                     let q25 := Scale.res q4 q7
                     let q26 := q7 - Scale.R.val q25
                     let q27 := q13 - tax z s
                     let q28 := max q27 0
                     let q29 := Slot.t s * Slot.nu s
                     have q30 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                     let q31 := Slot.t s * 2
                     let q32 := HB.a (Slot.I s)
                     let q33 := Tropic.Op.inv q16 q32
                     let q34 := q31 / Slot.a s
                     let q35 := Slot.t s * q34
                     let q36 := slotCap q2
                     let q37 := floorWide q2
                     let q38 := Tropic.Op.sub q16 q37 q18
                     let q39 := Tropic.Op.sub q16 q18 q24
                     let q40 := Tropic.Op.sub q16 q37 x
                     let q41 := Slot.mu s / Slot.b s
                     let q42 := Tropic.Op.sub q16 q41 (Slot.nu s)
                     let q43 := HB.b (Slot.I s)
                     let q44 := Tropic.Op.sub q16 q43 q32
                     let q45 := 2 * Slot.a s
                     let q46 := Tropic.Op.sub q16 q43 q45
                     let q47 := Tropic.Op.sub q16 (Slot.self s) q35
                     let q48 := Tropic.Op.sub q16 q18 q9
                     let q49 := q29 / 2
                     let q50 := Tropic.Op.sub q16 q49 (Slot.self s)
                     let q51 := Tropic.Step.zero q16
                     let q52 := Tropic.Op.sub q16 q28 q27
                     let q53 := index z s (advance z q11)
                     let q54 := q10 + Slot.mu s * Slot.nu s
                     let q55 := Tropic.Op.sub q16 q54 ((q9 + 2) * Slot.self s)
                     let q56 := Tropic.Op.sub q16 q28 q51
                     let q57 : (Tropic.Basis q16) := { base := 69, env := Tropic.fork q16 34 (Tropic.fork q16 16 (Tropic.fork q16 7 (Tropic.fork q16 3 (Tropic.fork q16 1 (Tropic.fork q16 0 (fun h => q26) fun h => q18) (Tropic.fork q16 2
                                                         (fun h => q28) fun h => q19)) (Tropic.fork q16 5 (Tropic.fork q16 4 (fun h => Tropic.Step.cost q16 q19) fun h => q17) (Tropic.fork q16 6 (fun h => Tropic.Step.cost q16 q17) fun h =>
                                                         q7))) (Tropic.fork q16 11 (Tropic.fork q16 9 (Tropic.fork q16 8 (fun h => x) fun h => Slot.nu s) (Tropic.fork q16 10 (fun h => Slot.t s) fun h => q29)) (Tropic.fork q16 13
                                                         (Tropic.fork q16 12 (fun h => q31) fun h => q33) (Tropic.fork q16 14 (fun h => q34) (Tropic.fork q16 15 (fun h => q35) fun h => Tropic.Step.cost q16 q36))))) (Tropic.fork q16 25
                                                         (Tropic.fork q16 20 (Tropic.fork q16 18 (Tropic.fork q16 17 (fun h => q36) fun h => Slot.self s) (Tropic.fork q16 19 (fun h => q3.bar) fun h => q37)) (Tropic.fork q16 22
                                                         (Tropic.fork q16 21 (fun h => q38) fun h => q39) (Tropic.fork q16 23 (fun h => q24) (Tropic.fork q16 24 (fun h => q40) fun h => q42)))) (Tropic.fork q16 29 (Tropic.fork q16 27
                                                         (Tropic.fork q16 26 (fun h => q41) fun h => q44) (Tropic.fork q16 28 (fun h => q32) fun h => q43)) (Tropic.fork q16 31 (Tropic.fork q16 30 (fun h => q45) fun h => q46)
                                                         (Tropic.fork q16 32 (fun h => q47) (Tropic.fork q16 33 (fun h => q48) fun h => q9)))))) (Tropic.fork q16 52 (Tropic.fork q16 43 (Tropic.fork q16 38 (Tropic.fork q16 36
                       (Tropic.fork q16 35 (fun h => q49) fun h => q50) (Tropic.fork q16 37 (fun h => Tropic.Op.sub q16 (Slot.t s) q36) fun h => Tropic.Op.sub q16 q33 q36)) (Tropic.fork q16 40 (Tropic.fork q16 39 (fun h => Slot.nu s * q8)
                       fun h => q7 + Slot.nu s * q8) (Tropic.fork q16 41 (fun h => q10) (Tropic.fork q16 42 (fun h => q7 + Slot.nu s * q8 + q10) fun h => q7 + Slot.nu s * q8 + q10 - Scale.R.val (base c))))) (Tropic.fork q16 47
                       (Tropic.fork q16 45 (Tropic.fork q16 44 (fun h => Scale.R.val (base c)) fun h => Scale.R.val (base c) - q12) (Tropic.fork q16 46 (fun h => q12) fun h => q51)) (Tropic.fork q16 49 (Tropic.fork q16 48 (fun h =>
                       0 + (Scale.R.val (base c) - q12)) fun h => q13) (Tropic.fork q16 50 (fun h => q27) (Tropic.fork q16 51 (fun h => (q9 + 2) * Slot.self s) fun h => q52))))) (Tropic.fork q16 61 (Tropic.fork q16 56 (Tropic.fork q16 54
                       (Tropic.fork q16 53 (fun h => -(Slot.mu s * Slot.nu s)) fun h => Slot.mu s * Slot.nu s) (Tropic.fork q16 55 (fun h => -(Slot.mu s * Slot.nu s) - Scale.R.val (rent a)) fun h => Scale.R.val (rent a)))
                       (Tropic.fork q16 58 (Tropic.fork q16 57 (fun h => Tropic.Op.sub q16 (max (-(Slot.mu s * Slot.nu s) - Scale.R.val (rent a)) 0) (-(Slot.mu s * Slot.nu s) - Scale.R.val (rent a))) fun h => max
                       (-(Slot.mu s * Slot.nu s) - Scale.R.val (rent a)) 0) (Tropic.fork q16 59 (fun h => Scale.R.val q53 - Scale.R.val (index z s q11)) (Tropic.fork q16 60 (fun h => Scale.R.val (index z s q11)) fun h => Scale.R.val q53))))
                       (Tropic.fork q16 65 (Tropic.fork q16 63 (Tropic.fork q16 62 (fun h => Scale.R.val (q53 - index z s q11) - Slot.nu s * q8) fun h => q54) (Tropic.fork q16 64 (fun h => q55) fun h => q12 - Scale.R.val q53))
                       (Tropic.fork q16 67 (Tropic.fork q16 66 (fun h => Scale.R.val q25) fun h => Scale.R.val (rent a) + Scale.R.val q25) (Tropic.fork q16 68 (fun h => Scale.R.val (rent a + q25) - Scale.R.val (index z s q11))
                       (Tropic.fork q16 69 (fun h => q12 - Scale.R.val q53 - (Scale.R.val (rent a + q25) - Scale.R.val (index z s q11))) fun h => q56)))))) }
                     have q58 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q16 q57 24 q40 69 rfl rfl) _ _ (Tropic.spot_intro q16 q57 8 x 69 rfl rfl) _ _ (Tropic.spot_intro q16 q57 20 q37 69 rfl rfl) (Tropic.Op.subRow q16 q37 x)
                     have q59 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q16 q57 21 q38 69 rfl rfl) _ _ (Tropic.spot_intro q16 q57 1 q18 69 rfl rfl) _ _ (Tropic.spot_intro q16 q57 20 q37 69 rfl rfl) (Tropic.Op.subRow q16 q37 q18)
                     have q60 := Tropic.Lin.rzPlus _ _ _ q58 _ (Tropic.Lin.rzNeg _ _ _ q59)
                     have q61 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q16 _ _ (@Tropic.Lin.radd q16 _ _ _ (@Tropic.spot_intro q16 _ 22 _ 69 rfl rfl) q24 _ (@Tropic.spot_intro q16 _ 23 q24 69 rfl rfl) q18 _
                       (@Tropic.spot_intro q16 _ 1 q18 69 rfl rfl) (@Tropic.Op.subRow q16 q18 q24))) _ q60
                     have q66 := fun (q64 : ¬Tropic.Good q16 true false q39) => @Iff.mp (q24 < 1) _ (Tropic.Op.ltNot q16 q24 q18) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q16 q18 q24) (@Tropic.Step.sign_cover q16 q39 q64))
                     have q67 := Tropic.Lin.ofGood _ _ _ q24 _ _ _ (Tropic.spot_intro q16 q57 22 q39 69 rfl rfl) (Classical.byContradiction q66)
                     have q68 := @Iff.mp _ (Tropic.Good q16 true true q40) (Tropic.Op.leSub q16 q37 x) (@And.right _ _ (@Tropic.Op.impApp _ _ (@wide z s x i) a))
                     have q69 := Tropic.Lin.ofGood _ _ _ q24 _ _ _ (Tropic.spot_intro q16 q57 24 q40 69 rfl rfl) q68
                     have q72 := fun (q70 : ¬Tropic.Good q16 true false q38) => @Iff.mp (1 < q37) _ (Tropic.Op.ltNot q16 q18 q37) (@And.left _ _ (@gaps_floorWide q2)) (@Iff.mpr _ _ (@Tropic.Op.leSub q16 q37 q18)
                       (@Tropic.Step.sign_cover q16 q38 q70))
                     have q73 := Tropic.Lin.ofGood _ _ _ q24 _ _ _ (Tropic.spot_intro q16 q57 21 q38 69 rfl rfl) (Classical.byContradiction q72)
                     have q74 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 24))) q69 (Tropic.Pack.spot (Nat.pow 69 21)) q73
                     have q75 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 69 22)) q67 _ q74
                     have q77 := fun (q22 : ¬Tropic.Cmp q16 q23 q24 x) => have q62 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q16 q57 8 x 69 rfl rfl) q22 :); have q63 := (Tropic.Lin.plus _ _ _ _ _
                       (Tropic.Lin.ofZero _ _ true q24 _ q61) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 8))) q62 :);
                       (Tropic.Lin.finish q16 q57 true q24 true (Tropic.Pack.spot (Nat.pow 69 23)) (@Tropic.spot_intro q16 _ 23 q24 69 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 22)) (Tropic.Pack.spot (Nat.pow 69 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                          (Tropic.Pack.spot (Nat.pow 69 24)) (Tropic.Pack.spot (Nat.pow 69 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 20)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 21))
                          (Tropic.Pack.spot (Nat.pow 69 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 20))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 22))
                          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 24))) (Tropic.Pack.spot (Nat.pow 69 21))))) (Tropic.Lin.plus _ _ _ _ _ q63 _ q75) 0 (@Tropic.checked q16 q57 _ 69 rfl rfl) (@Iff.mp _ _
                       (@Tropic.Op.ltNot q16 q51 q24) (@HB.ell_pos _)) :)
                     have q80 := fun (q78 : Tropic.Good q16 false false q24) => @Iff.mp (0 < q24) (¬Tropic.Good q16 true true q24) (Tropic.Op.ltNot q16 q51 q24) (HB.ell_pos (Slot.I s)) (Tropic.Step.of_zero q16 q24 true q78)
                     have q81 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q77) q80
                     have q83 := Tropic.spot_intro q16 q57 9 (Slot.nu s) 69 rfl rfl
                     have q84 := @Iff.mp _ (Tropic.Good q16 true true q42) (Tropic.Op.leSub q16 q41 (Slot.nu s)) (And.left (Slot.nu_bounds s))
                     have q85 := Tropic.Lin.ofGood _ _ _ q41 _ _ _ (Tropic.spot_intro q16 q57 25 q42 69 rfl rfl) q84
                     let q89 := Slot.t s * Slot.ell s
                     have q92 := fun (q90 : Tropic.Good q16 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q16 true true (Slot.t s)) (Tropic.Op.ltNot q16 q51 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q16
                       (Slot.t s) true q90)
                     have q93 := Tropic.Step.prod_nz q16 (Slot.t s) q24 q89 rfl q92 q80
                     let q95 := Tropic.Op.inv q16 q43
                     have q97 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q16 q57 _ (@Tropic.Lin.radd q16 q57 q44 _ (Tropic.spot_intro q16 q57 27 q44 69 rfl rfl) q32 _ (@Tropic.spot_intro q16 q57 28 q32 69 rfl rfl) q43 _
                       (@Tropic.spot_intro q16 q57 29 q43 69 rfl rfl) (@Tropic.Op.subRow q16 q43 q32))) 2
                     have q98 := Tropic.Op.scaleMul q16 2 q32 q45 1 2 rfl (Tropic.Op.castRow q16 2)
                     have q99 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q16 q57 30 q45 69 rfl rfl) _ _ (Tropic.spot_intro q16 q57 28 q32 69 rfl rfl) _ _ q98
                     have q100 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q16 q57 31 q46 69 rfl rfl) _ _ (Tropic.spot_intro q16 q57 30 q45 69 rfl rfl) _ _ (Tropic.spot_intro q16 q57 29 q43 69 rfl rfl) (Tropic.Op.subRow q16 q43 q45)
                     have q101 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q99) _ q100
                     have q102 := Tropic.Lin.ofZero _ _ true q44 _ (Tropic.Lin.rzPlus _ _ _ q97 _ q101)
                     have q104 := @Iff.mp _ (Tropic.Good q16 true true q46) (Tropic.Op.leSub q16 q43 q45) (b_le s)
                     have q105 := Tropic.Lin.ofGood _ _ _ q44 _ _ _ (Tropic.spot_intro q16 q57 31 q46 69 rfl rfl) q104
                     have q109 := fun (q107 : Tropic.Good q16 true true q44) => Iff.mp (Tropic.Op.ltNot q16 q32 q43) (HB.lt (Slot.I s)) (@Iff.mpr _ _ (@Tropic.Op.leSub q16 q43 q32) q107)
                     have q111 := fun (q96 : ¬Tropic.Promo q16 true q44 q43) => have q103 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q16 q57 29 q43 69 rfl rfl) q96 :); have q106 := (Tropic.Lin.plus q16 q57 true q44
                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 29))) q103 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 31))) q105 :);
                       (Tropic.Lin.finish q16 q57 true q44 true (Tropic.Pack.spot (Nat.pow 69 27)) (Tropic.spot_intro q16 q57 27 q44 69 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 27)) (Tropic.Pack.spot (Nat.pow 69 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 29))))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                          (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 69 30)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 69 28)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 31))
                          (Tropic.Pack.spot (Nat.pow 69 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 29)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 29))) (Tropic.Pack.swap (Tropic.Pack.spot
                          (Nat.pow 69 31))))) (Tropic.Lin.plus _ _ _ _ _ q102 _ q106) 1 (@Tropic.checked q16 q57 _ 69 rfl rfl) q109 :)
                     have q112 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q111)
                     have q116 := fun (q113 : Tropic.Good q16 false false q44) => have q114 := (@Iff.mpr _ (Tropic.Good q16 true true q44) (Tropic.Op.leSub q16 q43 q32) (Tropic.Step.of_zero _ _ true q113) :);
                       (Iff.mp (Tropic.Op.ltNot q16 q32 q43) (HB.lt (Slot.I s)) q114 :)
                     have q118 := fun (q94 : Tropic.Good q16 false false q95) => Tropic.Step.cmp_link _ q23 _ _ q112 q116 (@Iff.mp _ _ (@Tropic.Step.inv_good q16 q43 q95 rfl _ _) q94)
                     have q121 := fun (q119 : ¬Tropic.Good q16 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q16 true true (Slot.t s)) (Tropic.Op.ltNot q16 q51 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.sign_cover _ _ q119)
                     have q124 := fun (q122 : ¬Tropic.Good q16 true false q24) => @Iff.mp (0 < q24) (¬Tropic.Good q16 true true q24) (Tropic.Op.ltNot q16 q51 q24) (HB.ell_pos (Slot.I s)) (Tropic.Step.sign_cover _ _ q122)
                     have q125 := Tropic.Step.prod_sign q16 (Slot.t s) q24 q89 rfl false false (Classical.byContradiction q121) (Classical.byContradiction q124)
                     have q128 := fun (q126 : ¬Tropic.Good q16 true false q95) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q111) (@Iff.mp _ _ (@Tropic.Step.inv_good q16 q43 q95 rfl _ _)
                       (@Tropic.Step.sign_cover q16 q95 q126))
                     have q129 := Tropic.Step.prod_sign q16 q89 q95 q41 (Tropic.Op.divRow q16 q89 q43) false false q125 (Classical.byContradiction q128)
                     have q131 := fun (q88 : Tropic.Good q16 true true q41) => Tropic.Step.prod_nz _ q89 _ q41 (Tropic.Op.divRow q16 q89 q43) q93 q118 (Tropic.Step.sign_zero _ _ q129 q88)
                     have q133 := fun (q82 : ¬Tropic.Cmp q16 q23 q41 (Slot.nu s)) => have q86 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 9))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q83 q82)
                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 25))) q85 :); have q87 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q16 q57 _ q41 _ (@Tropic.Lin.radd q16 q57 q42 _
                       (@Tropic.spot_intro q16 q57 25 q42 69 rfl rfl) _ _ (@Tropic.spot_intro q16 q57 9 _ 69 rfl rfl) q41 _ (Tropic.spot_intro q16 q57 26 q41 69 rfl rfl) (@Tropic.Op.subRow q16 q41 _))) _ q86 :);
                       (Tropic.Lin.finish q16 q57 true q41 true (Tropic.Pack.spot (Nat.pow 69 26)) (Tropic.spot_intro q16 q57 26 q41 69 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 25))
                          (Tropic.Pack.spot (Nat.pow 69 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 26)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                          (Nat.pow 69 25))))) q87 0 (@Tropic.checked q16 q57 _ 69 rfl rfl) q131 :)
                     have q134 := Tropic.Step.prod_nz _ q89 _ q41 (Tropic.Op.divRow q16 q89 q43) q93 q118
                     have q135 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q133) q134
                     have q136 := Tropic.Step.prod_nz q16 x (Slot.nu s) q7 rfl q81 q135
                     have q137 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q16 q57 8 x 69 rfl rfl) _ _ q83 _ _ (Tropic.spot_intro q16 q57 7 q7 69 rfl rfl) (@Eq.refl (Hy ℝ) q7) q136
                     let q138 := Tropic.Mag.join q16 (Tropic.Mag.join q16 (Tropic.Mag.join q16 (Tropic.Mag.join q16 q17 (Scale.v (Params.d q2))) q6) q19) q36
                     have q139 := Tropic.Mag.ofUnit _ _ q138 _ (@Tropic.Mag.negUnit q16 q57 _ (@Tropic.Mag.ofMul q16 q57 _ _ (@Tropic.spot_intro q16 q57 10 _ 69 rfl rfl) _ _ q83 q29 _ (@Tropic.spot_intro q16 q57 11 q29 69 rfl rfl) rfl
                       (@Tropic.Step.prod_nz q16 _ _ q29 rfl q92 q135)))
                     have q140 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q138 _ q137) _ q139
                     have q143 := Tropic.spot_intro q16 q57 18 (Slot.self s) 69 rfl rfl
                     have q145 := @Iff.mp _ (Tropic.Good q16 true true q47) (Tropic.Op.leSub q16 (Slot.self s) q35) (@And.right _ _ (@Slot.self_bounds s))
                     have q146 := Tropic.Lin.ofGood _ _ _ (Slot.self s) _ _ _ (Tropic.spot_intro q16 q57 32 q47 69 rfl rfl) q145
                     have q151 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q16 q57 33 q48 69 rfl rfl) _ _ (Tropic.spot_intro q16 q57 34 q9 69 rfl rfl) _ _ (Tropic.spot_intro q16 q57 1 q18 69 rfl rfl) (Tropic.Op.subRow q16 q18 q9)
                     have q152 := Tropic.Lin.rzPlus _ _ _ q151 _ (@Tropic.Lin.rzNeg q16 q57 _ (@Tropic.Lin.radd q16 q57 q39 _ (Tropic.spot_intro q16 q57 22 q39 69 rfl rfl) q24 _ (Tropic.spot_intro q16 q57 23 q24 69 rfl rfl) q18 _
                       (Tropic.spot_intro q16 q57 1 q18 69 rfl rfl) (@Tropic.Op.subRow q16 q18 q24)))
                     have q155 := @Iff.mp (1 ≤ q9) (Tropic.Good q16 true true q48) (Tropic.Op.leSub q16 q18 q9) (@And.left _ _ (@Ambient.bound_K0 _))
                     have q156 := Tropic.Lin.ofGood _ _ _ q24 _ _ _ (Tropic.spot_intro q16 q57 33 q48 69 rfl rfl) q155
                     have q157 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 33))) q156 (Tropic.Pack.spot (Nat.pow 69 22)) q67
                     have q159 := fun (q150 : ¬Tropic.Promo q16 true q24 q9) => have q153 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q16 q57 34 q9 69 rfl rfl) q150 :); have q154 := (Tropic.Lin.plus _ _ _ _ _
                       (Tropic.Lin.ofZero _ _ true q24 _ q152) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 34))) q153 :);
                       (Tropic.Lin.finish q16 q57 true q24 true (Tropic.Pack.spot (Nat.pow 69 23)) (Tropic.spot_intro q16 q57 23 q24 69 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                          (Tropic.Pack.spot (Nat.pow 69 33)) (Tropic.Pack.spot (Nat.pow 69 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 22))
                          (Tropic.Pack.spot (Nat.pow 69 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 1)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 34)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                          (Nat.pow 69 33))) (Tropic.Pack.spot (Nat.pow 69 22)))) (Tropic.Lin.plus _ _ _ _ _ q154 _ q157) 0 (@Tropic.checked q16 q57 _ 69 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q16 q51 q24) (HB.ell_pos (Slot.I s))) :)
                     have q160 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q159)
                     have q162 := Tropic.Op.flipMul q16 q29 (Tropic.Op.inv q16 2) q49 (Tropic.Op.divRow q16 q29 2)
                     have q163 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q16 2)
                     have q164 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q16 q57 35 q49 69 rfl rfl) _ _ (Tropic.spot_intro q16 q57 11 q29 69 rfl rfl) _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q162 q163)
                     have q165 := Tropic.Lin.rzPlus _ _ _ q164 _ (@Tropic.Lin.rzTimes q16 q57 _ (@Tropic.Lin.radd q16 q57 q50 _ (@Tropic.spot_intro q16 q57 36 q50 69 rfl rfl) _ _ q143 q49 _ (Tropic.spot_intro q16 q57 35 q49 69 rfl rfl)
                       (@Tropic.Op.subRow q16 q49 _)) 2)
                     have q167 := @Iff.mp _ (Tropic.Good q16 true true q50) (Tropic.Op.leSub q16 q49 (Slot.self s)) (@And.left _ _ (@Slot.self_bounds s))
                     have q168 := Tropic.Lin.ofGood _ _ _ q29 _ _ _ (Tropic.spot_intro q16 q57 36 q50 69 rfl rfl) q167
                     have q169 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 36))) q168 2
                     have q173 := Tropic.Lin.ofGood _ _ _ (Slot.nu s) false _ _ (Tropic.spot_intro q16 q57 26 q41 69 rfl rfl) q129
                     have q174 := Tropic.Lin.ofGood _ _ _ (Slot.nu s) _ _ _ (Tropic.spot_intro q16 q57 25 q42 69 rfl rfl) q84
                     have q175 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 69 26)) q173 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 25))) q174
                     have q176 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q16 q57 _ _ _ (@Tropic.Lin.radd q16 q57 q42 _ (Tropic.spot_intro q16 q57 25 q42 69 rfl rfl) _ _ q83 q41 _ (Tropic.spot_intro q16 q57 26 q41 69 rfl rfl)
                       (@Tropic.Op.subRow q16 q41 _))) _ q175
                     have q178 := fun (q172 : ¬Tropic.Good q16 true false (Slot.nu s)) => Tropic.Lin.finish q16 q57 true (Slot.nu s) false (Tropic.Pack.spot (Nat.pow 69 9)) q83 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                       (Tropic.Pack.spot (Nat.pow 69 25)) (Tropic.Pack.spot (Nat.pow 69 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 26)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 26)) (Tropic.Pack.swap (Tropic.Pack.spot
                       (Nat.pow 69 25))))) q176 0 (@Tropic.checked q16 q57 _ 69 rfl rfl) q172
                     have q179 := Tropic.Step.prod_sign q16 (Slot.t s) (Slot.nu s) q29 rfl false false (Classical.byContradiction q121) (Classical.byContradiction q178)
                     have q181 := fun (q171 : Tropic.Good q16 true true q29) => Tropic.Step.prod_nz q16 (Slot.t s) (Slot.nu s) q29 rfl q92 q135 (Tropic.Step.sign_zero _ _ q179 q171)
                     have q183 := fun (q161 : ¬Tropic.Cmp q16 q23 q29 (Slot.self s)) => have q166 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 18))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q143 q161) 2 :);
                       have q170 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q29 _ q165) _ (Tropic.Lin.plus _ _ _ _ _ q166 _ q169) :);
                       (Tropic.Lin.finish q16 q57 true q29 true (Tropic.Pack.spot (Nat.pow 69 11)) (Tropic.spot_intro q16 q57 11 q29 69 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                          (Nat.pow 69 35)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 69 11)) 1))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 36)) (Tropic.Pack.spot
                          (Nat.pow 69 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 35)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 18))) 2) (Tropic.Pack.times (Tropic.Pack.swap
                          (Tropic.Pack.spot (Nat.pow 69 36))) 2))) q170 0 (@Tropic.checked q16 q57 _ 69 rfl rfl) q181 :)
                     have q184 := Tropic.Step.prod_nz q16 (Slot.t s) (Slot.nu s) q29 rfl q92 q135
                     have q185 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q183) q184
                     have q188 := fun (q186 : ¬Tropic.Good q16 true false q9) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q159) (Tropic.Step.sign_cover _ _ q186)
                     have q190 := Tropic.Lin.ofGood _ _ _ (Slot.self s) false _ _ (Tropic.spot_intro q16 q57 11 q29 69 rfl rfl) q179
                     have q191 := Tropic.Lin.ofGood _ _ _ (Slot.self s) _ _ _ (Tropic.spot_intro q16 q57 36 q50 69 rfl rfl) q167
                     have q192 := Tropic.Lin.times q16 q57 true (Slot.self s) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 36))) q191 2
                     have q193 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 69 11)) q190 _ q192
                     have q194 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q16 q57 _ _ _ q165) _ q193
                     have q196 := fun (q189 : ¬Tropic.Good q16 true false (Slot.self s)) => Tropic.Lin.finish q16 q57 true (Slot.self s) false (Tropic.Pack.spot (Nat.pow 69 18)) q143 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 69 35)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 69 11)) 1))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                       (Nat.pow 69 36)) (Tropic.Pack.spot (Nat.pow 69 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 35)))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 11)) (Tropic.Pack.times (Tropic.Pack.swap
                       (Tropic.Pack.spot (Nat.pow 69 36))) 2))) q194 1 (@Tropic.checked q16 q57 _ 69 rfl rfl) q189
                     have q197 := Tropic.Step.prod_sign q16 q9 (Slot.self s) q10 rfl false false (Classical.byContradiction q188) (Classical.byContradiction q196)
                     have q200 := fun (q149 : Tropic.Good q16 true true (Slot.self s)) => have q198 := (Tropic.Step.prod_sign q16 q9 (Slot.self s) q10 rfl false true (Classical.byContradiction q188) q149 :);
                       (Tropic.Step.prod_nz q16 q9 (Slot.self s) q10 rfl (Tropic.Step.cmp_link _ q23 _ _ q160 q80) q185 (Tropic.Step.sign_zero _ _ q197 q198) :)
                     have q202 := fun (q142 : ¬Tropic.Promo q16 true (Slot.self s) q35) => have q144 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q16 q57 15 q35 69 rfl rfl) q142 :); have q147 := (Tropic.Lin.plus _ _ _ _
                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 15))) q144 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 32))) q146 :); have q148 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q16 q57 _ _ _
                       (@Tropic.Lin.radd q16 q57 q47 _ (@Tropic.spot_intro q16 q57 32 q47 69 rfl rfl) q35 _ (@Tropic.spot_intro q16 q57 15 q35 69 rfl rfl) _ _ q143 (@Tropic.Op.subRow q16 _ q35))) _ q147 :);
                       (Tropic.Lin.finish q16 q57 true (Slot.self s) true (Tropic.Pack.spot (Nat.pow 69 18)) q143 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 32)) (Tropic.Pack.spot (Nat.pow 69 15)))
                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 18)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 32))))) q148 0
                          (@Tropic.checked q16 q57 _ 69 rfl rfl) q200 :)
                     have q203 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q202)
                     have q205 := fun (q141 : Tropic.Good q16 false false q34) => have q204 := (Tropic.Step.prod_right q16 (Slot.t s) q34 q35 rfl q141 :); (Tropic.Step.cmp_link _ q23 _ _ q203 q185 q204 :)
                     have q206 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q16 q57 12 q31 69 rfl rfl) _ _ (Tropic.spot_intro q16 q57 13 q33 69 rfl rfl) _ _ (Tropic.spot_intro q16 q57 14 q34 69 rfl rfl) (Tropic.Op.divRow q16 q31 q32) q205
                     have q207 := And.right (@And.left _ _ (@Tropic.Op.impApp _ _ (@wide z s x i) a))
                     have q208 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q16 q138 _ q19 (@Tropic.Mag.leftMark q16 q138 _ q36 (@Tropic.Mag.rootMark q16 q138)))
                     have q209 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q16 q57 8 x 69 rfl rfl) _ _ (Tropic.spot_intro q16 q57 1 q18 69 rfl rfl) q207 q81 (Tropic.Mag.rightMark _ _ _ _ q208)
                     have q210 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q16 q57 q138 _ (@Tropic.Mag.ofMul q16 q57 _ _ (@Tropic.spot_intro q16 q57 10 _ 69 rfl rfl) q34 _ (Tropic.spot_intro q16 q57 14 q34 69 rfl rfl) q35 _
                       (Tropic.spot_intro q16 q57 15 q35 69 rfl rfl) rfl (@Tropic.Step.cmp_link q16 q23 _ q35 q203 q185))) _ q209
                     have q211 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q138 _ q206) _ q210
                     have q212 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q16 q57 16 _ 69 rfl rfl) (@Tropic.Mag.rightMark q16 q138 _ q36 (@Tropic.Mag.rootMark q16 q138))
                     let q213 := Scale.v q3.u
                     have q214 := @Iff.mp _ (¬Tropic.Cmp q16 q213 q36 q18) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap q2)))
                     have q215 := Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q16 q57 17 q36 69 rfl rfl) _ _ (@Tropic.spot_intro q16 q57 16 _ 69 rfl rfl) (Tropic.Step.cost_lb q16 q36) (Tropic.Step.cmp_z _ _ _ _ q214)
                       (Tropic.Mag.twoMark q16 q138)
                     have q216 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q16 q57 11 q29 69 rfl rfl) _ _ q143 (Classical.byContradiction q183) q184 (Tropic.Mag.twoMark q16 q138)
                     have q217 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q215 2) _ q216
                     have q218 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q212 2) _ q217
                     have q219 := Tropic.Mag.weak _ _ _ q23 _ _ q143 _ _ (Tropic.spot_intro q16 q57 15 q35 69 rfl rfl) q203 q185 (Tropic.Mag.twoMark q16 q138)
                     have q221 := Tropic.spot_intro q16 q57 10 (Slot.t s) 69 rfl rfl
                     have q222 := Tropic.Op.scaleMul _ _ _ _ _ _ (Tropic.Op.flipMul q16 (Slot.t s) 2 q31 rfl) (Tropic.Op.castRow q16 2)
                     have q223 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q16 q57 12 q31 69 rfl rfl) _ _ q221 _ _ q222
                     have q224 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q223) _ (@Tropic.Lin.rzTimes q16 q57 _ (@Tropic.Lin.radd q16 q57 _ _ (@Tropic.spot_intro q16 q57 37 _ 69 rfl rfl) q36 _
                       (Tropic.spot_intro q16 q57 17 q36 69 rfl rfl) _ _ q221 (@Tropic.Op.subRow q16 _ q36)) 2)
                     have q227 := And.right (@And.right _ _ (@Tropic.Op.impApp _ _ (@live z s _ i) c))
                     have q228 := @Iff.mp _ (Tropic.Good q16 true true (Tropic.Op.sub q16 (Slot.t s) q36)) (Tropic.Op.leSub q16 (Slot.t s) q36) q227
                     have q229 := Tropic.Lin.ofGood _ _ _ q31 _ _ _ (@Tropic.spot_intro q16 q57 37 _ 69 rfl rfl) q228
                     have q230 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 37))) q229 2
                     have q235 := fun (q233 : ¬Tropic.Good q16 true false q33) => @Iff.mp (0 < q32) (¬Tropic.Good q16 true true q32) (Tropic.Op.ltNot q16 q51 q32) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                       (@Tropic.Step.inv_good q16 q32 q33 rfl _ _) (@Tropic.Step.sign_cover q16 q33 q233))
                     have q239 := fun (q232 : Tropic.Good q16 true true q31) => have q236 := (Tropic.Step.prod_sign q16 q31 q33 q34 (Tropic.Op.divRow q16 q31 q32) true false q232 (Classical.byContradiction q235) :);
                       have q237 := (Tropic.Step.prod_sign q16 (Slot.t s) q34 q35 rfl false true (Classical.byContradiction q121) q236 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q202) q237 :)
                     have q241 := fun (q220 : ¬Tropic.Cmp q16 q23 q31 q36) => have q225 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q16 q57 17 q36 69 rfl rfl) q220 :); have q226 := (Tropic.Lin.times _ _ _ _
                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 17))) q225 2 :); have q231 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q31 _ q224) _ (Tropic.Lin.plus _ _ _ _ _ q226 _ q230) :);
                       (Tropic.Lin.finish q16 q57 true q31 true (Tropic.Pack.spot (Nat.pow 69 12)) (Tropic.spot_intro q16 q57 12 q31 69 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                          (Tropic.Pack.spot (Nat.pow 69 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 69 10)) 2)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 37))
                          (Tropic.Pack.spot (Nat.pow 69 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 10)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 17))) 2) (Tropic.Pack.times
                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 37))) 2))) q231 0 (@Tropic.checked q16 q57 _ 69 rfl rfl) q239 :)
                     have q245 := fun (q242 : Tropic.Good q16 false false q31) => have q243 := (Tropic.Step.prod_left q16 q31 q33 q34 (Tropic.Op.divRow q16 q31 q32) q242 :); have q244 := (Tropic.Step.prod_right q16
                       (Slot.t s) q34 q35 rfl q243 :); (Tropic.Step.cmp_link _ q23 _ _ q203 q185 q244 :)
                     have q246 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q16 q57 12 q31 69 rfl rfl) _ _ (Tropic.spot_intro q16 q57 17 q36 69 rfl rfl) (Classical.byContradiction q241) q245 (Tropic.Mag.twoMark q16 q138)
                     have q249 := And.left (@And.right _ _ (@Tropic.Op.impApp _ _ (@live z s _ i) c))
                     have q250 := @Iff.mp _ (Tropic.Good q16 true true (Tropic.Op.sub q16 q33 q36)) (Tropic.Op.leSub q16 q33 q36) q249
                     have q251 := Tropic.Lin.ofGood _ _ _ q33 _ _ _ (@Tropic.spot_intro q16 q57 38 _ 69 rfl rfl) q250
                     have q256 := fun (q254 : Tropic.Good q16 true true q33) => @Iff.mp (0 < q32) (¬Tropic.Good q16 true true q32) (Tropic.Op.ltNot q16 q51 q32) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                       (@Tropic.Step.inv_good q16 q32 q33 rfl _ _) q254)
                     have q258 := fun (q247 : ¬Tropic.Cmp q16 q23 q33 q36) => have q248 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q16 q57 17 q36 69 rfl rfl) q247 :); have q252 := (Tropic.Lin.plus _ _ _ _
                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 17))) q248 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 38))) q251 :); have q253 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q16 q57 _ q33 _
                       (@Tropic.Lin.radd q16 q57 _ _ (@Tropic.spot_intro q16 q57 38 _ 69 rfl rfl) q36 _ (Tropic.spot_intro q16 q57 17 q36 69 rfl rfl) q33 _ (Tropic.spot_intro q16 q57 13 q33 69 rfl rfl)
                       (@Tropic.Op.subRow q16 q33 q36))) _ q252 :); (Tropic.Lin.finish q16 q57 true q33 true (Tropic.Pack.spot (Nat.pow 69 13)) (Tropic.spot_intro q16 q57 13 q33 69 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 38)) (Tropic.Pack.spot (Nat.pow 69 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 13)))) (Tropic.Pack.plus
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 38))))) q253 0 (@Tropic.checked q16 q57 _ 69 rfl rfl) q256 :)
                     have q261 := fun (q259 : Tropic.Good q16 false false q33) => @Iff.mp (0 < q32) (¬Tropic.Good q16 true true q32) (Tropic.Op.ltNot q16 q51 q32) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                       (@Tropic.Step.inv_good q16 q32 q33 rfl _ _) (@Tropic.Step.of_zero q16 q33 _ q259))
                     have q262 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q16 q57 13 q33 69 rfl rfl) _ _ (Tropic.spot_intro q16 q57 17 q36 69 rfl rfl) (Classical.byContradiction q258) q261 (Tropic.Mag.twoMark q16 q138)
                     have q263 := Tropic.Mag.plus _ _ _ _ q219 _ (Tropic.Mag.plus _ _ _ _ q246 _ q262)
                     have q264 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q140 _ q211) _ (Tropic.Mag.plus _ _ _ _ q218 _ q263)
                     have q266 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                     have q267 := @Iff.mp _ (¬Tropic.Cmp q16 q213 q3.bar q18) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q3))
                     have q268 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q16 q138 _ q19 (@Tropic.Mag.leftMark q16 q138 _ q36 (@Tropic.Mag.rootMark q16 q138)))
                     have q269 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q16 q57 19 _ 69 rfl rfl) _ _ (Tropic.spot_intro q16 q57 1 q18 69 rfl rfl) (And.left q266) (Tropic.Step.cmp_z _ _ _ _ q267) q268
                     have q270 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q16 q57 1 q18 69 rfl rfl) _ _ (@Tropic.spot_intro q16 q57 19 _ 69 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@gaps_d q2))) q21 _ q269
                       (@Tropic.checked q16 q57 _ 69 rfl rfl)
                     have q271 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q16 q57 1 q18 69 rfl rfl)
                     have q272 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q16 q57 4 _ 69 rfl rfl) (@Tropic.Mag.rightMark q16 q138 _ q19 (@Tropic.Mag.leftMark q16 q138 _ q36 (@Tropic.Mag.rootMark q16 q138)))
                     have q273 := @Iff.mp _ (¬Tropic.Cmp q16 q6 q19 q18) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q3))
                     have q274 := Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q16 q57 3 q19 69 rfl rfl) _ _ (@Tropic.spot_intro q16 q57 4 _ 69 rfl rfl) (Tropic.Step.cost_lb q16 q19) (Tropic.Step.cmp_z _ _ _ _ q273)
                       (Tropic.Mag.twoMark q16 q138)
                     have q275 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q138 _ q271) _ (Tropic.Mag.plus _ _ _ _ q272 _ q274)
                     have q276 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q16 q57 1 q18 69 rfl rfl) _ _ (Tropic.spot_intro q16 q57 3 q19 69 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h q3))) q21 _ q275
                       (@Tropic.checked q16 q57 _ 69 rfl rfl)
                     have q278 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q138 _ q271) _ (@Tropic.Mag.plus q16 q57 q138 _ (@Tropic.Mag.marked q16 q57 q138 q17 _ (@Tropic.spot_intro q16 q57 6 _ 69 rfl rfl)
                       (@Tropic.Mag.leftMark q16 q138 q17 _ q208)) _ (@Tropic.Mag.weak q16 q57 q138 q23 q17 _ (Tropic.spot_intro q16 q57 5 q17 69 rfl rfl) _ _ (@Tropic.spot_intro q16 q57 6 _ 69 rfl rfl) (@Tropic.Step.cost_lb q16 q17)
                       (Tropic.Step.cmp_z _ _ _ _ q20) (Tropic.Mag.twoMark q16 q138)))
                     have q279 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q16 q57 1 q18 69 rfl rfl) _ _ (Tropic.spot_intro q16 q57 5 q17 69 rfl rfl) q20 q21 _ q278 (@Tropic.checked q16 q57 _ 69 rfl rfl)
                     have q280 := @Iff.mp _ (¬Tropic.Cmp q16 q36 q37 q18) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap q2)))
                     have q282 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q16 q57 _ (@Tropic.Lin.radd q16 q57 q39 _ (Tropic.spot_intro q16 q57 22 q39 69 rfl rfl) q24 _ (Tropic.spot_intro q16 q57 23 q24 69 rfl rfl) q18 _
                       (Tropic.spot_intro q16 q57 1 q18 69 rfl rfl) (@Tropic.Op.subRow q16 q18 q24))) _ (Tropic.Lin.rzNeg _ _ _ q59)
                     have q284 := Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q16 q57 34 q9 69 rfl rfl) _ _ (Tropic.spot_intro q16 q57 1 q18 69 rfl rfl) (@And.right _ _ (@Ambient.bound_K0 _)) (Tropic.Step.cmp_link _ q23 _ _ q160 q80)
                       (Tropic.Mag.twoMark q16 q36)
                     have q285 := Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q16 q57 23 q24 69 rfl rfl) _ _ (Tropic.spot_intro q16 q57 34 q9 69 rfl rfl) q160 q80 (Tropic.Mag.twoMark q16 q36)
                     have q286 := @Iff.mp _ (¬Tropic.Cmp q16 q213 q37 q18) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide q2)))
                     have q290 := fun (q283 : Tropic.Cmp q16 q23 q37 q24) => have q287 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q16 q57 20 q37 69 rfl rfl) _ _ (Tropic.spot_intro q16 q57 23 q24 69 rfl rfl) q283
                       (Tropic.Step.cmp_z _ _ _ _ q286) (Tropic.Mag.twoMark q16 q36) :); have q288 := (Tropic.Mag.plus _ _ _ _ q284 _ (Tropic.Mag.plus _ _ _ _ q285 _ q287) :); have q289 := (Tropic.Mag.forceOut _ _ _ _ _ _
                       (Tropic.spot_intro q16 q57 1 q18 69 rfl rfl) _ _ (Tropic.spot_intro q16 q57 20 q37 69 rfl rfl) q280 q21 _ q288 (@Tropic.checked q16 q57 _ 69 rfl rfl) :); (Tropic.Mag.finish _ _ q289 :)
                     have q291 := Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q16 q57 23 q24 69 rfl rfl) q290
                     have q292 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q37 _ q282) (Tropic.Pack.spot (Nat.pow 69 23)) q291
                     have q295 := Tropic.Lin.ofZero _ _ true q39 _ (@Tropic.Lin.rzNeg q16 q57 _ (@Tropic.Lin.radd q16 q57 q39 _ (Tropic.spot_intro q16 q57 22 q39 69 rfl rfl) q24 _ (Tropic.spot_intro q16 q57 23 q24 69 rfl rfl) q18 _
                       (Tropic.spot_intro q16 q57 1 q18 69 rfl rfl) (@Tropic.Op.subRow q16 q18 q24)))
                     have q297 := Tropic.Lin.ofGood _ _ _ q39 _ _ _ (Tropic.spot_intro q16 q57 23 q24 69 rfl rfl) (Classical.byContradiction q124)
                     have q301 := fun (q299 : Tropic.Good q16 true true q39) => @Iff.mp (q24 < 1) _ (Tropic.Op.ltNot q16 q24 q18) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q16 q18 q24) q299)
                     have q303 := fun (q294 : ¬Tropic.Cmp q16 q23 q39 q18) => have q296 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q16 q57 1 q18 69 rfl rfl) q294 :); have q298 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                       (Tropic.Pack.spot (Nat.pow 69 1))) q296 (Tropic.Pack.spot (Nat.pow 69 23)) q297 :);
                       (Tropic.Lin.finish q16 q57 true q39 true (Tropic.Pack.spot (Nat.pow 69 22)) (Tropic.spot_intro q16 q57 22 q39 69 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                          (Nat.pow 69 22)) (Tropic.Pack.spot (Nat.pow 69 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 1))) (Tropic.Pack.spot
                          (Nat.pow 69 23)))) (Tropic.Lin.plus _ _ _ _ _ q295 _ q298) 0 (@Tropic.checked q16 q57 _ 69 rfl rfl) q301 :)
                     have q307 := fun (q304 : Tropic.Good q16 false false q39) => have q305 := (@Iff.mpr _ (Tropic.Good q16 true true q39) (Tropic.Op.leSub q16 q18 q24) (Tropic.Step.of_zero _ _ true q304) :);
                       (@Iff.mp (q24 < 1) _ (Tropic.Op.ltNot q16 q24 q18) (Slot.ell_lt s) q305 :)
                     have q308 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q16 q57 22 q39 69 rfl rfl) _ _ (Tropic.spot_intro q16 q57 1 q18 69 rfl rfl) (Classical.byContradiction q303) q307 (Tropic.Mag.twoMark q16 q36)
                     have q311 := fun (q293 : Tropic.Cmp q16 q23 q37 q39) => have q309 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q16 q57 20 q37 69 rfl rfl) _ _ (Tropic.spot_intro q16 q57 22 q39 69 rfl rfl) q293
                       (Tropic.Step.cmp_z _ _ _ _ q286) (Tropic.Mag.twoMark q16 q36) :); have q310 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q16 q57 1 q18 69 rfl rfl) _ _ (Tropic.spot_intro q16 q57 20 q37 69 rfl rfl) q280 q21 _
                       (Tropic.Mag.plus _ _ _ _ q308 _ q309) (@Tropic.checked q16 q57 _ 69 rfl rfl) :); (Tropic.Mag.finish _ _ q310 :)
                     have q312 := Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q16 q57 22 q39 69 rfl rfl) q311
                     have q316 := fun (q281 : ¬Tropic.Cmp q16 q23 q37 q38) => have q313 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q16 q57 21 q38 69 rfl rfl) q281 :); have q314 := (Tropic.Lin.plus _ _ _ _
                       (Tropic.Pack.spot (Nat.pow 69 22)) q312 (Tropic.Pack.spot (Nat.pow 69 21)) q313 :);
                       (Tropic.Lin.finish q16 q57 false q37 false (Tropic.Pack.spot (Nat.pow 69 20)) (Tropic.spot_intro q16 q57 20 q37 69 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 22)) (Tropic.Pack.spot (Nat.pow 69 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 1))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                          (Tropic.Pack.spot (Nat.pow 69 21)) (Tropic.Pack.spot (Nat.pow 69 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 20)))))) (Tropic.Pack.spot (Nat.pow 69 23))) (Tropic.Pack.plus (Tropic.Pack.spot
                          (Nat.pow 69 22)) (Tropic.Pack.spot (Nat.pow 69 21)))) (Tropic.Lin.plus _ _ _ _ _ q292 _ q314) 0 (@Tropic.checked q16 q57 _ 69 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q286) :)
                     have q317 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q16 q57 20 q37 69 rfl rfl) _ _ (Tropic.spot_intro q16 q57 21 q38 69 rfl rfl) (Classical.byContradiction q316) (Tropic.Step.cmp_z _ _ _ _ q286)
                       (Tropic.Mag.twoMark q16 q138)
                     have q321 := fun (q319 : ¬Tropic.Good q16 true false q18) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q319)
                     have q322 := Tropic.Lin.ofGood _ _ _ q38 _ _ _ (Tropic.spot_intro q16 q57 1 q18 69 rfl rfl) (Classical.byContradiction q321)
                     have q323 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q16 q57 _ q38 _ q60) (Tropic.Pack.spot (Nat.pow 69 1)) q322
                     have q325 := Tropic.Lin.ofGood _ _ _ q38 _ _ _ (Tropic.spot_intro q16 q57 24 q40 69 rfl rfl) q68
                     have q329 := fun (q327 : Tropic.Good q16 true true q38) => @Iff.mp (1 < q37) _ (Tropic.Op.ltNot q16 q18 q37) (@And.left _ _ (@gaps_floorWide q2)) (@Iff.mpr _ _ (@Tropic.Op.leSub q16 q37 q18) q327)
                     have q331 := fun (q318 : ¬Tropic.Cmp q16 q23 q38 x) => have q324 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q16 q57 8 x 69 rfl rfl) q318 :); have q326 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                       (Tropic.Pack.spot (Nat.pow 69 8))) q324 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 24))) q325 :);
                       (Tropic.Lin.finish q16 q57 true q38 true (Tropic.Pack.spot (Nat.pow 69 21)) (Tropic.spot_intro q16 q57 21 q38 69 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                          (Tropic.Pack.spot (Nat.pow 69 24)) (Tropic.Pack.spot (Nat.pow 69 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 20)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 21))
                          (Tropic.Pack.spot (Nat.pow 69 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 20)))))) (Tropic.Pack.spot (Nat.pow 69 1))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 8)))
                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 24))))) (Tropic.Lin.plus _ _ _ _ _ q323 _ q326) 0 (@Tropic.checked q16 q57 _ 69 rfl rfl) q329 :)
                     have q335 := fun (q332 : Tropic.Good q16 false false q38) => have q333 := (@Iff.mpr _ (Tropic.Good q16 true true q38) (Tropic.Op.leSub q16 q37 q18) (Tropic.Step.of_zero _ _ true q332) :);
                       (@Iff.mp (1 < q37) _ (Tropic.Op.ltNot q16 q18 q37) (And.left (gaps_floorWide q2)) q333 :)
                     have q336 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q16 q57 21 q38 69 rfl rfl) _ _ (Tropic.spot_intro q16 q57 8 x 69 rfl rfl) (Classical.byContradiction q331) q335 (Tropic.Mag.twoMark q16 q138)
                     have q337 := Tropic.Mag.plus _ _ _ _ q209 _ (Tropic.Mag.plus _ _ _ _ q317 _ q336)
                     have q338 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q16 q57 1 q18 69 rfl rfl) _ _ (Tropic.spot_intro q16 q57 20 q37 69 rfl rfl) q280 q21 _ q337 (@Tropic.checked q16 q57 _ 69 rfl rfl)
                     have q340 := fun (q14 : ¬Tropic.Cmp q16 q17 q7 q18) => have q265 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q16 _ 1 q18 69 rfl rfl) _ _ (@Tropic.spot_intro q16 _ 7 q7 69 rfl rfl) q14 q21 _ q264
                       (@Tropic.checked q16 q57 _ 69 rfl rfl) :); have q277 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q265 q270) q276 :); have q339 := (Tropic.Mag.joinOut _ _ _ _
                       (Tropic.Mag.joinOut _ _ _ _ q277 q279) q338 :); (Tropic.Mag.finish _ _ q339 :)
                     have q341 := Tropic.Op.impApp _ _ (@Scale.res_approx q4 q7) (Classical.byContradiction q340)
                     have q342 := @Iff.mp _ (¬Tropic.Cmp q16 q17 q18 q26) (@Iff.refl _) q341
                     have q344 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q16 q57 _ (@Tropic.Lin.radd q16 q57 _ _ (@Tropic.spot_intro q16 q57 45 _ 69 rfl rfl) q12 _ (@Tropic.spot_intro q16 q57 46 q12 69 rfl rfl) _ _
                       (@Tropic.spot_intro q16 q57 44 _ 69 rfl rfl) (@Tropic.Op.subRow q16 _ q12))) _ (@Tropic.Lin.radd q16 q57 q51 _ (@Tropic.spot_intro q16 q57 47 q51 69 rfl rfl) _ _ (@Tropic.spot_intro q16 q57 45 _ 69 rfl rfl) _ _
                       (@Tropic.spot_intro q16 q57 48 _ 69 rfl rfl) rfl)
                     have q345 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q16 q57 _ (@Tropic.Lin.radd q16 q57 _ _ (@Tropic.spot_intro q16 q57 43 _ 69 rfl rfl) _ _ (@Tropic.spot_intro q16 q57 44 _ 69 rfl rfl) _ _
                       (@Tropic.spot_intro q16 q57 42 _ 69 rfl rfl) (@Tropic.Op.subRow q16 _ _))) _ q344
                     have q346 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q16 q57 _ (@Tropic.Lin.radd q16 q57 q7 _ (Tropic.spot_intro q16 q57 7 q7 69 rfl rfl) _ _ (@Tropic.spot_intro q16 q57 39 _ 69 rfl rfl) _ _
                       (@Tropic.spot_intro q16 q57 40 _ 69 rfl rfl) rfl) _ (@Tropic.Lin.radd q16 q57 _ _ (@Tropic.spot_intro q16 q57 40 _ 69 rfl rfl) q10 _ (@Tropic.spot_intro q16 q57 41 q10 69 rfl rfl) _ _
                       (@Tropic.spot_intro q16 q57 42 _ 69 rfl rfl) rfl)) _ q345
                     have q347 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q16 q57 _ _ (@Tropic.spot_intro q16 q57 43 _ 69 rfl rfl) _ _ (@Tropic.spot_intro q16 q57 48 _ 69 rfl rfl) q13 _
                       (@Tropic.spot_intro q16 q57 49 q13 69 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg q16 q57 _ (@Tropic.Lin.radd q16 q57 q27 _ (@Tropic.spot_intro q16 q57 50 q27 69 rfl rfl) _ _ (@Tropic.spot_intro q16 q57 51 _ 69 rfl rfl) q13 _
                       (@Tropic.spot_intro q16 q57 49 q13 69 rfl rfl) (@Tropic.Op.subRow q16 q13 _)))
                     have q348 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q16 q57 52 q52 69 rfl rfl) _ _ (Tropic.spot_intro q16 q57 50 q27 69 rfl rfl) _ _ (Tropic.spot_intro q16 q57 2 q28 69 rfl rfl) (Tropic.Op.subRow q16 q28 q27)
                     have q349 := Tropic.Lin.rzPlus _ _ _ q348 _ (@Tropic.Lin.rzPlus q16 q57 _ (@Tropic.Lin.radd q16 q57 _ _ (@Tropic.spot_intro q16 q57 53 _ 69 rfl rfl) _ _ (@Tropic.spot_intro q16 q57 54 _ 69 rfl rfl) q51 _
                       (@Tropic.spot_intro q16 q57 47 q51 69 rfl rfl) (@Tropic.Op.negRow q16 _)) _ (@Tropic.Lin.radd q16 q57 _ _ (@Tropic.spot_intro q16 q57 55 _ 69 rfl rfl) _ _ (@Tropic.spot_intro q16 q57 56 _ 69 rfl rfl) _ _
                       (@Tropic.spot_intro q16 q57 53 _ 69 rfl rfl) (@Tropic.Op.subRow q16 _ _)))
                     have q350 := Tropic.Lin.rzPlus _ _ _ q346 _ (Tropic.Lin.rzPlus _ _ _ q347 _ q349)
                     have q351 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q16 q57 _ (@Tropic.Lin.radd q16 q57 _ _ (@Tropic.spot_intro q16 q57 57 _ 69 rfl rfl) _ _ (@Tropic.spot_intro q16 q57 55 _ 69 rfl rfl) _ _
                       (@Tropic.spot_intro q16 q57 58 _ 69 rfl rfl) (@Tropic.Op.subRow q16 _ _))) _ (@Tropic.Lin.rzNeg q16 q57 _ (@Tropic.Lin.radd q16 q57 _ _ (@Tropic.spot_intro q16 q57 59 _ 69 rfl rfl) _ _
                       (@Tropic.spot_intro q16 q57 60 _ 69 rfl rfl) _ _ (@Tropic.spot_intro q16 q57 61 _ 69 rfl rfl) (@Tropic.Op.subRow q16 _ _)))
                     have q352 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q16 q57 _ (@Tropic.Lin.radd q16 q57 q10 _ (@Tropic.spot_intro q16 q57 41 q10 69 rfl rfl) _ _ (@Tropic.spot_intro q16 q57 54 _ 69 rfl rfl) q54 _
                       (@Tropic.spot_intro q16 q57 63 q54 69 rfl rfl) rfl)) _ (@Tropic.Lin.radd q16 q57 q55 _ (@Tropic.spot_intro q16 q57 64 q55 69 rfl rfl) _ _ (@Tropic.spot_intro q16 q57 51 _ 69 rfl rfl) q54 _
                       (@Tropic.spot_intro q16 q57 63 q54 69 rfl rfl) (@Tropic.Op.subRow q16 q54 _))
                     have q353 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q16 q57 _ (@Tropic.Lin.radd q16 q57 _ _ (@Tropic.spot_intro q16 q57 62 _ 69 rfl rfl) _ _ (@Tropic.spot_intro q16 q57 39 _ 69 rfl rfl) _ _
                       (@Tropic.spot_intro q16 q57 59 _ 69 rfl rfl) (@Tropic.Op.subRow q16 _ _))) _ q352
                     have q354 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q16 q57 _ (@Tropic.Lin.radd q16 q57 _ _ (@Tropic.spot_intro q16 q57 65 _ 69 rfl rfl) _ _ (@Tropic.spot_intro q16 q57 61 _ 69 rfl rfl) q12 _
                       (@Tropic.spot_intro q16 q57 46 q12 69 rfl rfl) (@Tropic.Op.subRow q16 q12 _))) _ (@Tropic.Lin.rzNeg q16 q57 _ (@Tropic.Lin.radd q16 q57 _ _ (@Tropic.spot_intro q16 q57 56 _ 69 rfl rfl) _ _
                       (@Tropic.spot_intro q16 q57 66 _ 69 rfl rfl) _ _ (@Tropic.spot_intro q16 q57 67 _ 69 rfl rfl) rfl))
                     have q355 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q16 q57 _ (@Tropic.Lin.radd q16 q57 _ _ (@Tropic.spot_intro q16 q57 69 _ 69 rfl rfl) _ _ (@Tropic.spot_intro q16 q57 68 _ 69 rfl rfl) _ _
                       (@Tropic.spot_intro q16 q57 65 _ 69 rfl rfl) (@Tropic.Op.subRow q16 _ _))) _ (@Tropic.Lin.radd q16 q57 q26 _ (@Tropic.spot_intro q16 q57 0 q26 69 rfl rfl) _ _ (@Tropic.spot_intro q16 q57 66 _ 69 rfl rfl) q7 _
                       (Tropic.spot_intro q16 q57 7 q7 69 rfl rfl) (@Tropic.Op.subRow q16 q7 _))
                     have q356 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q16 q57 _ _ (@Tropic.spot_intro q16 q57 68 _ 69 rfl rfl) _ _ (@Tropic.spot_intro q16 q57 60 _ 69 rfl rfl) _ _ (@Tropic.spot_intro q16 q57 67 _ 69 rfl rfl)
                       (@Tropic.Op.subRow q16 _ _)) _ q355
                     have q357 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q351 _ q353) _ (Tropic.Lin.rzPlus _ _ _ q354 _ q356)
                     have q358 := Tropic.Lin.ofZero _ _ true q28 _ (Tropic.Lin.rzPlus _ _ _ q350 _ q357)
                     have q364 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) q51)
                     have q365 := Tropic.Lin.ofGood _ _ _ q28 _ _ _ (Tropic.spot_intro q16 q57 47 q51 69 rfl rfl) q364
                     have q372 := Tropic.Lin.ofZero _ _ true q28 _ (@Tropic.Lin.rzNeg q16 q57 _ (@Tropic.Lin.radd q16 q57 q56 _ (Tropic.spot_intro q16 q57 70 q56 69 rfl rfl) q51 _ (Tropic.spot_intro q16 q57 47 q51 69 rfl rfl) q28 _
                       (Tropic.spot_intro q16 q57 2 q28 69 rfl rfl) (@Tropic.Op.subRow q16 q28 q51)))
                     have q373 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q51)
                     have q374 := Tropic.Lin.ofGood _ _ _ q28 _ _ _ (Tropic.spot_intro q16 q57 47 q51 69 rfl rfl) q373
                     have q375 := Tropic.Lin.ofGood _ _ true q28 false _ _ (Tropic.spot_intro q16 q57 70 q56 69 rfl rfl) (Tropic.Op.maxY q16 q27 q51)
                     have q376 := Tropic.Lin.plus q16 q57 true q28 (Tropic.Pack.spot (Nat.pow 69 47)) q374 (Tropic.Pack.spot (Nat.pow 69 70)) q375
                     have q378 := fun (q371 : ¬Tropic.Good q16 true false q28) => Tropic.Lin.finish q16 q57 true q28 false (Tropic.Pack.spot (Nat.pow 69 2)) (Tropic.spot_intro q16 q57 2 q28 69 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 70)) (Tropic.Pack.spot (Nat.pow 69 47))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 47))
                       (Tropic.Pack.spot (Nat.pow 69 70)))) (Tropic.Lin.plus _ _ _ _ _ q372 _ q376) 0 (@Tropic.checked q16 q57 _ 69 rfl rfl) q371
                     have q392 := Tropic.Lin.ofGood _ _ true q28 false _ _ (@Tropic.spot_intro q16 q57 57 _ 69 rfl rfl) (@Tropic.Op.maxX q16 _ q51)
                     have q395 := Tropic.Mag.rootMark q16 (Tropic.Mag.join q16 (Tropic.Mag.join q16 q17 q6) q19)
                     have q396 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q395)
                     have q400 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q16 q57 _ _ q271) _ (@Tropic.Mag.plus q16 q57 _ _ (@Tropic.Mag.marked q16 q57 _ q19 _ (@Tropic.spot_intro q16 q57 4 _ 69 rfl rfl)
                       (@Tropic.Mag.rightMark q16 _ _ q19 q395)) _ (@Tropic.Mag.weak q16 q57 _ q23 q19 _ (Tropic.spot_intro q16 q57 3 q19 69 rfl rfl) _ _ (@Tropic.spot_intro q16 q57 4 _ 69 rfl rfl) (Tropic.Step.cost_lb q16 q19)
                       (Tropic.Step.cmp_z _ _ _ _ q273) (@Tropic.Mag.twoMark q16 _)))
                     have q401 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q16 q57 1 q18 69 rfl rfl) _ _ (Tropic.spot_intro q16 q57 3 q19 69 rfl rfl) q273 q21 _ q400 (@Tropic.checked q16 q57 _ 69 rfl rfl)
                     have q402 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q16 q57 _ _ q271) _ (@Tropic.Mag.plus q16 q57 _ _ (@Tropic.Mag.marked q16 q57 _ q17 _ (@Tropic.spot_intro q16 q57 6 _ 69 rfl rfl)
                       (@Tropic.Mag.leftMark q16 _ q17 q6 (Tropic.Mag.leftMark _ _ _ _ q395))) _ (@Tropic.Mag.weak q16 q57 _ q23 q17 _ (Tropic.spot_intro q16 q57 5 q17 69 rfl rfl) _ _ (@Tropic.spot_intro q16 q57 6 _ 69 rfl rfl)
                       (@Tropic.Step.cost_lb q16 q17) (Tropic.Step.cmp_z _ _ _ _ q20) (@Tropic.Mag.twoMark q16 _)))
                     have q403 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q16 q57 1 q18 69 rfl rfl) _ _ (Tropic.spot_intro q16 q57 5 q17 69 rfl rfl) q20 q21 _ q402 (@Tropic.checked q16 q57 _ 69 rfl rfl)
                     have q407 := @Iff.mp (q54 ≤ tax z s) (Tropic.Good q16 true true q55) (@Tropic.Op.leSub q16 q54 _) (tax_covers z s)
                     have q408 := Tropic.Lin.ofGood _ _ _ q28 _ _ _ (Tropic.spot_intro q16 q57 64 q55 69 rfl rfl) q407
                     have q421 := Tropic.checked q16 q57 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                       (Nat.pow 69 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 2)))))) 69 rfl rfl
                     have q424 := fun (q1 : ¬AlmostLE q6 q13 (tax z s)) => have q361 := (fun (q360 : ¬Tropic.Cmp q16 q6 q18 q28) => q1 (@Iff.mpr _ _ (@Iff.refl _) q360) :); have q362 := (Tropic.Step.cmp_link _ _ _ _
                       (Classical.byContradiction q361) q21 :); have q381 := (fun (q370 : Tropic.Good q16 true true q28) => have q379 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q378) q370 :); (Tropic.Step.cmp_link _ _ _ _
                       (Classical.byContradiction q361) q21 q379 :) :); have q383 := (fun (q363 : ¬Tropic.Good q16 false false q52) => have q366 := (Tropic.Step.of_zero _ q56 true (Tropic.Op.maxComp q16 q27 q51 q363) :);
                       have q367 := (Tropic.Lin.ofGood q16 q57 true q28 true q56 (Tropic.Pack.spot (Nat.pow 69 70)) (Tropic.spot_intro q16 q57 70 q56 69 rfl rfl) q366 :); have q368 := (Tropic.Lin.plus q16 q57 true q28 (Tropic.Pack.swap
                       (Tropic.Pack.spot (Nat.pow 69 47))) q365 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 70))) q367 :); have q369 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q16 q57 _ q28 _ (@Tropic.Lin.radd q16 q57 q56 _
                       (@Tropic.spot_intro q16 q57 70 q56 69 rfl rfl) q51 _ (@Tropic.spot_intro q16 q57 47 q51 69 rfl rfl) q28 _ (Tropic.spot_intro q16 q57 2 q28 69 rfl rfl) (@Tropic.Op.subRow q16 q28 q51))) _ q368 :);
                       (Tropic.Lin.finish q16 q57 true q28 true (Tropic.Pack.spot (Nat.pow 69 2)) (Tropic.spot_intro q16 q57 2 q28 69 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 70))
                       (Tropic.Pack.spot (Nat.pow 69 47))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 47))) (Tropic.Pack.swap (Tropic.Pack.spot
                       (Nat.pow 69 70))))) q369 0 (@Tropic.checked q16 q57 _ 69 rfl rfl) q381 :) :); have q385 := (fun (q359 : Tropic.Cmp q16 q23 q28 q52) => Tropic.Step.cmp_link _ _ _ _ q359 q362 (Classical.byContradiction q383) :);
                       have q386 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q16 q57 52 q52 69 rfl rfl) q385 :); have q387 := (Tropic.Lin.plus _ _ _ _ _ q358 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 52))) q386 :);
                       have q390 := (fun (q388 : Tropic.Promo q16 true q28 (max (-(Slot.mu s * Slot.nu s) - Scale.R.val (rent a)) 0)) => have q389 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q16 q57 58 _ 69 rfl rfl) _ _
                       (Tropic.spot_intro q16 q57 1 q18 69 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@rent_lower z s x i a)) (@Tropic.Step.cmp_link q16 q23 q28 _ (@Tropic.Step.promo_cmp q16 q28 _ _ q388) q362) _ (@Tropic.Mag.plus q16 q57 q6 _
                       (@Tropic.Mag.weak q16 q57 q6 q6 q18 _ (Tropic.spot_intro q16 q57 1 q18 69 rfl rfl) q28 _ (Tropic.spot_intro q16 q57 2 q28 69 rfl rfl) (Classical.byContradiction q361) q21 (@Tropic.Mag.rootMark q16 q6)) _
                       (@Tropic.Mag.weak q16 q57 q6 q23 q28 _ (Tropic.spot_intro q16 q57 2 q28 69 rfl rfl) _ _ (@Tropic.spot_intro q16 q57 58 _ 69 rfl rfl) (@Tropic.Step.promo_cmp q16 q28 _ _ q388) q362 (@Tropic.Mag.twoMark q16 q6)))
                       (@Tropic.checked q16 q57 _ 69 rfl rfl) :); (Tropic.Mag.finish _ _ q389 :) :); have q391 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q16 q57 58 _ 69 rfl rfl) q390 :); have q393 := (Tropic.Lin.plus _ _ _ _
                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 58))) q391 (Tropic.Pack.spot (Nat.pow 69 57)) q392 :); have q397 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q16 q57 1 q18 69 rfl rfl) _ _
                       (Tropic.spot_intro q16 q57 2 q28 69 rfl rfl) (Classical.byContradiction q361) q21 q396 :); have q405 := (fun (q394 : Tropic.Promo q16 false q28 (Scale.R.val (q53 - index z s q11) - Slot.nu s * q8)) =>
                       have q398 := (Tropic.Mag.plus _ _ _ _ q397 _ (@Tropic.Mag.weak q16 q57 _ q23 q28 _ (Tropic.spot_intro q16 q57 2 q28 69 rfl rfl) _ _ (@Tropic.spot_intro q16 q57 62 _ 69 rfl rfl)
                       (@Tropic.Step.promo_cmp q16 q28 _ _ q394) q362 (@Tropic.Mag.twoMark q16 _)) :); have q399 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q16 q57 62 _ 69 rfl rfl) _ _
                       (Tropic.spot_intro q16 q57 1 q18 69 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@index_advance z s q11 (@live z s x i a) hm)) (@Tropic.Step.cmp_link q16 q23 q28 _ (@Tropic.Step.promo_cmp q16 q28 _ _ q394) q362) _ q398
                       (@Tropic.checked q16 q57 _ 69 rfl rfl) :); have q404 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q399 q401) q403 :); (Tropic.Mag.finish _ _ q404 :) :); have q406 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                       (@Tropic.spot_intro q16 q57 62 _ 69 rfl rfl) q405 :); have q409 := (Tropic.Lin.plus q16 q57 true q28 (Tropic.Pack.spot (Nat.pow 69 62)) q406 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 64))) q408 :);
                       have q412 := (fun (q410 : Tropic.Promo q16 false q28 (q12 - Scale.R.val q53 - (Scale.R.val (rent a + q25) - Scale.R.val (index z s q11)))) => have q411 := (Tropic.Mag.forceOut _ _ _ _ _ _
                       (@Tropic.spot_intro q16 q57 69 _ 69 rfl rfl) _ _ (Tropic.spot_intro q16 q57 1 q18 69 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) e) (@Tropic.Step.cmp_link q16 q23 q28 _ (@Tropic.Step.promo_cmp q16 q28 _ _ q410) q362) _
                       (@Tropic.Mag.plus q16 q57 q6 _ (@Tropic.Mag.weak q16 q57 q6 q6 q18 _ (Tropic.spot_intro q16 q57 1 q18 69 rfl rfl) q28 _ (Tropic.spot_intro q16 q57 2 q28 69 rfl rfl) (Classical.byContradiction q361) q21
                       (@Tropic.Mag.rootMark q16 q6)) _ (@Tropic.Mag.weak q16 q57 q6 q23 q28 _ (Tropic.spot_intro q16 q57 2 q28 69 rfl rfl) _ _ (@Tropic.spot_intro q16 q57 69 _ 69 rfl rfl) (@Tropic.Step.promo_cmp q16 q28 _ _ q410) q362
                       (@Tropic.Mag.twoMark q16 q6))) (@Tropic.checked q16 q57 _ 69 rfl rfl) :); (Tropic.Mag.finish _ _ q411 :) :); have q413 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q16 q57 69 _ 69 rfl rfl) q412 :);
                       have q418 := (fun (q343 : ¬Tropic.Promo q16 true q28 q26) => have q414 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q16 q57 0 q26 69 rfl rfl) q343 :); have q415 := (Tropic.Lin.plus _ _ _ _
                       (Tropic.Pack.spot (Nat.pow 69 69)) q413 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 0))) q414 :); have q416 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q387 _ q393) _
                       (Tropic.Lin.plus _ _ _ _ _ q409 _ q415) :); (Tropic.Lin.finish q16 q57 true q28 true (Tropic.Pack.spot (Nat.pow 69 2)) (Tropic.spot_intro q16 q57 2 q28 69 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 7)) (Tropic.Pack.spot (Nat.pow 69 39))) (Tropic.Pack.swap (Tropic.Pack.spot
                       (Nat.pow 69 40)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 40)) (Tropic.Pack.spot (Nat.pow 69 41))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 42))))) (Tropic.Pack.plus (Tropic.Pack.swap
                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 43)) (Tropic.Pack.spot (Nat.pow 69 44))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 42))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 45)) (Tropic.Pack.spot (Nat.pow 69 46))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 44))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 47))
                       (Tropic.Pack.spot (Nat.pow 69 45))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 48))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 43))
                       (Tropic.Pack.spot (Nat.pow 69 48))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 49)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 50)) (Tropic.Pack.spot (Nat.pow 69 51)))
                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 49)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 52)) (Tropic.Pack.spot (Nat.pow 69 50))) (Tropic.Pack.swap (Tropic.Pack.spot
                       (Nat.pow 69 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 53)) (Tropic.Pack.spot (Nat.pow 69 54))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 47)))) (Tropic.Pack.plus
                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 55)) (Tropic.Pack.spot (Nat.pow 69 56))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 53)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 57)) (Tropic.Pack.spot (Nat.pow 69 55))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 58))))) (Tropic.Pack.swap (Tropic.Pack.plus
                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 59)) (Tropic.Pack.spot (Nat.pow 69 60))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 61)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                       (Tropic.Pack.spot (Nat.pow 69 62)) (Tropic.Pack.spot (Nat.pow 69 39))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 59))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                       (Nat.pow 69 41)) (Tropic.Pack.spot (Nat.pow 69 54))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 63))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 64)) (Tropic.Pack.spot (Nat.pow 69 51)))
                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 63))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 65)) (Tropic.Pack.spot
                       (Nat.pow 69 61))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 46))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 56)) (Tropic.Pack.spot (Nat.pow 69 66))) (Tropic.Pack.swap
                       (Tropic.Pack.spot (Nat.pow 69 67)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 68)) (Tropic.Pack.spot (Nat.pow 69 60))) (Tropic.Pack.swap (Tropic.Pack.spot
                       (Nat.pow 69 67)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 69)) (Tropic.Pack.spot (Nat.pow 69 68))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 65)))))
                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 0)) (Tropic.Pack.spot (Nat.pow 69 66))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 7))))))))) (Tropic.Pack.swap (Tropic.Pack.spot
                       (Nat.pow 69 52)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 58))) (Tropic.Pack.spot (Nat.pow 69 57)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 62)) (Tropic.Pack.swap
                       (Tropic.Pack.spot (Nat.pow 69 64)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 69 69)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 69 0)))))) q416 0 (@Tropic.checked q16 q57 _ 69 rfl rfl) q381 :) :);
                       have q419 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q418) :); have q420 := (Tropic.Mag.plus _ _ _ _ q397 _ (@Tropic.Mag.weak q16 q57 _ q23 q28 _ (Tropic.spot_intro q16 q57 2 q28 69 rfl rfl) q26 _
                       (Tropic.spot_intro q16 q57 0 q26 69 rfl rfl) q419 q362 (@Tropic.Mag.twoMark q16 _)) :); have q422 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q16 q57 0 q26 69 rfl rfl) _ _
                       (Tropic.spot_intro q16 q57 1 q18 69 rfl rfl) q342 (Tropic.Step.cmp_link _ q23 _ _ q419 q362) _ q420 q421 :); have q423 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q422 q401) q403 :);
                       (Tropic.Mag.finish _ _ q423 :)
                     exact Classical.byContradiction q424))

end Station.Ticket

namespace Station
open Terrace Params Chassis Sheets Plates Trial Factory

variable (z : Station) {s : Slot} {x : ℝˢ} {n : ℕ} {M N : Swatch}

set_option maxHeartbeats 4000000 in
theorem slot_row (price : PriceN z.toPlates n)
    (hs : s.Mod z.u) (hd : z.Dyad s) (app : 1 ≼ₐ[z.G.v] s.mu)
    (hm : z.Worn M) (hn : z.Worn N)
    (A : Fin (n+1) → z.branch) (ha : ∀ j, z.OkB (A j)) (ht : ∀ j, z.htB (A j) ≤ 0)
    (route : ∀ j, z.Route s M N (A j)) :
    ((z.slot s x M).rack n).Budget z.u (z.slot s x N)
      (stripe (fun j => z.br s (A j))) (z.tax s) := by
  have hc (j) : z.CheapB (A j) := by (set_option backward.isDefEq.respectTransparency false in
                                      let q2 := z.toParams
                                      let q3 := priceB q2 (A j)
                                      have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                      let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                      have q6 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 q3 (htB q2 (A j))) (Tropic.fork q5 1 (fun h => htB q2 (A j)) fun h => q3) }) 1 (htB q2 (A j)) 7 rfl rfl
                                      have q7 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q3 (htB q2 (A j)))) (@Tropic.Op.leSub q5 q3 _) (priceB_le _ (ha j))
                                      have q8 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 q3 (htB q2 (A j))) (Tropic.fork q5 1 (fun h => htB q2 (A j)) fun h => q3) }) 0 (Tropic.Op.sub q5 q3
                                        (htB q2 (A j))) 7 rfl rfl
                                      have q9 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Lin.ofGood _ _ true q3 true _ _ q6 (ht j)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))
                                        (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q8 q7)
                                      have q10 := Tropic.Lin.ofZero _ _ true q3 _ (@Tropic.Lin.radd q5 _ _ _ q8 _ _ q6 q3 _ (@Tropic.spot_intro q5 _ 2 q3 7 rfl rfl) (@Tropic.Op.subRow q5 q3 _))
                                      have q16 := fun (q1 : ¬CheapB q2 (A j)) => have q14 := (fun (q11 : Tropic.Good q5 true true q3) => have q12 := (Tropic.Step.sign_zero q5 q3 (priceB_nonneg q2 (A j)) q11 :); (Tropic.Step.cmp_z q5
                                        (Scale.v (Params.d q2)) q3 (Tropic.Step.one q5) q1 q12 :) :); (Tropic.Lin.finish q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 q3 (htB q2 (A j))) (Tropic.fork q5 1 (fun h =>
                                                                                                         htB q2 (A j)) fun h => q3) }) true q3 true (Tropic.Pack.spot (Nat.pow 7 2)) (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) (Tropic.Pack.plus
                                                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap
                                                                                                         (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap
                                                                                                         (Tropic.Pack.spot (Nat.pow 7 0))))) (Tropic.Lin.plus _ _ _ _ _ q10 _ q9) 0 (@Tropic.checked q5 _ _ 7 rfl rfl) q14 :)
                                      exact Classical.byContradiction q16)
  have ls : z.Live s := by (set_option backward.isDefEq.respectTransparency false in
                            let q2 := z.toParams
                            have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                            let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                            let q5 := q2.toSettings
                            let q6 := Scale.v q5.u
                            let q7 := slotCap q2
                            let q8 := Tropic.Step.one q4
                            have q9 := @Iff.mp _ (¬Tropic.Cmp q4 q6 q7 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap q2)))
                            let q10 := q5.bar
                            have q11 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v (Params.d q2)) q10 q8) (@Iff.refl _) (@And.right _ _ (@gaps_d q2))
                            have q12 := Tropic.Step.cmp_link q4 (Scale.v q5.r) q10 q8 (@And.right _ _ (@Settings.on_r q5)) (Tropic.Step.cmp_z _ _ _ _ q11)
                            let q14 := Tropic.Step.two q4
                            let q15 := HB.ell (Slot.I s)
                            let q16 := Tropic.Op.sub q4 q8 q15
                            let q17 := Tropic.Op.sub q4 q7 q8
                            let q18 := Scale.v (Scale.of 2 Scale.instBot._proof_1)
                            have q19 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                            let q20 := Tropic.Op.sub q4 (Scale.v ⊥) q18
                            let q21 := (Slot.a s)⁻¹
                            let q22 := HB.b (Slot.I s)
                            let q23 := Tropic.Op.sub q4 q22 q7
                            let q24 := Tropic.Op.sub q4 q21 q7
                            let q25 := 2 * Slot.a s
                            let q26 := HB.a (Slot.I s)
                            let q27 := Tropic.Op.sub q4 q22 q25
                            let q28 : (Tropic.Basis q4) := { base := 23, env := Tropic.fork q4 9 (Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q8) fun h => q7) (Tropic.fork q4 2 (fun h => q16) (Tropic.fork q4 3 (fun h =>
                                                               q15) fun h => q17))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => q18) fun h => 2) (Tropic.fork q4 7 (fun h => Tropic.Op.sub q4 (Scale.v ⊥) 2) (Tropic.fork q4 8 (fun h =>
                                                               Scale.v ⊥) fun h => q20)))) (Tropic.fork q4 14 (Tropic.fork q4 11 (Tropic.fork q4 10 (fun h => q21) fun h => q23) (Tropic.fork q4 12 (fun h => q24) (Tropic.fork q4 13 (fun h =>
                              Tropic.Op.sub q4 (Slot.t s) q7) fun h => Slot.t s))) (Tropic.fork q4 16 (Tropic.fork q4 15 (fun h => q22) fun h => q25) (Tropic.fork q4 17 (fun h => q26) (Tropic.fork q4 18 (fun h => q27) fun h =>
                              Tropic.Op.sub q4 q22 q26)))) }
                            have q29 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q28 2 q16 23 rfl rfl) _ _ (Tropic.spot_intro q4 q28 3 q15 23 rfl rfl) _ _ (Tropic.spot_intro q4 q28 0 q8 23 rfl rfl) (Tropic.Op.subRow q4 q8 q15)
                            have q30 := Tropic.Lin.ofZero _ _ true q16 _ (Tropic.Lin.rzNeg _ _ _ q29)
                            let q33 := Tropic.Step.zero q4
                            have q35 := fun (q32 : ¬Tropic.Good q4 true false q15) => @Iff.mp (0 < q15) (¬Tropic.Good q4 true true q15) (Tropic.Op.ltNot q4 q33 q15) (HB.ell_pos (Slot.I s)) (Tropic.Step.sign_cover _ _ q32)
                            have q36 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q4 q28 3 q15 23 rfl rfl) (Classical.byContradiction q35)
                            have q40 := fun (q38 : Tropic.Good q4 true true q16) => @Iff.mp (q15 < 1) _ (Tropic.Op.ltNot q4 q15 q8) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q8 q15) q38)
                            have q42 := fun (q13 : ¬Tropic.Cmp q4 q14 q16 q8) => have q31 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q28 0 q8 23 rfl rfl) q13 :); have q37 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                              (Tropic.Pack.spot (Nat.pow 23 0))) q31 (Tropic.Pack.spot (Nat.pow 23 3)) q36 :);
                              (Tropic.Lin.finish q4 q28 true q16 true (Tropic.Pack.spot (Nat.pow 23 2)) (@Tropic.spot_intro q4 _ 2 q16 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                 (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.spot
                                 (Nat.pow 23 3)))) (Tropic.Lin.plus _ _ _ _ _ q30 _ q37) 0 (@Tropic.checked q4 q28 _ 23 rfl rfl) q40 :)
                            have q46 := fun (q43 : Tropic.Good q4 false false q16) => have q44 := (@Iff.mpr _ (Tropic.Good q4 true true q16) (Tropic.Op.leSub q4 q8 q15) (Tropic.Step.of_zero _ _ true q43) :);
                              (@Iff.mp (q15 < 1) _ (Tropic.Op.ltNot q4 q15 q8) (Slot.ell_lt s) q44 :)
                            have q47 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q28 2 q16 23 rfl rfl) _ _ (Tropic.spot_intro q4 q28 0 q8 23 rfl rfl) (Classical.byContradiction q42) q46 (Tropic.Mag.twoMark q4 q6)
                            have q49 := Tropic.Lin.ofZero _ _ false q7 _ (@Tropic.Lin.rzPlus q4 q28 _ (@Tropic.Lin.radd q4 q28 q17 _ (@Tropic.spot_intro q4 q28 4 q17 23 rfl rfl) q8 _ (Tropic.spot_intro q4 q28 0 q8 23 rfl rfl) q7 _
                              (Tropic.spot_intro q4 q28 1 q7 23 rfl rfl) (@Tropic.Op.subRow q4 q7 q8)) _ q29)
                            have q52 := Tropic.spot_intro q4 q28 8 (Scale.v ⊥) 23 rfl rfl
                            have q53 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q28 9 q20 23 rfl rfl) _ _ (Tropic.spot_intro q4 q28 5 q18 23 rfl rfl) _ _ q52 (Tropic.Op.subRow q4 (Scale.v ⊥) q18)
                            have q54 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q28 _ (@Tropic.Lin.radd q4 q28 _ _ (@Tropic.spot_intro q4 q28 7 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q4 q28 6 _ 23 rfl rfl) _ _
                              (@Tropic.spot_intro q4 q28 8 _ 23 rfl rfl) (@Tropic.Op.subRow q4 _ _))) _ q53
                            have q55 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q4 q28 _ (@Tropic.Lin.rscale q4 q28 _ _ (@Tropic.spot_intro q4 q28 6 _ 23 rfl rfl) q8 _ (Tropic.spot_intro q4 q28 0 q8 23 rfl rfl) 1 2
                              (@Tropic.Op.castRow q4 2)) _ (@Tropic.Lin.rzTimes q4 q28 _ (Tropic.Lin.rzNeg _ _ _ q29) 2)) _ q54
                            have q58 := fun (q56 : ¬Tropic.Good q4 true false q16) => @Iff.mp (q15 < 1) _ (Tropic.Op.ltNot q4 q15 q8) (Slot.ell_lt s) (@Iff.mpr _ _ (Tropic.Op.leSub q4 q8 q15) (@Tropic.Step.sign_cover q4 q16 q56))
                            have q59 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q4 q28 2 q16 23 rfl rfl) (Classical.byContradiction q58)
                            have q60 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 2)) q59 2
                            have q61 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q15 _ q55) _ q60
                            have q62 := Tropic.spot_intro q4 q28 7 (Tropic.Op.sub q4 (Scale.v ⊥) 2) 23 rfl rfl
                            have q63 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ _) Scale.v_bot)
                            have q65 := @Iff.mp _ (Tropic.Good q4 false false q20) (Tropic.Op.eqSub q4 (Scale.v ⊥) q18) rfl
                            have q66 := Tropic.Lin.ofGood q4 q28 true q15 true q20 (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.spot_intro q4 q28 9 q20 23 rfl rfl) (Tropic.Step.of_zero _ _ true q65)
                            have q70 := fun (q51 : ¬Tropic.Promo q4 true q15 q18) => have q64 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q28 5 q18 23 rfl rfl) q51 :); have q67 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                              (Tropic.Pack.spot (Nat.pow 23 5))) q64 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) q66 :); have q68 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 7))
                              (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q62 q63) _ q67 :); (Tropic.Lin.finish q4 q28 true q15 true (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.spot_intro q4 q28 3 q15 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                       (Tropic.Pack.spot (Nat.pow 23 0)) 2))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2))
                                                                                       (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))))
                                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                       (Nat.pow 23 8)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 2)) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.plus
                                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))))) (Tropic.Lin.plus _ _ _ _ _ q61 _ q68) 1
                                                                                       (@Tropic.checked q4 q28 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q4 q33 q15) (HB.ell_pos (Slot.I s))) :)
                            have q71 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q70)
                            have q74 := fun (q72 : Tropic.Good q4 false false q15) => @Iff.mp (0 < q15) (¬Tropic.Good q4 true true q15) (Tropic.Op.ltNot q4 q33 q15) (HB.ell_pos (Slot.I s)) (Tropic.Step.of_zero q4 q15 true q72)
                            have q75 := Tropic.Mag.weak _ _ _ q14 _ _ (Tropic.spot_intro q4 q28 5 q18 23 rfl rfl) _ _ (Tropic.spot_intro q4 q28 0 q8 23 rfl rfl) (@And.left _ _ (@Scale.v_of _ Scale.instBot._proof_1))
                              (Tropic.Step.cmp_link _ q14 _ _ q71 q74) (Tropic.Mag.twoMark q4 q6)
                            have q78 := fun (q50 : Tropic.Cmp q4 q14 q7 q15) => have q76 := (Tropic.Mag.plus _ _ _ _ q75 _ (@Tropic.Mag.plus q4 q28 q6 _ (@Tropic.Mag.weak q4 q28 q6 q14 q15 _ (Tropic.spot_intro q4 q28 3 q15 23 rfl rfl) q18 _
                              (Tropic.spot_intro q4 q28 5 q18 23 rfl rfl) q71 q74 (Tropic.Mag.twoMark q4 q6)) _ (@Tropic.Mag.weak q4 q28 q6 q14 q7 _ (Tropic.spot_intro q4 q28 1 q7 23 rfl rfl) q15 _
                              (Tropic.spot_intro q4 q28 3 q15 23 rfl rfl) q50 (@Tropic.Step.cmp_z q4 q6 q7 q8 q9) (Tropic.Mag.twoMark q4 q6))) :); have q77 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q28 0 q8 23 rfl rfl) _ _
                              (Tropic.spot_intro q4 q28 1 q7 23 rfl rfl) q9 q12 _ q76 (@Tropic.checked q4 q28 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q77 :)
                            have q79 := Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q28 3 q15 23 rfl rfl) q78
                            have q80 := Tropic.Lin.plus _ _ _ _ _ q49 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) q79
                            have q86 := fun (q82 : Tropic.Good q4 false false q26) => have q83 := (Iff.mpr (Tropic.Step.inv_good q4 q26 q21 rfl false false) q82 :); have q84 := (Iff.mp (Tropic.Step.inv_good q4 q26 q21 rfl true true)
                              (Tropic.Step.of_zero q4 q21 true q83) :); (@Iff.mp (0 < q26) (¬Tropic.Good q4 true true q26) (Tropic.Op.ltNot q4 q33 q26) (HB.a_pos (Slot.I s)) q84 :)
                            have q87 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q28 17 q26 23 rfl rfl) _ _ (Tropic.spot_intro q4 q28 0 q8 23 rfl rfl) (@And.left _ _ hs) q86 (Tropic.Mag.rootMark q4 q6)
                            have q90 := Tropic.Op.scaleMul q4 2 q26 q25 1 2 rfl (Tropic.Op.castRow q4 2)
                            have q91 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q4 q28 16 q25 23 rfl rfl) _ _ (Tropic.spot_intro q4 q28 17 q26 23 rfl rfl) _ _ q90
                            have q92 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q28 _ (@Tropic.Lin.radd q4 q28 q23 _ (@Tropic.spot_intro q4 q28 11 q23 23 rfl rfl) q7 _ (Tropic.spot_intro q4 q28 1 q7 23 rfl rfl) q22 _
                              (@Tropic.spot_intro q4 q28 15 q22 23 rfl rfl) (@Tropic.Op.subRow q4 q22 q7))) _ (Tropic.Lin.rzNeg _ _ _ q91)
                            have q93 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q28 18 q27 23 rfl rfl) _ _ (Tropic.spot_intro q4 q28 16 q25 23 rfl rfl) _ _ (Tropic.spot_intro q4 q28 15 q22 23 rfl rfl) (Tropic.Op.subRow q4 q22 q25)
                            have q94 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q28 _ (@Tropic.Lin.radd q4 q28 q17 _ (Tropic.spot_intro q4 q28 4 q17 23 rfl rfl) q8 _ (Tropic.spot_intro q4 q28 0 q8 23 rfl rfl) q7 _
                              (Tropic.spot_intro q4 q28 1 q7 23 rfl rfl) (@Tropic.Op.subRow q4 q7 q8))) _ (Tropic.Lin.rzNeg _ _ _ q29)
                            have q95 := Tropic.Lin.rzPlus _ _ _ q92 _ (Tropic.Lin.rzPlus _ _ _ q93 _ q94)
                            have q100 := fun (q97 : Tropic.Good q4 false false q17) => have q98 := (@Iff.mpr _ (Tropic.Good q4 true true q17) (Tropic.Op.leSub q4 q7 q8) (Tropic.Step.of_zero _ _ true q97) :);
                              (@Iff.mp (1 < q7) _ (Tropic.Op.ltNot q4 q8 q7) (And.left (gaps_slotCap q2)) q98 :)
                            have q103 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q28 11 q23 23 rfl rfl) _ _ (Tropic.spot_intro q4 q28 1 q7 23 rfl rfl) _ _ (Tropic.spot_intro q4 q28 15 q22 23 rfl rfl) (Tropic.Op.subRow q4 q22 q7)
                            have q104 := Tropic.Lin.rzPlus _ _ _ q103 _ (@Tropic.Lin.rzNeg q4 q28 _ (@Tropic.Lin.radd q4 q28 q24 _ (@Tropic.spot_intro q4 q28 12 q24 23 rfl rfl) q7 _ (Tropic.spot_intro q4 q28 1 q7 23 rfl rfl) q21 _
                              (@Tropic.spot_intro q4 q28 10 q21 23 rfl rfl) (@Tropic.Op.subRow q4 q21 q7)))
                            have q105 := Tropic.Lin.rzPlus _ _ _ q104 _ (@Tropic.Lin.rzPlus q4 q28 _ q91 _ (@Tropic.Lin.rzNeg q4 q28 _ q93))
                            have q108 := fun (q106 : ¬Tropic.Good q4 true false q21) => @Iff.mp (0 < q26) (¬Tropic.Good q4 true true q26) (Tropic.Op.ltNot q4 q33 q26) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                              (Tropic.Step.inv_good q4 q26 q21 rfl true true) (@Tropic.Step.sign_cover q4 q21 q106))
                            have q109 := Iff.mp (Tropic.Step.inv_good q4 q26 q21 rfl true false) (Classical.byContradiction q108)
                            have q110 := Tropic.Lin.ofGood _ _ _ q23 _ _ _ (Tropic.spot_intro q4 q28 17 q26 23 rfl rfl) q109
                            have q111 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 17)) q110 2
                            have q112 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q23 _ q105) _ q111
                            have q116 := fun (q114 : Tropic.Good q4 false false q21) => @Iff.mp (0 < q26) (¬Tropic.Good q4 true true q26) (Tropic.Op.ltNot q4 q33 q26) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                              (Tropic.Step.inv_good q4 q26 q21 rfl true true) (@Tropic.Step.of_zero q4 q21 _ q114))
                            have q117 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q28 10 q21 23 rfl rfl) _ _ (Tropic.spot_intro q4 q28 0 q8 23 rfl rfl) (@And.left _ _ (@And.right _ _ hs)) q116 (Tropic.Mag.rootMark q4 q6)
                            have q123 := Tropic.spot_intro q4 q28 14 (Slot.t s) 23 rfl rfl
                            have q126 := fun (q124 : Tropic.Good q4 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q4 true true (Slot.t s)) (Tropic.Op.ltNot q4 q33 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q4
                              (Slot.t s) true q124)
                            have q127 := Tropic.Mag.weak _ _ _ _ _ _ q123 _ _ (Tropic.spot_intro q4 q28 0 q8 23 rfl rfl) (@And.right _ _ (@And.right _ _ hs)) q126 (Tropic.Mag.rootMark q4 q6)
                            have q131 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q28 12 q24 23 rfl rfl) _ _ (Tropic.spot_intro q4 q28 1 q7 23 rfl rfl) _ _ (Tropic.spot_intro q4 q28 10 q21 23 rfl rfl) (Tropic.Op.subRow q4 q21 q7)
                            have q132 := Tropic.Lin.rzPlus _ _ _ q131 _ (@Tropic.Lin.rzNeg q4 q28 _ (@Tropic.Lin.radd q4 q28 _ _ (@Tropic.spot_intro q4 q28 13 _ 23 rfl rfl) q7 _ (Tropic.spot_intro q4 q28 1 q7 23 rfl rfl) _ _ q123
                              (@Tropic.Op.subRow q4 _ q7)))
                            have q133 := Tropic.Lin.ofGood _ _ _ q24 _ _ _ (Tropic.spot_intro q4 q28 10 q21 23 rfl rfl) (Classical.byContradiction q108)
                            have q134 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q24 _ q132) (Tropic.Pack.spot (Nat.pow 23 10)) q133
                            have q157 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q28 _ (@Tropic.Lin.radd q4 q28 _ _ (@Tropic.spot_intro q4 q28 19 _ 23 rfl rfl) q26 _ (Tropic.spot_intro q4 q28 17 q26 23 rfl rfl) q22 _
                              (Tropic.spot_intro q4 q28 15 q22 23 rfl rfl) (@Tropic.Op.subRow q4 q22 q26))) _ (@Tropic.Lin.rzPlus q4 q28 _ (Tropic.Lin.rzNeg _ _ _ q91) _ q93)
                            have q161 := fun (q159 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 q22 q26)) => Iff.mp (Tropic.Op.ltNot q4 q26 q22) (HB.lt (Slot.I s)) (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q22 q26)
                              (@Tropic.Step.sign_cover q4 _ q159))
                            have q162 := Tropic.Lin.ofGood _ _ _ q27 _ _ _ (@Tropic.spot_intro q4 q28 19 _ 23 rfl rfl) (Classical.byContradiction q161)
                            have q182 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q4 q28 3 q15 23 rfl rfl) (Classical.byContradiction q35)
                            have q183 := @Iff.mp _ (Tropic.Good q4 true true q27) (Tropic.Op.leSub q4 q22 q25) (b_le s)
                            have q184 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q4 q28 18 q27 23 rfl rfl) q183
                            have q185 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q4 q28 2 q16 23 rfl rfl) (Classical.byContradiction q58)
                            have q186 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 18))) q184 (Tropic.Pack.spot (Nat.pow 23 2)) q185
                            have q187 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 3)) q182 _ q186
                            have q190 := fun (q188 : Tropic.Good q4 true true q17) => @Iff.mp (1 < q7) _ (Tropic.Op.ltNot q4 q8 q7) (And.left (gaps_slotCap q2)) (@Iff.mpr _ _ (Tropic.Op.leSub q4 q7 q8) q188)
                            have q204 := fun (q1 : ¬Live q2 s) => have q196 := (fun (q81 : Tropic.Cmp q4 q14 q7 q17) => have q88 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q28 1 q7 23 rfl rfl) _ _
                              (Tropic.spot_intro q4 q28 4 q17 23 rfl rfl) q81 (Tropic.Step.cmp_z _ _ _ _ q9) (Tropic.Mag.twoMark q4 q6) :); have q176 := (fun (q96 : Tropic.Promo q4 false q17 q23) =>
                              have q101 := (Tropic.Mag.weak _ _ _ q14 _ _ (Tropic.spot_intro q4 q28 4 q17 23 rfl rfl) _ _ (Tropic.spot_intro q4 q28 11 q23 23 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q96) q100 (Tropic.Mag.twoMark q4 q6) :);
                              have q120 := (fun (q113 : Tropic.Cmp q4 q14 q23 q21) => have q118 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q117 _ q88) _ (@Tropic.Mag.plus q4 q28 q6 _ q101 _ (@Tropic.Mag.weak q4 q28 q6 q14 q23 _
                              (Tropic.spot_intro q4 q28 11 q23 23 rfl rfl) q21 _ (Tropic.spot_intro q4 q28 10 q21 23 rfl rfl) q113 (@Tropic.Step.cmp_link q4 q14 q17 q23 (Tropic.Step.promo_cmp _ _ _ _ q96) q100)
                              (Tropic.Mag.twoMark q4 q6))) :); have q119 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q28 0 q8 23 rfl rfl) _ _ (Tropic.spot_intro q4 q28 1 q7 23 rfl rfl) q9 q12 _ q118
                              (@Tropic.checked q4 q28 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q119 :) :); have q121 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q28 10 q21 23 rfl rfl) q120 :);
                              have q128 := (Tropic.Step.cmp_link _ q14 _ _ (Tropic.Step.promo_cmp _ _ _ _ q96) q100 :); have q148 := (fun (q122 : Tropic.Promo q4 false q23 q24) => have q129 := (Tropic.Mag.weak _ _ _ q14 _ _
                              (Tropic.spot_intro q4 q28 11 q23 23 rfl rfl) _ _ (Tropic.spot_intro q4 q28 12 q24 23 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q122) q128 (Tropic.Mag.twoMark q4 q6) :); have q138 := (fun
                              (q135 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 (Slot.t s) q7)) => have q136 := (And.intro (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q21 q7) (@Tropic.Step.sign_cover q4 q24
                              (@Tropic.Step.promo_sign q4 q23 q24 _ q122))) (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ q7) (@Tropic.Step.sign_cover q4 _ q135)) :); have q137 := (And.intro (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q22 q7)
                              (@Tropic.Step.sign_cover q4 q23 (@Tropic.Step.promo_sign q4 q17 q23 _ q96))) q136 :); (q1 q137 :) :); have q139 := (Tropic.Lin.ofGood _ _ _ q24 _ _ _ (@Tropic.spot_intro q4 q28 13 _ 23 rfl rfl)
                              (Classical.byContradiction q138) :); have q142 := (fun (q130 : ¬Tropic.Cmp q4 q14 q24 (Slot.t s)) => have q140 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14)))
                              (Tropic.Lin.ofSmall _ _ true _ true _ _ q123 q130) (Tropic.Pack.spot (Nat.pow 23 13)) q139 :); (Tropic.Lin.finish q4 q28 true q24 false (Tropic.Pack.spot (Nat.pow 23 12))
                              (Tropic.spot_intro q4 q28 12 q24 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 1)))
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap
                              (Tropic.Pack.spot (Nat.pow 23 14)))))) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))) (Tropic.Pack.spot (Nat.pow 23 13))))
                              (Tropic.Lin.plus _ _ _ _ _ q134 _ q140) 0 (@Tropic.checked q4 q28 _ 23 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q122) :) :); have q143 := (Tropic.Step.cmp_link _ q14 _ _
                              (Tropic.Step.promo_cmp _ _ _ _ q122) q128 :); have q144 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q28 12 q24 23 rfl rfl) _ _ q123 (Classical.byContradiction q142) q143 (Tropic.Mag.twoMark q4 q6) :);
                              have q145 := (Tropic.Mag.plus _ _ _ _ q101 _ (Tropic.Mag.plus _ _ _ _ q129 _ q144) :); have q146 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q127 _ q88) _ q145 :);
                              have q147 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q28 0 q8 23 rfl rfl) _ _ (Tropic.spot_intro q4 q28 1 q7 23 rfl rfl) q9 q12 _ q146 (@Tropic.checked q4 q28 _ 23 rfl rfl) :);
                              (Tropic.Mag.finish _ _ q147 :) :); have q149 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q28 12 q24 23 rfl rfl) q148 :); have q154 := (fun (q102 : ¬Tropic.Cmp q4 q14 q23 q27) =>
                              have q150 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q4 q28 18 q27 23 rfl rfl) q102 :); have q151 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 12)) q149 (Tropic.Pack.spot
                              (Nat.pow 23 18)) q150 :); have q152 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) q121 _ q151 :); (Tropic.Lin.finish q4 q28 true q23 false (Tropic.Pack.spot (Nat.pow 23 11))
                              (Tropic.spot_intro q4 q28 11 q23 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot
                              (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 1)))
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 16)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                              (Nat.pow 23 17)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 18)) (Tropic.Pack.spot (Nat.pow 23 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15)))))))
                              (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 17)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot
                              (Nat.pow 23 18))))) (Tropic.Lin.plus _ _ _ _ _ q112 _ q152) 0 (@Tropic.checked q4 q28 _ 23 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q96) :) :); have q155 := (Tropic.Mag.weak _ _ _ _ _ _
                              (Tropic.spot_intro q4 q28 11 q23 23 rfl rfl) _ _ (Tropic.spot_intro q4 q28 18 q27 23 rfl rfl) (Classical.byContradiction q154) q128 (Tropic.Mag.twoMark q4 q6) :); have q168 := (fun
                              (q165 : Tropic.Good q4 true false q27) => have q166 := (Tropic.Step.sign_zero _ _ q165 (@Iff.mp _ _ (@Tropic.Op.leSub q4 q22 q25) (@b_le s)) :); (Tropic.Step.cmp_link _ _ _ _
                              (Classical.byContradiction q154) q128 q166 :) :); have q170 := (fun (q156 : ¬Tropic.Cmp q4 q14 q27 q26) => have q158 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                              (Tropic.spot_intro q4 q28 17 q26 23 rfl rfl) q156 :); have q163 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 17))) q158 (Tropic.Pack.spot (Nat.pow 23 19)) q162 :);
                              have q164 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q27 _ q157) _ q163 :); (Tropic.Lin.finish q4 q28 true q27 false (Tropic.Pack.spot (Nat.pow 23 18))
                              (Tropic.spot_intro q4 q28 18 q27 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 19)) (Tropic.Pack.spot (Nat.pow 23 17)))
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 16)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                              (Tropic.Pack.spot (Nat.pow 23 17)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 18)) (Tropic.Pack.spot (Nat.pow 23 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15))))))
                              (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 17))) (Tropic.Pack.spot (Nat.pow 23 19)))) q164 0 (@Tropic.checked q4 q28 _ 23 rfl rfl) q168 :) :); have q171 := (Tropic.Step.cmp_link _ _ _ _
                              (Classical.byContradiction q154) q128 :); have q172 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q28 18 q27 23 rfl rfl) _ _ (Tropic.spot_intro q4 q28 17 q26 23 rfl rfl)
                              (Classical.byContradiction q170) q171 (Tropic.Mag.twoMark q4 q6) :); have q173 := (Tropic.Mag.plus _ _ _ _ q101 _ (Tropic.Mag.plus _ _ _ _ q155 _ q172) :); have q174 := (Tropic.Mag.plus _ _ _ _
                              (@Tropic.Mag.plus q4 q28 q6 _ q87 _ q88) _ q173 :); have q175 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q28 0 q8 23 rfl rfl) _ _ (Tropic.spot_intro q4 q28 1 q7 23 rfl rfl) q9 q12 _ q174
                              (@Tropic.checked q4 q28 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q175 :) :); have q177 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q28 11 q23 23 rfl rfl) q176 :); have q192 := (fun
                              (q89 : ¬Tropic.Cmp q4 q14 q17 q26) => have q178 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q28 17 q26 23 rfl rfl) q89 :); have q179 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                              (Tropic.Pack.spot (Nat.pow 23 17))) q178 2 :); have q180 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 11)) q177 _ q179 :); have q181 := (Tropic.Lin.plus _ _ _ _ _
                              (Tropic.Lin.ofZero _ _ true q17 _ q95) _ q180 :); (Tropic.Lin.finish q4 q28 true q17 true (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.spot_intro q4 q28 4 q17 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                              (Nat.pow 23 15))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 16)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 17)) 2))))) (Tropic.Pack.plus
                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 18)) (Tropic.Pack.spot (Nat.pow 23 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15)))) (Tropic.Pack.plus (Tropic.Pack.swap
                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))) (Tropic.Pack.swap (Tropic.Pack.plus
                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11))
                              (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 17))) 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 18)))
                              (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Lin.plus _ _ _ _ _ q181 _ q187) 0 (@Tropic.checked q4 q28 _ 23 rfl rfl) q190 :) :); have q193 := (Tropic.Mag.weak _ _ _ _ _ _
                              (Tropic.spot_intro q4 q28 4 q17 23 rfl rfl) _ _ (Tropic.spot_intro q4 q28 17 q26 23 rfl rfl) (Classical.byContradiction q192) q100 (Tropic.Mag.twoMark q4 q6) :); have q194 := (Tropic.Mag.plus _ _ _ _ q87 _
                              (Tropic.Mag.plus _ _ _ _ q88 _ q193) :); have q195 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q28 0 q8 23 rfl rfl) _ _ (Tropic.spot_intro q4 q28 1 q7 23 rfl rfl) q9 q12 _ q194
                              (@Tropic.checked q4 q28 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q195 :) :); have q197 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q28 4 q17 23 rfl rfl) q196 :); have q201 := (fun
                              (q48 : ¬Tropic.Cmp q4 q14 q7 q16) => have q198 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q28 2 q16 23 rfl rfl) q48 :); have q199 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                              (Tropic.Pack.spot (Nat.pow 23 4))) q197 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) q198 :); (Tropic.Lin.finish q4 q28 false q7 true (Tropic.Pack.spot (Nat.pow 23 1))
                              (Tropic.spot_intro q4 q28 1 q7 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 0)))
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                              (Nat.pow 23 0))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))))
                              (Tropic.Lin.plus _ _ _ _ _ q80 _ q199) 0 (@Tropic.checked q4 q28 _ 23 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q9) :) :); have q202 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q28 1 q7 23 rfl rfl) _ _
                              (Tropic.spot_intro q4 q28 2 q16 23 rfl rfl) (Classical.byContradiction q201) (Tropic.Step.cmp_z _ _ _ _ q9) (Tropic.Mag.twoMark q4 q6) :); have q203 := (Tropic.Mag.forceOut _ _ _ _ _ _
                              (@Tropic.spot_intro _ _ 0 _ 23 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 23 rfl rfl) q9 q12 _ (Tropic.Mag.plus _ _ _ _ q47 _ q202) (@Tropic.checked q4 q28 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q203 :)
                            exact Classical.byContradiction q204)
  have ho := z.worn_canon.untwist (seat z s)

  obtain ⟨P,hp,p,p'⟩ := common_lower s ho hm
  obtain ⟨Q,hq,q,q'⟩ := common_upper s (z.worn_advance ho) hn
  have a := ((z.slot_shrink ls x hp ho p).rack n).bill
  have b := (z.slot_shrink ls x (z.worn_advance ho) hq q).bill
  have h : ((z.slot s x P).rack n).Budget z.u (z.slot s x Q)
      (stripe (fun j => z.br s (A j))) (z.tax s) := by
    rw [show z.tax s = 0 + z.tax s + 0 by ring]
    rw [← Hom.comp_id (stripe _), ← Hom.id_comp ((stripe _).comp _)]
    apply b.comp; apply Budget.comp _ a
    rw [z.slot_eq ls,z.slot_eq ls]
    exact (Ticket.dyad_row _ A price app hd ha hc ht).coarsen (by (set_option backward.isDefEq.respectTransparency false in
                                                                   let qq2 := z.toSettings
                                                                   have qq3 := fun (qq1 : ¬qq2.u ≤ qq2.r) => qq1 (@And.left _ _ b)
                                                                   exact Classical.byContradiction qq3))
  exact h.refine (by (set_option backward.isDefEq.respectTransparency false in
                      let qq2 := z.toParams
                      let qq3 := qq2.toSettings
                      let qq4 := Settings.roof qq3
                      let qq5 := qq4.r
                      have qq7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                      let qq8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq7 }
                      let qq9 := Tropic.Step.two qq8
                      have qq10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                      let qq11 := Slot.t s * 2
                      let qq12 := qq11 / Slot.a s
                      let qq13 := Slot.t s * qq12
                      let qq14 := Scale.v qq3.G
                      let qq15 := Tropic.Step.one qq8
                      have qq16 := @Iff.mp _ (¬Tropic.Cmp qq8 (Scale.v qq4.h) qq14 qq15) (@Iff.refl _) (@And.left _ _ (@Settings.on_h qq3))
                      have qq17 := Tropic.Step.cmp_link qq8 (Scale.v qq3.sharp) qq14 qq15 (@And.right _ _ (@Settings.on_sharp qq3)) (Tropic.Step.cmp_z _ _ _ _ qq16)
                      let qq18 := Tropic.Op.sub qq8 (Slot.self s) qq13
                      let qq19 := qq2.K0
                      let qq20 := qq19 + 2
                      let qq21 := qq20 * Slot.self s
                      let qq22 := qq3.bar
                      let qq23 := Tropic.Op.sub qq8 qq15 qq19
                      let qq24 := HB.ell (Slot.I s)
                      let qq25 := Slot.t s * Slot.nu s
                      let qq26 := qq25 / 2
                      let qq27 := Tropic.Op.sub qq8 qq26 (Slot.self s)
                      let qq28 := Slot.mu s / Slot.b s
                      let qq29 := Tropic.Op.sub qq8 qq28 (Slot.nu s)
                      let qq30 := HB.a (Slot.I s)
                      let qq31 : (Tropic.Basis qq8) := { base := 29, env := Tropic.fork qq8 11 (Tropic.fork qq8 5 (Tropic.fork qq8 2 (Tropic.fork qq8 0 (fun h => qq13) (Tropic.fork qq8 1 (fun h => Slot.self s) fun h => qq18))
                                                           (Tropic.fork qq8 3 (fun h => qq11) (Tropic.fork qq8 4 (fun h => Slot.t s) fun h => qq15))) (Tropic.fork qq8 8 (Tropic.fork qq8 6 (fun h => qq21) (Tropic.fork qq8 7 (fun h => qq20)
                                                           fun h => (Slot.a s)⁻¹)) (Tropic.fork qq8 9 (fun h => qq12) (Tropic.fork qq8 10 (fun h => qq22) fun h => 2)))) (Tropic.fork qq8 17 (Tropic.fork qq8 14 (Tropic.fork qq8 12 (fun h =>
                        qq19) (Tropic.fork qq8 13 (fun h => qq23) fun h => Tropic.Op.sub qq8 qq15 qq24)) (Tropic.fork qq8 15 (fun h => qq24) (Tropic.fork qq8 16 (fun h => qq26) fun h => qq25))) (Tropic.fork qq8 20 (Tropic.fork qq8 18
                        (fun h => qq27) (Tropic.fork qq8 19 (fun h => qq29) fun h => Slot.nu s)) (Tropic.fork qq8 22 (Tropic.fork qq8 21 (fun h => qq28) fun h => Tropic.Op.sub qq8 (HB.b (Slot.I s)) qq30) (Tropic.fork qq8 23 (fun h => qq30)
                        fun h => HB.b (Slot.I s))))) }
                      have qq32 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq8 qq31 5 qq15 29 rfl rfl)
                      let qq33 := Scale.v qq5
                      let qq34 := Scale.v qq3.u
                      let qq35 := Tropic.Mag.join qq8 qq33 qq34
                      have qq36 := Tropic.Mag.ofUnit _ _ qq35 _ (Tropic.Mag.negUnit _ _ _ qq32)
                      have qq38 := Tropic.spot_intro qq8 qq31 8 ((Slot.a s)⁻¹) 29 rfl rfl
                      let qq40 := Tropic.Step.zero qq8
                      have qq42 := fun (qq39 : Tropic.Good qq8 false false (Slot.a s)⁻¹) => @Iff.mp (0 < qq30) (¬Tropic.Good qq8 true true qq30) (Tropic.Op.ltNot qq8 qq40 qq30) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                        (@Tropic.Step.inv_good qq8 qq30 _ rfl _ _) (@Tropic.Step.of_zero qq8 _ _ qq39))
                      have qq43 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark qq8 qq35)
                      have qq44 := Tropic.Mag.weak _ _ _ _ _ _ qq38 _ _ (Tropic.spot_intro qq8 qq31 5 qq15 29 rfl rfl) (@And.left _ _ (@And.right _ _ hs)) qq42 qq43
                      have qq45 := Tropic.spot_intro qq8 qq31 4 (Slot.t s) 29 rfl rfl
                      have qq48 := fun (qq46 : Tropic.Good qq8 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good qq8 true true (Slot.t s)) (Tropic.Op.ltNot qq8 qq40 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero qq8
                        (Slot.t s) true qq46)
                      have qq49 := Tropic.Mag.weak _ _ _ _ _ _ qq45 _ _ (Tropic.spot_intro qq8 qq31 5 qq15 29 rfl rfl) (@And.right _ _ (@And.right _ _ hs)) qq48 qq43
                      have qq51 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq8 qq31 13 qq23 29 rfl rfl) _ _ (Tropic.spot_intro qq8 qq31 12 qq19 29 rfl rfl) _ _ (Tropic.spot_intro qq8 qq31 5 qq15 29 rfl rfl)
                        (Tropic.Op.subRow qq8 qq15 qq19)
                      have qq52 := Tropic.Lin.rzPlus _ _ _ qq51 _ (@Tropic.Lin.rzNeg qq8 qq31 _ (@Tropic.Lin.radd qq8 qq31 _ _ (@Tropic.spot_intro qq8 qq31 14 _ 29 rfl rfl) qq24 _ (Tropic.spot_intro qq8 qq31 15 qq24 29 rfl rfl) qq15 _
                        (Tropic.spot_intro qq8 qq31 5 qq15 29 rfl rfl) (@Tropic.Op.subRow qq8 qq15 qq24)))
                      have qq55 := @Iff.mp (1 ≤ qq19) (Tropic.Good qq8 true true qq23) (Tropic.Op.leSub qq8 qq15 qq19) (@And.left _ _ (@Ambient.bound_K0 _))
                      have qq56 := Tropic.Lin.ofGood _ _ _ qq24 _ _ _ (Tropic.spot_intro qq8 qq31 13 qq23 29 rfl rfl) qq55
                      have qq59 := fun (qq57 : ¬Tropic.Good qq8 true false (Tropic.Op.sub qq8 qq15 qq24)) => @Iff.mp (qq24 < 1) _ (Tropic.Op.ltNot qq8 qq24 qq15) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub qq8 qq15 qq24)
                        (@Tropic.Step.sign_cover qq8 _ qq57))
                      have qq60 := Tropic.Lin.ofGood _ _ _ qq24 _ _ _ (@Tropic.spot_intro qq8 qq31 14 _ 29 rfl rfl) (Classical.byContradiction qq59)
                      have qq61 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13))) qq56 (Tropic.Pack.spot (Nat.pow 29 14)) qq60
                      have qq63 := fun (qq50 : ¬Tropic.Promo qq8 true qq24 qq19) => have qq53 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq8 qq31 12 qq19 29 rfl rfl) qq50 :); have qq54 := (Tropic.Lin.plus _ _ _ _ _
                        (Tropic.Lin.ofZero _ _ true qq24 _ qq52) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))) qq53 :);
                        (Tropic.Lin.finish qq8 qq31 true qq24 true (Tropic.Pack.spot (Nat.pow 29 15)) (Tropic.spot_intro qq8 qq31 15 qq24 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                           (Tropic.Pack.spot (Nat.pow 29 13)) (Tropic.Pack.spot (Nat.pow 29 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 14))
                           (Tropic.Pack.spot (Nat.pow 29 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                           (Nat.pow 29 13))) (Tropic.Pack.spot (Nat.pow 29 14)))) (Tropic.Lin.plus _ _ _ _ _ qq54 _ qq61) 0 (@Tropic.checked qq8 qq31 _ 29 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot qq8 qq40 qq24) (@HB.ell_pos _)) :)
                      have qq64 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq63)
                      have qq67 := fun (qq65 : Tropic.Good qq8 false false qq24) => @Iff.mp (0 < qq24) (¬Tropic.Good qq8 true true qq24) (Tropic.Op.ltNot qq8 qq40 qq24) (HB.ell_pos (Slot.I s)) (Tropic.Step.of_zero qq8 qq24 true qq65)
                      have qq68 := Tropic.Mag.weak _ _ _ qq9 _ _ (Tropic.spot_intro qq8 qq31 12 qq19 29 rfl rfl) _ _ (Tropic.spot_intro qq8 qq31 5 qq15 29 rfl rfl) (@And.right _ _ (@Ambient.bound_K0 _))
                        (Tropic.Step.cmp_link _ qq9 _ _ qq64 qq67) (Tropic.Mag.twoMark qq8 qq35)
                      have qq69 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ qq49 2) _ qq68
                      have qq80 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq8 qq31 12 qq19 29 rfl rfl) _ _ (Tropic.spot_intro qq8 qq31 11 2 29 rfl rfl) _ _ (Tropic.spot_intro qq8 qq31 7 qq20 29 rfl rfl) rfl
                      have qq81 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq8 qq31 _ (@Tropic.Lin.rscale qq8 qq31 _ _ (@Tropic.spot_intro qq8 qq31 11 _ 29 rfl rfl) qq15 _ (Tropic.spot_intro qq8 qq31 5 qq15 29 rfl rfl) 1 2
                        (@Tropic.Op.castRow qq8 2))) _ qq80
                      have qq87 := Tropic.spot_intro qq8 qq31 1 (Slot.self s) 29 rfl rfl
                      have qq90 := Tropic.Op.scaleMul _ _ _ _ _ _ (Tropic.Op.flipMul qq8 (Slot.t s) 2 qq11 rfl) (Tropic.Op.castRow qq8 2)
                      have qq91 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro qq8 qq31 3 qq11 29 rfl rfl) _ _ qq45 _ _ qq90
                      have qq92 := Tropic.Lin.ofZero _ _ false qq11 _ (Tropic.Lin.rzNeg _ _ _ qq91)
                      have qq105 := @Iff.mp _ (¬Tropic.Cmp qq8 qq34 qq22 qq15) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps qq3)))
                      have qq106 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps qq3)))
                      have qq107 := @Iff.mp _ (¬Tropic.Cmp qq8 (Scale.v (Params.d qq2)) qq22 qq15) (@Iff.refl _) (@And.right _ _ (@gaps_d qq2))
                      have qq108 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark qq8 qq35)
                      have qq109 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq8 qq31 10 qq22 29 rfl rfl) _ _ (Tropic.spot_intro qq8 qq31 5 qq15 29 rfl rfl) (And.left qq106) (Tropic.Step.cmp_z _ _ _ _ qq107) qq108
                      have qq110 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq8 qq31 5 qq15 29 rfl rfl) _ _ (Tropic.spot_intro qq8 qq31 10 qq22 29 rfl rfl) qq105 qq17 _ qq109 (@Tropic.checked qq8 qq31 _ 29 rfl rfl)
                      have qq123 := Tropic.checked qq8 qq31 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                        (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))) 3) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                        (Nat.pow 29 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
                        (Nat.pow 29 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4)))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))))))) (Tropic.Pack.plus
                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9)))) (Tropic.Pack.plus (Tropic.Pack.plus
                        (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.swap
                        (Tropic.Pack.spot (Nat.pow 29 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 4))
                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))))))))) 29 rfl rfl
                      have qq128 := Tropic.Op.flipMul qq8 qq25 (Tropic.Op.inv qq8 2) qq26 (Tropic.Op.divRow qq8 qq25 2)
                      have qq129 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow qq8 2)
                      have qq130 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro qq8 qq31 16 qq26 29 rfl rfl) _ _ (Tropic.spot_intro qq8 qq31 17 qq25 29 rfl rfl) _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ qq128 qq129)
                      have qq131 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes qq8 qq31 _ (@Tropic.Lin.radd qq8 qq31 qq27 _ (@Tropic.spot_intro qq8 qq31 18 qq27 29 rfl rfl) _ _ qq87 qq26 _ (Tropic.spot_intro qq8 qq31 16 qq26 29 rfl rfl)
                        (@Tropic.Op.subRow qq8 qq26 _)) 2) _ (@Tropic.Lin.rzTimes qq8 qq31 _ (@Tropic.Lin.radd qq8 qq31 qq18 _ (Tropic.spot_intro qq8 qq31 2 qq18 29 rfl rfl) qq13 _ (Tropic.spot_intro qq8 qq31 0 qq13 29 rfl rfl) _ _ qq87
                        (@Tropic.Op.subRow qq8 _ qq13)) 2)
                      have qq132 := Tropic.Lin.ofZero _ _ true qq18 _ (Tropic.Lin.rzPlus _ _ _ qq130 _ qq131)
                      have qq136 := fun (qq134 : ¬Tropic.Good qq8 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good qq8 true true (Slot.t s)) (Tropic.Op.ltNot qq8 qq40 (Slot.t s)) (Slot.t_pos s)
                        (Tropic.Step.sign_cover _ _ qq134)
                      have qq138 := Tropic.spot_intro qq8 qq31 20 (Slot.nu s) 29 rfl rfl
                      have qq140 := Tropic.Op.divRow qq8 (Slot.t s * Slot.ell s) (HB.b (Slot.I s))
                      have qq143 := fun (qq141 : ¬Tropic.Good qq8 true false qq24) => @Iff.mp (0 < qq24) (¬Tropic.Good qq8 true true qq24) (Tropic.Op.ltNot qq8 qq40 qq24) (HB.ell_pos (Slot.I s)) (Tropic.Step.sign_cover _ _ qq141)
                      have qq144 := Tropic.Step.prod_sign qq8 (Slot.t s) qq24 (Slot.t s * Slot.ell s) rfl false false (Classical.byContradiction qq136) (Classical.byContradiction qq143)
                      let qq146 := Tropic.Op.inv qq8 (HB.b (Slot.I s))
                      have qq147 := Tropic.Lin.ofZero _ _ true qq30 _ (@Tropic.Lin.rzNeg qq8 qq31 _ (@Tropic.Lin.radd qq8 qq31 _ _ (@Tropic.spot_intro qq8 qq31 22 _ 29 rfl rfl) qq30 _ (Tropic.spot_intro qq8 qq31 23 qq30 29 rfl rfl) _ _
                        (@Tropic.spot_intro qq8 qq31 24 _ 29 rfl rfl) (@Tropic.Op.subRow qq8 _ qq30)))
                      have qq148 := Tropic.spot_intro qq8 qq31 24 (HB.b (Slot.I s)) 29 rfl rfl
                      have qq149 := Tropic.Step.inv_good qq8 (HB.b (Slot.I s)) qq146 rfl true true
                      have qq153 := fun (qq151 : ¬Tropic.Good qq8 true false (Tropic.Op.sub qq8 (HB.b (Slot.I s)) qq30)) => Iff.mp (Tropic.Op.ltNot qq8 qq30 (HB.b (Slot.I s))) (HB.lt (Slot.I s)) (@Iff.mpr _ _ (@Tropic.Op.leSub qq8 _ qq30)
                        (@Tropic.Step.sign_cover qq8 _ qq151))
                      have qq154 := Tropic.Lin.ofGood _ _ _ qq30 _ _ _ (@Tropic.spot_intro qq8 qq31 22 _ 29 rfl rfl) (Classical.byContradiction qq153)
                      have qq157 := fun (qq145 : ¬Tropic.Good qq8 true false qq146) => have qq150 := (Tropic.Lin.ofGood _ _ _ qq30 _ _ _ qq148 (Iff.mp qq149 (Tropic.Step.sign_cover _ _ qq145)) :); have qq155 := (Tropic.Lin.plus _ _ _ _
                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 24))) qq150 (Tropic.Pack.spot (Nat.pow 29 22)) qq154 :);
                        (Tropic.Lin.finish qq8 qq31 true qq30 true (Tropic.Pack.spot (Nat.pow 29 23)) (Tropic.spot_intro qq8 qq31 23 qq30 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                           (Nat.pow 29 22)) (Tropic.Pack.spot (Nat.pow 29 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 24))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 24))) (Tropic.Pack.spot
                           (Nat.pow 29 22)))) (Tropic.Lin.plus _ _ _ _ _ qq147 _ qq155) 0 (@Tropic.checked qq8 qq31 _ 29 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot qq8 qq40 qq30) (HB.a_pos (Slot.I s))) :)
                      have qq158 := Tropic.Step.prod_sign qq8 (Slot.t s * Slot.ell s) qq146 qq28 qq140 false false qq144 (Classical.byContradiction qq157)
                      have qq159 := fun (qq139 : Tropic.Promo qq8 false (Slot.nu s) qq28) => Tropic.Step.promo_sign _ _ _ _ qq139 qq158
                      have qq160 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq8 qq31 21 qq28 29 rfl rfl) qq159
                      have qq161 := @Iff.mp _ (Tropic.Good qq8 true true qq29) (Tropic.Op.leSub qq8 qq28 (Slot.nu s)) (And.left (Slot.nu_bounds s))
                      have qq162 := Tropic.Lin.ofGood _ _ _ (Slot.nu s) _ _ _ (Tropic.spot_intro qq8 qq31 19 qq29 29 rfl rfl) qq161
                      have qq163 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 21)) qq160 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 19))) qq162
                      have qq164 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq8 qq31 _ _ _ (@Tropic.Lin.radd qq8 qq31 qq29 _ (@Tropic.spot_intro qq8 qq31 19 qq29 29 rfl rfl) _ _ qq138 qq28 _
                        (@Tropic.spot_intro qq8 qq31 21 qq28 29 rfl rfl) (@Tropic.Op.subRow qq8 qq28 _))) _ qq163
                      have qq166 := fun (qq137 : ¬Tropic.Good qq8 true false (Slot.nu s)) => Tropic.Lin.finish qq8 qq31 true (Slot.nu s) false (Tropic.Pack.spot (Nat.pow 29 20)) qq138 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                        (Tropic.Pack.spot (Nat.pow 29 19)) (Tropic.Pack.spot (Nat.pow 29 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 21)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 21)) (Tropic.Pack.swap (Tropic.Pack.spot
                        (Nat.pow 29 19))))) qq164 0 (@Tropic.checked qq8 qq31 _ 29 rfl rfl) qq137
                      have qq167 := Tropic.Step.prod_sign qq8 (Slot.t s) (Slot.nu s) qq25 rfl false false (Classical.byContradiction qq136) (Classical.byContradiction qq166)
                      have qq168 := fun (qq133 : Tropic.Promo qq8 false qq18 qq25) => Tropic.Step.promo_sign _ _ _ _ qq133 qq167
                      have qq169 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq8 qq31 17 qq25 29 rfl rfl) qq168
                      have qq170 := Tropic.Lin.plus _ _ _ _ _ qq132 (Tropic.Pack.spot (Nat.pow 29 17)) qq169
                      have qq171 := @Iff.mp _ (Tropic.Good qq8 true true qq27) (Tropic.Op.leSub qq8 qq26 (Slot.self s)) (@And.left _ _ (@Slot.self_bounds s))
                      have qq172 := Tropic.Lin.ofGood _ _ _ qq18 _ _ _ (Tropic.spot_intro qq8 qq31 18 qq27 29 rfl rfl) qq171
                      have qq173 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 18))) qq172 2
                      have qq194 := Tropic.checked qq8 qq31 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                        (Nat.pow 29 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))))) 29 rfl rfl
                      have qq196 := fun (qq1 : ¬Scale.Mod qq5 (tax z s)) => have qq37 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ qq36 3) _ (@Tropic.Mag.ofUnit qq8 qq31 qq35 _ (@Tropic.Mag.ofMul qq8 qq31 qq20 _
                        (@Tropic.spot_intro qq8 qq31 7 qq20 29 rfl rfl) _ _ (@Tropic.spot_intro qq8 qq31 1 _ 29 rfl rfl) qq21 _ (@Tropic.spot_intro qq8 qq31 6 qq21 29 rfl rfl) rfl (@Tropic.Step.cmp_z qq8 qq33 qq21 qq15 qq1))) :);
                        have qq70 := (Tropic.Mag.plus _ _ _ _ qq37 _ (Tropic.Mag.plus _ _ _ _ qq44 _ qq69) :); have qq74 := (fun (qq72 : Tropic.Good qq8 false false (Slot.self s)) => have qq73 := (Tropic.Step.prod_right qq8 qq20
                        (Slot.self s) qq21 rfl qq72 :); (Tropic.Step.cmp_z qq8 qq33 qq21 qq15 qq1 qq73 :) :); have qq85 := (fun (qq83 : Tropic.Good qq8 false false qq20) => have qq84 := (Tropic.Step.prod_left qq8 qq20
                        (Slot.self s) qq21 rfl qq83 :); (Tropic.Step.cmp_z qq8 qq33 qq21 qq15 qq1 qq84 :) :); have qq126 := (fun (qq6 : Tropic.Cmp qq8 qq9 (Slot.self s) qq13) => have qq76 := (fun (qq71 : Tropic.Good qq8 false false qq12) =>
                        have qq75 := (Tropic.Step.prod_right qq8 (Slot.t s) qq12 qq13 rfl qq71 :); (Tropic.Step.cmp_link _ _ _ _ qq6 qq74 qq75 :) :); have qq77 := (Tropic.Mag.ofMul _ _ _ _
                        (Tropic.spot_intro qq8 qq31 3 qq11 29 rfl rfl) _ _ qq38 _ _ (Tropic.spot_intro qq8 qq31 9 qq12 29 rfl rfl) (Tropic.Op.divRow qq8 qq11 qq30) qq76 :); have qq78 := (Tropic.Mag.plus _ _ _ _
                        (Tropic.Mag.ofUnit _ _ qq35 _ qq77) _ (@Tropic.Mag.ofUnit qq8 qq31 qq35 _ (@Tropic.Mag.ofMul qq8 qq31 _ _ qq45 qq12 _ (Tropic.spot_intro qq8 qq31 9 qq12 29 rfl rfl) qq13 _
                        (@Tropic.spot_intro qq8 qq31 0 qq13 29 rfl rfl) rfl (@Tropic.Step.cmp_link qq8 qq9 _ qq13 qq6 qq74))) :); have qq88 := (Tropic.Mag.weak _ _ _ _ _ _ qq87 _ _ (Tropic.spot_intro qq8 qq31 0 qq13 29 rfl rfl) qq6 qq74
                        (Tropic.Mag.twoMark qq8 qq35) :); have qq98 := (fun (qq95 : Tropic.Good qq8 false false qq11) => have qq96 := (Tropic.Step.prod_left qq8 qq11 ((Slot.a s)⁻¹) qq12 (Tropic.Op.divRow qq8 qq11 qq30) qq95 :);
                        have qq97 := (Tropic.Step.prod_right qq8 (Slot.t s) qq12 qq13 rfl qq96 :); (Tropic.Step.cmp_link _ _ _ _ qq6 qq74 qq97 :) :); have qq100 := (fun (qq89 : ¬Tropic.Cmp qq8 qq9 qq11 (Slot.t s)) =>
                        have qq93 := (Tropic.Lin.ofSmall _ _ false _ true _ _ qq45 qq89 :); have qq94 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))) qq93 2 :); (Tropic.Lin.finish qq8 qq31 false qq11 true
                        (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.spot_intro qq8 qq31 3 qq11 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 3)) 1) (Tropic.Pack.swap
                        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 4)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))) 2)) (Tropic.Lin.plus _ _ _ _ _ qq92 _ qq94) 0
                        (@Tropic.checked qq8 qq31 _ 29 rfl rfl) qq98 :) :); have qq101 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq8 qq31 3 qq11 29 rfl rfl) _ _ qq45 (Classical.byContradiction qq100) qq98
                        (Tropic.Mag.twoMark qq8 qq35) :); have qq112 := (fun (qq82 : Tropic.Cmp qq8 qq9 qq20 qq15) => have qq86 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq8 qq31 7 qq20 29 rfl rfl) _ _
                        (Tropic.spot_intro qq8 qq31 5 qq15 29 rfl rfl) qq82 qq85 (Tropic.Mag.twoMark qq8 qq35) :); have qq102 := (Tropic.Mag.plus _ _ _ _ qq86 _ (Tropic.Mag.plus _ _ _ _ qq88 _ qq101) :);
                        have qq103 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq8 qq31 qq35 _ qq37 _ (@Tropic.Mag.plus qq8 qq31 qq35 _ qq44 _ (Tropic.Mag.times _ _ _ _ qq49 2))) _ (Tropic.Mag.plus _ _ _ _ qq78 _ qq102) :);
                        have qq104 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq8 qq31 5 qq15 29 rfl rfl) _ _ (Tropic.spot_intro qq8 qq31 6 qq21 29 rfl rfl) qq1 qq17 _ qq103 (@Tropic.checked qq8 qq31 _ 29 rfl rfl) :);
                        (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq104 qq110) :) :); have qq113 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro qq8 qq31 5 qq15 29 rfl rfl) qq112 :);
                        have qq114 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))) qq113 2 :); have qq119 := (fun (qq79 : ¬Tropic.Cmp qq8 qq9 qq20 qq19) =>
                        have qq115 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro qq8 qq31 12 qq19 29 rfl rfl) qq79 :); have qq116 := (Tropic.Lin.plus _ _ _ _ _ qq114 (Tropic.Pack.swap (Tropic.Pack.spot
                        (Nat.pow 29 12))) qq115 :); have qq117 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false qq20 _ qq81) _ qq116 :); (Tropic.Lin.finish qq8 qq31 false qq20 true (Tropic.Pack.spot (Nat.pow 29 7))
                        (Tropic.spot_intro qq8 qq31 7 qq20 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                        (Tropic.Pack.spot (Nat.pow 29 5)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.spot (Nat.pow 29 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7)))))
                        (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))))) qq117 0 (@Tropic.checked qq8 qq31 _ 29 rfl rfl) qq85 :) :);
                        have qq120 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq8 qq31 7 qq20 29 rfl rfl) _ _ (Tropic.spot_intro qq8 qq31 12 qq19 29 rfl rfl) (Classical.byContradiction qq119) qq85 (Tropic.Mag.twoMark qq8 qq35) :);
                        have qq121 := (Tropic.Mag.plus _ _ _ _ qq120 _ (Tropic.Mag.plus _ _ _ _ qq88 _ qq101) :); have qq122 := (Tropic.Mag.plus _ _ _ _ qq70 _ (Tropic.Mag.plus _ _ _ _ qq78 _ qq121) :);
                        have qq124 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq8 qq31 5 qq15 29 rfl rfl) _ _ (Tropic.spot_intro qq8 qq31 6 qq21 29 rfl rfl) qq1 qq17 _ qq122 qq123 :); (Tropic.Mag.finish _ _
                        (Tropic.Mag.joinOut _ _ _ _ qq124 qq110) :) :); have qq179 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro qq8 qq31 0 qq13 29 rfl rfl) qq126 :); have qq184 := (fun (qq178 : ¬Tropic.Cmp qq8 qq9
                        (Slot.self s) qq18) => have qq180 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro qq8 qq31 2 qq18 29 rfl rfl) qq178 :); have qq181 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                        (Nat.pow 29 0))) qq179 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))) qq180 :); have qq182 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq8 qq31 _ _ _ (@Tropic.Lin.radd qq8 qq31 qq18 _
                        (Tropic.spot_intro qq8 qq31 2 qq18 29 rfl rfl) qq13 _ (Tropic.spot_intro qq8 qq31 0 qq13 29 rfl rfl) _ _ qq87 (@Tropic.Op.subRow qq8 _ qq13))) _ qq181 :); (Tropic.Lin.finish qq8 qq31 false (Slot.self s) true
                        (Tropic.Pack.spot (Nat.pow 29 1)) qq87 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1))))
                        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) qq182 0 (@Tropic.checked qq8 qq31 _ 29 rfl rfl) qq74 :) :); have qq187 := (fun
                        (qq177 : Tropic.Good qq8 true false qq18) => have qq185 := (Tropic.Step.sign_zero _ _ qq177 (@Iff.mp _ _ (@Tropic.Op.leSub qq8 _ qq13) (@And.right _ _ (@Slot.self_bounds s))) :); (Tropic.Step.cmp_link _ _ _ _
                        (Classical.byContradiction qq184) qq74 qq185 :) :); have qq189 := (fun (qq127 : ¬Tropic.Promo qq8 true qq18 qq13) => have qq174 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                        (Tropic.spot_intro qq8 qq31 0 qq13 29 rfl rfl) qq127 :); have qq175 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))) qq174 2 :); have qq176 := (Tropic.Lin.plus _ _ _ _ _ qq170 _
                        (Tropic.Lin.plus _ _ _ _ _ qq173 _ qq175) :); (Tropic.Lin.finish qq8 qq31 true qq18 false (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.spot_intro qq8 qq31 2 qq18 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 16)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 17)) 1))) (Tropic.Pack.plus (Tropic.Pack.times
                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 18)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 16)))) 2) (Tropic.Pack.times (Tropic.Pack.plus
                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) 2))) (Tropic.Pack.spot (Nat.pow 29 17))) (Tropic.Pack.plus
                        (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 18))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))) 2))) qq176 1 (@Tropic.checked qq8 qq31 _ 29 rfl rfl) qq187 :) :);
                        have qq190 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq189) :); have qq191 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq184) qq74 :);
                        have qq192 := (Tropic.Mag.weak _ _ _ _ _ _ qq87 _ _ (Tropic.spot_intro qq8 qq31 2 qq18 29 rfl rfl) (Classical.byContradiction qq184) qq74 (Tropic.Mag.rootMark qq8 qq9) :); have qq193 := (Tropic.Mag.weak _ _ _ qq9 _ _
                        (Tropic.spot_intro qq8 qq31 2 qq18 29 rfl rfl) _ _ (Tropic.spot_intro qq8 qq31 0 qq13 29 rfl rfl) qq190 qq191 (Tropic.Mag.rootMark qq8 qq9) :); have qq195 := (Tropic.Mag.forceOut _ _ _ _ _ _
                        (Tropic.spot_intro qq8 qq31 0 qq13 29 rfl rfl) _ _ qq87 qq126 (Tropic.Step.cmp_link _ qq9 _ _ qq190 qq191) _ (Tropic.Mag.plus _ _ _ _ qq192 _ qq193) qq194 :); (Tropic.Mag.finish _ _ qq195 :)
                      exact Classical.byContradiction qq196)) ((z.slot_shrink ls x hp hm p').rack n)
    (z.slot_shrink ls x hn hq q') (fun v hv =>
      ⟨_,spec_stripe (fun j => z.slot_spec_br ls hv _ _ (hm _ hv) (hn _ hv) (hc j) (route j v hv))⟩)

end Station
end OAI.NumberTheory.RankCircuits.Square
