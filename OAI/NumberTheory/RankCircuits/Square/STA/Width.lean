-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.STA.Paint
public import OAI.NumberTheory.RankCircuits.Square.WC.Budget

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj Yard Curve Curve.Bundle

set_option synthInstance.maxSize 4096

open scoped CastFees
namespace Curve.Bundle

variable {z : Station}
  {X Y : z.C.Obj} {X' Y' : HPrime → z.H.Obj}
  {a : z.curve.Bundle X X'}

theorem Arrow.bill {b : z.curve.Bundle Y Y'} {f g} (h : a.Arrow b f g) :
    a.Budget z.u b f 0 :=
  h.budget (by (set_option backward.isDefEq.respectTransparency false in
                let q2 := z.toSettings
                let q3 := q2.u
                have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                let q6 := Tropic.Step.one q5
                have q7 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v (Settings.roof q2).h) (Scale.v q2.G) q6) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))
                have q8 := Tropic.Step.cmp_link q5 (Scale.v q2.sharp) (Scale.v q2.G) q6 (@And.right _ _ (@Settings.on_sharp q2)) (Tropic.Step.cmp_z _ _ _ _ q7)
                have q9 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v ⊥) (Scale.v q3) q6) (@Iff.refl _) (@And.left _ _ (@Settings.gaps q2))
                have q10 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Scale.v q3) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Scale.v q3)) fun h => q2.bar) }) 1
                  (Scale.v q3) 7 rfl rfl
                have q11 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Scale.v q3) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Scale.v q3)) fun h => q2.bar) }) 2
                  (Tropic.Step.cost q5 (Scale.v q3)) 7 rfl rfl
                have q12 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Scale.v (Settings.roof q2).r) (Scale.v q3))
                have q13 := Tropic.Mag.weak _ _ _ (Tropic.Step.two q5) _ _ q10 _ _ q11 (Tropic.Step.cost_lb q5 (Scale.v q3)) (Tropic.Step.cmp_z _ _ _ _ q9) q12
                have q14 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ (@Tropic.Mag.rootMark q5 _))) _ q13
                have q15 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q6 7 rfl rfl))) _ q14
                have q16 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Scale.v q3) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Scale.v q3)) fun h => q2.bar) }) 0 q6 7 rfl rfl
                have q17 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Scale.v q3) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Scale.v q3)) fun h => q2.bar) }) (Tropic.Pack.plus
                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                  (Nat.pow 7 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))))) 7 rfl rfl
                have q19 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q3) q2.bar q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                have q20 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                have q21 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Scale.v q3) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Scale.v q3)) fun h => q2.bar) }) 3 q2.bar 7 rfl rfl
                have q22 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Scale.v (Settings.roof q2).r) (Scale.v q3))
                have q23 := Tropic.Mag.weak _ _ _ _ _ _ q21 _ _ q16 (And.left q20) (Tropic.Step.cmp_z _ _ _ _ q19) (Tropic.Mag.leftMark _ _ _ _ q22)
                have q24 := Tropic.Mag.forceOut _ _ _ _ _ _ q16 _ _ (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl) q19 q8 _ q23 (@Tropic.checked q5 _ _ 7 rfl rfl)
                have q26 := fun (q1 : ¬q3 ≤ (Settings.roof q2).r) => have q18 := (Tropic.Mag.forceOut _ _ _ _ _ _ q16 _ _ q10 q1 q8 _ q15 q17 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q18 q24) :)
                exact Classical.byContradiction q26))

theorem Shrink.bill {b : z.curve.Bundle X Y'} {i} (h : a.Shrink b i) :
    b.Budget z.u a (Hom.id _) 0 :=
  h.budget (by (set_option backward.isDefEq.respectTransparency false in
                let q2 := z.toSettings
                let q3 := q2.u
                have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                let q6 := Tropic.Step.one q5
                have q7 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v (Settings.roof q2).h) (Scale.v q2.G) q6) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))
                have q8 := Tropic.Step.cmp_link q5 (Scale.v q2.sharp) (Scale.v q2.G) q6 (@And.right _ _ (@Settings.on_sharp q2)) (Tropic.Step.cmp_z _ _ _ _ q7)
                have q9 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v ⊥) (Scale.v q3) q6) (@Iff.refl _) (@And.left _ _ (@Settings.gaps q2))
                have q10 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Scale.v q3) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Scale.v q3)) fun h => q2.bar) }) 1
                  (Scale.v q3) 7 rfl rfl
                have q11 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Scale.v q3) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Scale.v q3)) fun h => q2.bar) }) 2
                  (Tropic.Step.cost q5 (Scale.v q3)) 7 rfl rfl
                have q12 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Scale.v (Settings.roof q2).r) (Scale.v q3))
                have q13 := Tropic.Mag.weak _ _ _ (Tropic.Step.two q5) _ _ q10 _ _ q11 (Tropic.Step.cost_lb q5 (Scale.v q3)) (Tropic.Step.cmp_z _ _ _ _ q9) q12
                have q14 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ (@Tropic.Mag.rootMark q5 _))) _ q13
                have q15 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q6 7 rfl rfl))) _ q14
                have q16 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Scale.v q3) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Scale.v q3)) fun h => q2.bar) }) 0 q6 7 rfl rfl
                have q17 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Scale.v q3) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Scale.v q3)) fun h => q2.bar) }) (Tropic.Pack.plus
                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                  (Nat.pow 7 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))))) 7 rfl rfl
                have q19 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q3) q2.bar q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                have q20 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                have q21 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Scale.v q3) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Scale.v q3)) fun h => q2.bar) }) 3 q2.bar 7 rfl rfl
                have q22 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Scale.v (Settings.roof q2).r) (Scale.v q3))
                have q23 := Tropic.Mag.weak _ _ _ _ _ _ q21 _ _ q16 (And.left q20) (Tropic.Step.cmp_z _ _ _ _ q19) (Tropic.Mag.leftMark _ _ _ _ q22)
                have q24 := Tropic.Mag.forceOut _ _ _ _ _ _ q16 _ _ (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl) q19 q8 _ q23 (@Tropic.checked q5 _ _ 7 rfl rfl)
                have q26 := fun (q1 : ¬q3 ≤ (Settings.roof q2).r) => have q18 := (Tropic.Mag.forceOut _ _ _ _ _ _ q16 _ _ q10 q1 q8 _ q15 q17 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q18 q24) :)
                exact Classical.byContradiction q26))

end Curve.Bundle

namespace Station
open Params Chassis Sheets Plates Trial Factory

variable (z : Station)
  {s t : Slot} {x y : ℝˢ} {p : HPrime} {M N : Swatch}

open Terrace

theorem slot_arrow_id (hs : z.Live s) (hx : z.u.Mod x) (hy : z.u.Mod y)
    (hm : z.Worn M) (h : x ≤ₐ[z.sharp.v] y) :
    (z.slot s x M).Arrow (z.slot s y M) (Hom.id _) (fun _ => Hom.id _) := by
  rw [z.slot_eq hs,z.slot_eq hs]
  refine Ticket.ascend _ _ le_rfl ?_ hm
  rw [widen_at z s hx,widen_at z s hy]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := z.toParams
   let q3 := q2.toSettings
   let q4 := Scale.v q3.sharp
   let q5 := fare q2 q3.q (hnatCast (offset z s))
   let q6 := q5 + x + (q5 - q5)
   let q7 := q5 + y
   let q8 := q6 - q7
   let q9 := max q8 0
   have q10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q11 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q10 }
   let q12 := Tropic.Op.sub q11 q9 (Tropic.Step.zero q11)
   let q13 := Tropic.Step.one q11
   let q14 : (Tropic.Basis q11) := { base := 33, env := Tropic.fork q11 7 (Tropic.fork q11 3 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => q12) fun h => Tropic.Step.zero q11) (Tropic.fork q11 2 (fun h => q9) fun h => hintCast (hnatCast
                                       (offset z s)) * HPrime.log q3.q / hnatCast q3.n)) (Tropic.fork q11 5 (Tropic.fork q11 4 (fun h => x) fun h => q5 + x) (Tropic.fork q11 6 (fun h => q5 - q5) fun h => q6))) (Tropic.fork q11 11
     (Tropic.fork q11 9 (Tropic.fork q11 8 (fun h => y) fun h => q7) (Tropic.fork q11 10 (fun h => q8) fun h => Tropic.Op.sub q11 q9 q8)) (Tropic.fork q11 13 (Tropic.fork q11 12 (fun h => x - y) fun h => Tropic.Op.sub q11 (max (x - y) 0)
     (x - y)) (Tropic.fork q11 14 (fun h => max (x - y) 0) fun h => q13))) }
   have q15 := Tropic.spot_intro q11 q14 1 (Tropic.Step.zero q11) 33 rfl rfl
   have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q14 0 q12 33 rfl rfl) _ _ q15 _ _ (Tropic.spot_intro q11 q14 2 q9 33 rfl rfl) (Tropic.Op.subRow q11 q9 (Tropic.Step.zero q11))
   have q17 := Tropic.Lin.ofZero _ _ false q9 _ (Tropic.Lin.rzNeg _ _ _ q16)
   let q19 := Tropic.Step.two q11
   have q20 := Tropic.spot_intro q11 q14 14 (max (x - y) 0) 33 rfl rfl
   have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q11 q14 _ _ (@Tropic.spot_intro q11 q14 3 _ 33 rfl rfl) x _ (@Tropic.spot_intro q11 q14 4 x 33 rfl rfl) _ _ (@Tropic.spot_intro q11 q14 5 _ 33 rfl rfl) rfl) _
     (@Tropic.Lin.rzNeg q11 q14 _ (@Tropic.Lin.radd q11 q14 _ _ (@Tropic.spot_intro q11 q14 6 _ 33 rfl rfl) _ _ (@Tropic.spot_intro q11 q14 3 _ 33 rfl rfl) _ _ (@Tropic.spot_intro q11 q14 3 _ 33 rfl rfl) (@Tropic.Op.subRow q11 _ _)))
   have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q11 q14 _ _ (@Tropic.spot_intro q11 q14 5 _ 33 rfl rfl) _ _ (@Tropic.spot_intro q11 q14 6 _ 33 rfl rfl) q6 _ (@Tropic.spot_intro q11 q14 7 q6 33 rfl rfl) rfl) _
     (@Tropic.Lin.rzNeg q11 q14 _ (@Tropic.Lin.radd q11 q14 _ _ (@Tropic.spot_intro q11 q14 3 _ 33 rfl rfl) y _ (@Tropic.spot_intro q11 q14 8 y 33 rfl rfl) q7 _ (@Tropic.spot_intro q11 q14 9 q7 33 rfl rfl) rfl))
   have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q14 _ (@Tropic.Lin.radd q11 q14 q8 _ (@Tropic.spot_intro q11 q14 10 q8 33 rfl rfl) q7 _ (@Tropic.spot_intro q11 q14 9 q7 33 rfl rfl) q6 _
     (@Tropic.spot_intro q11 q14 7 q6 33 rfl rfl) (@Tropic.Op.subRow q11 q6 q7))) _ (@Tropic.Lin.radd q11 q14 _ _ (@Tropic.spot_intro q11 q14 11 _ 33 rfl rfl) q8 _ (@Tropic.spot_intro q11 q14 10 q8 33 rfl rfl) q9 _
     (Tropic.spot_intro q11 q14 2 q9 33 rfl rfl) (@Tropic.Op.subRow q11 q9 q8))
   have q25 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q14 12 (x - y) 33 rfl rfl) _ _ (Tropic.spot_intro q11 q14 8 y 33 rfl rfl) _ _ (Tropic.spot_intro q11 q14 4 x 33 rfl rfl) (Tropic.Op.subRow q11 x y)
   have q26 := Tropic.Lin.rzPlus _ _ _ q25 _ (@Tropic.Lin.rzNeg q11 q14 _ (@Tropic.Lin.radd q11 q14 _ _ (@Tropic.spot_intro q11 q14 13 _ 33 rfl rfl) _ _ (Tropic.spot_intro q11 q14 12 (x - y) 33 rfl rfl) _ _ q20 (@Tropic.Op.subRow q11 _ _)))
   have q27 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q16) _ q26
   have q28 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q22 _ q23) _ (Tropic.Lin.rzPlus _ _ _ q24 _ q27)
   have q29 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q11)
   have q30 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ q15 (Tropic.Step.of_zero _ _ false q29)
   have q31 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q28) (Tropic.Pack.spot (Nat.pow 33 1)) q30
   have q35 := @Iff.mp _ (¬Tropic.Cmp q11 (Scale.v (Params.d q2)) q3.bar q13) (@Iff.refl _) (@And.right _ _ (@gaps_d q2))
   have q36 := Tropic.Step.cmp_link q11 (Scale.v q3.r) q3.bar q13 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q35)
   have q42 := Tropic.Op.maxX q11 (x - y) (Tropic.Step.zero q11)
   have q43 := Tropic.Lin.ofGood _ _ true q12 false _ _ (@Tropic.spot_intro q11 q14 13 _ 33 rfl rfl) q42
   have q60 := fun (q1 : ¬AlmostLE q4 q6 q7) => have q34 := (fun (q33 : ¬Tropic.Cmp q11 q4 q13 q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q33) :); have q37 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) q36 :);
     have q53 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q14 15 q13 33 rfl rfl) _ _ (Tropic.spot_intro q11 q14 2 q9 33 rfl rfl) (Classical.byContradiction q34) q36 (Tropic.Mag.rootMark q11 q4) :); have q56 := (fun
     (q18 : Tropic.Cmp q11 q19 q9 q12) => have q39 := (fun (q32 : ¬Tropic.Good q11 false false (Tropic.Op.sub q11 q9 q8)) => have q38 := (Tropic.Op.maxComp q11 q8 (Tropic.Step.zero q11) q32 :);
     (Tropic.Step.cmp_link _ _ _ _ q18 q37 q38 :) :); have q40 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q39) :); have q41 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _ (@Tropic.spot_intro q11 q14 11 _ 33 rfl rfl) q40 :);
     have q48 := (fun (q46 : Tropic.Good q11 true true q12) => have q47 := (Tropic.Step.sign_zero _ q12 (Tropic.Op.maxY q11 q8 (Tropic.Step.zero q11)) q46 :); (Tropic.Step.cmp_link _ _ _ _ q18 q37 q47 :) :); have q50 := (fun
     (q21 : ¬Tropic.Promo q11 true q12 (max (x - y) 0)) => have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q20 q21) (Tropic.Pack.spot (Nat.pow 33 13)) q43 :);
     have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 11))) q41 _ q44 :); (Tropic.Lin.finish q11 q14 true q12 true (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.spot_intro q11 q14 0 q12 33 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 33 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot (Nat.pow 33 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.Pack.spot (Nat.pow 33 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3))
     (Tropic.Pack.spot (Nat.pow 33 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 10)) (Tropic.Pack.spot
     (Nat.pow 33 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.Pack.spot (Nat.pow 33 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 13))
     (Tropic.Pack.spot (Nat.pow 33 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14))))))))) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 11))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14))) (Tropic.Pack.spot (Nat.pow 33 13))))) (Tropic.Lin.plus _ _ _ _ _ q31 _ q45) 0 (@Tropic.checked q11 q14 _ 33 rfl rfl) q48 :) :); have q51 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q50) :); have q52 := (Tropic.Step.cmp_link _ q19 _ _ q51 (Tropic.Step.cmp_link _ _ _ _ q18 q37) :); have q54 := (Tropic.Mag.plus _ _ _ _ q53 _ (@Tropic.Mag.plus q11 q14 q4 _
     (@Tropic.Mag.weak q11 q14 q4 q19 q9 _ (Tropic.spot_intro q11 q14 2 q9 33 rfl rfl) q12 _ (Tropic.spot_intro q11 q14 0 q12 33 rfl rfl) q18 q37 (@Tropic.Mag.twoMark q11 q4)) _ (@Tropic.Mag.weak q11 q14 q4 q19 q12 _
     (Tropic.spot_intro q11 q14 0 q12 33 rfl rfl) _ _ q20 q51 (Tropic.Step.cmp_link _ _ _ _ q18 q37) (@Tropic.Mag.twoMark q11 q4))) :); have q55 := (Tropic.Mag.forceOut _ _ _ _ _ _ q20 _ _ (Tropic.spot_intro q11 q14 15 q13 33 rfl rfl)
     (@Iff.mp _ _ (@Iff.refl _) h) q52 _ q54 (@Tropic.checked q11 q14 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q55 :) :); have q57 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q11 q14 0 q12 33 rfl rfl) q56 :);
     have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Lin.ofGood _ _ false q9 false _ _ q15 rfl) (Tropic.Pack.spot (Nat.pow 33 0)) q57 :);
     (Tropic.Lin.finish q11 q14 false q9 false (Tropic.Pack.spot (Nat.pow 33 2)) (@Tropic.spot_intro _ _ 2 _ 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0))
        (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Pack.spot (Nat.pow 33 0)))) (Tropic.Lin.plus _ _ _ _ _ q17 _ q58) 0
        (@Tropic.checked q11 q14 _ 33 rfl rfl) q37 :)
   exact Classical.byContradiction q60)

theorem slot_price_width (hs : z.Live s) (hx : z.u.Mod x) (hy : z.u.Mod y)
    (hm : z.Worn M) :
    (z.slot s x M).Budget z.u (z.slot s y M) (Hom.id _) (max 0 (x-y) * s.nu) := by
  rcases le_total x y with h|h
  · exact (z.slot_arrow_id hs hx hy hm (by (set_option backward.isDefEq.respectTransparency false in
                                            let q2 := z.toSettings
                                            let q3 := Scale.v q2.sharp
                                            have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                            let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                            let q7 := Tropic.Step.two q6
                                            let q8 := x - y
                                            let q9 := max q8 0
                                            let q10 := Tropic.Op.sub q6 q9 q8
                                            let q11 : (Tropic.Basis q6) := { base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q10) fun h => q8) (Tropic.fork q6 2 (fun h => q9) (Tropic.fork q6 3 (fun h => Tropic.Op.sub q6 q9
                                              (Tropic.Step.zero q6)) fun h => Tropic.Step.zero q6)) }
                                            have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q11 0 q10 11 rfl rfl) _ _ (Tropic.spot_intro q6 q11 1 q8 11 rfl rfl) _ _ (Tropic.spot_intro q6 q11 2 q9 11 rfl rfl)
                                              (Tropic.Op.subRow q6 q9 q8)
                                            have q13 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q6 q11 _ _ (@Tropic.spot_intro q6 q11 3 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q6 q11 4 _ 11 rfl rfl) q9 _
                                              (Tropic.spot_intro q6 q11 2 q9 11 rfl rfl) (@Tropic.Op.subRow q6 q9 _))
                                            have q14 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q12 _ q13)
                                            have q15 := Tropic.spot_intro q6 q11 4 (Tropic.Step.zero q6) 11 rfl rfl
                                            have q16 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q6)
                                            have q17 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ q15 (Tropic.Step.of_zero _ _ false q16)
                                            have q18 := Tropic.Lin.plus _ _ _ _ _ q14 (Tropic.Pack.spot (Nat.pow 11 4)) q17
                                            have q20 := Tropic.Lin.ofGood _ _ true q8 false _ _ (@Tropic.spot_intro q6 q11 3 _ 11 rfl rfl) (Tropic.Op.maxY q6 q8 (Tropic.Step.zero q6))
                                            let q27 := Tropic.Step.one q6
                                            have q29 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v (Params.d z.toParams)) q2.bar q27) (@Iff.refl _) (@And.right _ _ (@gaps_d _))
                                            have q30 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q2.bar q27 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q29)
                                            have q53 := fun (q1 : ¬AlmostLE q3 x y) => have q28 := (fun (q26 : ¬Tropic.Cmp q6 q3 q27 q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q26) :); have q31 := (Tropic.Step.cmp_link _ _ _ _
                                              (Classical.byContradiction q28) q30 :); have q38 := (fun (q32 : ¬Tropic.Good q6 false false q10) => have q33 := (Tropic.Op.maxComp q6 q8 (Tropic.Step.zero q6) q32 :);
                                              have q34 := (Tropic.Lin.ofGood _ _ false q9 true _ _ (@Tropic.spot_intro q6 q11 3 _ 11 rfl rfl) q33 :); have q35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))
                                              (Tropic.Lin.ofGood _ _ false q9 true _ _ q15 rfl) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q34 :); have q36 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q11 _ q9 _
                                              (@Tropic.Lin.radd q6 q11 _ _ (@Tropic.spot_intro q6 q11 3 _ 11 rfl rfl) _ _ q15 q9 _ (Tropic.spot_intro q6 q11 2 q9 11 rfl rfl) (@Tropic.Op.subRow q6 q9 _))) _ q35 :);
                                              (Tropic.Lin.finish q6 q11 false q9 true (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q6 q11 2 q9 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                              (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap
                                              (Tropic.Pack.spot (Nat.pow 11 3))))) q36 0 (@Tropic.checked q6 q11 _ 11 rfl rfl) q31 :) :); have q40 := (fun (q25 : Tropic.Cmp q6 q7 q9 q10) => Tropic.Step.cmp_link _ _ _ _ q25 q31
                                              (Classical.byContradiction q38) :); have q41 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q11 0 q10 11 rfl rfl) q40 :); have q45 := (fun (q23 : ¬Tropic.Cmp q6 q7 q9 q8) =>
                                              have q24 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q11 1 q8 11 rfl rfl) q23 :); have q42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 11 1))) q24 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q41 :); have q43 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q11 _ q9 _ q12) _ q42 :);
                                              (Tropic.Lin.finish _ _ _ _ true _ (Tropic.spot_intro q6 q11 2 q9 11 rfl rfl) _ q43 0 (@Tropic.checked q6 q11 _ 11 rfl rfl) q31 :) :); have q48 := (fun (q22 : Tropic.Good q6 true false q8) =>
                                              have q46 := (Tropic.Step.sign_zero _ _ q22 (@Iff.mp _ _ (@Tropic.Op.leSub q6 x y) h) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q45) q31 q46 :) :); have q50 := (fun
                                              (q4 : ¬Tropic.Cmp q6 q7 q8 q10) => have q19 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q11 0 q10 11 rfl rfl) q4 :); have q21 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                              (Tropic.Pack.spot (Nat.pow 11 0))) q19 (Tropic.Pack.spot (Nat.pow 11 3)) q20 :); (Tropic.Lin.finish q6 q11 true q8 false (Tropic.Pack.spot (Nat.pow 11 1))
                                              (@Tropic.spot_intro q6 _ 1 q8 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot
                                              (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4)))
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.spot
                                              (Nat.pow 11 3)))) (Tropic.Lin.plus _ _ _ _ _ q18 _ q21) 0 (@Tropic.checked q6 q11 _ 11 rfl rfl) q48 :) :); have q51 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q45) q31 :);
                                              (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q50) q51 (Classical.byContradiction q38) :)
                                            exact Classical.byContradiction q53))).bill.relax (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                   let q2 := z.toSettings
                                                                                                   let q3 := Scale.v q2.u
                                                                                                   let q4 := x - y
                                                                                                   let q5 := max 0 q4
                                                                                                   let q6 := q5 * Slot.nu s
                                                                                                   have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                   let q9 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                                                                                                   let q10 := Tropic.Step.two q9
                                                                                                   let q11 := Tropic.Op.sub q9 q5 q4
                                                                                                   let q12 := Tropic.Step.zero q9
                                                                                                   let q13 := 0 - q6
                                                                                                   let q14 := max q13 0
                                                                                                   let q15 := Tropic.Op.sub q9 q14 q13
                                                                                                   let q16 : (Tropic.Basis q9) := { base := 11, env := Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => Tropic.Op.sub q9 q5 q12)
                                                                                                                                      fun h => q12) (Tropic.fork q9 2 (fun h => q5) (Tropic.fork q9 3 (fun h => q11) fun h => q4)))
                                                                                                                                      (Tropic.fork q9 6 (Tropic.fork q9 5 (fun h => q13) fun h => q6) (Tropic.fork q9 7 (fun h => q15)
                                                                                                     (Tropic.fork q9 8 (fun h => q14) fun h => Tropic.Op.sub q9 q14 q12))) }
                                                                                                   have q17 := Tropic.spot_intro q9 q16 0 (Tropic.Op.sub q9 q5 q12) 11 rfl rfl
                                                                                                   have q18 := Tropic.Lin.radd _ _ _ _ q17 _ _ (Tropic.spot_intro q9 q16 1 q12 11 rfl rfl) _ _ (Tropic.spot_intro q9 q16 2 q5 11 rfl rfl)
                                                                                                     (Tropic.Op.subRow q9 q5 q12)
                                                                                                   have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q16 3 q11 11 rfl rfl) _ _ (Tropic.spot_intro q9 q16 4 q4 11 rfl rfl) _ _
                                                                                                     (Tropic.spot_intro q9 q16 2 q5 11 rfl rfl) (Tropic.Op.subRow q9 q5 q4)
                                                                                                   have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q18) _ q19
                                                                                                   have q21 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q12)
                                                                                                   have q22 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ (Tropic.spot_intro q9 q16 1 q12 11 rfl rfl) q21
                                                                                                   have q23 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q20) (Tropic.Pack.spot (Nat.pow 11 1)) q22
                                                                                                   have q25 := Tropic.Lin.ofGood _ _ true q4 false _ _ q17 (Tropic.Op.maxX q9 q12 q4)
                                                                                                   have q33 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q16 7 q15 11 rfl rfl) _ _ (Tropic.spot_intro q9 q16 5 q13 11 rfl rfl) _ _
                                                                                                     (Tropic.spot_intro q9 q16 8 q14 11 rfl rfl) (Tropic.Op.subRow q9 q14 q13)
                                                                                                   have q34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q16 _ (@Tropic.Lin.radd q9 q16 q13 _
                                                                                                     (@Tropic.spot_intro q9 q16 5 q13 11 rfl rfl) q6 _ (@Tropic.spot_intro q9 q16 6 q6 11 rfl rfl) q12 _
                                                                                                     (Tropic.spot_intro q9 q16 1 q12 11 rfl rfl) (@Tropic.Op.subRow q9 q12 q6))) _ q33
                                                                                                   have q35 := Tropic.Lin.ofGood _ _ false q14 true _ _ (Tropic.spot_intro q9 q16 1 q12 11 rfl rfl) rfl
                                                                                                   have q36 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q14 _ q34) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) q35
                                                                                                   let q40 := Tropic.Step.one q9
                                                                                                   have q42 := @Iff.mp _ (¬Tropic.Cmp q9 q10 (Scale.v q2.G) q40) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q2))
                                                                                                   have q43 := Tropic.Step.cmp_link q9 (Scale.v q2.sharp) (Scale.v q2.G) q40 (@And.right _ _ (@Settings.on_sharp q2))
                                                                                                     (Tropic.Step.cmp_z _ _ _ _ q42)
                                                                                                   have q46 := Tropic.Lin.ofZero _ _ false q14 _ (@Tropic.Lin.rzNeg q9 q16 _ (@Tropic.Lin.radd q9 q16 _ _
                                                                                                     (@Tropic.spot_intro q9 q16 9 _ 11 rfl rfl) q12 _ (Tropic.spot_intro q9 q16 1 q12 11 rfl rfl) q14 _
                                                                                                     (Tropic.spot_intro q9 q16 8 q14 11 rfl rfl) (@Tropic.Op.subRow q9 q14 q12)))
                                                                                                   have q47 := Tropic.Lin.ofGood _ _ false q14 false _ _ (Tropic.spot_intro q9 q16 1 q12 11 rfl rfl) rfl
                                                                                                   have q62 := Tropic.Lin.ofGood _ _ false q5 false _ _ (Tropic.spot_intro q9 q16 1 q12 11 rfl rfl) rfl
                                                                                                   have q65 := Tropic.checked q9 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                     (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus
                                                                                                     (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                                     (Nat.pow 11 2)) 1))) 11 rfl rfl
                                                                                                   have q82 := fun (q1 : ¬AlmostLE q3 0 q6) => have q41 := (fun (q39 : ¬Tropic.Cmp q9 q3 q40 q14) => q1 (@Iff.mpr _ _ (@Iff.refl _) q39) :);
                                                                                                     have q44 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q41) q43 :); have q51 := (fun
                                                                                                     (q45 : ¬Tropic.Good q9 false false q15) => have q48 := (Tropic.Lin.ofGood _ _ false q14 false _ _
                                                                                                     (@Tropic.spot_intro q9 q16 9 _ 11 rfl rfl) (Tropic.Op.maxComp q9 q13 q12 q45) :); have q49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                                                                     (Nat.pow 11 1)) q47 (Tropic.Pack.spot (Nat.pow 11 9)) q48 :); (Tropic.Lin.finish q9 q16 false q14 false (Tropic.Pack.spot (Nat.pow 11 8))
                                                                                                     (Tropic.spot_intro q9 q16 8 q14 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                     (Nat.pow 11 9)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))))) (Tropic.Pack.plus
                                                                                                     (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.spot (Nat.pow 11 9)))) (Tropic.Lin.plus _ _ _ _ _ q46 _ q49) 0
                                                                                                     (@Tropic.checked q9 q16 _ 11 rfl rfl) q44 :) :); have q53 := (fun (q38 : Tropic.Cmp q9 q10 q14 q15) => Tropic.Step.cmp_link _ _ _ _ q38 q44
                                                                                                     (Classical.byContradiction q51) :); have q54 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                                                                     (Tropic.spot_intro q9 q16 7 q15 11 rfl rfl) q53 :); have q57 := (fun (q32 : ¬Tropic.Cmp q9 q10 q14 q6) =>
                                                                                                     have q37 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q16 6 q6 11 rfl rfl) q32 :);
                                                                                                     have q55 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 6)) q37 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))) q54 :);
                                                                                                     (Tropic.Lin.finish q9 q16 false q14 true (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.spot_intro q9 q16 8 q14 11 rfl rfl) (Tropic.Pack.plus
                                                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5))
                                                                                                     (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                     (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8)))))
                                                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.swap
                                                                                                     (Tropic.Pack.spot (Nat.pow 11 7))))) (Tropic.Lin.plus _ _ _ _ _ q36 _ q55) 0 (@Tropic.checked q9 q16 _ 11 rfl rfl) q44 :) :);
                                                                                                     have q60 := (fun (q31 : Tropic.Good q9 false false q5) => have q58 := (Tropic.Step.prod_left q9 q5 (Slot.nu s) q6 rfl q31 :);
                                                                                                     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q57) q44 q58 :) :); have q67 := (fun (q61 : Tropic.Good q9 false false
                                                                                                     (Tropic.Op.sub q9 q5 q12)) => have q63 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 1)) q62 (Tropic.Pack.spot (Nat.pow 11 0))
                                                                                                     (@Tropic.Lin.ofGood q9 q16 _ q5 _ _ _ q17 q61) :); have q64 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q16 _ q5 _
                                                                                                     (Tropic.Lin.rzNeg _ _ _ q18)) _ q63 :); (Tropic.Lin.finish q9 q16 false q5 false (Tropic.Pack.spot (Nat.pow 11 2))
                                                                                                     (Tropic.spot_intro q9 q16 2 q5 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                     (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus
                                                                                                     (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.spot (Nat.pow 11 0)))) q64 0 q65 q60 :) :); have q69 := (fun
                                                                                                     (q30 : Tropic.Cmp q9 q10 q5 q11) => Tropic.Step.cmp_link _ _ _ _ q30 q60 (Tropic.Op.maxComp q9 q12 q4 q67) :);
                                                                                                     have q70 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q16 3 q11 11 rfl rfl) q69 :); have q74 := (fun
                                                                                                     (q28 : ¬Tropic.Cmp q9 q10 q5 q4) => have q29 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                                                     (Tropic.spot_intro q9 q16 4 q4 11 rfl rfl) q28 :); have q71 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 4)) q29
                                                                                                     (Tropic.Pack.spot (Nat.pow 11 3)) q70 :); have q72 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q16 _ q5 _
                                                                                                     (@Tropic.Lin.rzNeg q9 q16 _ q19)) _ q71 :); (Tropic.Lin.finish q9 q16 false q5 false (Tropic.Pack.spot (Nat.pow 11 2))
                                                                                                     (Tropic.spot_intro q9 q16 2 q5 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                     (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus
                                                                                                     (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 3)))) q72 0 (@Tropic.checked q9 q16 _ 11 rfl rfl) q60 :) :);
                                                                                                     have q77 := (fun (q27 : Tropic.Good q9 true false q4) => have q75 := (Tropic.Step.sign_zero _ _ q27 (@Iff.mp _ _
                                                                                                     (@Tropic.Op.leSub q9 x y) h) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q74) q60 q75 :) :); have q79 := (fun
                                                                                                     (q7 : ¬Tropic.Cmp q9 q10 q4 q11) => have q24 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q16 3 q11 11 rfl rfl) q7 :);
                                                                                                     have q26 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 0)) q25 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q24 :);
                                                                                                     (Tropic.Lin.finish q9 q16 true q4 false (Tropic.Pack.spot (Nat.pow 11 4)) (@Tropic.spot_intro q9 _ 4 q4 11 rfl rfl) (Tropic.Pack.plus
                                                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
                                                                                                     (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                     (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))
                                                                                                     (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                     (Nat.pow 11 3))))) (Tropic.Lin.plus _ _ _ _ _ q23 _ q26) 0 (@Tropic.checked q9 q16 _ 11 rfl rfl) q77 :) :);
                                                                                                     have q80 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q74) q60 :);
                                                                                                     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q79) q80 (Tropic.Op.maxComp q9 q12 q4 q67) :)
                                                                                                   exact Classical.byContradiction q82))
  refine (z.slot_arrow_id hs hy hx hm (by (set_option backward.isDefEq.respectTransparency false in
                                           let q2 := z.toSettings
                                           let q3 := Scale.v q2.sharp
                                           have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                           let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                           let q7 := Tropic.Step.two q6
                                           let q8 := y - x
                                           let q9 := max q8 0
                                           let q10 := Tropic.Op.sub q6 q9 q8
                                           let q11 : (Tropic.Basis q6) := { base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q10) fun h => q8) (Tropic.fork q6 2 (fun h => q9) (Tropic.fork q6 3 (fun h => Tropic.Op.sub q6 q9
                                             (Tropic.Step.zero q6)) fun h => Tropic.Step.zero q6)) }
                                           have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q11 0 q10 11 rfl rfl) _ _ (Tropic.spot_intro q6 q11 1 q8 11 rfl rfl) _ _ (Tropic.spot_intro q6 q11 2 q9 11 rfl rfl)
                                             (Tropic.Op.subRow q6 q9 q8)
                                           have q13 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q6 q11 _ _ (@Tropic.spot_intro q6 q11 3 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q6 q11 4 _ 11 rfl rfl) q9 _
                                             (Tropic.spot_intro q6 q11 2 q9 11 rfl rfl) (@Tropic.Op.subRow q6 q9 _))
                                           have q14 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q12 _ q13)
                                           have q15 := Tropic.spot_intro q6 q11 4 (Tropic.Step.zero q6) 11 rfl rfl
                                           have q16 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q6)
                                           have q17 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ q15 (Tropic.Step.of_zero _ _ false q16)
                                           have q18 := Tropic.Lin.plus _ _ _ _ _ q14 (Tropic.Pack.spot (Nat.pow 11 4)) q17
                                           have q20 := Tropic.Lin.ofGood _ _ true q8 false _ _ (@Tropic.spot_intro q6 q11 3 _ 11 rfl rfl) (Tropic.Op.maxY q6 q8 (Tropic.Step.zero q6))
                                           let q27 := Tropic.Step.one q6
                                           have q29 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v (Params.d z.toParams)) q2.bar q27) (@Iff.refl _) (@And.right _ _ (@gaps_d _))
                                           have q30 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q2.bar q27 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q29)
                                           have q53 := fun (q1 : ¬AlmostLE q3 y x) => have q28 := (fun (q26 : ¬Tropic.Cmp q6 q3 q27 q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q26) :); have q31 := (Tropic.Step.cmp_link _ _ _ _
                                             (Classical.byContradiction q28) q30 :); have q38 := (fun (q32 : ¬Tropic.Good q6 false false q10) => have q33 := (Tropic.Op.maxComp q6 q8 (Tropic.Step.zero q6) q32 :);
                                             have q34 := (Tropic.Lin.ofGood _ _ false q9 true _ _ (@Tropic.spot_intro q6 q11 3 _ 11 rfl rfl) q33 :); have q35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))
                                             (Tropic.Lin.ofGood _ _ false q9 true _ _ q15 rfl) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q34 :); have q36 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q11 _ q9 _
                                             (@Tropic.Lin.radd q6 q11 _ _ (@Tropic.spot_intro q6 q11 3 _ 11 rfl rfl) _ _ q15 q9 _ (Tropic.spot_intro q6 q11 2 q9 11 rfl rfl) (@Tropic.Op.subRow q6 q9 _))) _ q35 :);
                                             (Tropic.Lin.finish q6 q11 false q9 true (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q6 q11 2 q9 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                             (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap
                                             (Tropic.Pack.spot (Nat.pow 11 3))))) q36 0 (@Tropic.checked q6 q11 _ 11 rfl rfl) q31 :) :); have q40 := (fun (q25 : Tropic.Cmp q6 q7 q9 q10) => Tropic.Step.cmp_link _ _ _ _ q25 q31
                                             (Classical.byContradiction q38) :); have q41 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q11 0 q10 11 rfl rfl) q40 :); have q45 := (fun (q23 : ¬Tropic.Cmp q6 q7 q9 q8) =>
                                             have q24 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q11 1 q8 11 rfl rfl) q23 :); have q42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 11 1))) q24 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q41 :); have q43 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q11 _ q9 _ q12) _ q42 :);
                                             (Tropic.Lin.finish _ _ _ _ true _ (Tropic.spot_intro q6 q11 2 q9 11 rfl rfl) _ q43 0 (@Tropic.checked q6 q11 _ 11 rfl rfl) q31 :) :); have q48 := (fun (q22 : Tropic.Good q6 true false q8) =>
                                             have q46 := (Tropic.Step.sign_zero _ _ q22 (@Iff.mp _ _ (@Tropic.Op.leSub q6 y x) h) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q45) q31 q46 :) :); have q50 := (fun
                                             (q4 : ¬Tropic.Cmp q6 q7 q8 q10) => have q19 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q11 0 q10 11 rfl rfl) q4 :); have q21 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                             (Tropic.Pack.spot (Nat.pow 11 0))) q19 (Tropic.Pack.spot (Nat.pow 11 3)) q20 :); (Tropic.Lin.finish q6 q11 true q8 false (Tropic.Pack.spot (Nat.pow 11 1))
                                             (@Tropic.spot_intro q6 _ 1 q8 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot
                                             (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4)))
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.spot
                                             (Nat.pow 11 3)))) (Tropic.Lin.plus _ _ _ _ _ q18 _ q21) 0 (@Tropic.checked q6 q11 _ 11 rfl rfl) q48 :) :); have q51 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q45) q31 :);
                                             (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q50) q51 (Classical.byContradiction q38) :)
                                           exact Classical.byContradiction q53))).bill.reverse.relax ?_
  rw [max_eq_right (by (set_option backward.isDefEq.respectTransparency false in
                        have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                        let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                        have q4 := Tropic.spot_intro q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => x - y) fun h => y) (Tropic.fork q3 2 (fun h => x) fun h => Tropic.Op.sub q3 y x) }) 0 (x - y) 9 rfl rfl
                        have q5 := Tropic.spot_intro q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => x - y) fun h => y) (Tropic.fork q3 2 (fun h => x) fun h => Tropic.Op.sub q3 y x) }) 1 y 9 rfl rfl
                        have q6 := Tropic.spot_intro q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => x - y) fun h => y) (Tropic.fork q3 2 (fun h => x) fun h => Tropic.Op.sub q3 y x) }) 2 x 9 rfl rfl
                        have q7 := Tropic.Lin.radd _ _ _ _ q4 _ _ q5 _ _ q6 (Tropic.Op.subRow q3 x y)
                        have q8 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q3 _ 3 _ 9 rfl rfl) _ _ q6 _ _ q5 (Tropic.Op.subRow q3 y x)
                        have q9 := Tropic.Lin.ofZero _ _ true (x - y) _ (Tropic.Lin.rzPlus _ _ _ q7 _ q8)
                        have q10 := Tropic.spot_intro q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => x - y) fun h => y) (Tropic.fork q3 2 (fun h => x) fun h => Tropic.Op.sub q3 y x) }) 3
                          (Tropic.Op.sub q3 y x) 9 rfl rfl
                        have q11 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 y x)) (Tropic.Op.leSub q3 y x) h
                        have q12 := Tropic.Lin.plus _ _ _ _ _ q9 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Lin.ofGood _ _ _ (x - y) _ _ _ q10 q11)
                        have q14 := fun (q1 : ¬0 ≤ x - y) => Tropic.Lin.finish q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => x - y) fun h => y) (Tropic.fork q3 2 (fun h => x) fun h => Tropic.Op.sub q3 y x) }) true
                          (x - y) false (Tropic.Pack.spot (Nat.pow 9 0)) (@Tropic.spot_intro _ _ 0 _ 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot
                          (Nat.pow 9 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                          (Nat.pow 9 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) q12 0 (@Tropic.checked q3 _ _ 9 rfl rfl) q1
                        exact Classical.byContradiction q14)),sub_mul]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := z.toSettings
   let q3 := Scale.v q2.u
   let q4 := Roof.fast (Settings.roof q2)
   let q5 := Scale.R.val (vol (slot z s x M) q4)
   let q6 := Scale.R.val (vol (slot z s y M) q4)
   let q7 := 0 + (q5 - q6)
   have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q10 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q9 }
   let q11 := q7 - (x * Slot.nu s - y * Slot.nu s)
   let q12 := max q11 0
   let q13 := Tropic.Op.sub q10 q12 (Tropic.Step.zero q10)
   let q14 : (Tropic.Basis q10) := { base := 41, env := Tropic.fork q10 9 (Tropic.fork q10 4 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q6 - (Scale.R.val (intercept z s) + y * Slot.nu s + Scale.R.val (index z s M))) fun h =>
                                       Tropic.Step.one q10) (Tropic.fork q10 2 (fun h => q12) (Tropic.fork q10 3 (fun h => q13) fun h => q5 - q6))) (Tropic.fork q10 6 (Tropic.fork q10 5 (fun h => q6) fun h => q5) (Tropic.fork q10 7
                                       (fun h => Tropic.Step.zero q10) (Tropic.fork q10 8 (fun h => q7) fun h => x * Slot.nu s - y * Slot.nu s)))) (Tropic.fork q10 14 (Tropic.fork q10 11 (Tropic.fork q10 10 (fun h => y * Slot.nu s) fun h =>
     x * Slot.nu s) (Tropic.fork q10 12 (fun h => q11) (Tropic.fork q10 13 (fun h => Tropic.Op.sub q10 q12 q11) fun h => Scale.R.val (intercept z s)))) (Tropic.fork q10 17 (Tropic.fork q10 15 (fun h => Scale.R.val
     (intercept z s) + x * Slot.nu s) (Tropic.fork q10 16 (fun h => Scale.R.val (index z s M)) fun h => Scale.R.val (intercept z s) + x * Slot.nu s + Scale.R.val (index z s M))) (Tropic.fork q10 18 (fun h => q5 - (Scale.R.val
     (intercept z s) + x * Slot.nu s + Scale.R.val (index z s M))) (Tropic.fork q10 19 (fun h => Scale.R.val (intercept z s) + y * Slot.nu s) fun h => Scale.R.val (intercept z s) + y * Slot.nu s + Scale.R.val (index z s M))))) }
   have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q14 4 (q5 - q6) 41 rfl rfl) _ _ (Tropic.spot_intro q10 q14 5 q6 41 rfl rfl) _ _ (Tropic.spot_intro q10 q14 6 q5 41 rfl rfl) (Tropic.Op.subRow q10 q5 q6)
   have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q10 q14 _ _ (@Tropic.spot_intro q10 q14 7 _ 41 rfl rfl) _ _ (Tropic.spot_intro q10 q14 4 (q5 - q6) 41 rfl rfl) q7 _ (@Tropic.spot_intro q10 q14 8 q7 41 rfl rfl) rfl) _
     (@Tropic.Lin.radd q10 q14 _ _ (@Tropic.spot_intro q10 q14 9 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q10 q14 10 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q10 q14 11 _ 41 rfl rfl) (@Tropic.Op.subRow q10 _ _))
   have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q15) _ q16
   have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q10 q14 _ _ (@Tropic.spot_intro q10 q14 13 _ 41 rfl rfl) q11 _ (@Tropic.spot_intro q10 q14 12 q11 41 rfl rfl) q12 _ (@Tropic.spot_intro q10 q14 2 q12 41 rfl rfl)
     (@Tropic.Op.subRow q10 q12 q11)) _ (@Tropic.Lin.rzNeg q10 q14 _ (@Tropic.Lin.radd q10 q14 q13 _ (@Tropic.spot_intro q10 q14 3 q13 41 rfl rfl) _ _ (@Tropic.spot_intro q10 q14 7 _ 41 rfl rfl) q12 _
     (@Tropic.spot_intro q10 q14 2 q12 41 rfl rfl) (@Tropic.Op.subRow q10 q12 _)))
   have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q14 _ (@Tropic.Lin.radd q10 q14 q11 _ (@Tropic.spot_intro q10 q14 12 q11 41 rfl rfl) _ _ (@Tropic.spot_intro q10 q14 9 _ 41 rfl rfl) q7 _
     (@Tropic.spot_intro q10 q14 8 q7 41 rfl rfl) (@Tropic.Op.subRow q10 q7 _))) _ q18
   have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q10 q14 _ _ (@Tropic.spot_intro q10 q14 14 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q10 q14 11 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q10 q14 15 _ 41 rfl rfl) rfl) _
     (@Tropic.Lin.rzPlus q10 q14 _ (@Tropic.Lin.radd q10 q14 _ _ (@Tropic.spot_intro q10 q14 15 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q10 q14 16 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q10 q14 17 _ 41 rfl rfl) rfl) _
     (@Tropic.Lin.radd q10 q14 _ _ (@Tropic.spot_intro q10 q14 18 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q10 q14 17 _ 41 rfl rfl) q5 _ (Tropic.spot_intro q10 q14 6 q5 41 rfl rfl) (@Tropic.Op.subRow q10 q5 _)))
   have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q14 _ (@Tropic.Lin.radd q10 q14 _ _ (@Tropic.spot_intro q10 q14 19 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q10 q14 16 _ 41 rfl rfl) _ _
     (@Tropic.spot_intro q10 q14 20 _ 41 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q10 q14 _ (@Tropic.Lin.radd q10 q14 _ _ (@Tropic.spot_intro q10 q14 0 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q10 q14 20 _ 41 rfl rfl) q6 _
     (Tropic.spot_intro q10 q14 5 q6 41 rfl rfl) (@Tropic.Op.subRow q10 q6 _)))
   have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q14 _ (@Tropic.Lin.radd q10 q14 _ _ (@Tropic.spot_intro q10 q14 14 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q10 q14 10 _ 41 rfl rfl) _ _
     (@Tropic.spot_intro q10 q14 19 _ 41 rfl rfl) rfl)) _ q21
   have q23 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q17 _ q19) _ (Tropic.Lin.rzPlus _ _ _ q20 _ q22)
   let q26 := Tropic.Step.two q10
   have q27 := Tropic.Lin.ofZero _ _ false q12 _ (@Tropic.Lin.rzNeg q10 q14 _ (@Tropic.Lin.radd q10 q14 q13 _ (@Tropic.spot_intro q10 q14 3 q13 41 rfl rfl) _ _ (@Tropic.spot_intro q10 q14 7 _ 41 rfl rfl) q12 _
     (Tropic.spot_intro q10 q14 2 q12 41 rfl rfl) (@Tropic.Op.subRow q10 q12 _)))
   have q28 := Tropic.spot_intro q10 q14 7 (Tropic.Step.zero q10) 41 rfl rfl
   have q29 := Tropic.Lin.ofGood _ _ false q12 false _ _ q28 rfl
   have q44 := Tropic.spot_intro q10 q14 1 (Tropic.Step.one q10) 41 rfl rfl
   have q60 := Tropic.spot_intro q10 q14 0 (q6 - (Scale.R.val (intercept z s) + y * Slot.nu s + Scale.R.val (index z s M))) 41 rfl rfl
   have q61 := @Iff.mp _ (¬Tropic.Cmp q10 q3 (Tropic.Step.one q10) (q6 - (Scale.R.val (intercept z s) + y * Slot.nu s + Scale.R.val (index z s M)))) (@Iff.refl _) (slot_vol _ hs hy hm)
   have q62 := Tropic.checked q10 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 3))))))) 41 rfl rfl
   have q64 := fun (q1 : ¬AlmostLE q3 q7 (x * Slot.nu s - y * Slot.nu s)) => have q33 := (fun (q32 : ¬Tropic.Cmp q10 q3 (Tropic.Step.one q10) q12) => q1 (@Iff.mpr _ _ (@Iff.refl _) q32) :); have q34 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q33) (@Tropic.Step.cmp_z q10 q3 _ _ (@Iff.mp _ _ (@Iff.refl _) (@slot_vol z s y M hs hy hm))) :); have q36 := (fun (q25 : ¬Tropic.Cmp q10 q26 q12 q13) => have q30 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q10 q14 3 q13 41 rfl rfl) q25 :); have q31 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 41 7)) q29 (Tropic.Pack.spot (Nat.pow 41 3)) q30 :); (Tropic.Lin.finish q10 q14 false q12 false (Tropic.Pack.spot
     (Nat.pow 41 2)) (Tropic.spot_intro q10 q14 2 q12 41 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 3)) (Tropic.Pack.spot (Nat.pow 41 7))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 41 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 7)) (Tropic.Pack.spot (Nat.pow 41 3)))) (Tropic.Lin.plus _ _ _ _ _ q27 _ q31) 0 (@Tropic.checked q10 q14 _ 41 rfl rfl) q34 :) :); have q39 := (fun
     (q24 : ¬Tropic.Good q10 false false (Tropic.Op.sub q10 q12 q11)) => have q37 := (Tropic.Op.maxComp q10 q11 (Tropic.Step.zero q10) q24 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) q34 q37 :) :);
     have q40 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q39) :); have q41 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _ (@Tropic.spot_intro q10 q14 13 _ 41 rfl rfl) q40 :); have q42 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q13 _ q23) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 13))) q41 :); have q45 := (Tropic.Mag.weak _ _ _ _ _ _ q44 _ _ (Tropic.spot_intro q10 q14 2 q12 41 rfl rfl) (Classical.byContradiction q33)
     (@Tropic.Step.cmp_z q10 q3 _ _ (@Iff.mp _ _ (@Iff.refl _) (@slot_vol z s y M hs hy hm))) (Tropic.Mag.rootMark q10 q3) :); have q48 := (fun (q43 : Tropic.Promo q10 true q13 (q5 - (Scale.R.val
     (intercept z s) + x * Slot.nu s + Scale.R.val (index z s M)))) => have q46 := (Tropic.Mag.plus _ _ _ _ q45 _ (@Tropic.Mag.plus q10 q14 q3 _ (@Tropic.Mag.weak q10 q14 q3 q26 q12 _ (Tropic.spot_intro q10 q14 2 q12 41 rfl rfl) q13 _
     (Tropic.spot_intro q10 q14 3 q13 41 rfl rfl) (Classical.byContradiction q36) q34 (@Tropic.Mag.twoMark q10 q3)) _ (@Tropic.Mag.weak q10 q14 q3 q26 q13 _ (Tropic.spot_intro q10 q14 3 q13 41 rfl rfl) _ _
     (@Tropic.spot_intro q10 q14 18 _ 41 rfl rfl) (@Tropic.Step.promo_cmp q10 q13 _ _ q43) (@Tropic.Step.cmp_link q10 q26 q12 q13 (Classical.byContradiction q36) q34) (@Tropic.Mag.twoMark q10 q3))) :);
     have q47 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q10 q14 18 _ 41 rfl rfl) _ _ q44 (@Iff.mp _ _ (@Iff.refl _) (@slot_vol z s x M hs hx hm)) (@Tropic.Step.cmp_link q10 q26 q13 _ (@Tropic.Step.promo_cmp q10 q13 _ _ q43)
     (@Tropic.Step.cmp_link q10 q26 q12 q13 (Classical.byContradiction q36) q34)) _ q46 (@Tropic.checked q10 q14 _ 41 rfl rfl) :); (Tropic.Mag.finish _ _ q47 :) :); have q49 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (@Tropic.spot_intro q10 q14 18 _ 41 rfl rfl) q48 :); have q54 := (fun (q51 : Tropic.Good q10 true true q13) => have q52 := (Tropic.Step.sign_zero _ q13 (Tropic.Op.maxY q10 q11 (Tropic.Step.zero q10)) q51 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) q34 q52 :) :); have q56 := (fun (q8 : ¬Tropic.Promo q10 false q13 (q6 - (Scale.R.val (intercept z s) + y * Slot.nu s + Scale.R.val (index z s M)))) =>
     have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 18))) q49 (Tropic.Pack.spot (Nat.pow 41 0)) (@Tropic.Lin.ofNotPromo q10 q14 q13 _ _ _ (@Tropic.spot_intro q10 q14 0 _ 41 rfl rfl) q8) :);
     (Tropic.Lin.finish q10 q14 true q13 true (Tropic.Pack.spot (Nat.pow 41 3)) (@Tropic.spot_intro q10 _ 3 q13 41 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 4)) (Tropic.Pack.spot (Nat.pow 41 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 41 7)) (Tropic.Pack.spot (Nat.pow 41 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 9)) (Tropic.Pack.spot (Nat.pow 41 10))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 41 11)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 12)) (Tropic.Pack.spot (Nat.pow 41 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 8)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 13)) (Tropic.Pack.spot (Nat.pow 41 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 41 3)) (Tropic.Pack.spot (Nat.pow 41 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 2)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 14))
     (Tropic.Pack.spot (Nat.pow 41 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 15)) (Tropic.Pack.spot (Nat.pow 41 16))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 41 17)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 18)) (Tropic.Pack.spot (Nat.pow 41 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 6)))))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 14)) (Tropic.Pack.spot (Nat.pow 41 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 19))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 41 19)) (Tropic.Pack.spot (Nat.pow 41 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 20))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 0)) (Tropic.Pack.spot
     (Nat.pow 41 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 5))))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 13)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 18))) (Tropic.Pack.spot
     (Nat.pow 41 0)))) (Tropic.Lin.plus _ _ _ _ _ q42 _ q50) 0 (@Tropic.checked q10 q14 _ 41 rfl rfl) q54 :) :); have q57 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q56) :); have q58 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q36) q34 :); have q59 := (Tropic.Mag.plus _ _ _ _ q45 _ (@Tropic.Mag.plus q10 q14 q3 _ (@Tropic.Mag.weak q10 q14 q3 q26 q12 _ (Tropic.spot_intro q10 q14 2 q12 41 rfl rfl) q13 _
     (Tropic.spot_intro q10 q14 3 q13 41 rfl rfl) (Classical.byContradiction q36) q34 (@Tropic.Mag.twoMark q10 q3)) _ (@Tropic.Mag.weak q10 q14 q3 q26 q13 _ (Tropic.spot_intro q10 q14 3 q13 41 rfl rfl) _ _
     (@Tropic.spot_intro q10 q14 0 _ 41 rfl rfl) q57 q58 (@Tropic.Mag.twoMark q10 q3))) :); have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _ q60 _ _ q44 q61 (Tropic.Step.cmp_link _ q26 _ _ q57 q58) _ q59 q62 :); (Tropic.Mag.finish _ _ q63 :)
   exact Classical.byContradiction q64)

theorem slot_width (hs : s.Mod z.u) (hx : z.u.Mod x) (hy : z.u.Mod y)
    (hm : z.Worn M) (h : x ≤ₐ[z.u.v] y) :
    (z.slot s x M).Budget z.u (z.slot s y M) (Hom.id _) 0 :=
  (z.slot_price_width (s := s) (by (set_option backward.isDefEq.respectTransparency false in
                                    let q2 := z.toParams
                                    have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                    let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                    let q5 := q2.toSettings
                                    let q6 := slotCap q2
                                    let q7 := Tropic.Step.one q4
                                    have q8 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v q5.u) q6 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap q2)))
                                    let q9 := Tropic.Step.two q4
                                    have q10 := @Iff.mp _ (¬Tropic.Cmp q4 q9 (Scale.v q5.G) q7) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q5))
                                    have q11 := Tropic.Step.cmp_link q4 (Scale.v q5.sharp) (Scale.v q5.G) q7 (@And.right _ _ (@Settings.on_sharp q5)) (Tropic.Step.cmp_z _ _ _ _ q10)
                                    let q13 := HB.a (Slot.I s)
                                    let q14 := Tropic.Step.zero q4
                                    let q15 := (Slot.a s)⁻¹
                                    have q19 := fun (q12 : Tropic.Good q4 false false q13) => have q16 := (Iff.mpr (Tropic.Step.inv_good q4 q13 q15 rfl false false) q12 :); have q17 := (Iff.mp (Tropic.Step.inv_good q4 q13 q15 rfl true true)
                                      (Tropic.Step.of_zero q4 q15 true q16) :); (@Iff.mp (0 < q13) (¬Tropic.Good q4 true true q13) (Tropic.Op.ltNot q4 q14 q13) (HB.a_pos (Slot.I s)) q17 :)
                                    let q20 := Tropic.Op.sub q4 q6 q7
                                    let q21 := Tropic.Op.sub q4 (HB.b (Slot.I s)) q6
                                    have q22 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                    let q23 := Tropic.Op.sub q4 (HB.b (Slot.I s)) (2 * Slot.a s)
                                    let q24 := Tropic.Op.sub q4 q15 q6
                                    let q25 : (Tropic.Basis q4) := { base := 19, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q7) (Tropic.fork q4 1 (fun h => q6) fun h => q13)) (Tropic.fork q4 3 (fun h => q20)
                                                                       (Tropic.fork q4 4 (fun h => q21) fun h => HB.b (Slot.I s)))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => 2 * Slot.a s) (Tropic.fork q4 7 (fun h => q23) fun h => q15))
                                      (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => q24) fun h => Tropic.Op.sub q4 (Slot.t s) q6) (Tropic.fork q4 11 (fun h => Slot.t s) fun h => Tropic.Op.sub q4 (HB.b (Slot.I s)) q13))) }
                                    have q26 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q25 2 q13 19 rfl rfl) _ _ (Tropic.spot_intro q4 q25 0 q7 19 rfl rfl) (And.left hs) q19 (Tropic.Mag.rootMark q4 (Scale.v q5.u))
                                    have q30 := fun (q28 : Tropic.Cmp q4 q9 q6 q7) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q4 q25 _ _ q7 _ (Tropic.spot_intro q4 q25 0 q7 19 rfl rfl) q6 _
                                      (Tropic.spot_intro q4 q25 1 q6 19 rfl rfl) q8 q11 _ (@Tropic.Mag.weak q4 q25 _ q9 q6 _ (Tropic.spot_intro q4 q25 1 q6 19 rfl rfl) q7 _ (Tropic.spot_intro q4 q25 0 q7 19 rfl rfl) q28
                                      (@Tropic.Step.cmp_z q4 _ q6 q7 q8) (@Tropic.Mag.twoMark q4 _)) (@Tropic.checked q4 q25 _ 19 rfl rfl))
                                    have q31 := Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q25 0 q7 19 rfl rfl) q30
                                    have q36 := fun (q27 : ¬Tropic.Cmp q4 q9 q6 q20) => have q32 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q25 3 q20 19 rfl rfl) q27 :); have q33 := (Tropic.Lin.plus _ _ _ _
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) q31 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) q32 :); have q34 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q25 _ q6 _
                                      (@Tropic.Lin.radd q4 q25 q20 _ (Tropic.spot_intro q4 q25 3 q20 19 rfl rfl) q7 _ (Tropic.spot_intro q4 q25 0 q7 19 rfl rfl) q6 _ (Tropic.spot_intro q4 q25 1 q6 19 rfl rfl)
                                      (@Tropic.Op.subRow q4 q6 q7))) _ q33 :); (Tropic.Lin.finish q4 q25 false q6 true (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q4 q25 1 q6 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus
                                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))) q34 0 (@Tropic.checked q4 q25 _ 19 rfl rfl)
                                                                                  (@Tropic.Step.cmp_z q4 _ q6 q7 q8) :)
                                    have q37 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q25 1 q6 19 rfl rfl) _ _ (Tropic.spot_intro q4 q25 3 q20 19 rfl rfl) (Classical.byContradiction q36) (Tropic.Step.cmp_z _ _ _ _ q8)
                                      (Tropic.Mag.twoMark q4 (Scale.v q5.u))
                                    have q39 := Tropic.spot_intro q4 q25 6 (2 * Slot.a s) 19 rfl rfl
                                    have q40 := Tropic.Op.scaleMul q4 2 q13 (2 * Slot.a s) 1 2 rfl (Tropic.Op.castRow q4 2)
                                    have q41 := Tropic.Lin.rscale _ _ _ _ q39 _ _ (Tropic.spot_intro q4 q25 2 q13 19 rfl rfl) _ _ q40
                                    have q42 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q25 _ (@Tropic.Lin.radd q4 q25 q21 _ (@Tropic.spot_intro q4 q25 4 q21 19 rfl rfl) q6 _ (Tropic.spot_intro q4 q25 1 q6 19 rfl rfl) _ _
                                      (@Tropic.spot_intro q4 q25 5 _ 19 rfl rfl) (@Tropic.Op.subRow q4 _ q6))) _ (Tropic.Lin.rzNeg _ _ _ q41)
                                    have q43 := Tropic.spot_intro q4 q25 5 (HB.b (Slot.I s)) 19 rfl rfl
                                    have q44 := Tropic.Op.subRow q4 (HB.b (Slot.I s)) (2 * Slot.a s)
                                    have q45 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q25 7 q23 19 rfl rfl) _ _ q39 _ _ q43 q44
                                    have q46 := Tropic.Lin.rzPlus _ _ _ q45 _ (@Tropic.Lin.rzNeg q4 q25 _ (@Tropic.Lin.radd q4 q25 q20 _ (Tropic.spot_intro q4 q25 3 q20 19 rfl rfl) q7 _ (Tropic.spot_intro q4 q25 0 q7 19 rfl rfl) q6 _
                                      (Tropic.spot_intro q4 q25 1 q6 19 rfl rfl) (@Tropic.Op.subRow q4 q6 q7)))
                                    have q47 := Tropic.Lin.ofZero _ _ true q20 _ (Tropic.Lin.rzPlus _ _ _ q42 _ q46)
                                    have q50 := fun (q48 : ¬Tropic.Good q4 true false q7) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q48)
                                    have q51 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro q4 q25 0 q7 19 rfl rfl) (Classical.byContradiction q50)
                                    have q52 := Tropic.Lin.plus _ _ _ _ _ q47 (Tropic.Pack.spot (Nat.pow 19 0)) q51
                                    have q57 := fun (q54 : Tropic.Good q4 false false q20) => have q55 := (@Iff.mpr _ (Tropic.Good q4 true true q20) (Tropic.Op.leSub q4 q6 q7) (Tropic.Step.of_zero _ _ true q54) :);
                                      (@Iff.mp (1 < q6) _ (Tropic.Op.ltNot q4 q7 q6) (And.left (gaps_slotCap q2)) q55 :)
                                    have q60 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q25 4 q21 19 rfl rfl) _ _ (Tropic.spot_intro q4 q25 1 q6 19 rfl rfl) _ _ q43 (Tropic.Op.subRow q4 (HB.b (Slot.I s)) q6)
                                    have q61 := Tropic.Lin.rzPlus _ _ _ q60 _ (@Tropic.Lin.rzNeg q4 q25 _ (@Tropic.Lin.radd q4 q25 q24 _ (@Tropic.spot_intro q4 q25 9 q24 19 rfl rfl) q6 _ (Tropic.spot_intro q4 q25 1 q6 19 rfl rfl) q15 _
                                      (@Tropic.spot_intro q4 q25 8 q15 19 rfl rfl) (@Tropic.Op.subRow q4 q15 q6)))
                                    have q62 := Tropic.Lin.rzPlus _ _ _ q61 _ (@Tropic.Lin.rzPlus q4 q25 _ q41 _ (@Tropic.Lin.rzNeg q4 q25 _ q45))
                                    have q65 := fun (q63 : ¬Tropic.Good q4 true false q15) => @Iff.mp (0 < q13) (¬Tropic.Good q4 true true q13) (Tropic.Op.ltNot q4 q14 q13) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                      (Tropic.Step.inv_good q4 q13 q15 rfl true true) (@Tropic.Step.sign_cover q4 q15 q63))
                                    have q66 := Iff.mp (Tropic.Step.inv_good q4 q13 q15 rfl true false) (Classical.byContradiction q65)
                                    have q67 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (Tropic.spot_intro q4 q25 2 q13 19 rfl rfl) q66
                                    have q68 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 2)) q67 2
                                    have q69 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q21 _ q62) _ q68
                                    have q73 := fun (q71 : Tropic.Good q4 false false q15) => @Iff.mp (0 < q13) (¬Tropic.Good q4 true true q13) (Tropic.Op.ltNot q4 q14 q13) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                      (Tropic.Step.inv_good q4 q13 q15 rfl true true) (@Tropic.Step.of_zero q4 q15 _ q71))
                                    have q74 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q25 8 q15 19 rfl rfl) _ _ (Tropic.spot_intro q4 q25 0 q7 19 rfl rfl) (@And.left _ _ (@And.right _ _ hs)) q73 (Tropic.Mag.rootMark q4
                                      (Scale.v q5.u))
                                    have q80 := Tropic.spot_intro q4 q25 11 (Slot.t s) 19 rfl rfl
                                    have q83 := fun (q81 : Tropic.Good q4 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q4 true true (Slot.t s)) (Tropic.Op.ltNot q4 q14 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q4
                                      (Slot.t s) true q81)
                                    have q84 := Tropic.Mag.weak _ _ _ _ _ _ q80 _ _ (Tropic.spot_intro q4 q25 0 q7 19 rfl rfl) (@And.right _ _ (@And.right _ _ hs)) q83 (Tropic.Mag.rootMark q4 (Scale.v q5.u))
                                    have q86 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q25 9 q24 19 rfl rfl) _ _ (Tropic.spot_intro q4 q25 1 q6 19 rfl rfl) _ _ (Tropic.spot_intro q4 q25 8 q15 19 rfl rfl) (Tropic.Op.subRow q4 q15 q6)
                                    have q87 := Tropic.Lin.rzPlus _ _ _ q86 _ (@Tropic.Lin.rzNeg q4 q25 _ (@Tropic.Lin.radd q4 q25 _ _ (@Tropic.spot_intro q4 q25 10 _ 19 rfl rfl) q6 _ (Tropic.spot_intro q4 q25 1 q6 19 rfl rfl) _ _ q80
                                      (@Tropic.Op.subRow q4 _ q6)))
                                    have q88 := Tropic.Lin.ofGood _ _ _ q24 _ _ _ (Tropic.spot_intro q4 q25 8 q15 19 rfl rfl) (Classical.byContradiction q65)
                                    have q89 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q24 _ q87) (Tropic.Pack.spot (Nat.pow 19 8)) q88
                                    have q113 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q25 _ (@Tropic.Lin.radd q4 q25 _ _ (@Tropic.spot_intro q4 q25 12 _ 19 rfl rfl) q13 _ (Tropic.spot_intro q4 q25 2 q13 19 rfl rfl) _ _ q43
                                      (@Tropic.Op.subRow q4 _ q13))) _ (@Tropic.Lin.rzPlus q4 q25 _ (Tropic.Lin.rzNeg _ _ _ q41) _ q45)
                                    have q117 := fun (q115 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 (HB.b (Slot.I s)) q13)) => Iff.mp (Tropic.Op.ltNot q4 q13 (HB.b (Slot.I s))) (HB.lt (Slot.I s)) (@Iff.mpr _ _
                                      (@Tropic.Op.leSub q4 _ q13) (@Tropic.Step.sign_cover q4 _ q115))
                                    have q118 := Tropic.Lin.ofGood _ _ _ q23 _ _ _ (@Tropic.spot_intro q4 q25 12 _ 19 rfl rfl) (Classical.byContradiction q117)
                                    have q136 := Tropic.Op.leSub q4 (HB.b (Slot.I s)) (2 * Slot.a s)
                                    have q137 := @Iff.mp _ (Tropic.Good q4 true true q23) q136 (b_le s)
                                    have q138 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro q4 q25 7 q23 19 rfl rfl) q137
                                    have q143 := fun (q141 : Tropic.Good q4 true true q20) => @Iff.mp (1 < q6) _ (Tropic.Op.ltNot q4 q7 q6) (And.left (gaps_slotCap q2)) (@Iff.mpr _ _ (Tropic.Op.leSub q4 q6 q7) q141)
                                    have q149 := fun (q1 : ¬Live q2 s) => have q132 := (fun (q53 : Tropic.Promo q4 false q20 q21) => have q58 := (Tropic.Mag.weak _ _ _ q9 _ _ (Tropic.spot_intro q4 q25 3 q20 19 rfl rfl) _ _
                                      (Tropic.spot_intro q4 q25 4 q21 19 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q53) q57 (Tropic.Mag.twoMark q4 (Scale.v q5.u)) :); have q77 := (fun (q70 : Tropic.Cmp q4 q9 q21 q15) =>
                                      have q75 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q74 _ q37) _ (@Tropic.Mag.plus q4 q25 _ _ q58 _ (@Tropic.Mag.weak q4 q25 _ q9 q21 _ (Tropic.spot_intro q4 q25 4 q21 19 rfl rfl) q15 _
                                      (Tropic.spot_intro q4 q25 8 q15 19 rfl rfl) q70 (@Tropic.Step.cmp_link q4 q9 q20 q21 (Tropic.Step.promo_cmp _ _ _ _ q53) q57) (Tropic.Mag.twoMark q4 (Scale.v q5.u)))) :);
                                      have q76 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q25 0 q7 19 rfl rfl) _ _ (Tropic.spot_intro q4 q25 1 q6 19 rfl rfl) q8 q11 _ q75 (@Tropic.checked q4 q25 _ 19 rfl rfl) :);
                                      (Tropic.Mag.finish _ _ q76 :) :); have q78 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q25 8 q15 19 rfl rfl) q77 :); have q98 := (Tropic.Step.cmp_link _ q9 _ _
                                      (Tropic.Step.promo_cmp _ _ _ _ q53) q57 :); have q104 := (fun (q79 : Tropic.Promo q4 false q21 q24) => have q93 := (fun (q90 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 (Slot.t s) q6)) =>
                                      have q91 := (And.intro (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q15 q6) (@Tropic.Step.sign_cover q4 q24 (@Tropic.Step.promo_sign q4 q21 q24 _ q79))) (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ q6)
                                      (@Tropic.Step.sign_cover q4 _ q90)) :); have q92 := (And.intro (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ q6) (@Tropic.Step.sign_cover q4 q21 (@Tropic.Step.promo_sign q4 q20 q21 _ q53))) q91 :);
                                      (q1 q92 :) :); have q94 := (Tropic.Lin.ofGood _ _ _ q24 _ _ _ (@Tropic.spot_intro q4 q25 10 _ 19 rfl rfl) (Classical.byContradiction q93) :); have q97 := (fun (q85 : ¬Tropic.Cmp q4 q9 q24 (Slot.t s)) =>
                                      have q95 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q80 q85) (Tropic.Pack.spot (Nat.pow 19 10)) q94 :);
                                      (Tropic.Lin.finish q4 q25 true q24 false (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.spot_intro q4 q25 9 q24 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                      (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11)))))) (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.plus (Tropic.Pack.swap
                                      (Tropic.Pack.spot (Nat.pow 19 11))) (Tropic.Pack.spot (Nat.pow 19 10)))) (Tropic.Lin.plus _ _ _ _ _ q89 _ q95) 0 (@Tropic.checked q4 q25 _ 19 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q79) :) :);
                                      have q99 := (Tropic.Step.cmp_link _ q9 _ _ (Tropic.Step.promo_cmp _ _ _ _ q79) q98 :); have q100 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q25 9 q24 19 rfl rfl) _ _ q80
                                      (Classical.byContradiction q97) q99 (Tropic.Mag.twoMark q4 (Scale.v q5.u)) :); have q101 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 q25 _ q9 q21 _ (Tropic.spot_intro q4 q25 4 q21 19 rfl rfl) q24 _
                                      (Tropic.spot_intro q4 q25 9 q24 19 rfl rfl) (@Tropic.Step.promo_cmp q4 q21 q24 _ q79) (@Tropic.Step.cmp_link q4 q9 q20 q21 (Tropic.Step.promo_cmp _ _ _ _ q53) q57) (Tropic.Mag.twoMark q4
                                      (Scale.v q5.u))) _ q100 :); have q102 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q84 _ q37) _ (Tropic.Mag.plus _ _ _ _ q58 _ q101) :); have q103 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                      (Tropic.spot_intro q4 q25 0 q7 19 rfl rfl) _ _ (Tropic.spot_intro q4 q25 1 q6 19 rfl rfl) q8 q11 _ q102 (@Tropic.checked q4 q25 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q103 :) :);
                                      have q105 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q25 9 q24 19 rfl rfl) q104 :); have q110 := (fun (q59 : ¬Tropic.Cmp q4 q9 q21 q23) =>
                                      have q106 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q4 q25 7 q23 19 rfl rfl) q59 :); have q107 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 9)) q105 (Tropic.Pack.spot
                                      (Nat.pow 19 7)) q106 :); have q108 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))) q78 _ q107 :); (Tropic.Lin.finish q4 q25 true q21 false (Tropic.Pack.spot
                                      (Nat.pow 19 4)) (Tropic.spot_intro q4 q25 4 q21 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4))
                                      (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot
                                      (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                      (Tropic.Pack.spot (Nat.pow 19 2)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                      (Nat.pow 19 5))))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 2)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9))
                                      (Tropic.Pack.spot (Nat.pow 19 7))))) (Tropic.Lin.plus _ _ _ _ _ q69 _ q108) 0 (@Tropic.checked q4 q25 _ 19 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q53) :) :); have q111 := (Tropic.Mag.weak _ _ _ _ _ _
                                      (Tropic.spot_intro q4 q25 4 q21 19 rfl rfl) _ _ (Tropic.spot_intro q4 q25 7 q23 19 rfl rfl) (Classical.byContradiction q110) q98 (Tropic.Mag.twoMark q4 (Scale.v q5.u)) :); have q124 := (fun
                                      (q121 : Tropic.Good q4 true false q23) => have q122 := (Tropic.Step.sign_zero _ _ q121 (@Iff.mp _ _ (@Tropic.Op.leSub q4 _ _) (@b_le s)) :); (Tropic.Step.cmp_link _ _ _ _
                                      (Classical.byContradiction q110) q98 q122 :) :); have q126 := (fun (q112 : ¬Tropic.Cmp q4 q9 q23 q13) => have q114 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                      (Tropic.spot_intro q4 q25 2 q13 19 rfl rfl) q112 :); have q119 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) q114 (Tropic.Pack.spot (Nat.pow 19 12)) q118 :);
                                      have q120 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q23 _ q113) _ q119 :); (Tropic.Lin.finish q4 q25 true q23 false (Tropic.Pack.spot (Nat.pow 19 7))
                                      (Tropic.spot_intro q4 q25 7 q23 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 12)) (Tropic.Pack.spot
                                      (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 6)) 1) (Tropic.Pack.swap
                                      (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 2)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                      (Nat.pow 19 5)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.spot (Nat.pow 19 12)))) q120 0 (@Tropic.checked q4 q25 _ 19 rfl rfl) q124 :) :);
                                      have q127 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q110) q98 :); have q128 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q25 7 q23 19 rfl rfl) _ _
                                      (Tropic.spot_intro q4 q25 2 q13 19 rfl rfl) (Classical.byContradiction q126) q127 (Tropic.Mag.twoMark q4 (Scale.v q5.u)) :); have q129 := (Tropic.Mag.plus _ _ _ _ q58 _
                                      (Tropic.Mag.plus _ _ _ _ q111 _ q128) :); have q130 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q4 q25 _ _ q26 _ q37) _ q129 :); have q131 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                      (Tropic.spot_intro q4 q25 0 q7 19 rfl rfl) _ _ (Tropic.spot_intro q4 q25 1 q6 19 rfl rfl) q8 q11 _ q130 (@Tropic.checked q4 q25 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q131 :) :);
                                      have q133 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q25 4 q21 19 rfl rfl) q132 :); have q145 := (fun (q38 : ¬Tropic.Cmp q4 q9 q20 q13) =>
                                      have q134 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q25 2 q13 19 rfl rfl) q38 :); have q135 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                      (Nat.pow 19 2))) q134 2 :); have q139 := (Tropic.Lin.plus _ _ _ _ _ q135 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) q138 :); have q140 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                      (Nat.pow 19 4)) q133 _ q139 :); (Tropic.Lin.finish q4 q25 true q20 true (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.spot_intro q4 q25 3 q20 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                      (Nat.pow 19 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 2)) 2)))))
                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.swap
                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))))) (Tropic.Pack.spot (Nat.pow 19 0)))
                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))))
                                      (Tropic.Lin.plus _ _ _ _ _ q52 _ q140) 0 (@Tropic.checked q4 q25 _ 19 rfl rfl) q143 :) :); have q146 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q25 3 q20 19 rfl rfl) _ _
                                      (Tropic.spot_intro q4 q25 2 q13 19 rfl rfl) (Classical.byContradiction q145) q57 (Tropic.Mag.twoMark q4 (Scale.v q5.u)) :); have q147 := (Tropic.Mag.plus _ _ _ _ q26 _
                                      (Tropic.Mag.plus _ _ _ _ q37 _ q146) :); have q148 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 19 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 19 rfl rfl) q8 q11 _ q147
                                      (@Tropic.checked q4 q25 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q148 :)
                                    exact Classical.byContradiction q149)) hx hy hm).relax (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                let q2 := z.toSettings
                                                                                                let q3 := Scale.v q2.u
                                                                                                let q4 := max 0 (x - y)
                                                                                                let q5 := q4 * Slot.nu s
                                                                                                have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                                                                                let q9 := Tropic.Step.zero q8
                                                                                                let q10 := Tropic.Op.sub q8 q4 q9
                                                                                                let q11 := Tropic.Step.one q8
                                                                                                let q12 := q5 - 0
                                                                                                let q13 := max q12 0
                                                                                                let q14 := HB.ell (Slot.I s)
                                                                                                let q15 := Slot.t s * Slot.ell s
                                                                                                let q16 := Tropic.Op.sub q8 (Slot.nu s) (Slot.mu s / Slot.a s)
                                                                                                let q17 := Tropic.Op.sub q8 q13 q12
                                                                                                have q18 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                let q19 := HB.a (Slot.I s)
                                                                                                let q20 : (Tropic.Basis q8) := { base := 35, env := Tropic.fork q8 14 (Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => max
                                                                                                                                   (x - y) 0) (Tropic.fork q8 1 (fun h => q11) fun h => q4)) (Tropic.fork q8 4 (Tropic.fork q8 3 (fun h =>
                                                                                                                                   Slot.nu s) fun h => q5) (Tropic.fork q8 5 (fun h => q13) fun h => (Slot.a s)⁻¹))) (Tropic.fork q8 10
                                                                                                                                   (Tropic.fork q8 8 (Tropic.fork q8 7 (fun h => Slot.t s) fun h => q14) (Tropic.fork q8 9 (fun h => q15)
                                                                                                                                   fun h => Slot.mu s / Slot.a s)) (Tropic.fork q8 12 (Tropic.fork q8 11 (fun h => Scale.v
                                                                                                                                   (Scale.of 2 Scale.instBot._proof_1)) fun h => q10) (Tropic.fork q8 13 (fun h => q16) fun h => q9))))
                                                                                                                                   (Tropic.fork q8 22 (Tropic.fork q8 18 (Tropic.fork q8 16 (Tropic.fork q8 15 (fun h => Tropic.Op.sub q8 q4
                                                                                                  (x - y)) fun h => x - y) (Tropic.fork q8 17 (fun h => Tropic.Op.sub q8 (max (x - y) 0) (x - y)) fun h => q12)) (Tropic.fork q8 20
                                                                                                  (Tropic.fork q8 19 (fun h => q17) fun h => Tropic.Op.sub q8 q13 q9) (Tropic.fork q8 21 (fun h => 2) fun h => Tropic.Op.sub q8 q11 q14)))
                                                                                                  (Tropic.fork q8 26 (Tropic.fork q8 24 (Tropic.fork q8 23 (fun h => Tropic.Op.sub q8 (Scale.v ⊥) 2) fun h => Scale.v ⊥) (Tropic.fork q8 25
                                                                                                  (fun h => Tropic.Op.sub q8 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))) fun h => Tropic.Op.sub q8 (Slot.mu s / Slot.b s)
                                                                                                  (Slot.nu s))) (Tropic.fork q8 28 (Tropic.fork q8 27 (fun h => Slot.mu s / Slot.b s) fun h => Tropic.Op.sub q8 (HB.b (Slot.I s)) q19)
                                                                                                  (Tropic.fork q8 29 (fun h => q19) fun h => HB.b (Slot.I s))))) }
                                                                                                have q21 := Tropic.spot_intro q8 q20 15 (Tropic.Op.sub q8 q4 (x - y)) 35 rfl rfl
                                                                                                have q22 := Tropic.Lin.radd _ _ _ _ q21 _ _ (Tropic.spot_intro q8 q20 16 (x - y) 35 rfl rfl) _ _ (Tropic.spot_intro q8 q20 2 q4 35 rfl rfl)
                                                                                                  (Tropic.Op.subRow q8 q4 (x - y))
                                                                                                have q23 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q8 q20 _ _ (@Tropic.spot_intro q8 q20 17 _ 35 rfl rfl) _ _ (Tropic.spot_intro q8 q20 16
                                                                                                  (x - y) 35 rfl rfl) _ _ (@Tropic.spot_intro q8 q20 0 _ 35 rfl rfl) (@Tropic.Op.subRow q8 _ _))
                                                                                                have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 _ _ (@Tropic.Lin.radd q8 _ q10 _ (@Tropic.spot_intro q8 _ 12 q10 35 rfl rfl) q9 _
                                                                                                  (@Tropic.spot_intro q8 _ 14 q9 35 rfl rfl) q4 _ (@Tropic.spot_intro q8 _ 2 q4 35 rfl rfl) (@Tropic.Op.subRow q8 q4 q9))) _
                                                                                                  (Tropic.Lin.rzPlus _ _ _ q22 _ q23)
                                                                                                have q25 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q9)
                                                                                                have q26 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q8 q20 14 q9 35 rfl rfl) q25
                                                                                                have q27 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q24) (Tropic.Pack.spot (Nat.pow 35 14)) q26
                                                                                                let q29 := Tropic.Step.two q8
                                                                                                have q30 := Tropic.Lin.ofZero _ _ false q4 _ (@Tropic.Lin.rzNeg q8 q20 _ (@Tropic.Lin.radd q8 q20 q10 _
                                                                                                  (@Tropic.spot_intro q8 q20 12 q10 35 rfl rfl) q9 _ (Tropic.spot_intro q8 q20 14 q9 35 rfl rfl) q4 _ (Tropic.spot_intro q8 q20 2 q4 35 rfl rfl)
                                                                                                  (@Tropic.Op.subRow q8 q4 q9)))
                                                                                                have q31 := Tropic.Lin.ofGood _ _ false q4 false _ _ (Tropic.spot_intro q8 q20 14 q9 35 rfl rfl) rfl
                                                                                                have q36 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q20 19 q17 35 rfl rfl) _ _ (Tropic.spot_intro q8 q20 18 q12 35 rfl rfl) _ _
                                                                                                  (Tropic.spot_intro q8 q20 5 q13 35 rfl rfl) (Tropic.Op.subRow q8 q13 q12)
                                                                                                have q37 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q20 _ (@Tropic.Lin.radd q8 q20 q12 _
                                                                                                  (@Tropic.spot_intro q8 q20 18 q12 35 rfl rfl) q9 _ (Tropic.spot_intro q8 q20 14 q9 35 rfl rfl) q5 _
                                                                                                  (@Tropic.spot_intro q8 q20 4 q5 35 rfl rfl) (@Tropic.Op.subRow q8 q5 q9))) _ q36
                                                                                                have q38 := Tropic.Lin.ofGood _ _ false q13 false _ _ (Tropic.spot_intro q8 q20 14 q9 35 rfl rfl) rfl
                                                                                                have q39 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q13 _ q37) (Tropic.Pack.spot (Nat.pow 35 14)) q38
                                                                                                have q44 := @Iff.mp _ (¬Tropic.Cmp q8 q29 (Scale.v q2.G) q11) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q2))
                                                                                                have q45 := Tropic.Step.cmp_link q8 (Scale.v q2.sharp) (Scale.v q2.G) q11 (@And.right _ _ (@Settings.on_sharp q2))
                                                                                                  (Tropic.Step.cmp_z _ _ _ _ q44)
                                                                                                have q48 := Tropic.Lin.ofZero _ _ false q13 _ (@Tropic.Lin.rzNeg q8 q20 _ (@Tropic.Lin.radd q8 q20 _ _
                                                                                                  (@Tropic.spot_intro q8 q20 20 _ 35 rfl rfl) q9 _ (Tropic.spot_intro q8 q20 14 q9 35 rfl rfl) q13 _ (Tropic.spot_intro q8 q20 5 q13 35 rfl rfl)
                                                                                                  (@Tropic.Op.subRow q8 q13 q9)))
                                                                                                have q66 := Tropic.spot_intro q8 q20 0 (max (x - y) 0) 35 rfl rfl
                                                                                                have q67 := Tropic.Lin.ofGood _ _ true q10 false _ _ (@Tropic.spot_intro q8 q20 17 _ 35 rfl rfl) (Tropic.Op.maxX q8 (x - y) q9)
                                                                                                have q77 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q20 1 q11 35 rfl rfl)
                                                                                                have q78 := Tropic.Mag.ofUnit _ _ q3 _ (Tropic.Mag.negUnit _ _ _ q77)
                                                                                                have q82 := Tropic.spot_intro q8 q20 6 ((Slot.a s)⁻¹) 35 rfl rfl
                                                                                                have q85 := fun (q83 : Tropic.Good q8 false false (Slot.a s)⁻¹) => @Iff.mp (0 < q19) (¬Tropic.Good q8 true true q19) (Tropic.Op.ltNot q8 q9 q19)
                                                                                                  (HB.a_pos (Slot.I s)) (@Iff.mp _ _ (@Tropic.Step.inv_good q8 q19 _ rfl _ _) (@Tropic.Step.of_zero q8 _ _ q83))
                                                                                                have q86 := Tropic.Mag.weak _ _ _ _ _ _ q82 _ _ (Tropic.spot_intro q8 q20 1 q11 35 rfl rfl) (@And.left _ _ (@And.right _ _ hs)) q85
                                                                                                  (Tropic.Mag.rootMark q8 q3)
                                                                                                have q89 := fun (q87 : Tropic.Good q8 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q8 true true (Slot.t s))
                                                                                                  (Tropic.Op.ltNot q8 q9 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q8 (Slot.t s) true q87)
                                                                                                have q90 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q20 7 (Slot.t s) 35 rfl rfl) _ _ (Tropic.spot_intro q8 q20 1 q11 35 rfl rfl)
                                                                                                  (@And.right _ _ (@And.right _ _ hs)) q89 (Tropic.Mag.rootMark q8 q3)
                                                                                                have q93 := fun (q91 : Tropic.Good q8 false false q14) => @Iff.mp (0 < q14) (¬Tropic.Good q8 true true q14) (Tropic.Op.ltNot q8 q9 q14)
                                                                                                  (HB.ell_pos (Slot.I s)) (Tropic.Step.of_zero q8 q14 true q91)
                                                                                                have q94 := Tropic.Step.prod_nz q8 (Slot.t s) q14 q15 rfl q89 q93
                                                                                                have q95 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q20 7 (Slot.t s) 35 rfl rfl) _ _ (Tropic.spot_intro q8 q20 8 q14 35 rfl rfl) _ _
                                                                                                  (Tropic.spot_intro q8 q20 9 q15 35 rfl rfl) rfl q94
                                                                                                have q96 := Tropic.spot_intro q8 q20 10 (Slot.mu s / Slot.a s) 35 rfl rfl
                                                                                                have q97 := Tropic.Step.prod_nz _ q15 _ (Slot.mu s / Slot.a s) (Tropic.Op.divRow q8 q15 q19) q94 q85
                                                                                                have q98 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q20 9 q15 35 rfl rfl) _ _ q82 _ _ q96 (Tropic.Op.divRow q8 q15 q19) q97
                                                                                                have q99 := Tropic.Mag.ofUnit _ _ q3 _ q95
                                                                                                have q100 := Tropic.Mag.ofUnit _ _ q3 _ q98
                                                                                                have q101 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q86 _ q90) _ (Tropic.Mag.plus _ _ _ _ q99 _ q100)
                                                                                                have q102 := Tropic.spot_intro q8 q20 11 (Scale.v (Scale.of 2 Scale.instBot._proof_1)) 35 rfl rfl
                                                                                                have q104 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q8 q20 21 2 35 rfl rfl) _ _ (Tropic.spot_intro q8 q20 1 q11 35 rfl rfl) _ _
                                                                                                  (Tropic.Op.castRow q8 2)
                                                                                                have q105 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q8 q20 _ (@Tropic.Lin.radd q8 q20 _ _ (@Tropic.spot_intro q8 q20 22 _ 35 rfl rfl) q14 _
                                                                                                  (Tropic.spot_intro q8 q20 8 q14 35 rfl rfl) q11 _ (Tropic.spot_intro q8 q20 1 q11 35 rfl rfl) (@Tropic.Op.subRow q8 q11 q14))) 2
                                                                                                have q106 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q20 _ (@Tropic.Lin.radd q8 q20 _ _ (@Tropic.spot_intro q8 q20 23 _ 35 rfl rfl) _ _
                                                                                                  (Tropic.spot_intro q8 q20 21 2 35 rfl rfl) _ _ (@Tropic.spot_intro q8 q20 24 _ 35 rfl rfl) (@Tropic.Op.subRow q8 _ _))) _
                                                                                                  (@Tropic.Lin.radd q8 q20 _ _ (@Tropic.spot_intro q8 q20 25 _ 35 rfl rfl) _ _ q102 _ _ (@Tropic.spot_intro q8 q20 24 _ 35 rfl rfl)
                                                                                                  (@Tropic.Op.subRow q8 _ _))
                                                                                                have q107 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q104 _ q105) _ q106
                                                                                                have q110 := fun (q108 : ¬Tropic.Good q8 true false (Tropic.Op.sub q8 q11 q14)) => @Iff.mp (q14 < 1) _ (Tropic.Op.ltNot q8 q14 q11)
                                                                                                  (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q8 q11 q14) (@Tropic.Step.sign_cover q8 _ q108))
                                                                                                have q111 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro q8 q20 22 _ 35 rfl rfl) (Classical.byContradiction q110)
                                                                                                have q112 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 22)) q111 2
                                                                                                have q113 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q107) _ q112
                                                                                                have q114 := Tropic.spot_intro q8 q20 23 (Tropic.Op.sub q8 (Scale.v ⊥) 2) 35 rfl rfl
                                                                                                have q115 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q8 _ _) Scale.v_bot)
                                                                                                have q116 := Tropic.spot_intro q8 q20 25 (Tropic.Op.sub q8 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))) 35 rfl rfl
                                                                                                have q117 := Tropic.Op.eqSub q8 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))
                                                                                                have q118 := @Iff.mp _ (Tropic.Good q8 false false (Tropic.Op.sub q8 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1)))) q117 rfl
                                                                                                have q119 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ q116 (Tropic.Step.of_zero _ _ true q118)
                                                                                                have q123 := fun (q103 : ¬Tropic.Promo q8 true q14 (Scale.v (Scale.of 2 Scale.instBot._proof_1))) => have q120 := (Tropic.Lin.plus _ _ _ _
                                                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q102 q103) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                  (Nat.pow 35 25))) q119 :); have q121 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 23))
                                                                                                  (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q114 q115) _ q120 :);
                                                                                                  (Tropic.Lin.finish q8 q20 true q14 true (Tropic.Pack.spot (Nat.pow 35 8)) (Tropic.spot_intro q8 q20 8 q14 35 rfl rfl) (Tropic.Pack.plus
                                                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 21)) 1)
                                                                                                     (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 1)) 2))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 22)) (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                     (Nat.pow 35 1))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 23))
                                                                                                     (Tropic.Pack.spot (Nat.pow 35 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 24))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                     (Tropic.Pack.spot (Nat.pow 35 25)) (Tropic.Pack.spot (Nat.pow 35 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 24))))))
                                                                                                     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 22)) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 23)) (Tropic.Pack.plus
                                                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 25))))))
                                                                                                     (Tropic.Lin.plus _ _ _ _ _ q113 _ q121) 1 (@Tropic.checked q8 q20 _ 35 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q8 q9 q14) (HB.ell_pos
                                                                                                  (Slot.I s))) :)
                                                                                                have q124 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q123)
                                                                                                have q125 := Tropic.Mag.weak _ _ _ q29 _ _ q102 _ _ (Tropic.spot_intro q8 q20 1 q11 35 rfl rfl) (@And.left _ _
                                                                                                  (@Scale.v_of _ Scale.instBot._proof_1)) (Tropic.Step.cmp_link _ q29 _ _ q124 q93) (Tropic.Mag.twoMark q8 q3)
                                                                                                have q127 := Tropic.spot_intro q8 q20 3 (Slot.nu s) 35 rfl rfl
                                                                                                have q148 := Tropic.Lin.ofZero _ _ true q16 _ (@Tropic.Lin.rzPlus q8 q20 _ (@Tropic.Lin.radd q8 q20 _ _
                                                                                                  (@Tropic.spot_intro q8 q20 26 _ 35 rfl rfl) _ _ q127 _ _ (@Tropic.spot_intro q8 q20 27 _ 35 rfl rfl) (@Tropic.Op.subRow q8 _ _)) _
                                                                                                  (@Tropic.Lin.radd q8 q20 q16 _ (Tropic.spot_intro q8 q20 13 q16 35 rfl rfl) _ _ q96 _ _ q127 (@Tropic.Op.subRow q8 _ _)))
                                                                                                have q149 := Tropic.spot_intro q8 q20 27 (Slot.mu s / Slot.b s) 35 rfl rfl
                                                                                                have q153 := fun (q151 : ¬Tropic.Good q8 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q8 true true (Slot.t s))
                                                                                                  (Tropic.Op.ltNot q8 q9 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.sign_cover _ _ q151)
                                                                                                have q156 := fun (q154 : ¬Tropic.Good q8 true false q14) => @Iff.mp (0 < q14) (¬Tropic.Good q8 true true q14) (Tropic.Op.ltNot q8 q9 q14)
                                                                                                  (HB.ell_pos (Slot.I s)) (Tropic.Step.sign_cover _ _ q154)
                                                                                                have q157 := Tropic.Step.prod_sign q8 (Slot.t s) q14 q15 rfl false false (Classical.byContradiction q153) (Classical.byContradiction q156)
                                                                                                let q159 := Tropic.Op.inv q8 (HB.b (Slot.I s))
                                                                                                have q160 := Tropic.Lin.ofZero _ _ true q19 _ (@Tropic.Lin.rzNeg q8 q20 _ (@Tropic.Lin.radd q8 q20 _ _
                                                                                                  (@Tropic.spot_intro q8 q20 28 _ 35 rfl rfl) q19 _ (Tropic.spot_intro q8 q20 29 q19 35 rfl rfl) _ _ (@Tropic.spot_intro q8 q20 30 _ 35 rfl rfl)
                                                                                                  (@Tropic.Op.subRow q8 _ q19)))
                                                                                                have q161 := Tropic.spot_intro q8 q20 30 (HB.b (Slot.I s)) 35 rfl rfl
                                                                                                have q162 := Tropic.Step.inv_good q8 (HB.b (Slot.I s)) q159 rfl true true
                                                                                                have q166 := fun (q164 : ¬Tropic.Good q8 true false (Tropic.Op.sub q8 (HB.b (Slot.I s)) q19)) => Iff.mp (Tropic.Op.ltNot q8 q19 (HB.b
                                                                                                  (Slot.I s))) (HB.lt (Slot.I s)) (@Iff.mpr _ _ (@Tropic.Op.leSub q8 _ q19) (@Tropic.Step.sign_cover q8 _ q164))
                                                                                                have q167 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (@Tropic.spot_intro q8 q20 28 _ 35 rfl rfl) (Classical.byContradiction q166)
                                                                                                have q170 := fun (q158 : ¬Tropic.Good q8 true false q159) => have q163 := (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q161 (Iff.mp q162
                                                                                                  (Tropic.Step.sign_cover _ _ q158)) :); have q168 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 30))) q163
                                                                                                  (Tropic.Pack.spot (Nat.pow 35 28)) q167 :); (Tropic.Lin.finish q8 q20 true q19 true (Tropic.Pack.spot (Nat.pow 35 29))
                                                                                                                                                 (Tropic.spot_intro q8 q20 29 q19 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 28)) (Tropic.Pack.spot
                                                                                                                                                 (Nat.pow 35 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 30))))) (Tropic.Pack.plus
                                                                                                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 30))) (Tropic.Pack.spot (Nat.pow 35 28))))
                                                                                                                                                 (Tropic.Lin.plus _ _ _ _ _ q160 _ q168) 0 (@Tropic.checked q8 q20 _ 35 rfl rfl) (@Iff.mp _ _
                                                                                                  (Tropic.Op.ltNot q8 q9 q19) (HB.a_pos (Slot.I s))) :)
                                                                                                have q171 := Tropic.Step.prod_sign q8 q15 q159 (Slot.mu s / Slot.b s) (Tropic.Op.divRow q8 q15 (HB.b (Slot.I s))) false false q157
                                                                                                  (Classical.byContradiction q170)
                                                                                                have q172 := fun (q150 : Tropic.Promo q8 false q16 (Slot.mu s / Slot.b s)) => Tropic.Step.promo_sign _ _ _ _ q150 q171
                                                                                                have q173 := Tropic.Lin.plus _ _ _ _ _ q148 (Tropic.Pack.spot (Nat.pow 35 27)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q149 q172)
                                                                                                have q174 := Tropic.spot_intro q8 q20 26 (Tropic.Op.sub q8 (Slot.mu s / Slot.b s) (Slot.nu s)) 35 rfl rfl
                                                                                                have q175 := Tropic.Op.leSub q8 (Slot.mu s / Slot.b s) (Slot.nu s)
                                                                                                have q176 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 (Slot.mu s / Slot.b s) (Slot.nu s))) q175 (And.left (Slot.nu_bounds s))
                                                                                                have q188 := @Iff.mp _ (¬Tropic.Cmp q8 q3 q11 (max (x - y) 0)) (@Iff.refl _) h
                                                                                                have q189 := Tropic.checked q8 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                  (Nat.pow 35 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                  (Nat.pow 35 1))) 3) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.Pack.spot (Nat.pow 35 3)))
                                                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                  (Nat.pow 35 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.Pack.swap
                                                                                                  (Tropic.Pack.spot (Nat.pow 35 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7)))))
                                                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.swap
                                                                                                  (Tropic.Pack.spot (Nat.pow 35 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 9)) (Tropic.Pack.spot (Nat.pow 35 6)))
                                                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                  (Nat.pow 35 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 11))
                                                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                  (Nat.pow 35 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 12)) (Tropic.Pack.swap
                                                                                                  (Tropic.Pack.spot (Nat.pow 35 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                  (Nat.pow 35 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                  (Nat.pow 35 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13))))))))) 35 rfl rfl
                                                                                                have q191 := fun (q1 : ¬AlmostLE q3 q5 0) => have q43 := (fun (q42 : ¬Tropic.Cmp q8 q3 q11 q13) => q1 (@Iff.mpr _ _ (@Iff.refl _) q42) :);
                                                                                                  have q46 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q43) q45 :); have q52 := (fun (q47 : ¬Tropic.Good q8 false false q17) =>
                                                                                                  have q49 := (Tropic.Lin.ofGood _ _ false q13 false _ _ (@Tropic.spot_intro q8 q20 20 _ 35 rfl rfl) (Tropic.Op.maxComp q8 q12 q9 q47) :);
                                                                                                  have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 14)) q38 (Tropic.Pack.spot (Nat.pow 35 20)) q49 :);
                                                                                                  (Tropic.Lin.finish q8 q20 false q13 false (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.spot_intro q8 q20 5 q13 35 rfl rfl) (Tropic.Pack.plus
                                                                                                  (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 20)) (Tropic.Pack.spot (Nat.pow 35 14))) (Tropic.Pack.swap
                                                                                                  (Tropic.Pack.spot (Nat.pow 35 5))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 14)) (Tropic.Pack.spot (Nat.pow 35 20))))
                                                                                                  (Tropic.Lin.plus _ _ _ _ _ q48 _ q50) 0 (@Tropic.checked q8 q20 _ 35 rfl rfl) q46 :) :); have q54 := (fun (q41 : Tropic.Cmp q8 q29 q13 q17) =>
                                                                                                  Tropic.Step.cmp_link _ _ _ _ q41 q46 (Classical.byContradiction q52) :); have q55 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                                                                  (Tropic.spot_intro q8 q20 19 q17 35 rfl rfl) q54 :); have q58 := (fun (q35 : ¬Tropic.Cmp q8 q29 q13 q5) =>
                                                                                                  have q40 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q8 q20 4 q5 35 rfl rfl) q35 :); have q56 := (Tropic.Lin.plus _ _ _ _
                                                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4))) q40 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 19))) q55 :);
                                                                                                  (Tropic.Lin.finish q8 q20 false q13 true (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.spot_intro q8 q20 5 q13 35 rfl rfl) (Tropic.Pack.plus
                                                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 18)) (Tropic.Pack.spot
                                                                                                  (Nat.pow 35 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                  (Nat.pow 35 19)) (Tropic.Pack.spot (Nat.pow 35 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5))))) (Tropic.Pack.spot
                                                                                                  (Nat.pow 35 14))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                  (Nat.pow 35 19))))) (Tropic.Lin.plus _ _ _ _ _ q39 _ q56) 0 (@Tropic.checked q8 q20 _ 35 rfl rfl) q46 :) :); have q61 := (fun
                                                                                                  (q34 : Tropic.Good q8 false false q4) => have q59 := (Tropic.Step.prod_left q8 q4 (Slot.nu s) q5 rfl q34 :); (Tropic.Step.cmp_link _ _ _ _
                                                                                                  (Classical.byContradiction q58) q46 q59 :) :); have q63 := (fun (q28 : ¬Tropic.Cmp q8 q29 q4 q10) =>
                                                                                                  have q32 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q20 12 q10 35 rfl rfl) q28 :);
                                                                                                  have q33 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 14)) q31 (Tropic.Pack.spot (Nat.pow 35 12)) q32 :);
                                                                                                  (Tropic.Lin.finish q8 q20 false q4 false (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.spot_intro q8 q20 2 q4 35 rfl rfl) (Tropic.Pack.plus
                                                                                                  (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 12)) (Tropic.Pack.spot (Nat.pow 35 14))) (Tropic.Pack.swap
                                                                                                  (Tropic.Pack.spot (Nat.pow 35 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 14)) (Tropic.Pack.spot (Nat.pow 35 12))))
                                                                                                  (Tropic.Lin.plus _ _ _ _ _ q30 _ q33) 0 (@Tropic.checked q8 q20 _ 35 rfl rfl) q61 :) :); have q64 := (Tropic.Step.cmp_link _ _ _ _
                                                                                                  (Classical.byContradiction q63) q61 :); have q65 := (Tropic.Step.of_zero _ (Tropic.Op.sub q8 q4 (x - y)) true (Tropic.Op.maxComp q8 q9
                                                                                                  (x - y) q64) :); have q73 := (fun (q70 : Tropic.Good q8 true true q10) => have q71 := (Tropic.Step.sign_zero _ q10 (Tropic.Op.maxX q8 q9
                                                                                                  (x - y)) q70 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q63) q61 q71 :) :); have q75 := (fun (q6 : ¬Tropic.Promo q8 true q10
                                                                                                  (max (x - y) 0)) => have q68 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0)))
                                                                                                  (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q66 q6) (Tropic.Pack.spot (Nat.pow 35 17)) q67 :); have q69 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                                                  (Tropic.Pack.spot (Nat.pow 35 15))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q21 q65) _ q68 :); (Tropic.Lin.finish q8 q20 true q10 true
                                                                                                  (Tropic.Pack.spot (Nat.pow 35 12)) (@Tropic.spot_intro q8 _ 12 q10 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                  (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 12)) (Tropic.Pack.spot (Nat.pow 35 14))) (Tropic.Pack.swap
                                                                                                  (Tropic.Pack.spot (Nat.pow 35 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 15))
                                                                                                  (Tropic.Pack.spot (Nat.pow 35 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 17)) (Tropic.Pack.spot (Nat.pow 35 16))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                  (Nat.pow 35 0))))))) (Tropic.Pack.spot (Nat.pow 35 14))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 15)))
                                                                                                  (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))) (Tropic.Pack.spot (Nat.pow 35 17)))))
                                                                                                  (Tropic.Lin.plus _ _ _ _ _ q27 _ q69) 0 (@Tropic.checked q8 q20 _ 35 rfl rfl) q73 :) :); have q76 := (Tropic.Step.promo_cmp _ _ _ _
                                                                                                  (Classical.byContradiction q75) :); have q79 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q20 1 q11 35 rfl rfl) _ _
                                                                                                  (Tropic.spot_intro q8 q20 5 q13 35 rfl rfl) (Classical.byContradiction q43) q45 (Tropic.Mag.rootMark q8 q3) :);
                                                                                                  have q80 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q20 q3 _ (@Tropic.Mag.ofMul q8 q20 q4 _
                                                                                                  (Tropic.spot_intro q8 q20 2 q4 35 rfl rfl) _ _ (@Tropic.spot_intro q8 q20 3 _ 35 rfl rfl) q5 _ (Tropic.spot_intro q8 q20 4 q5 35 rfl rfl) rfl
                                                                                                  (@Tropic.Step.cmp_link q8 q29 q13 q5 (Classical.byContradiction q58) q46))) _ q79 :); have q81 := (Tropic.Mag.plus _ _ _ _
                                                                                                  (Tropic.Mag.times _ _ _ _ q78 3) _ q80 :); have q126 := (Tropic.Mag.plus _ _ _ _ q125 _ (@Tropic.Mag.plus q8 q20 q3 _
                                                                                                  (@Tropic.Mag.weak q8 q20 q3 q29 q14 _ (Tropic.spot_intro q8 q20 8 q14 35 rfl rfl) _ _ q102 q124 q93 (Tropic.Mag.twoMark q8 q3)) _
                                                                                                  (@Tropic.Mag.weak q8 q20 q3 q29 q13 _ (Tropic.spot_intro q8 q20 5 q13 35 rfl rfl) q5 _ (Tropic.spot_intro q8 q20 4 q5 35 rfl rfl)
                                                                                                  (Classical.byContradiction q58) q46 (Tropic.Mag.twoMark q8 q3))) :); have q130 := (Tropic.Mag.weak _ _ _ q29 _ _
                                                                                                  (Tropic.spot_intro q8 q20 12 q10 35 rfl rfl) _ _ q66 q76 q64 (Tropic.Mag.twoMark q8 q3) :); have q134 := (fun
                                                                                                  (q131 : Tropic.Good q8 false false (Slot.nu s)) => have q132 := (Tropic.Step.prod_right q8 q4 (Slot.nu s) q5 rfl q131 :);
                                                                                                  (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q58) q46 q132 :) :); have q140 := (fun (q129 : Tropic.Cmp q8 q29 (Slot.nu s)
                                                                                                  (Slot.mu s / Slot.a s)) => have q135 := (Tropic.Mag.weak _ _ _ _ _ _ q127 _ _ q96 q129 q134 (Tropic.Mag.twoMark q8 q3) :);
                                                                                                  have q136 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q20 q3 _ (@Tropic.Mag.weak q8 q20 q3 q29 q13 _
                                                                                                  (Tropic.spot_intro q8 q20 5 q13 35 rfl rfl) q5 _ (Tropic.spot_intro q8 q20 4 q5 35 rfl rfl) (Classical.byContradiction q58) q46
                                                                                                  (Tropic.Mag.twoMark q8 q3)) _ (@Tropic.Mag.weak q8 q20 q3 q29 q4 _ (Tropic.spot_intro q8 q20 2 q4 35 rfl rfl) q10 _
                                                                                                  (Tropic.spot_intro q8 q20 12 q10 35 rfl rfl) (Classical.byContradiction q63) q61 (Tropic.Mag.twoMark q8 q3))) _
                                                                                                  (Tropic.Mag.plus _ _ _ _ q130 _ q135) :); have q137 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q20 q3 _ q100 _
                                                                                                  (@Tropic.Mag.plus q8 q20 q3 _ q125 _ (@Tropic.Mag.weak q8 q20 q3 q29 q14 _ (Tropic.spot_intro q8 q20 8 q14 35 rfl rfl) _ _ q102 q124 q93
                                                                                                  (Tropic.Mag.twoMark q8 q3)))) _ q136 :); have q138 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q20 q3 _ q81 _
                                                                                                  (@Tropic.Mag.plus q8 q20 q3 _ q86 _ (@Tropic.Mag.plus q8 q20 q3 _ q90 _ q99))) _ q137 :);
                                                                                                  have q139 := (Tropic.Mag.forceOut _ _ _ _ _ _ q66 _ _ (Tropic.spot_intro q8 q20 1 q11 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) h)
                                                                                                  (Tropic.Step.cmp_link _ q29 _ _ q76 q64) _ q138 (@Tropic.checked q8 q20 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q139 :) :); have q145 := (fun
                                                                                                  (q128 : ¬Tropic.Cmp q8 q29 (Slot.nu s) q16) => have q141 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                                                                  (Tropic.spot_intro q8 q20 13 q16 35 rfl rfl) q128 :); have q142 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                  (Nat.pow 35 10))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q96 q140) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13))) q141 :);
                                                                                                  have q143 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q20 _ _ _ (@Tropic.Lin.radd q8 q20 q16 _
                                                                                                  (Tropic.spot_intro q8 q20 13 q16 35 rfl rfl) _ _ q96 _ _ q127 (@Tropic.Op.subRow q8 _ _))) _ q142 :); (Tropic.Lin.finish q8 q20 false
                                                                                                  (Slot.nu s) true (Tropic.Pack.spot (Nat.pow 35 3)) q127 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                  (Nat.pow 35 13)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                  (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13))))) q143 0
                                                                                                  (@Tropic.checked q8 q20 _ 35 rfl rfl) q134 :) :); have q146 := (Tropic.Mag.weak _ _ _ _ _ _ q127 _ _
                                                                                                  (Tropic.spot_intro q8 q20 13 q16 35 rfl rfl) (Classical.byContradiction q145) q134 (Tropic.Mag.twoMark q8 q3) :); have q181 := (fun
                                                                                                  (q178 : Tropic.Good q8 true false q16) => have q179 := (Tropic.Step.sign_zero _ _ q178 (@Iff.mp _ _ (@Tropic.Op.leSub q8 _ _) (@And.right _ _
                                                                                                  (Slot.nu_bounds s))) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q145) q134 q179 :) :); have q183 := (fun
                                                                                                  (q147 : ¬Tropic.Cmp q8 q29 q16 (Slot.mu s / Slot.a s)) => have q177 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                  (Nat.pow 35 26))) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q174 q176) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10)))
                                                                                                  (Tropic.Lin.ofSmall _ _ true _ true _ _ q96 q147) :); (Tropic.Lin.finish q8 q20 true q16 false (Tropic.Pack.spot (Nat.pow 35 13))
                                                                                                  (Tropic.spot_intro q8 q20 13 q16 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                  (Tropic.Pack.spot (Nat.pow 35 26)) (Tropic.Pack.spot (Nat.pow 35 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 27)))) (Tropic.Pack.plus
                                                                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                  (Nat.pow 35 3))))) (Tropic.Pack.spot (Nat.pow 35 27))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 26)))
                                                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10))))) (Tropic.Lin.plus _ _ _ _ _ q173 _ q177) 0
                                                                                                  (@Tropic.checked q8 q20 _ 35 rfl rfl) q181 :) :); have q184 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q145) q134 :);
                                                                                                  have q185 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q20 13 q16 35 rfl rfl) _ _ q96 (Classical.byContradiction q183) q184
                                                                                                  (Tropic.Mag.twoMark q8 q3) :); have q186 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q20 q3 _ (@Tropic.Mag.weak q8 q20 q3 q29 q4 _
                                                                                                  (Tropic.spot_intro q8 q20 2 q4 35 rfl rfl) q10 _ (Tropic.spot_intro q8 q20 12 q10 35 rfl rfl) (Classical.byContradiction q63) q61
                                                                                                  (Tropic.Mag.twoMark q8 q3)) _ (@Tropic.Mag.weak q8 q20 q3 q29 q10 _ (Tropic.spot_intro q8 q20 12 q10 35 rfl rfl) _ _ q66 q76 q64
                                                                                                  (Tropic.Mag.twoMark q8 q3))) _ (Tropic.Mag.plus _ _ _ _ q146 _ q185) :); have q187 := (Tropic.Mag.plus _ _ _ _
                                                                                                  (Tropic.Mag.plus _ _ _ _ q81 _ q101) _ (Tropic.Mag.plus _ _ _ _ q126 _ q186) :); have q190 := (Tropic.Mag.forceOut _ _ _ _ _ _ q66 _ _
                                                                                                  (Tropic.spot_intro q8 q20 1 q11 35 rfl rfl) q188 (Tropic.Step.cmp_link _ q29 _ _ q76 q64) _ q187 q189 :); (Tropic.Mag.finish _ _ q190 :)
                                                                                                exact Classical.byContradiction q191))

theorem slot_ev (hs : s.Mod z.u) (hx : z.Width x) (hy : z.u.Mod y)
    (h : x ≤ₐ[z.u.v] y) :
    (z.sec x).Budget z.u (z.slot s y .canon) (z.ev s x) 0 := by
  have f := z.slot_arrow_ev (s := s) (by (set_option backward.isDefEq.respectTransparency false in
                                          let q2 := z.toParams
                                          have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                          let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                          let q5 := q2.toSettings
                                          let q6 := slotCap q2
                                          let q7 := Tropic.Step.one q4
                                          have q8 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v q5.u) q6 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap q2)))
                                          let q9 := Tropic.Step.two q4
                                          have q10 := @Iff.mp _ (¬Tropic.Cmp q4 q9 (Scale.v q5.G) q7) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q5))
                                          have q11 := Tropic.Step.cmp_link q4 (Scale.v q5.sharp) (Scale.v q5.G) q7 (@And.right _ _ (@Settings.on_sharp q5)) (Tropic.Step.cmp_z _ _ _ _ q10)
                                          let q13 := HB.a (Slot.I s)
                                          let q14 := Tropic.Step.zero q4
                                          let q15 := (Slot.a s)⁻¹
                                          have q19 := fun (q12 : Tropic.Good q4 false false q13) => have q16 := (Iff.mpr (Tropic.Step.inv_good q4 q13 q15 rfl false false) q12 :); have q17 := (Iff.mp
                                            (Tropic.Step.inv_good q4 q13 q15 rfl true true) (Tropic.Step.of_zero q4 q15 true q16) :);
                                            (@Iff.mp (0 < q13) (¬Tropic.Good q4 true true q13) (Tropic.Op.ltNot q4 q14 q13) (HB.a_pos (Slot.I s)) q17 :)
                                          let q20 := Tropic.Op.sub q4 q6 q7
                                          let q21 := Tropic.Op.sub q4 (HB.b (Slot.I s)) q6
                                          have q22 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                          let q23 := Tropic.Op.sub q4 (HB.b (Slot.I s)) (2 * Slot.a s)
                                          let q24 := Tropic.Op.sub q4 q15 q6
                                          let q25 : (Tropic.Basis q4) := { base := 19, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q7) (Tropic.fork q4 1 (fun h => q6) fun h => q13)) (Tropic.fork q4 3 (fun h => q20)
                                                                             (Tropic.fork q4 4 (fun h => q21) fun h => HB.b (Slot.I s)))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => 2 * Slot.a s) (Tropic.fork q4 7 (fun h => q23) fun h =>
                                            q15)) (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => q24) fun h => Tropic.Op.sub q4 (Slot.t s) q6) (Tropic.fork q4 11 (fun h => Slot.t s) fun h => Tropic.Op.sub q4 (HB.b (Slot.I s)) q13))) }
                                          have q26 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q25 2 q13 19 rfl rfl) _ _ (Tropic.spot_intro q4 q25 0 q7 19 rfl rfl) (And.left hs) q19 (Tropic.Mag.rootMark q4 (Scale.v q5.u))
                                          have q30 := fun (q28 : Tropic.Cmp q4 q9 q6 q7) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q4 q25 _ _ q7 _ (Tropic.spot_intro q4 q25 0 q7 19 rfl rfl) q6 _
                                            (Tropic.spot_intro q4 q25 1 q6 19 rfl rfl) q8 q11 _ (@Tropic.Mag.weak q4 q25 _ q9 q6 _ (Tropic.spot_intro q4 q25 1 q6 19 rfl rfl) q7 _ (Tropic.spot_intro q4 q25 0 q7 19 rfl rfl) q28
                                            (@Tropic.Step.cmp_z q4 _ q6 q7 q8) (@Tropic.Mag.twoMark q4 _)) (@Tropic.checked q4 q25 _ 19 rfl rfl))
                                          have q31 := Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q25 0 q7 19 rfl rfl) q30
                                          have q36 := fun (q27 : ¬Tropic.Cmp q4 q9 q6 q20) => have q32 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q25 3 q20 19 rfl rfl) q27 :); have q33 := (Tropic.Lin.plus _ _ _ _
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) q31 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) q32 :); have q34 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q25 _ q6 _
                                            (@Tropic.Lin.radd q4 q25 q20 _ (Tropic.spot_intro q4 q25 3 q20 19 rfl rfl) q7 _ (Tropic.spot_intro q4 q25 0 q7 19 rfl rfl) q6 _ (Tropic.spot_intro q4 q25 1 q6 19 rfl rfl)
                                            (@Tropic.Op.subRow q4 q6 q7))) _ q33 :); (Tropic.Lin.finish q4 q25 false q6 true (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q4 q25 1 q6 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))
                                                                                        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))) q34 0
                                                                                        (@Tropic.checked q4 q25 _ 19 rfl rfl) (@Tropic.Step.cmp_z q4 _ q6 q7 q8) :)
                                          have q37 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q25 1 q6 19 rfl rfl) _ _ (Tropic.spot_intro q4 q25 3 q20 19 rfl rfl) (Classical.byContradiction q36) (Tropic.Step.cmp_z _ _ _ _ q8)
                                            (Tropic.Mag.twoMark q4 (Scale.v q5.u))
                                          have q39 := Tropic.spot_intro q4 q25 6 (2 * Slot.a s) 19 rfl rfl
                                          have q40 := Tropic.Op.scaleMul q4 2 q13 (2 * Slot.a s) 1 2 rfl (Tropic.Op.castRow q4 2)
                                          have q41 := Tropic.Lin.rscale _ _ _ _ q39 _ _ (Tropic.spot_intro q4 q25 2 q13 19 rfl rfl) _ _ q40
                                          have q42 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q25 _ (@Tropic.Lin.radd q4 q25 q21 _ (@Tropic.spot_intro q4 q25 4 q21 19 rfl rfl) q6 _ (Tropic.spot_intro q4 q25 1 q6 19 rfl rfl) _ _
                                            (@Tropic.spot_intro q4 q25 5 _ 19 rfl rfl) (@Tropic.Op.subRow q4 _ q6))) _ (Tropic.Lin.rzNeg _ _ _ q41)
                                          have q43 := Tropic.spot_intro q4 q25 5 (HB.b (Slot.I s)) 19 rfl rfl
                                          have q44 := Tropic.Op.subRow q4 (HB.b (Slot.I s)) (2 * Slot.a s)
                                          have q45 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q25 7 q23 19 rfl rfl) _ _ q39 _ _ q43 q44
                                          have q46 := Tropic.Lin.rzPlus _ _ _ q45 _ (@Tropic.Lin.rzNeg q4 q25 _ (@Tropic.Lin.radd q4 q25 q20 _ (Tropic.spot_intro q4 q25 3 q20 19 rfl rfl) q7 _ (Tropic.spot_intro q4 q25 0 q7 19 rfl rfl) q6 _
                                            (Tropic.spot_intro q4 q25 1 q6 19 rfl rfl) (@Tropic.Op.subRow q4 q6 q7)))
                                          have q47 := Tropic.Lin.ofZero _ _ true q20 _ (Tropic.Lin.rzPlus _ _ _ q42 _ q46)
                                          have q50 := fun (q48 : ¬Tropic.Good q4 true false q7) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q48)
                                          have q51 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro q4 q25 0 q7 19 rfl rfl) (Classical.byContradiction q50)
                                          have q52 := Tropic.Lin.plus _ _ _ _ _ q47 (Tropic.Pack.spot (Nat.pow 19 0)) q51
                                          have q57 := fun (q54 : Tropic.Good q4 false false q20) => have q55 := (@Iff.mpr _ (Tropic.Good q4 true true q20) (Tropic.Op.leSub q4 q6 q7) (Tropic.Step.of_zero _ _ true q54) :);
                                            (@Iff.mp (1 < q6) _ (Tropic.Op.ltNot q4 q7 q6) (And.left (gaps_slotCap q2)) q55 :)
                                          have q60 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q25 4 q21 19 rfl rfl) _ _ (Tropic.spot_intro q4 q25 1 q6 19 rfl rfl) _ _ q43 (Tropic.Op.subRow q4 (HB.b (Slot.I s)) q6)
                                          have q61 := Tropic.Lin.rzPlus _ _ _ q60 _ (@Tropic.Lin.rzNeg q4 q25 _ (@Tropic.Lin.radd q4 q25 q24 _ (@Tropic.spot_intro q4 q25 9 q24 19 rfl rfl) q6 _
                                            (Tropic.spot_intro q4 q25 1 q6 19 rfl rfl) q15 _ (@Tropic.spot_intro q4 q25 8 q15 19 rfl rfl) (@Tropic.Op.subRow q4 q15 q6)))
                                          have q62 := Tropic.Lin.rzPlus _ _ _ q61 _ (@Tropic.Lin.rzPlus q4 q25 _ q41 _ (@Tropic.Lin.rzNeg q4 q25 _ q45))
                                          have q65 := fun (q63 : ¬Tropic.Good q4 true false q15) => @Iff.mp (0 < q13) (¬Tropic.Good q4 true true q13) (Tropic.Op.ltNot q4 q14 q13) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                            (Tropic.Step.inv_good q4 q13 q15 rfl true true) (@Tropic.Step.sign_cover q4 q15 q63))
                                          have q66 := Iff.mp (Tropic.Step.inv_good q4 q13 q15 rfl true false) (Classical.byContradiction q65)
                                          have q67 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (Tropic.spot_intro q4 q25 2 q13 19 rfl rfl) q66
                                          have q68 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 2)) q67 2
                                          have q69 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q21 _ q62) _ q68
                                          have q73 := fun (q71 : Tropic.Good q4 false false q15) => @Iff.mp (0 < q13) (¬Tropic.Good q4 true true q13) (Tropic.Op.ltNot q4 q14 q13) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                            (Tropic.Step.inv_good q4 q13 q15 rfl true true) (@Tropic.Step.of_zero q4 q15 _ q71))
                                          have q74 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q25 8 q15 19 rfl rfl) _ _ (Tropic.spot_intro q4 q25 0 q7 19 rfl rfl) (@And.left _ _ (@And.right _ _ hs)) q73 (Tropic.Mag.rootMark q4
                                            (Scale.v q5.u))
                                          have q80 := Tropic.spot_intro q4 q25 11 (Slot.t s) 19 rfl rfl
                                          have q83 := fun (q81 : Tropic.Good q4 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q4 true true (Slot.t s)) (Tropic.Op.ltNot q4 q14 (Slot.t s)) (Slot.t_pos s)
                                            (Tropic.Step.of_zero q4 (Slot.t s) true q81)
                                          have q84 := Tropic.Mag.weak _ _ _ _ _ _ q80 _ _ (Tropic.spot_intro q4 q25 0 q7 19 rfl rfl) (@And.right _ _ (@And.right _ _ hs)) q83 (Tropic.Mag.rootMark q4 (Scale.v q5.u))
                                          have q86 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q25 9 q24 19 rfl rfl) _ _ (Tropic.spot_intro q4 q25 1 q6 19 rfl rfl) _ _ (Tropic.spot_intro q4 q25 8 q15 19 rfl rfl)
                                            (Tropic.Op.subRow q4 q15 q6)
                                          have q87 := Tropic.Lin.rzPlus _ _ _ q86 _ (@Tropic.Lin.rzNeg q4 q25 _ (@Tropic.Lin.radd q4 q25 _ _ (@Tropic.spot_intro q4 q25 10 _ 19 rfl rfl) q6 _ (Tropic.spot_intro q4 q25 1 q6 19 rfl rfl) _ _ q80
                                            (@Tropic.Op.subRow q4 _ q6)))
                                          have q88 := Tropic.Lin.ofGood _ _ _ q24 _ _ _ (Tropic.spot_intro q4 q25 8 q15 19 rfl rfl) (Classical.byContradiction q65)
                                          have q89 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q24 _ q87) (Tropic.Pack.spot (Nat.pow 19 8)) q88
                                          have q113 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q25 _ (@Tropic.Lin.radd q4 q25 _ _ (@Tropic.spot_intro q4 q25 12 _ 19 rfl rfl) q13 _ (Tropic.spot_intro q4 q25 2 q13 19 rfl rfl) _ _ q43
                                            (@Tropic.Op.subRow q4 _ q13))) _ (@Tropic.Lin.rzPlus q4 q25 _ (Tropic.Lin.rzNeg _ _ _ q41) _ q45)
                                          have q117 := fun (q115 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 (HB.b (Slot.I s)) q13)) => Iff.mp (Tropic.Op.ltNot q4 q13 (HB.b (Slot.I s))) (HB.lt (Slot.I s)) (@Iff.mpr _ _
                                            (@Tropic.Op.leSub q4 _ q13) (@Tropic.Step.sign_cover q4 _ q115))
                                          have q118 := Tropic.Lin.ofGood _ _ _ q23 _ _ _ (@Tropic.spot_intro q4 q25 12 _ 19 rfl rfl) (Classical.byContradiction q117)
                                          have q136 := Tropic.Op.leSub q4 (HB.b (Slot.I s)) (2 * Slot.a s)
                                          have q137 := @Iff.mp _ (Tropic.Good q4 true true q23) q136 (b_le s)
                                          have q138 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro q4 q25 7 q23 19 rfl rfl) q137
                                          have q143 := fun (q141 : Tropic.Good q4 true true q20) => @Iff.mp (1 < q6) _ (Tropic.Op.ltNot q4 q7 q6) (And.left (gaps_slotCap q2)) (@Iff.mpr _ _ (Tropic.Op.leSub q4 q6 q7) q141)
                                          have q149 := fun (q1 : ¬Live q2 s) => have q132 := (fun (q53 : Tropic.Promo q4 false q20 q21) => have q58 := (Tropic.Mag.weak _ _ _ q9 _ _ (Tropic.spot_intro q4 q25 3 q20 19 rfl rfl) _ _
                                            (Tropic.spot_intro q4 q25 4 q21 19 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q53) q57 (Tropic.Mag.twoMark q4 (Scale.v q5.u)) :); have q77 := (fun (q70 : Tropic.Cmp q4 q9 q21 q15) =>
                                            have q75 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q74 _ q37) _ (@Tropic.Mag.plus q4 q25 _ _ q58 _ (@Tropic.Mag.weak q4 q25 _ q9 q21 _ (Tropic.spot_intro q4 q25 4 q21 19 rfl rfl) q15 _
                                            (Tropic.spot_intro q4 q25 8 q15 19 rfl rfl) q70 (@Tropic.Step.cmp_link q4 q9 q20 q21 (Tropic.Step.promo_cmp _ _ _ _ q53) q57) (Tropic.Mag.twoMark q4 (Scale.v q5.u)))) :);
                                            have q76 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q25 0 q7 19 rfl rfl) _ _ (Tropic.spot_intro q4 q25 1 q6 19 rfl rfl) q8 q11 _ q75 (@Tropic.checked q4 q25 _ 19 rfl rfl) :);
                                            (Tropic.Mag.finish _ _ q76 :) :); have q78 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q25 8 q15 19 rfl rfl) q77 :); have q98 := (Tropic.Step.cmp_link _ q9 _ _
                                            (Tropic.Step.promo_cmp _ _ _ _ q53) q57 :); have q104 := (fun (q79 : Tropic.Promo q4 false q21 q24) => have q93 := (fun (q90 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 (Slot.t s) q6)) =>
                                            have q91 := (And.intro (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q15 q6) (@Tropic.Step.sign_cover q4 q24 (@Tropic.Step.promo_sign q4 q21 q24 _ q79))) (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ q6)
                                            (@Tropic.Step.sign_cover q4 _ q90)) :); have q92 := (And.intro (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ q6) (@Tropic.Step.sign_cover q4 q21 (@Tropic.Step.promo_sign q4 q20 q21 _ q53))) q91 :);
                                            (q1 q92 :) :); have q94 := (Tropic.Lin.ofGood _ _ _ q24 _ _ _ (@Tropic.spot_intro q4 q25 10 _ 19 rfl rfl) (Classical.byContradiction q93) :); have q97 := (fun (q85 : ¬Tropic.Cmp q4 q9 q24
                                            (Slot.t s)) => have q95 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q80 q85) (Tropic.Pack.spot
                                            (Nat.pow 19 10)) q94 :); (Tropic.Lin.finish q4 q25 true q24 false (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.spot_intro q4 q25 9 q24 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))) (Tropic.Pack.swap
                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11)))))) (Tropic.Pack.spot
                                            (Nat.pow 19 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))) (Tropic.Pack.spot (Nat.pow 19 10)))) (Tropic.Lin.plus _ _ _ _ _ q89 _ q95) 0
                                            (@Tropic.checked q4 q25 _ 19 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q79) :) :); have q99 := (Tropic.Step.cmp_link _ q9 _ _ (Tropic.Step.promo_cmp _ _ _ _ q79) q98 :);
                                            have q100 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q25 9 q24 19 rfl rfl) _ _ q80 (Classical.byContradiction q97) q99 (Tropic.Mag.twoMark q4 (Scale.v q5.u)) :);
                                            have q101 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 q25 _ q9 q21 _ (Tropic.spot_intro q4 q25 4 q21 19 rfl rfl) q24 _ (Tropic.spot_intro q4 q25 9 q24 19 rfl rfl)
                                            (@Tropic.Step.promo_cmp q4 q21 q24 _ q79) (@Tropic.Step.cmp_link q4 q9 q20 q21 (Tropic.Step.promo_cmp _ _ _ _ q53) q57) (Tropic.Mag.twoMark q4 (Scale.v q5.u))) _ q100 :);
                                            have q102 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q84 _ q37) _ (Tropic.Mag.plus _ _ _ _ q58 _ q101) :); have q103 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                            (Tropic.spot_intro q4 q25 0 q7 19 rfl rfl) _ _ (Tropic.spot_intro q4 q25 1 q6 19 rfl rfl) q8 q11 _ q102 (@Tropic.checked q4 q25 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q103 :) :);
                                            have q105 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q25 9 q24 19 rfl rfl) q104 :); have q110 := (fun (q59 : ¬Tropic.Cmp q4 q9 q21 q23) =>
                                            have q106 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q4 q25 7 q23 19 rfl rfl) q59 :); have q107 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 9)) q105
                                            (Tropic.Pack.spot (Nat.pow 19 7)) q106 :); have q108 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))) q78 _ q107 :); (Tropic.Lin.finish q4 q25 true q21 false
                                            (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.spot_intro q4 q25 4 q21 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                            (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                            (Nat.pow 19 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 2)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7))
                                            (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 2)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap
                                            (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 7))))) (Tropic.Lin.plus _ _ _ _ _ q69 _ q108) 0
                                            (@Tropic.checked q4 q25 _ 19 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q53) :) :); have q111 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q25 4 q21 19 rfl rfl) _ _
                                            (Tropic.spot_intro q4 q25 7 q23 19 rfl rfl) (Classical.byContradiction q110) q98 (Tropic.Mag.twoMark q4 (Scale.v q5.u)) :); have q124 := (fun (q121 : Tropic.Good q4 true false q23) =>
                                            have q122 := (Tropic.Step.sign_zero _ _ q121 (@Iff.mp _ _ (@Tropic.Op.leSub q4 _ _) (@b_le s)) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q110) q98 q122 :) :); have q126 := (fun
                                            (q112 : ¬Tropic.Cmp q4 q9 q23 q13) => have q114 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q25 2 q13 19 rfl rfl) q112 :); have q119 := (Tropic.Lin.plus _ _ _ _
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) q114 (Tropic.Pack.spot (Nat.pow 19 12)) q118 :); have q120 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q23 _ q113) _ q119 :);
                                            (Tropic.Lin.finish q4 q25 true q23 false (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.spot_intro q4 q25 7 q23 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 12)) (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                            (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 2)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                            (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.spot
                                            (Nat.pow 19 12)))) q120 0 (@Tropic.checked q4 q25 _ 19 rfl rfl) q124 :) :); have q127 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q110) q98 :);
                                            have q128 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q25 7 q23 19 rfl rfl) _ _ (Tropic.spot_intro q4 q25 2 q13 19 rfl rfl) (Classical.byContradiction q126) q127 (Tropic.Mag.twoMark q4
                                            (Scale.v q5.u)) :); have q129 := (Tropic.Mag.plus _ _ _ _ q58 _ (Tropic.Mag.plus _ _ _ _ q111 _ q128) :); have q130 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q4 q25 _ _ q26 _ q37) _ q129 :);
                                            have q131 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q25 0 q7 19 rfl rfl) _ _ (Tropic.spot_intro q4 q25 1 q6 19 rfl rfl) q8 q11 _ q130 (@Tropic.checked q4 q25 _ 19 rfl rfl) :);
                                            (Tropic.Mag.finish _ _ q131 :) :); have q133 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q25 4 q21 19 rfl rfl) q132 :); have q145 := (fun (q38 : ¬Tropic.Cmp q4 q9 q20 q13) =>
                                            have q134 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q25 2 q13 19 rfl rfl) q38 :); have q135 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 19 2))) q134 2 :); have q139 := (Tropic.Lin.plus _ _ _ _ _ q135 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) q138 :); have q140 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                            (Nat.pow 19 4)) q133 _ q139 :); (Tropic.Lin.finish q4 q25 true q20 true (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.spot_intro q4 q25 3 q20 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 19 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 2)) 2)))))
                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.swap
                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))))) (Tropic.Pack.spot (Nat.pow 19 0)))
                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) 2) (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 19 7)))))) (Tropic.Lin.plus _ _ _ _ _ q52 _ q140) 0 (@Tropic.checked q4 q25 _ 19 rfl rfl) q143 :) :); have q146 := (Tropic.Mag.weak _ _ _ _ _ _
                                            (Tropic.spot_intro q4 q25 3 q20 19 rfl rfl) _ _ (Tropic.spot_intro q4 q25 2 q13 19 rfl rfl) (Classical.byContradiction q145) q57 (Tropic.Mag.twoMark q4 (Scale.v q5.u)) :);
                                            have q147 := (Tropic.Mag.plus _ _ _ _ q26 _ (Tropic.Mag.plus _ _ _ _ q37 _ q146) :); have q148 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 19 rfl rfl) _ _
                                            (@Tropic.spot_intro _ _ 1 _ 19 rfl rfl) q8 q11 _ q147 (@Tropic.checked q4 q25 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q148 :)
                                          exact Classical.byContradiction q149)) hx (y := x) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                  let q2 := z.toSettings
                                                                                                  let q3 := q2.u
                                                                                                  have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                  let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                                                  let q6 := Tropic.Step.one q5
                                                                                                  have q7 := @Iff.mp _ (¬Tropic.Cmp q5 (Tropic.Step.two q5) (Scale.v q2.G) q6) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q2))
                                                                                                  have q8 := Tropic.Step.cmp_link q5 (Scale.v q2.sharp) (Scale.v q2.G) q6 (@And.right _ _ (@Settings.on_sharp q2))
                                                                                                    (Tropic.Step.cmp_z _ _ _ _ q7)
                                                                                                  have q10 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => x)
                                                                                                                                        fun h => max (x - y) 0)) (Tropic.fork q5 3 (fun h => x - y) (Tropic.fork q5 4 (fun h => y) fun h =>
                                                                                                    Tropic.Op.sub q5 (max (x - y) 0) (x - y))) }) 3 (x - y) 11 rfl rfl
                                                                                                  have q11 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => x)
                                                                                                                                        fun h => max (x - y) 0)) (Tropic.fork q5 3 (fun h => x - y) (Tropic.fork q5 4 (fun h => y) fun h =>
                                                                                                    Tropic.Op.sub q5 (max (x - y) 0) (x - y))) }) 4 y 11 rfl rfl
                                                                                                  have q12 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => x)
                                                                                                                                        fun h => max (x - y) 0)) (Tropic.fork q5 3 (fun h => x - y) (Tropic.fork q5 4 (fun h => y) fun h =>
                                                                                                    Tropic.Op.sub q5 (max (x - y) 0) (x - y))) }) 1 x 11 rfl rfl
                                                                                                  have q13 := Tropic.Lin.radd _ _ _ _ q10 _ _ q11 _ _ q12 (Tropic.Op.subRow q5 x y)
                                                                                                  have q14 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 5 _ 11 rfl rfl) _ _ q10 _ _
                                                                                                    (@Tropic.spot_intro q5 _ 2 _ 11 rfl rfl) (@Tropic.Op.subRow q5 _ _))
                                                                                                  have q15 := Tropic.Lin.ofZero _ _ true x _ (Tropic.Lin.rzPlus _ _ _ q13 _ q14)
                                                                                                  have q21 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => x)
                                                                                                                                        fun h => max (x - y) 0)) (Tropic.fork q5 3 (fun h => x - y) (Tropic.fork q5 4 (fun h => y) fun h =>
                                                                                                    Tropic.Op.sub q5 (max (x - y) 0) (x - y))) }) 2 (max (x - y) 0) 11 rfl rfl
                                                                                                  have q22 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => x)
                                                                                                                                        fun h => max (x - y) 0)) (Tropic.fork q5 3 (fun h => x - y) (Tropic.fork q5 4 (fun h => y) fun h =>
                                                                                                    Tropic.Op.sub q5 (max (x - y) 0) (x - y))) }) 5 (Tropic.Op.sub q5 (max (x - y) 0) (x - y)) 11 rfl rfl
                                                                                                  have q23 := Tropic.Lin.ofGood _ _ true x false _ _ q22 (Tropic.Op.maxX q5 (x - y) (Tropic.Step.zero q5))
                                                                                                  let q27 := Scale.v q3
                                                                                                  have q33 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => x)
                                                                                                                                        fun h => max (x - y) 0)) (Tropic.fork q5 3 (fun h => x - y) (Tropic.fork q5 4 (fun h => y) fun h =>
                                                                                                    Tropic.Op.sub q5 (max (x - y) 0) (x - y))) }) 0 q6 11 rfl rfl
                                                                                                  have q34 := @Iff.mp _ (¬Tropic.Cmp q5 q27 q6 (max (x - y) 0)) (@Iff.refl _) h
                                                                                                  have q37 := Tropic.checked q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => x) fun h =>
                                                                                                                                     max (x - y) 0)) (Tropic.fork q5 3 (fun h => x - y) (Tropic.fork q5 4 (fun h => y) fun h => Tropic.Op.sub q5
                                                                                                    (max (x - y) 0) (x - y))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                    (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                    (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))) 11 rfl rfl
                                                                                                  have q39 := fun (q1 : ¬Scale.Mod q3 x) => have q19 := (fun (q16 : Tropic.Promo q5 true x y) => have q17 := (Tropic.Mag.plus _ _ _ _
                                                                                                    (@Tropic.Mag.weak q5 _ _ _ y _ q11 q6 _ (@Tropic.spot_intro q5 _ 0 q6 11 rfl rfl) hy (@Tropic.Step.cmp_link q5 _ x y
                                                                                                    (@Tropic.Step.promo_cmp q5 x y _ q16) (@Tropic.Step.cmp_z q5 _ x q6 q1)) (@Tropic.Mag.rootMark q5 _)) _
                                                                                                    (@Tropic.Mag.weak q5 _ _ _ x _ q12 y _ q11 (@Tropic.Step.promo_cmp q5 x y _ q16) (@Tropic.Step.cmp_z q5 _ x q6 q1)
                                                                                                    (@Tropic.Mag.twoMark q5 _)) :); have q18 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 q6 11 rfl rfl) _ _ q12 q1 q8 _ q17
                                                                                                    (@Tropic.checked q5 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q18 :) :); have q20 := (Tropic.Lin.plus _ _ _ _ _ q15 (Tropic.Pack.swap
                                                                                                    (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q11 q19) :); have q28 := (fun (q25 : Tropic.Good q5 true true x) =>
                                                                                                    have q26 := (Tropic.Step.sign_zero q5 x (@And.left _ _ hx) q25 :); (Tropic.Step.cmp_z q5 q27 x q6 q1 q26 :) :); have q30 := (fun
                                                                                                    (q9 : ¬Tropic.Promo q5 true x (max (x - y) 0)) => have q24 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))
                                                                                                    (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q21 q9) (Tropic.Pack.spot (Nat.pow 11 5)) q23 :); (Tropic.Lin.finish q5
                                                                                                    ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => x) fun h => max (x - y) 0))
                                                                                                         (Tropic.fork q5 3 (fun h => x - y) (Tropic.fork q5 4 (fun h => y) fun h => Tropic.Op.sub q5 (max (x - y) 0) (x - y))) }) true x true
                                                                                                    (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q5 _ 1 x 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                    (Nat.pow 11 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 3)))
                                                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus
                                                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.spot (Nat.pow 11 5)))) (Tropic.Lin.plus _ _ _ _ _ q20 _ q24) 0
                                                                                                    (@Tropic.checked q5 _ _ 11 rfl rfl) q28 :) :); have q31 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q30) :);
                                                                                                    have q32 := (Tropic.Step.cmp_link _ (Tropic.Step.two q5) _ _ q31 (Tropic.Step.cmp_z q5 q27 x q6 q1) :);
                                                                                                    have q35 := (Tropic.Mag.strong _ _ q27 _ _ _ q21 _ _ q33 q34 q32 :); have q36 := (Tropic.Mag.plus _ _ _ _ q35 _
                                                                                                    (@Tropic.Mag.weak q5 _ q27 _ x _ q12 _ _ q21 q31 (Tropic.Step.cmp_z q5 q27 x q6 q1) (@Tropic.Mag.twoMark q5 q27)) :);
                                                                                                    have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _ q33 _ _ q12 q1 q8 _ q36 q37 :); (Tropic.Mag.finish _ _ q38 :)
                                                                                                  exact Classical.byContradiction q39)) (by 
                                                                         (set_option backward.isDefEq.respectTransparency false in
                                                                          let q2 := z.toSettings
                                                                          let q3 := Scale.v q2.sharp
                                                                          have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                          let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                          let q6 := max (x - x) 0
                                                                          let q7 := Tropic.Op.sub q5 q6 (x - x)
                                                                          let q8 := Tropic.Step.zero q5
                                                                          let q9 : (Tropic.Basis q5) := { base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => x - x) (Tropic.fork q5 1 (fun h => x) fun h => q7)) (Tropic.fork q5 3
                                                                            (fun h => q6) (Tropic.fork q5 4 (fun h => Tropic.Op.sub q5 q6 q8) fun h => q8)) }
                                                                          have q10 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q9 2 q7 13 rfl rfl) _ _ (Tropic.spot_intro q5 q9 0 (x - x) 13 rfl rfl) _ _
                                                                            (Tropic.spot_intro q5 q9 3 q6 13 rfl rfl) (Tropic.Op.subRow q5 q6 (x - x))
                                                                          have q11 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q5 q9 4 _ 13 rfl rfl) _ _ (Tropic.spot_intro q5 q9 5 q8 13 rfl rfl) _ _
                                                                            (Tropic.spot_intro q5 q9 3 q6 13 rfl rfl) (Tropic.Op.subRow q5 q6 q8)
                                                                          have q12 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q10) _ q11
                                                                          have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q9 0 (x - x) 13 rfl rfl) _ _ (Tropic.spot_intro q5 q9 1 x 13 rfl rfl) _ _
                                                                            (Tropic.spot_intro q5 q9 1 x 13 rfl rfl) (Tropic.Op.subRow q5 x x)
                                                                          have q14 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q13 _ q12)
                                                                          have q15 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q8)
                                                                          have q16 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q5 q9 5 q8 13 rfl rfl) q15
                                                                          let q21 := Tropic.Step.one q5
                                                                          let q23 := q2.bar
                                                                          have q24 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.u) q23 q21) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                                          have q25 := Tropic.Step.cmp_link q5 (Scale.v q2.r) q23 q21 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q24)
                                                                          have q38 := fun (q1 : ¬AlmostLE q3 x x) => have q22 := (fun (q20 : ¬Tropic.Cmp q5 q3 q21 q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q20) :);
                                                                            have q26 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q22) q25 :); have q28 := (fun (q17 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q6 q7) =>
                                                                            have q18 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q9 2 q7 13 rfl rfl) q17 :); have q19 := (Tropic.Lin.plus _ _ _ _ _
                                                                            (@Tropic.Lin.ofZero q5 q9 _ q6 _ (@Tropic.Lin.rzPlus q5 q9 _ (@Tropic.Lin.rzNeg q5 q9 _ q13) _ q10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) q18 :);
                                                                            (Tropic.Lin.finish q5 q9 false q6 true (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.spot_intro q5 q9 3 q6 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                            (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                            (Nat.pow 13 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                            (Nat.pow 13 3))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) q19 0 (@Tropic.checked q5 q9 _ 13 rfl rfl) q26 :) :);
                                                                            have q29 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q28) q26 :); have q30 := (Tropic.Step.of_zero _ (Tropic.Op.sub q5 q6 q8) true
                                                                            (Tropic.Op.maxComp q5 (x - x) q8 q29) :); have q31 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _ (@Tropic.spot_intro q5 q9 4 _ 13 rfl rfl) q30 :);
                                                                            have q32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q16 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) q31 :);
                                                                            have q36 := (fun (q33 : Tropic.Good q5 true true q7) => have q34 := (Tropic.Step.sign_zero _ q7 (Tropic.Op.maxX q5 (x - x) q8) q33 :); (Tropic.Step.cmp_link _ _ _ _
                                                                            (Classical.byContradiction q28) q26 q34 :) :); (Tropic.Lin.finish q5 q9 true q7 true (Tropic.Pack.spot (Nat.pow 13 2)) (@Tropic.spot_intro _ _ 2 _ 13 rfl rfl)
                                                                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0))
                                                                                                                              (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus
                                                                                                                              (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot
                                                                                                                              (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                              (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                              (Nat.pow 13 3)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap
                                                                                                                              (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Lin.plus _ _ _ _ _ q14 _ q32) 0
                                                                                                                              (@Tropic.checked q5 q9 _ 13 rfl rfl) q36 :)
                                                                          exact Classical.byContradiction q38))
  simpa only [Hom.id_comp,zero_add] using
    (z.slot_width hs (by (set_option backward.isDefEq.respectTransparency false in
                          let q2 := z.toSettings
                          let q3 := q2.u
                          have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                          let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                          let q6 := Tropic.Step.one q5
                          have q7 := @Iff.mp _ (¬Tropic.Cmp q5 (Tropic.Step.two q5) (Scale.v q2.G) q6) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q2))
                          have q8 := Tropic.Step.cmp_link q5 (Scale.v q2.sharp) (Scale.v q2.G) q6 (@And.right _ _ (@Settings.on_sharp q2)) (Tropic.Step.cmp_z _ _ _ _ q7)
                          have q10 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => x) fun h => max (x - y) 0)) (Tropic.fork q5 3 (fun h => x - y) (Tropic.fork q5 4
                            (fun h => y) fun h => Tropic.Op.sub q5 (max (x - y) 0) (x - y))) }) 3 (x - y) 11 rfl rfl
                          have q11 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => x) fun h => max (x - y) 0)) (Tropic.fork q5 3 (fun h => x - y) (Tropic.fork q5 4
                            (fun h => y) fun h => Tropic.Op.sub q5 (max (x - y) 0) (x - y))) }) 4 y 11 rfl rfl
                          have q12 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => x) fun h => max (x - y) 0)) (Tropic.fork q5 3 (fun h => x - y) (Tropic.fork q5 4
                            (fun h => y) fun h => Tropic.Op.sub q5 (max (x - y) 0) (x - y))) }) 1 x 11 rfl rfl
                          have q13 := Tropic.Lin.radd _ _ _ _ q10 _ _ q11 _ _ q12 (Tropic.Op.subRow q5 x y)
                          have q14 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 5 _ 11 rfl rfl) _ _ q10 _ _ (@Tropic.spot_intro q5 _ 2 _ 11 rfl rfl) (@Tropic.Op.subRow q5 _ _))
                          have q15 := Tropic.Lin.ofZero _ _ true x _ (Tropic.Lin.rzPlus _ _ _ q13 _ q14)
                          have q21 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => x) fun h => max (x - y) 0)) (Tropic.fork q5 3 (fun h => x - y) (Tropic.fork q5 4
                            (fun h => y) fun h => Tropic.Op.sub q5 (max (x - y) 0) (x - y))) }) 2 (max (x - y) 0) 11 rfl rfl
                          have q22 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => x) fun h => max (x - y) 0)) (Tropic.fork q5 3 (fun h => x - y) (Tropic.fork q5 4
                            (fun h => y) fun h => Tropic.Op.sub q5 (max (x - y) 0) (x - y))) }) 5 (Tropic.Op.sub q5 (max (x - y) 0) (x - y)) 11 rfl rfl
                          have q23 := Tropic.Lin.ofGood _ _ true x false _ _ q22 (Tropic.Op.maxX q5 (x - y) (Tropic.Step.zero q5))
                          let q27 := Scale.v q3
                          have q33 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => x) fun h => max (x - y) 0)) (Tropic.fork q5 3 (fun h => x - y) (Tropic.fork q5 4
                            (fun h => y) fun h => Tropic.Op.sub q5 (max (x - y) 0) (x - y))) }) 0 q6 11 rfl rfl
                          have q34 := @Iff.mp _ (¬Tropic.Cmp q5 q27 q6 (max (x - y) 0)) (@Iff.refl _) h
                          have q37 := Tropic.checked q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => x) fun h => max (x - y) 0)) (Tropic.fork q5 3 (fun h => x - y) (Tropic.fork q5 4
                            (fun h => y) fun h => Tropic.Op.sub q5 (max (x - y) 0) (x - y))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus
                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 11 1)))))) 11 rfl rfl
                          have q39 := fun (q1 : ¬Scale.Mod q3 x) => have q19 := (fun (q16 : Tropic.Promo q5 true x y) => have q17 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 _ _ _ y _ q11 q6 _
                            (@Tropic.spot_intro q5 _ 0 q6 11 rfl rfl) hy (@Tropic.Step.cmp_link q5 _ x y (@Tropic.Step.promo_cmp q5 x y _ q16) (@Tropic.Step.cmp_z q5 _ x q6 q1)) (@Tropic.Mag.rootMark q5 _)) _
                            (@Tropic.Mag.weak q5 _ _ _ x _ q12 y _ q11 (@Tropic.Step.promo_cmp q5 x y _ q16) (@Tropic.Step.cmp_z q5 _ x q6 q1) (@Tropic.Mag.twoMark q5 _)) :); have q18 := (Tropic.Mag.forceOut _ _ _ _ _ _
                            (@Tropic.spot_intro q5 _ 0 q6 11 rfl rfl) _ _ q12 q1 q8 _ q17 (@Tropic.checked q5 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q18 :) :); have q20 := (Tropic.Lin.plus _ _ _ _ _ q15 (Tropic.Pack.swap
                            (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q11 q19) :); have q28 := (fun (q25 : Tropic.Good q5 true true x) => have q26 := (Tropic.Step.sign_zero q5 x (@And.left _ _ hx) q25 :);
                            (Tropic.Step.cmp_z q5 q27 x q6 q1 q26 :) :); have q30 := (fun (q9 : ¬Tropic.Promo q5 true x (max (x - y) 0)) => have q24 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))
                            (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q21 q9) (Tropic.Pack.spot (Nat.pow 11 5)) q23 :); (Tropic.Lin.finish q5
                            ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => x) fun h => max (x - y) 0)) (Tropic.fork q5 3 (fun h => x - y) (Tropic.fork q5 4 (fun h => y) fun h =>
                            Tropic.Op.sub q5 (max (x - y) 0) (x - y))) }) true x true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q5 _ 1 x 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                            (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.swap
                            (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.spot (Nat.pow 11 5)))) (Tropic.Lin.plus _ _ _ _ _ q20 _ q24) 0 (@Tropic.checked q5 _ _ 11 rfl rfl) q28 :) :); have q31 := (Tropic.Step.promo_cmp _ _ _ _
                            (Classical.byContradiction q30) :); have q32 := (Tropic.Step.cmp_link _ (Tropic.Step.two q5) _ _ q31 (Tropic.Step.cmp_z q5 q27 x q6 q1) :); have q35 := (Tropic.Mag.strong _ _ q27 _ _ _ q21 _ _ q33 q34 q32 :);
                            have q36 := (Tropic.Mag.plus _ _ _ _ q35 _ (@Tropic.Mag.weak q5 _ q27 _ x _ q12 _ _ q21 q31 (Tropic.Step.cmp_z q5 q27 x q6 q1) (@Tropic.Mag.twoMark q5 q27)) :);
                            have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _ q33 _ _ q12 q1 q8 _ q36 q37 :); (Tropic.Mag.finish _ _ q38 :)
                          exact Classical.byContradiction q39)) hy z.worn_canon h).comp f.bill

theorem slot_ver (hs : s.Mod z.u) (hx : z.u.Mod x) (hy : z.u.Mod y)
    (hm : z.Worn M) (hn : z.Worn N) {A} (ha : z.OK A)
    (h : x + z.ht A ≤ₐ[z.u.v] y)
    (k : ∀ p, z.Has p → z.FliesV s p (M p) (N p) A) :
    (z.slot s x M).Budget z.u (z.slot s y N) (z.ver s A) 0 := by
  have hy' : z.u.Mod (x + z.ht A) := by (set_option backward.isDefEq.respectTransparency false in
                                         let q2 := z.toParams
                                         let q3 := q2.toSettings
                                         let q4 := q3.u
                                         let q5 := Params.ht q2 A
                                         let q6 := x + q5
                                         have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                         let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                         let q9 := Tropic.Step.two q8
                                         have q10 := @Iff.mp _ (¬Tropic.Cmp q8 q9 (Scale.v q3.G) (Tropic.Step.one q8)) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q3))
                                         have q11 := Tropic.Step.cmp_link q8 (Scale.v q3.sharp) (Scale.v q3.G) (Tropic.Step.one q8) (@And.right _ _ (@Settings.on_sharp q3)) (Tropic.Step.cmp_z _ _ _ _ q10)
                                         let q13 : (Tropic.Basis q8) := { base := 15, env := Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => Tropic.Step.one q8) fun h => q6) (Tropic.fork q8 2 (fun h => max (q6 - y) 0)
                                                                            fun h => q5)) (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => x) fun h => q6 - y) (Tropic.fork q8 6 (fun h => y) fun h => Tropic.Op.sub q8 (max (q6 - y) 0)
                                           (q6 - y))) }
                                         have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q13 5 (q6 - y) 15 rfl rfl) _ _ (Tropic.spot_intro q8 q13 6 y 15 rfl rfl) _ _ (Tropic.spot_intro q8 q13 1 q6 15 rfl rfl)
                                           (Tropic.Op.subRow q8 q6 y)
                                         have q15 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q8 q13 _ _ (@Tropic.spot_intro q8 q13 7 _ 15 rfl rfl) _ _ (Tropic.spot_intro q8 q13 5 (q6 - y) 15 rfl rfl) _ _
                                           (@Tropic.spot_intro q8 q13 2 _ 15 rfl rfl) (@Tropic.Op.subRow q8 _ _))
                                         have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 _ _ (@Tropic.Lin.radd q8 _ x _ (@Tropic.spot_intro q8 _ 4 x 15 rfl rfl) q5 _ (@Tropic.spot_intro q8 _ 3 q5 15 rfl rfl) q6 _
                                           (@Tropic.spot_intro q8 _ 1 q6 15 rfl rfl) rfl)) _ (Tropic.Lin.rzPlus _ _ _ q14 _ q15)
                                         have q18 := Tropic.spot_intro q8 q13 0 (Tropic.Step.one q8) 15 rfl rfl
                                         have q20 := Tropic.Lin.ofZero _ _ false q6 _ (@Tropic.Lin.rzNeg q8 q13 _ (@Tropic.Lin.radd q8 q13 x _ (Tropic.spot_intro q8 q13 4 x 15 rfl rfl) q5 _ (@Tropic.spot_intro q8 q13 3 q5 15 rfl rfl) q6 _
                                           (Tropic.spot_intro q8 q13 1 q6 15 rfl rfl) rfl))
                                         have q44 := Tropic.Lin.ofGood _ _ true q5 false _ _ (@Tropic.spot_intro q8 q13 7 _ 15 rfl rfl) (@Tropic.Op.maxX q8 _ _)
                                         have q54 := Tropic.spot_intro q8 q13 2 (max (q6 - y) 0) 15 rfl rfl
                                         have q55 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q4) (Tropic.Step.one q8) (max (q6 - y) 0)) (@Iff.refl _) h
                                         have q58 := Tropic.checked q8 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))))) 15 rfl rfl
                                         have q60 := fun (q1 : ¬Scale.Mod q4 q6) => have q24 := (fun (q21 : Tropic.Cmp q8 q9 q6 x) => have q22 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q8 q13 _ _ x _
                                           (Tropic.spot_intro q8 q13 4 x 15 rfl rfl) _ _ q18 hx (@Tropic.Step.cmp_link q8 q9 q6 x q21 (@Tropic.Step.cmp_z q8 _ q6 _ q1)) (@Tropic.Mag.rootMark q8 _)) _ (@Tropic.Mag.weak q8 q13 _ q9 q6 _
                                           (Tropic.spot_intro q8 q13 1 q6 15 rfl rfl) x _ (Tropic.spot_intro q8 q13 4 x 15 rfl rfl) q21 (@Tropic.Step.cmp_z q8 _ q6 _ q1) (@Tropic.Mag.twoMark q8 _)) :);
                                           have q23 := (Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ (Tropic.spot_intro q8 q13 1 q6 15 rfl rfl) q1 q11 _ q22 (@Tropic.checked q8 q13 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q23 :) :);
                                           have q25 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q13 4 x 15 rfl rfl) q24 :); have q29 := (fun (q19 : ¬Tropic.Cmp q8 q9 q6 q5) =>
                                           have q26 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q13 3 q5 15 rfl rfl) q19 :); have q27 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 4)) q25 (Tropic.Pack.spot
                                           (Nat.pow 15 3)) q26 :); (Tropic.Lin.finish q8 q13 false q6 false (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q8 q13 1 q6 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4))
                                           (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Lin.plus _ _ _ _ _ q20 _ q27) 0 (@Tropic.checked q8 q13 _ 15 rfl rfl) (@Tropic.Step.cmp_z q8 _ q6 _ q1) :) :); have q30 := (Tropic.Step.cmp_link _ _ _ _
                                           (Classical.byContradiction q29) (@Tropic.Step.cmp_z q8 _ q6 _ q1) :); have q35 := (fun (q17 : Tropic.Promo q8 false q5 x) => have q31 := (Tropic.Step.cmp_link _ q9 _ _
                                           (Tropic.Step.promo_cmp _ _ _ _ q17) q30 :); have q32 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q13 4 x 15 rfl rfl) _ _ q18 hx q31 (@Tropic.Mag.rootMark q8 _) :);
                                           have q33 := (Tropic.Mag.plus _ _ _ _ q32 _ (@Tropic.Mag.plus q8 q13 _ _ (@Tropic.Mag.weak q8 q13 _ q9 q6 _ (Tropic.spot_intro q8 q13 1 q6 15 rfl rfl) q5 _ (Tropic.spot_intro q8 q13 3 q5 15 rfl rfl)
                                           (Classical.byContradiction q29) (@Tropic.Step.cmp_z q8 _ q6 _ q1) (@Tropic.Mag.twoMark q8 _)) _ (@Tropic.Mag.weak q8 q13 _ q9 q5 _ (Tropic.spot_intro q8 q13 3 q5 15 rfl rfl) x _
                                           (Tropic.spot_intro q8 q13 4 x 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q17) q30 (@Tropic.Mag.twoMark q8 _))) :); have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _
                                           (Tropic.spot_intro q8 q13 1 q6 15 rfl rfl) q1 q11 _ q33 (@Tropic.checked q8 q13 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q34 :) :); have q36 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                           (Tropic.spot_intro q8 q13 4 x 15 rfl rfl) q35 :); have q37 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q16) (Tropic.Pack.spot (Nat.pow 15 4)) q36 :); have q41 := (fun
                                           (q38 : Tropic.Promo q8 true q5 y) => have q39 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q8 q13 _ _ y _ (Tropic.spot_intro q8 q13 6 y 15 rfl rfl) _ _ q18 hy (@Tropic.Step.cmp_link q8 q9 q5 y
                                           (@Tropic.Step.promo_cmp q8 q5 y _ q38) q30) (@Tropic.Mag.rootMark q8 _)) _ (@Tropic.Mag.plus q8 q13 _ _ (@Tropic.Mag.weak q8 q13 _ q9 q6 _ (Tropic.spot_intro q8 q13 1 q6 15 rfl rfl) q5 _
                                           (Tropic.spot_intro q8 q13 3 q5 15 rfl rfl) (Classical.byContradiction q29) (@Tropic.Step.cmp_z q8 _ q6 _ q1) (@Tropic.Mag.twoMark q8 _)) _ (@Tropic.Mag.weak q8 q13 _ q9 q5 _
                                           (Tropic.spot_intro q8 q13 3 q5 15 rfl rfl) y _ (Tropic.spot_intro q8 q13 6 y 15 rfl rfl) (@Tropic.Step.promo_cmp q8 q5 y _ q38) q30 (@Tropic.Mag.twoMark q8 _))) :);
                                           have q40 := (Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ (Tropic.spot_intro q8 q13 1 q6 15 rfl rfl) q1 q11 _ q39 (@Tropic.checked q8 q13 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q40 :) :);
                                           have q42 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q13 6 y 15 rfl rfl) q41 :); have q50 := (fun (q47 : Tropic.Good q8 true true q5) => have q48 := (Tropic.Step.sign_zero q8 q5
                                           (Params.ht_nonneg q2 A) q47 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29) (@Tropic.Step.cmp_z q8 _ q6 _ q1) q48 :) :); have q52 := (fun (q12 : ¬Tropic.Promo q8 true q5 (max
                                           (q6 - y) 0)) => have q43 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q8 q13 2 _ 15 rfl rfl) q12 :); have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 15 2))) q43 (Tropic.Pack.spot (Nat.pow 15 7)) q44 :); have q46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) q42 _ q45 :);
                                           (Tropic.Lin.finish q8 q13 true q5 true (Tropic.Pack.spot (Nat.pow 15 3)) (@Tropic.spot_intro q8 _ 3 q5 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))))) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.plus (Tropic.Pack.swap
                                           (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.spot (Nat.pow 15 7))))) (Tropic.Lin.plus _ _ _ _ _ q37 _ q46) 0
                                           (@Tropic.checked q8 q13 _ 15 rfl rfl) q50 :) :); have q53 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q52) :); have q56 := (Tropic.Mag.strong _ _ (Scale.v q4) _ _ _ q54 _ _ q18 q55
                                           (Tropic.Step.cmp_link _ q9 _ _ q53 q30) :); have q57 := (Tropic.Mag.plus _ _ _ _ q56 _ (@Tropic.Mag.plus q8 q13 _ _ (@Tropic.Mag.weak q8 q13 _ q9 q6 _
                                           (Tropic.spot_intro q8 q13 1 q6 15 rfl rfl) q5 _ (Tropic.spot_intro q8 q13 3 q5 15 rfl rfl) (Classical.byContradiction q29) (@Tropic.Step.cmp_z q8 _ q6 _ q1) (@Tropic.Mag.twoMark q8 _)) _
                                           (@Tropic.Mag.weak q8 q13 _ q9 q5 _ (Tropic.spot_intro q8 q13 3 q5 15 rfl rfl) _ _ q54 q53 q30 (@Tropic.Mag.twoMark q8 _))) :); have q59 := (Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _
                                           (Tropic.spot_intro q8 q13 1 q6 15 rfl rfl) q1 q11 _ q57 q58 :); (Tropic.Mag.finish _ _ q59 :)
                                         exact Classical.byContradiction q60)
  have f := z.slot_arrow_ver (by (set_option backward.isDefEq.respectTransparency false in
                                  let q2 := z.toParams
                                  have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                  let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                  let q5 := q2.toSettings
                                  let q6 := slotCap q2
                                  let q7 := Tropic.Step.one q4
                                  have q8 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v q5.u) q6 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap q2)))
                                  let q9 := Tropic.Step.two q4
                                  have q10 := @Iff.mp _ (¬Tropic.Cmp q4 q9 (Scale.v q5.G) q7) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q5))
                                  have q11 := Tropic.Step.cmp_link q4 (Scale.v q5.sharp) (Scale.v q5.G) q7 (@And.right _ _ (@Settings.on_sharp q5)) (Tropic.Step.cmp_z _ _ _ _ q10)
                                  let q13 := HB.a (Slot.I s)
                                  let q14 := Tropic.Step.zero q4
                                  let q15 := (Slot.a s)⁻¹
                                  have q19 := fun (q12 : Tropic.Good q4 false false q13) => have q16 := (Iff.mpr (Tropic.Step.inv_good q4 q13 q15 rfl false false) q12 :); have q17 := (Iff.mp (Tropic.Step.inv_good q4 q13 q15 rfl true true)
                                    (Tropic.Step.of_zero q4 q15 true q16) :); (@Iff.mp (0 < q13) (¬Tropic.Good q4 true true q13) (Tropic.Op.ltNot q4 q14 q13) (HB.a_pos (Slot.I s)) q17 :)
                                  let q20 := Tropic.Op.sub q4 q6 q7
                                  let q21 := Tropic.Op.sub q4 (HB.b (Slot.I s)) q6
                                  have q22 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                  let q23 := Tropic.Op.sub q4 (HB.b (Slot.I s)) (2 * Slot.a s)
                                  let q24 := Tropic.Op.sub q4 q15 q6
                                  let q25 : (Tropic.Basis q4) := { base := 19, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q7) (Tropic.fork q4 1 (fun h => q6) fun h => q13)) (Tropic.fork q4 3 (fun h => q20)
                                                                     (Tropic.fork q4 4 (fun h => q21) fun h => HB.b (Slot.I s)))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => 2 * Slot.a s) (Tropic.fork q4 7 (fun h => q23) fun h => q15))
                                    (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => q24) fun h => Tropic.Op.sub q4 (Slot.t s) q6) (Tropic.fork q4 11 (fun h => Slot.t s) fun h => Tropic.Op.sub q4 (HB.b (Slot.I s)) q13))) }
                                  have q26 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q25 2 q13 19 rfl rfl) _ _ (Tropic.spot_intro q4 q25 0 q7 19 rfl rfl) (And.left hs) q19 (Tropic.Mag.rootMark q4 (Scale.v q5.u))
                                  have q30 := fun (q28 : Tropic.Cmp q4 q9 q6 q7) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q4 q25 _ _ q7 _ (Tropic.spot_intro q4 q25 0 q7 19 rfl rfl) q6 _
                                    (Tropic.spot_intro q4 q25 1 q6 19 rfl rfl) q8 q11 _ (@Tropic.Mag.weak q4 q25 _ q9 q6 _ (Tropic.spot_intro q4 q25 1 q6 19 rfl rfl) q7 _ (Tropic.spot_intro q4 q25 0 q7 19 rfl rfl) q28
                                    (@Tropic.Step.cmp_z q4 _ q6 q7 q8) (@Tropic.Mag.twoMark q4 _)) (@Tropic.checked q4 q25 _ 19 rfl rfl))
                                  have q31 := Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q25 0 q7 19 rfl rfl) q30
                                  have q36 := fun (q27 : ¬Tropic.Cmp q4 q9 q6 q20) => have q32 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q25 3 q20 19 rfl rfl) q27 :); have q33 := (Tropic.Lin.plus _ _ _ _
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) q31 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) q32 :); have q34 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q25 _ q6 _
                                    (@Tropic.Lin.radd q4 q25 q20 _ (Tropic.spot_intro q4 q25 3 q20 19 rfl rfl) q7 _ (Tropic.spot_intro q4 q25 0 q7 19 rfl rfl) q6 _ (Tropic.spot_intro q4 q25 1 q6 19 rfl rfl)
                                    (@Tropic.Op.subRow q4 q6 q7))) _ q33 :); (Tropic.Lin.finish q4 q25 false q6 true (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q4 q25 1 q6 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus
                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))) q34 0 (@Tropic.checked q4 q25 _ 19 rfl rfl)
                                                                                (@Tropic.Step.cmp_z q4 _ q6 q7 q8) :)
                                  have q37 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q25 1 q6 19 rfl rfl) _ _ (Tropic.spot_intro q4 q25 3 q20 19 rfl rfl) (Classical.byContradiction q36) (Tropic.Step.cmp_z _ _ _ _ q8)
                                    (Tropic.Mag.twoMark q4 (Scale.v q5.u))
                                  have q39 := Tropic.spot_intro q4 q25 6 (2 * Slot.a s) 19 rfl rfl
                                  have q40 := Tropic.Op.scaleMul q4 2 q13 (2 * Slot.a s) 1 2 rfl (Tropic.Op.castRow q4 2)
                                  have q41 := Tropic.Lin.rscale _ _ _ _ q39 _ _ (Tropic.spot_intro q4 q25 2 q13 19 rfl rfl) _ _ q40
                                  have q42 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q25 _ (@Tropic.Lin.radd q4 q25 q21 _ (@Tropic.spot_intro q4 q25 4 q21 19 rfl rfl) q6 _ (Tropic.spot_intro q4 q25 1 q6 19 rfl rfl) _ _
                                    (@Tropic.spot_intro q4 q25 5 _ 19 rfl rfl) (@Tropic.Op.subRow q4 _ q6))) _ (Tropic.Lin.rzNeg _ _ _ q41)
                                  have q43 := Tropic.spot_intro q4 q25 5 (HB.b (Slot.I s)) 19 rfl rfl
                                  have q44 := Tropic.Op.subRow q4 (HB.b (Slot.I s)) (2 * Slot.a s)
                                  have q45 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q25 7 q23 19 rfl rfl) _ _ q39 _ _ q43 q44
                                  have q46 := Tropic.Lin.rzPlus _ _ _ q45 _ (@Tropic.Lin.rzNeg q4 q25 _ (@Tropic.Lin.radd q4 q25 q20 _ (Tropic.spot_intro q4 q25 3 q20 19 rfl rfl) q7 _ (Tropic.spot_intro q4 q25 0 q7 19 rfl rfl) q6 _
                                    (Tropic.spot_intro q4 q25 1 q6 19 rfl rfl) (@Tropic.Op.subRow q4 q6 q7)))
                                  have q47 := Tropic.Lin.ofZero _ _ true q20 _ (Tropic.Lin.rzPlus _ _ _ q42 _ q46)
                                  have q50 := fun (q48 : ¬Tropic.Good q4 true false q7) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q48)
                                  have q51 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro q4 q25 0 q7 19 rfl rfl) (Classical.byContradiction q50)
                                  have q52 := Tropic.Lin.plus _ _ _ _ _ q47 (Tropic.Pack.spot (Nat.pow 19 0)) q51
                                  have q57 := fun (q54 : Tropic.Good q4 false false q20) => have q55 := (@Iff.mpr _ (Tropic.Good q4 true true q20) (Tropic.Op.leSub q4 q6 q7) (Tropic.Step.of_zero _ _ true q54) :);
                                    (@Iff.mp (1 < q6) _ (Tropic.Op.ltNot q4 q7 q6) (And.left (gaps_slotCap q2)) q55 :)
                                  have q60 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q25 4 q21 19 rfl rfl) _ _ (Tropic.spot_intro q4 q25 1 q6 19 rfl rfl) _ _ q43 (Tropic.Op.subRow q4 (HB.b (Slot.I s)) q6)
                                  have q61 := Tropic.Lin.rzPlus _ _ _ q60 _ (@Tropic.Lin.rzNeg q4 q25 _ (@Tropic.Lin.radd q4 q25 q24 _ (@Tropic.spot_intro q4 q25 9 q24 19 rfl rfl) q6 _ (Tropic.spot_intro q4 q25 1 q6 19 rfl rfl) q15 _
                                    (@Tropic.spot_intro q4 q25 8 q15 19 rfl rfl) (@Tropic.Op.subRow q4 q15 q6)))
                                  have q62 := Tropic.Lin.rzPlus _ _ _ q61 _ (@Tropic.Lin.rzPlus q4 q25 _ q41 _ (@Tropic.Lin.rzNeg q4 q25 _ q45))
                                  have q65 := fun (q63 : ¬Tropic.Good q4 true false q15) => @Iff.mp (0 < q13) (¬Tropic.Good q4 true true q13) (Tropic.Op.ltNot q4 q14 q13) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                    (Tropic.Step.inv_good q4 q13 q15 rfl true true) (@Tropic.Step.sign_cover q4 q15 q63))
                                  have q66 := Iff.mp (Tropic.Step.inv_good q4 q13 q15 rfl true false) (Classical.byContradiction q65)
                                  have q67 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (Tropic.spot_intro q4 q25 2 q13 19 rfl rfl) q66
                                  have q68 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 2)) q67 2
                                  have q69 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q21 _ q62) _ q68
                                  have q73 := fun (q71 : Tropic.Good q4 false false q15) => @Iff.mp (0 < q13) (¬Tropic.Good q4 true true q13) (Tropic.Op.ltNot q4 q14 q13) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                    (Tropic.Step.inv_good q4 q13 q15 rfl true true) (@Tropic.Step.of_zero q4 q15 _ q71))
                                  have q74 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q25 8 q15 19 rfl rfl) _ _ (Tropic.spot_intro q4 q25 0 q7 19 rfl rfl) (@And.left _ _ (@And.right _ _ hs)) q73 (Tropic.Mag.rootMark q4
                                    (Scale.v q5.u))
                                  have q80 := Tropic.spot_intro q4 q25 11 (Slot.t s) 19 rfl rfl
                                  have q83 := fun (q81 : Tropic.Good q4 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q4 true true (Slot.t s)) (Tropic.Op.ltNot q4 q14 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q4
                                    (Slot.t s) true q81)
                                  have q84 := Tropic.Mag.weak _ _ _ _ _ _ q80 _ _ (Tropic.spot_intro q4 q25 0 q7 19 rfl rfl) (@And.right _ _ (@And.right _ _ hs)) q83 (Tropic.Mag.rootMark q4 (Scale.v q5.u))
                                  have q86 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q25 9 q24 19 rfl rfl) _ _ (Tropic.spot_intro q4 q25 1 q6 19 rfl rfl) _ _ (Tropic.spot_intro q4 q25 8 q15 19 rfl rfl) (Tropic.Op.subRow q4 q15 q6)
                                  have q87 := Tropic.Lin.rzPlus _ _ _ q86 _ (@Tropic.Lin.rzNeg q4 q25 _ (@Tropic.Lin.radd q4 q25 _ _ (@Tropic.spot_intro q4 q25 10 _ 19 rfl rfl) q6 _ (Tropic.spot_intro q4 q25 1 q6 19 rfl rfl) _ _ q80
                                    (@Tropic.Op.subRow q4 _ q6)))
                                  have q88 := Tropic.Lin.ofGood _ _ _ q24 _ _ _ (Tropic.spot_intro q4 q25 8 q15 19 rfl rfl) (Classical.byContradiction q65)
                                  have q89 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q24 _ q87) (Tropic.Pack.spot (Nat.pow 19 8)) q88
                                  have q113 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q25 _ (@Tropic.Lin.radd q4 q25 _ _ (@Tropic.spot_intro q4 q25 12 _ 19 rfl rfl) q13 _ (Tropic.spot_intro q4 q25 2 q13 19 rfl rfl) _ _ q43
                                    (@Tropic.Op.subRow q4 _ q13))) _ (@Tropic.Lin.rzPlus q4 q25 _ (Tropic.Lin.rzNeg _ _ _ q41) _ q45)
                                  have q117 := fun (q115 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 (HB.b (Slot.I s)) q13)) => Iff.mp (Tropic.Op.ltNot q4 q13 (HB.b (Slot.I s))) (HB.lt (Slot.I s)) (@Iff.mpr _ _
                                    (@Tropic.Op.leSub q4 _ q13) (@Tropic.Step.sign_cover q4 _ q115))
                                  have q118 := Tropic.Lin.ofGood _ _ _ q23 _ _ _ (@Tropic.spot_intro q4 q25 12 _ 19 rfl rfl) (Classical.byContradiction q117)
                                  have q136 := Tropic.Op.leSub q4 (HB.b (Slot.I s)) (2 * Slot.a s)
                                  have q137 := @Iff.mp _ (Tropic.Good q4 true true q23) q136 (b_le s)
                                  have q138 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro q4 q25 7 q23 19 rfl rfl) q137
                                  have q143 := fun (q141 : Tropic.Good q4 true true q20) => @Iff.mp (1 < q6) _ (Tropic.Op.ltNot q4 q7 q6) (And.left (gaps_slotCap q2)) (@Iff.mpr _ _ (Tropic.Op.leSub q4 q6 q7) q141)
                                  have q149 := fun (q1 : ¬Live q2 s) => have q132 := (fun (q53 : Tropic.Promo q4 false q20 q21) => have q58 := (Tropic.Mag.weak _ _ _ q9 _ _ (Tropic.spot_intro q4 q25 3 q20 19 rfl rfl) _ _
                                    (Tropic.spot_intro q4 q25 4 q21 19 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q53) q57 (Tropic.Mag.twoMark q4 (Scale.v q5.u)) :); have q77 := (fun (q70 : Tropic.Cmp q4 q9 q21 q15) =>
                                    have q75 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q74 _ q37) _ (@Tropic.Mag.plus q4 q25 _ _ q58 _ (@Tropic.Mag.weak q4 q25 _ q9 q21 _ (Tropic.spot_intro q4 q25 4 q21 19 rfl rfl) q15 _
                                    (Tropic.spot_intro q4 q25 8 q15 19 rfl rfl) q70 (@Tropic.Step.cmp_link q4 q9 q20 q21 (Tropic.Step.promo_cmp _ _ _ _ q53) q57) (Tropic.Mag.twoMark q4 (Scale.v q5.u)))) :);
                                    have q76 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q25 0 q7 19 rfl rfl) _ _ (Tropic.spot_intro q4 q25 1 q6 19 rfl rfl) q8 q11 _ q75 (@Tropic.checked q4 q25 _ 19 rfl rfl) :);
                                    (Tropic.Mag.finish _ _ q76 :) :); have q78 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q25 8 q15 19 rfl rfl) q77 :); have q98 := (Tropic.Step.cmp_link _ q9 _ _
                                    (Tropic.Step.promo_cmp _ _ _ _ q53) q57 :); have q104 := (fun (q79 : Tropic.Promo q4 false q21 q24) => have q93 := (fun (q90 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 (Slot.t s) q6)) =>
                                    have q91 := (And.intro (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q15 q6) (@Tropic.Step.sign_cover q4 q24 (@Tropic.Step.promo_sign q4 q21 q24 _ q79))) (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ q6)
                                    (@Tropic.Step.sign_cover q4 _ q90)) :); have q92 := (And.intro (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ q6) (@Tropic.Step.sign_cover q4 q21 (@Tropic.Step.promo_sign q4 q20 q21 _ q53))) q91 :); (q1 q92 :) :);
                                    have q94 := (Tropic.Lin.ofGood _ _ _ q24 _ _ _ (@Tropic.spot_intro q4 q25 10 _ 19 rfl rfl) (Classical.byContradiction q93) :); have q97 := (fun (q85 : ¬Tropic.Cmp q4 q9 q24 (Slot.t s)) =>
                                    have q95 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q80 q85) (Tropic.Pack.spot (Nat.pow 19 10)) q94 :);
                                    (Tropic.Lin.finish q4 q25 true q24 false (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.spot_intro q4 q25 9 q24 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11)))))) (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.plus (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 19 11))) (Tropic.Pack.spot (Nat.pow 19 10)))) (Tropic.Lin.plus _ _ _ _ _ q89 _ q95) 0 (@Tropic.checked q4 q25 _ 19 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q79) :) :);
                                    have q99 := (Tropic.Step.cmp_link _ q9 _ _ (Tropic.Step.promo_cmp _ _ _ _ q79) q98 :); have q100 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q25 9 q24 19 rfl rfl) _ _ q80
                                    (Classical.byContradiction q97) q99 (Tropic.Mag.twoMark q4 (Scale.v q5.u)) :); have q101 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 q25 _ q9 q21 _ (Tropic.spot_intro q4 q25 4 q21 19 rfl rfl) q24 _
                                    (Tropic.spot_intro q4 q25 9 q24 19 rfl rfl) (@Tropic.Step.promo_cmp q4 q21 q24 _ q79) (@Tropic.Step.cmp_link q4 q9 q20 q21 (Tropic.Step.promo_cmp _ _ _ _ q53) q57) (Tropic.Mag.twoMark q4
                                    (Scale.v q5.u))) _ q100 :); have q102 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q84 _ q37) _ (Tropic.Mag.plus _ _ _ _ q58 _ q101) :); have q103 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                    (Tropic.spot_intro q4 q25 0 q7 19 rfl rfl) _ _ (Tropic.spot_intro q4 q25 1 q6 19 rfl rfl) q8 q11 _ q102 (@Tropic.checked q4 q25 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q103 :) :);
                                    have q105 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q25 9 q24 19 rfl rfl) q104 :); have q110 := (fun (q59 : ¬Tropic.Cmp q4 q9 q21 q23) =>
                                    have q106 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q4 q25 7 q23 19 rfl rfl) q59 :); have q107 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 9)) q105 (Tropic.Pack.spot
                                    (Nat.pow 19 7)) q106 :); have q108 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))) q78 _ q107 :); (Tropic.Lin.finish q4 q25 true q21 false (Tropic.Pack.spot
                                    (Nat.pow 19 4)) (Tropic.spot_intro q4 q25 4 q21 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4))
                                    (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot
                                    (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                    (Tropic.Pack.spot (Nat.pow 19 2)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 19 5))))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 2)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9))
                                    (Tropic.Pack.spot (Nat.pow 19 7))))) (Tropic.Lin.plus _ _ _ _ _ q69 _ q108) 0 (@Tropic.checked q4 q25 _ 19 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q53) :) :); have q111 := (Tropic.Mag.weak _ _ _ _ _ _
                                    (Tropic.spot_intro q4 q25 4 q21 19 rfl rfl) _ _ (Tropic.spot_intro q4 q25 7 q23 19 rfl rfl) (Classical.byContradiction q110) q98 (Tropic.Mag.twoMark q4 (Scale.v q5.u)) :); have q124 := (fun
                                    (q121 : Tropic.Good q4 true false q23) => have q122 := (Tropic.Step.sign_zero _ _ q121 (@Iff.mp _ _ (@Tropic.Op.leSub q4 _ _) (@b_le s)) :); (Tropic.Step.cmp_link _ _ _ _
                                    (Classical.byContradiction q110) q98 q122 :) :); have q126 := (fun (q112 : ¬Tropic.Cmp q4 q9 q23 q13) => have q114 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                    (Tropic.spot_intro q4 q25 2 q13 19 rfl rfl) q112 :); have q119 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) q114 (Tropic.Pack.spot (Nat.pow 19 12)) q118 :);
                                    have q120 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q23 _ q113) _ q119 :); (Tropic.Lin.finish q4 q25 true q23 false (Tropic.Pack.spot (Nat.pow 19 7))
                                    (Tropic.spot_intro q4 q25 7 q23 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 12)) (Tropic.Pack.spot (Nat.pow 19 2)))
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                    (Tropic.Pack.spot (Nat.pow 19 2)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))))
                                    (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.spot (Nat.pow 19 12)))) q120 0 (@Tropic.checked q4 q25 _ 19 rfl rfl) q124 :) :);
                                    have q127 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q110) q98 :); have q128 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q25 7 q23 19 rfl rfl) _ _
                                    (Tropic.spot_intro q4 q25 2 q13 19 rfl rfl) (Classical.byContradiction q126) q127 (Tropic.Mag.twoMark q4 (Scale.v q5.u)) :); have q129 := (Tropic.Mag.plus _ _ _ _ q58 _
                                    (Tropic.Mag.plus _ _ _ _ q111 _ q128) :); have q130 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q4 q25 _ _ q26 _ q37) _ q129 :); have q131 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                    (Tropic.spot_intro q4 q25 0 q7 19 rfl rfl) _ _ (Tropic.spot_intro q4 q25 1 q6 19 rfl rfl) q8 q11 _ q130 (@Tropic.checked q4 q25 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q131 :) :);
                                    have q133 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q25 4 q21 19 rfl rfl) q132 :); have q145 := (fun (q38 : ¬Tropic.Cmp q4 q9 q20 q13) =>
                                    have q134 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q25 2 q13 19 rfl rfl) q38 :); have q135 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 19 2))) q134 2 :); have q139 := (Tropic.Lin.plus _ _ _ _ _ q135 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) q138 :); have q140 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                    (Nat.pow 19 4)) q133 _ q139 :); (Tropic.Lin.finish q4 q25 true q20 true (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.spot_intro q4 q25 3 q20 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))))
                                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 2)) 2))))) (Tropic.Pack.plus
                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))))) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.plus
                                    (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))))
                                    (Tropic.Lin.plus _ _ _ _ _ q52 _ q140) 0 (@Tropic.checked q4 q25 _ 19 rfl rfl) q143 :) :); have q146 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q25 3 q20 19 rfl rfl) _ _
                                    (Tropic.spot_intro q4 q25 2 q13 19 rfl rfl) (Classical.byContradiction q145) q57 (Tropic.Mag.twoMark q4 (Scale.v q5.u)) :); have q147 := (Tropic.Mag.plus _ _ _ _ q26 _
                                    (Tropic.Mag.plus _ _ _ _ q37 _ q146) :); have q148 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 19 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 19 rfl rfl) q8 q11 _ q147
                                    (@Tropic.checked q4 q25 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q148 :)
                                  exact Classical.byContradiction q149)) hx hy' hm hn ha (by (set_option backward.isDefEq.respectTransparency false in
                                                                                              let q2 := z.toParams
                                                                                              let q3 := q2.toSettings
                                                                                              let q4 := Scale.v q3.sharp
                                                                                              let q5 := x + Params.ht q2 A
                                                                                              have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                              let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                                                              let q8 := q5 - q5
                                                                                              let q9 := max q8 0
                                                                                              let q10 := Tropic.Op.sub q7 q9 q8
                                                                                              let q11 := Tropic.Step.zero q7
                                                                                              let q12 : (Tropic.Basis q7) := { base := 13, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q8) (Tropic.fork q7 1 (fun h => q5) fun h =>
                                                                                                                                 q10)) (Tropic.fork q7 3 (fun h => q9) (Tropic.fork q7 4 (fun h => Tropic.Op.sub q7 q9 q11) fun h => q11)) }
                                                                                              have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q12 2 q10 13 rfl rfl) _ _ (Tropic.spot_intro q7 q12 0 q8 13 rfl rfl) _ _
                                                                                                (Tropic.spot_intro q7 q12 3 q9 13 rfl rfl) (Tropic.Op.subRow q7 q9 q8)
                                                                                              have q14 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q7 q12 4 _ 13 rfl rfl) _ _ (Tropic.spot_intro q7 q12 5 q11 13 rfl rfl) _ _
                                                                                                (Tropic.spot_intro q7 q12 3 q9 13 rfl rfl) (Tropic.Op.subRow q7 q9 q11)
                                                                                              have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ q14
                                                                                              have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q12 0 q8 13 rfl rfl) _ _ (Tropic.spot_intro q7 q12 1 q5 13 rfl rfl) _ _
                                                                                                (Tropic.spot_intro q7 q12 1 q5 13 rfl rfl) (Tropic.Op.subRow q7 q5 q5)
                                                                                              have q17 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q15)
                                                                                              have q18 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q11)
                                                                                              have q19 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q7 q12 5 q11 13 rfl rfl) q18
                                                                                              let q24 := Tropic.Step.one q7
                                                                                              let q26 := q3.bar
                                                                                              have q27 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q3.u) q26 q24) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                                                              have q28 := Tropic.Step.cmp_link q7 (Scale.v q3.r) q26 q24 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q27)
                                                                                              have q41 := fun (q1 : ¬AlmostLE q4 q5 q5) => have q25 := (fun (q23 : ¬Tropic.Cmp q7 q4 q24 q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q23) :);
                                                                                                have q29 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q25) q28 :); have q31 := (fun (q20 : ¬Tropic.Cmp q7
                                                                                                (Tropic.Step.two q7) q9 q10) => have q21 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q12 2 q10 13 rfl rfl) q20 :);
                                                                                                have q22 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q12 _ q9 _ (@Tropic.Lin.rzPlus q7 q12 _ (@Tropic.Lin.rzNeg q7 q12 _ q16) _ q13))
                                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) q21 :); (Tropic.Lin.finish q7 q12 false q9 true (Tropic.Pack.spot (Nat.pow 13 3))
                                                                                                (Tropic.spot_intro q7 q12 3 q9 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))) (Tropic.Pack.plus
                                                                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))))
                                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) q22 0 (@Tropic.checked q7 q12 _ 13 rfl rfl) q29 :) :);
                                                                                                have q32 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31) q29 :); have q33 := (Tropic.Step.of_zero _
                                                                                                (Tropic.Op.sub q7 q9 q11) true (Tropic.Op.maxComp q7 q8 q11 q32) :); have q34 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _
                                                                                                (@Tropic.spot_intro q7 q12 4 _ 13 rfl rfl) q33 :); have q35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q19
                                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) q34 :); have q39 := (fun (q36 : Tropic.Good q7 true true q10) =>
                                                                                                have q37 := (Tropic.Step.sign_zero _ q10 (Tropic.Op.maxX q7 q8 q11) q36 :); (Tropic.Step.cmp_link _ _ _ _
                                                                                                (Classical.byContradiction q31) q29 q37 :) :);
                                                                                                (Tropic.Lin.finish q7 q12 true q10 true (Tropic.Pack.spot (Nat.pow 13 2)) (@Tropic.spot_intro _ _ 2 _ 13 rfl rfl) (Tropic.Pack.plus
                                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap
                                                                                                   (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2))
                                                                                                   (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                   (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))))
                                                                                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))))
                                                                                                   (Tropic.Lin.plus _ _ _ _ _ q17 _ q35) 0 (@Tropic.checked q7 q12 _ 13 rfl rfl) q39 :)
                                                                                              exact Classical.byContradiction q41)) k
  simpa only [Hom.id_comp,zero_add] using (z.slot_width hs hy' hy hn h).comp f.bill

section

/-- Small self-penalty unit at a slot. -/
def tax (z : Station) (s : Slot) := (z.K0 + 2) * s.self
theorem legal_tax : Legal z.tax := by unfold tax; exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
  (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty (z.K0 + 2)) J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push
  ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push
  ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => ℝ) (fun ρ => ρ.2.t)
  (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J) ‹Plot x›))) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ)
  (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => ℝ) (fun ρ => ρ.2.t) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp)
  (legal_auto Transfer.Prog.empty J) ‹Plot x›))) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 - ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
  (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.2⁻¹) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ)
  (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Band) (fun ρ => ℝ) (fun ρ => ρ.2.a) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read
  ((_ : PUnit.{1}) × Stamp) (fun ρ => Band) (fun ρ => ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J) ‹Plot x›))))))) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (fun ρ =>
  ρ.2⁻¹) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Band) (fun ρ => ℝ) (fun ρ => ρ.2.b) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band)
  (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => Band) (fun ρ => ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J) ‹Plot x›)))))))))))))
  (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (fun ρ => Real.log ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ)
  (fun ρ => ρ.1.2 / ρ.2) (Transfer.Prog.plot_push
  ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty 2) J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Band) (fun ρ => ℝ) (fun ρ => Band.ell ρ.2)
    (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => Band) (fun ρ => ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp)
    (legal_auto Transfer.Prog.empty J) ‹Plot x›)))))))))))

theorem tax_covers (s : Slot) : z.K0 * s.self + s.mu * s.nu ≤ z.tax s := by
  rw [tax,add_mul]
  have mu : s.mu ≤ s.t := mul_le_of_le_one_right (by (set_option backward.isDefEq.respectTransparency false in
                                                      have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                      let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                      have q5 := Tropic.Op.ltNot q4 (Tropic.Step.zero q4) (Slot.t s)
                                                      have q7 := fun (q2 : ¬Tropic.Good q4 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q4 true true (Slot.t s)) q5 (Slot.t_pos s) (Tropic.Step.sign_cover _ _ q2)
                                                      have q8 := fun (q1 : ¬0 ≤ Slot.t s) => q1 (Classical.byContradiction q7)
                                                      exact Classical.byContradiction q8)) s.ell_lt.le
  have := mul_le_mul_of_nonneg_right mu s.nu_pos.le
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := z.K0 * Slot.self s
   let q3 := q2 + Slot.mu s * Slot.nu s
   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q5 := q2 + 2 * Slot.self s
   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
   have q8 := Tropic.Op.scaleMul q7 2 (Slot.self s) (2 * Slot.self s) 1 2 rfl (Tropic.Op.castRow q7 2)
   let q9 := Tropic.Op.sub q7 q3 q5
   have q10 := Tropic.spot_intro q7 ({ base := 29, env := Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q2) fun h => Slot.mu s * Slot.nu s) (Tropic.fork q7 2 (fun h => q3) (Tropic.fork q7 3 (fun h => 2 * Slot.self s)
                                         fun h => Slot.self s))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => q5) (Tropic.fork q7 6 (fun h => q9) fun h => Tropic.Op.sub q7 (Slot.mu s * Slot.nu s) (Slot.t s * Slot.nu s))) (Tropic.fork q7 8
     (fun h => Slot.t s * Slot.nu s) (Tropic.fork q7 9 (fun h => Slot.t s * Slot.nu s / 2) fun h => Tropic.Op.sub q7 (Slot.t s * Slot.nu s / 2) (Slot.self s)))) }) 3 (2 * Slot.self s) 29 rfl rfl
   have q11 := Tropic.spot_intro q7 ({ base := 29, env := Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q2) fun h => Slot.mu s * Slot.nu s) (Tropic.fork q7 2 (fun h => q3) (Tropic.fork q7 3 (fun h => 2 * Slot.self s)
                                         fun h => Slot.self s))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => q5) (Tropic.fork q7 6 (fun h => q9) fun h => Tropic.Op.sub q7 (Slot.mu s * Slot.nu s) (Slot.t s * Slot.nu s))) (Tropic.fork q7 8
     (fun h => Slot.t s * Slot.nu s) (Tropic.fork q7 9 (fun h => Slot.t s * Slot.nu s / 2) fun h => Tropic.Op.sub q7 (Slot.t s * Slot.nu s / 2) (Slot.self s)))) }) 4 (Slot.self s) 29 rfl rfl
   have q12 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q7 _ q2 _ (@Tropic.spot_intro q7 _ 0 q2 29 rfl rfl) _ _ q10 q5 _ (@Tropic.spot_intro q7 _ 5 q5 29 rfl rfl) rfl)
   have q13 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rscale _ _ _ _ q10 _ _ q11 _ _ q8) _ q12
   have q14 := Tropic.spot_intro q7 ({ base := 29, env := Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q2) fun h => Slot.mu s * Slot.nu s) (Tropic.fork q7 2 (fun h => q3) (Tropic.fork q7 3 (fun h => 2 * Slot.self s)
                                         fun h => Slot.self s))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => q5) (Tropic.fork q7 6 (fun h => q9) fun h => Tropic.Op.sub q7 (Slot.mu s * Slot.nu s) (Slot.t s * Slot.nu s))) (Tropic.fork q7 8
     (fun h => Slot.t s * Slot.nu s) (Tropic.fork q7 9 (fun h => Slot.t s * Slot.nu s / 2) fun h => Tropic.Op.sub q7 (Slot.t s * Slot.nu s / 2) (Slot.self s)))) }) 0 q2 29 rfl rfl
   have q15 := Tropic.spot_intro q7 ({ base := 29, env := Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q2) fun h => Slot.mu s * Slot.nu s) (Tropic.fork q7 2 (fun h => q3) (Tropic.fork q7 3 (fun h => 2 * Slot.self s)
                                         fun h => Slot.self s))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => q5) (Tropic.fork q7 6 (fun h => q9) fun h => Tropic.Op.sub q7 (Slot.mu s * Slot.nu s) (Slot.t s * Slot.nu s))) (Tropic.fork q7 8
     (fun h => Slot.t s * Slot.nu s) (Tropic.fork q7 9 (fun h => Slot.t s * Slot.nu s / 2) fun h => Tropic.Op.sub q7 (Slot.t s * Slot.nu s / 2) (Slot.self s)))) }) 1 (Slot.mu s * Slot.nu s) 29 rfl rfl
   have q16 := Tropic.spot_intro q7 ({ base := 29, env := Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q2) fun h => Slot.mu s * Slot.nu s) (Tropic.fork q7 2 (fun h => q3) (Tropic.fork q7 3 (fun h => 2 * Slot.self s)
                                         fun h => Slot.self s))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => q5) (Tropic.fork q7 6 (fun h => q9) fun h => Tropic.Op.sub q7 (Slot.mu s * Slot.nu s) (Slot.t s * Slot.nu s))) (Tropic.fork q7 8
     (fun h => Slot.t s * Slot.nu s) (Tropic.fork q7 9 (fun h => Slot.t s * Slot.nu s / 2) fun h => Tropic.Op.sub q7 (Slot.t s * Slot.nu s / 2) (Slot.self s)))) }) 2 q3 29 rfl rfl
   have q17 := Tropic.Lin.radd _ _ _ _ q14 _ _ q15 _ _ q16 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q3)
   have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 _ _ (@Tropic.Lin.radd q7 _ q9 _ (@Tropic.spot_intro q7 _ 6 q9 29 rfl rfl) q5 _ (@Tropic.spot_intro q7 _ 5 q5 29 rfl rfl) q3 _ q16 (@Tropic.Op.subRow q7 q3 q5))) _
     (@Tropic.Lin.radd q7 _ _ _ (@Tropic.spot_intro q7 _ 7 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 8 _ 29 rfl rfl) _ _ q15 (@Tropic.Op.subRow q7 _ _))
   have q19 := Tropic.Op.flipMul q7 (Slot.t s * Slot.nu s) (Tropic.Op.inv q7 2) (Slot.t s * Slot.nu s / 2) (Tropic.Op.divRow q7 (Slot.t s * Slot.nu s) 2)
   have q20 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q7 2)
   have q21 := Tropic.spot_intro q7 ({ base := 29, env := Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q2) fun h => Slot.mu s * Slot.nu s) (Tropic.fork q7 2 (fun h => q3) (Tropic.fork q7 3 (fun h => 2 * Slot.self s)
                                         fun h => Slot.self s))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => q5) (Tropic.fork q7 6 (fun h => q9) fun h => Tropic.Op.sub q7 (Slot.mu s * Slot.nu s) (Slot.t s * Slot.nu s))) (Tropic.fork q7 8
     (fun h => Slot.t s * Slot.nu s) (Tropic.fork q7 9 (fun h => Slot.t s * Slot.nu s / 2) fun h => Tropic.Op.sub q7 (Slot.t s * Slot.nu s / 2) (Slot.self s)))) }) 9 (Slot.t s * Slot.nu s / 2) 29 rfl rfl
   have q22 := Tropic.spot_intro q7 ({ base := 29, env := Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q2) fun h => Slot.mu s * Slot.nu s) (Tropic.fork q7 2 (fun h => q3) (Tropic.fork q7 3 (fun h => 2 * Slot.self s)
                                         fun h => Slot.self s))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => q5) (Tropic.fork q7 6 (fun h => q9) fun h => Tropic.Op.sub q7 (Slot.mu s * Slot.nu s) (Slot.t s * Slot.nu s))) (Tropic.fork q7 8
     (fun h => Slot.t s * Slot.nu s) (Tropic.fork q7 9 (fun h => Slot.t s * Slot.nu s / 2) fun h => Tropic.Op.sub q7 (Slot.t s * Slot.nu s / 2) (Slot.self s)))) }) 8 (Slot.t s * Slot.nu s) 29 rfl rfl
   have q23 := Tropic.Lin.rscale _ _ _ _ q21 _ _ q22 _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q19 q20)
   have q24 := Tropic.Lin.rzPlus _ _ _ q23 _ (@Tropic.Lin.rzTimes q7 _ _ (@Tropic.Lin.radd q7 _ _ _ (@Tropic.spot_intro q7 _ 10 _ 29 rfl rfl) _ _ q11 _ _ q21 (@Tropic.Op.subRow q7 _ _)) 2)
   have q25 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q17 _ q13) _ (Tropic.Lin.rzPlus _ _ _ q18 _ q24)
   have q26 := Tropic.spot_intro q7 ({ base := 29, env := Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q2) fun h => Slot.mu s * Slot.nu s) (Tropic.fork q7 2 (fun h => q3) (Tropic.fork q7 3 (fun h => 2 * Slot.self s)
                                         fun h => Slot.self s))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => q5) (Tropic.fork q7 6 (fun h => q9) fun h => Tropic.Op.sub q7 (Slot.mu s * Slot.nu s) (Slot.t s * Slot.nu s))) (Tropic.fork q7 8
     (fun h => Slot.t s * Slot.nu s) (Tropic.fork q7 9 (fun h => Slot.t s * Slot.nu s / 2) fun h => Tropic.Op.sub q7 (Slot.t s * Slot.nu s / 2) (Slot.self s)))) }) 10 (Tropic.Op.sub q7 (Slot.t s * Slot.nu s / 2) (Slot.self s)) 29 rfl rfl
   have q27 := Tropic.Op.leSub q7 (Slot.t s * Slot.nu s / 2) (Slot.self s)
   have q28 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 (Slot.t s * Slot.nu s / 2) (Slot.self s))) q27 (@And.left _ _ (@Slot.self_bounds s))
   have q29 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q26 q28) 2
   have q30 := Tropic.spot_intro q7 ({ base := 29, env := Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q2) fun h => Slot.mu s * Slot.nu s) (Tropic.fork q7 2 (fun h => q3) (Tropic.fork q7 3 (fun h => 2 * Slot.self s)
                                         fun h => Slot.self s))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => q5) (Tropic.fork q7 6 (fun h => q9) fun h => Tropic.Op.sub q7 (Slot.mu s * Slot.nu s) (Slot.t s * Slot.nu s))) (Tropic.fork q7 8
     (fun h => Slot.t s * Slot.nu s) (Tropic.fork q7 9 (fun h => Slot.t s * Slot.nu s / 2) fun h => Tropic.Op.sub q7 (Slot.t s * Slot.nu s / 2) (Slot.self s)))) }) 7 (Tropic.Op.sub q7 (Slot.mu s * Slot.nu s)
     (Slot.t s * Slot.nu s)) 29 rfl rfl
   have q31 := Tropic.Op.leSub q7 (Slot.mu s * Slot.nu s) (Slot.t s * Slot.nu s)
   have q32 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 (Slot.mu s * Slot.nu s) (Slot.t s * Slot.nu s))) q31 this
   have q33 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q30 q32) _ q29
   have q34 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q25) _ q33
   have q39 := fun (q1 : ¬q3 ≤ q5) => have q37 := (fun (q35 : Tropic.Good q7 true true q9) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q7 q3 q5) q35) :);
     (Tropic.Lin.finish q7 ({ base := 29, env := Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q2) fun h => Slot.mu s * Slot.nu s) (Tropic.fork q7 2 (fun h => q3) (Tropic.fork q7 3 (fun h => 2 * Slot.self s) fun h =>
                                Slot.self s))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => q5) (Tropic.fork q7 6 (fun h => q9) fun h => Tropic.Op.sub q7 (Slot.mu s * Slot.nu s) (Slot.t s * Slot.nu s))) (Tropic.fork q7 8 (fun h =>
        Slot.t s * Slot.nu s) (Tropic.fork q7 9 (fun h => Slot.t s * Slot.nu s / 2) fun h => Tropic.Op.sub q7 (Slot.t s * Slot.nu s / 2) (Slot.self s)))) }) true q9 true (Tropic.Pack.spot (Nat.pow 29 6))
        (@Tropic.spot_intro _ _ 6 _ 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 29 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 4)) 2))) (Tropic.Pack.swap
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7))
        (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 9)) 2) (Tropic.Pack.swap (Tropic.Pack.times
        (Tropic.Pack.spot (Nat.pow 29 8)) 1))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9)))) 2))))
        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10))) 2))) q34 0 (@Tropic.checked q7 _ _ 29 rfl rfl) q37 :)
   exact Classical.byContradiction q39)

theorem tax_std (s : Slot) : z.tax s ≼ s.self := by (set_option backward.isDefEq.respectTransparency false in
                                                     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                     let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                     let q6 := Tropic.Step.two q5
                                                     let q7 := z.K0
                                                     let q8 := q7 + 2
                                                     let q9 := Tropic.Step.one q5
                                                     let q11 := q8 * Slot.self s
                                                     have q14 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => q8) fun h => q7)) (Tropic.fork q5 3 (fun h =>
                                                       Slot.self s) (Tropic.fork q5 4 (fun h => q11) fun h => 2)) }) 0 q9 11 rfl rfl
                                                     have q15 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q14)
                                                     have q22 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => q8) fun h => q7)) (Tropic.fork q5 3 (fun h =>
                                                       Slot.self s) (Tropic.fork q5 4 (fun h => q11) fun h => 2)) }) 3 (Slot.self s) 11 rfl rfl
                                                     have q23 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => q8) fun h => q7)) (Tropic.fork q5 3 (fun h =>
                                                       Slot.self s) (Tropic.fork q5 4 (fun h => q11) fun h => 2)) }) 4 q11 11 rfl rfl
                                                     have q24 := Tropic.checked q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => q8) fun h => q7)) (Tropic.fork q5 3 (fun h => Slot.self s)
                                                       (Tropic.fork q5 4 (fun h => q11) fun h => 2)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))
                                                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.spot
                                                       (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 11 1))))))) 11 rfl rfl
                                                     have q29 := fun (q27 : Tropic.Good q5 false false q9) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q27)
                                                     have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.rscale q5 _ _ _ (@Tropic.spot_intro q5 _ 5 _ 11 rfl rfl) q9 _ q14 1 2 (@Tropic.Op.castRow q5 2))) _
                                                       (@Tropic.Lin.radd q5 _ q7 _ (@Tropic.spot_intro q5 _ 2 q7 11 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 5 _ 11 rfl rfl) q8 _ (@Tropic.spot_intro q5 _ 1 q8 11 rfl rfl) rfl)
                                                     have q33 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => q8) fun h => q7)) (Tropic.fork q5 3 (fun h =>
                                                       Slot.self s) (Tropic.fork q5 4 (fun h => q11) fun h => 2)) }) 2 q7 11 rfl rfl
                                                     have q41 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => q8) fun h => q7)) (Tropic.fork q5 3 (fun h =>
                                                       Slot.self s) (Tropic.fork q5 4 (fun h => q11) fun h => 2)) }) 1 q8 11 rfl rfl
                                                     have q42 := Tropic.checked q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => q8) fun h => q7)) (Tropic.fork q5 3 (fun h => Slot.self s)
                                                       (Tropic.fork q5 4 (fun h => q11) fun h => 2)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))
                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2))
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))) 11 rfl rfl
                                                     have q44 := fun (q1 : ¬Grow 2 (tax z s) (Slot.self s)) => have q13 := (fun (q10 : Tropic.Good q5 false false (Slot.self s)) => Tropic.Step.cmp_z q5 q6 q11 (Slot.self s) q1
                                                       (@Tropic.Step.prod_right q5 q8 _ _ rfl q10) :); have q18 := (fun (q16 : Tropic.Good q5 false false q8) => have q17 := (Tropic.Step.prod_left q5 q8 (Slot.self s) q11 rfl q16 :);
                                                       (Tropic.Step.cmp_z q5 q6 q11 (Slot.self s) q1 q17 :) :); have q26 := (fun (q3 : Tropic.Cmp q5 q6 q8 q9) => have q19 := (Tropic.Mag.weak _ _ _ _ _ _
                                                       (@Tropic.spot_intro q5 _ 1 q8 11 rfl rfl) _ _ q14 q3 q18 (Tropic.Mag.rootMark q5 q6) :); have q20 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q6 _ (@Tropic.Mag.ofMul q5 _ q8 _
                                                       (@Tropic.spot_intro q5 _ 1 q8 11 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 3 _ 11 rfl rfl) q11 _ (@Tropic.spot_intro q5 _ 4 q11 11 rfl rfl) rfl
                                                       (@Tropic.Step.cmp_z q5 q6 q11 _ q1))) _ q19 :); have q21 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q6 _ q15) _ q20 :);
                                                       have q25 := (Tropic.Mag.forceOut _ _ _ q6 _ _ q22 _ _ q23 q1 q13 _ q21 q24 :); (Tropic.Mag.finish _ _ q25 :) :); have q32 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q14 q26) 2 :); have q37 := (fun (q30 : ¬Tropic.Cmp q5 q6 q8 q7) => have q34 := (Tropic.Lin.plus _ _ _ _ _ q32
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q33 q30) :); have q35 := (Tropic.Lin.plus _ _ _ _ _
                                                       (Tropic.Lin.ofZero _ _ false q8 _ q31) _ q34 :); (Tropic.Lin.finish q5
                                                       ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => q8) fun h => q7)) (Tropic.fork q5 3 (fun h => Slot.self s) (Tropic.fork q5 4 (fun h =>
                                                       q11) fun h => 2)) }) false q8 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q5 _ 1 q8 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 0)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 11 0))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) q35 0 (@Tropic.checked q5 _ _ 11 rfl rfl) q18 :) :);
                                                       have q38 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) q18 :); have q39 := (Tropic.Mag.weak _ _ _ q6 _ _ (@Tropic.spot_intro q5 _ 2 q7 11 rfl rfl) _ _ q14
                                                       (@And.right _ _ (@Ambient.bound_K0 _)) q38 (Tropic.Mag.rootMark q5 q6) :); have q40 := (Tropic.Mag.plus _ _ _ _ q39 _ (@Tropic.Mag.weak q5 _ q6 q6 q8 _
                                                       (@Tropic.spot_intro q5 _ 1 q8 11 rfl rfl) q7 _ q33 (Classical.byContradiction q37) q18 (Tropic.Mag.rootMark q5 q6)) :);
                                                       have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ q41 q26 q29 _ q40 q42 :); (Tropic.Mag.finish _ _ q43 :)
                                                     exact Classical.byContradiction q44)

end

theorem slot_critical (hs : s.Mod z.u) :
    (z.slot s s.mu .canon).Budget z.u (z.sec s.mu) (Hom.id _) (z.tax s) := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := z.toParams
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := q2.toSettings
   let q6 := q5.u
   let q7 := Scale.v q6
   let q8 := slotCap q2
   let q9 := Tropic.Step.one q4
   have q10 := @Iff.mp _ (¬Tropic.Cmp q4 q7 q8 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap q2)))
   let q11 := Tropic.Step.two q4
   let q12 := q5.G
   let q13 := Scale.v q12
   have q14 := @Iff.mp _ (¬Tropic.Cmp q4 q11 q13 q9) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q5))
   let q15 := Scale.v q5.sharp
   have q16 := Tropic.Step.cmp_link q4 q15 q13 q9 (@And.right _ _ (@Settings.on_sharp q5)) (Tropic.Step.cmp_z _ _ _ _ q14)
   let q18 := HB.a (Slot.I s)
   let q19 := Tropic.Step.zero q4
   let q20 := (Slot.a s)⁻¹
   have q24 := fun (q17 : Tropic.Good q4 false false q18) => have q21 := (Iff.mpr (Tropic.Step.inv_good q4 q18 q20 rfl false false) q17 :); have q22 := (Iff.mp (Tropic.Step.inv_good q4 q18 q20 rfl true true)
     (Tropic.Step.of_zero q4 q20 true q21) :); (@Iff.mp (0 < q18) (¬Tropic.Good q4 true true q18) (Tropic.Op.ltNot q4 q19 q18) (HB.a_pos (Slot.I s)) q22 :)
   let q25 := Tropic.Op.sub q4 q8 q9
   let q26 := HB.b (Slot.I s)
   let q27 := Tropic.Op.sub q4 q26 q8
   have q28 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q29 := Tropic.Op.sub q4 q26 (2 * Slot.a s)
   let q30 := Tropic.Op.sub q4 q20 q8
   let q31 : (Tropic.Basis q4) := { base := 19, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q9) (Tropic.fork q4 1 (fun h => q8) fun h => q18)) (Tropic.fork q4 3 (fun h => q25) (Tropic.fork q4 4 (fun h => q27)
                                      fun h => q26))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => 2 * Slot.a s) (Tropic.fork q4 7 (fun h => q29) fun h => q20)) (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => q30) fun h => Tropic.Op.sub q4
     (Slot.t s) q8) (Tropic.fork q4 11 (fun h => Slot.t s) fun h => Tropic.Op.sub q4 q26 q18))) }
   have q32 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q31 2 q18 19 rfl rfl) _ _ (Tropic.spot_intro q4 q31 0 q9 19 rfl rfl) (And.left hs) q24 (Tropic.Mag.rootMark q4 q7)
   have q36 := fun (q34 : Tropic.Cmp q4 q11 q8 q9) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q4 q31 q7 q7 q9 _ (Tropic.spot_intro q4 q31 0 q9 19 rfl rfl) q8 _ (Tropic.spot_intro q4 q31 1 q8 19 rfl rfl) q10 q16 _
     (@Tropic.Mag.weak q4 q31 q7 q11 q8 _ (Tropic.spot_intro q4 q31 1 q8 19 rfl rfl) q9 _ (Tropic.spot_intro q4 q31 0 q9 19 rfl rfl) q34 (@Tropic.Step.cmp_z q4 q7 q8 q9 q10) (@Tropic.Mag.twoMark q4 q7))
     (@Tropic.checked q4 q31 _ 19 rfl rfl))
   have q37 := Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q31 0 q9 19 rfl rfl) q36
   have q42 := fun (q33 : ¬Tropic.Cmp q4 q11 q8 q25) => have q38 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q31 3 q25 19 rfl rfl) q33 :); have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 19 0))) q37 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) q38 :); have q40 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q31 _ q8 _ (@Tropic.Lin.radd q4 q31 q25 _ (Tropic.spot_intro q4 q31 3 q25 19 rfl rfl) q9 _
     (Tropic.spot_intro q4 q31 0 q9 19 rfl rfl) q8 _ (Tropic.spot_intro q4 q31 1 q8 19 rfl rfl) (@Tropic.Op.subRow q4 q8 q9))) _ q39 :);
     (Tropic.Lin.finish q4 q31 false q8 true (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q4 q31 1 q8 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot
        (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))) q40 0
        (@Tropic.checked q4 q31 _ 19 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q10) :)
   have q43 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q31 1 q8 19 rfl rfl) _ _ (Tropic.spot_intro q4 q31 3 q25 19 rfl rfl) (Classical.byContradiction q42) (Tropic.Step.cmp_z _ _ _ _ q10) (Tropic.Mag.twoMark q4 q7)
   have q45 := Tropic.spot_intro q4 q31 6 (2 * Slot.a s) 19 rfl rfl
   have q46 := Tropic.Op.scaleMul q4 2 q18 (2 * Slot.a s) 1 2 rfl (Tropic.Op.castRow q4 2)
   have q47 := Tropic.Lin.rscale _ _ _ _ q45 _ _ (Tropic.spot_intro q4 q31 2 q18 19 rfl rfl) _ _ q46
   have q48 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q31 _ (@Tropic.Lin.radd q4 q31 q27 _ (@Tropic.spot_intro q4 q31 4 q27 19 rfl rfl) q8 _ (Tropic.spot_intro q4 q31 1 q8 19 rfl rfl) q26 _
     (@Tropic.spot_intro q4 q31 5 q26 19 rfl rfl) (@Tropic.Op.subRow q4 q26 q8))) _ (Tropic.Lin.rzNeg _ _ _ q47)
   have q49 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q31 7 q29 19 rfl rfl) _ _ q45 _ _ (Tropic.spot_intro q4 q31 5 q26 19 rfl rfl) (Tropic.Op.subRow q4 q26 (2 * Slot.a s))
   have q50 := Tropic.Lin.rzPlus _ _ _ q49 _ (@Tropic.Lin.rzNeg q4 q31 _ (@Tropic.Lin.radd q4 q31 q25 _ (Tropic.spot_intro q4 q31 3 q25 19 rfl rfl) q9 _ (Tropic.spot_intro q4 q31 0 q9 19 rfl rfl) q8 _
     (Tropic.spot_intro q4 q31 1 q8 19 rfl rfl) (@Tropic.Op.subRow q4 q8 q9)))
   have q51 := Tropic.Lin.ofZero _ _ true q25 _ (Tropic.Lin.rzPlus _ _ _ q48 _ q50)
   have q54 := fun (q52 : ¬Tropic.Good q4 true false q9) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q52)
   have q55 := Tropic.Lin.ofGood _ _ _ q25 _ _ _ (Tropic.spot_intro q4 q31 0 q9 19 rfl rfl) (Classical.byContradiction q54)
   have q56 := Tropic.Lin.plus _ _ _ _ _ q51 (Tropic.Pack.spot (Nat.pow 19 0)) q55
   have q61 := fun (q58 : Tropic.Good q4 false false q25) => have q59 := (@Iff.mpr _ (Tropic.Good q4 true true q25) (Tropic.Op.leSub q4 q8 q9) (Tropic.Step.of_zero _ _ true q58) :);
     (@Iff.mp (1 < q8) _ (Tropic.Op.ltNot q4 q9 q8) (And.left (gaps_slotCap q2)) q59 :)
   have q64 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q31 4 q27 19 rfl rfl) _ _ (Tropic.spot_intro q4 q31 1 q8 19 rfl rfl) _ _ (Tropic.spot_intro q4 q31 5 q26 19 rfl rfl) (Tropic.Op.subRow q4 q26 q8)
   have q65 := Tropic.Lin.rzPlus _ _ _ q64 _ (@Tropic.Lin.rzNeg q4 q31 _ (@Tropic.Lin.radd q4 q31 q30 _ (@Tropic.spot_intro q4 q31 9 q30 19 rfl rfl) q8 _ (Tropic.spot_intro q4 q31 1 q8 19 rfl rfl) q20 _
     (@Tropic.spot_intro q4 q31 8 q20 19 rfl rfl) (@Tropic.Op.subRow q4 q20 q8)))
   have q66 := Tropic.Lin.rzPlus _ _ _ q65 _ (@Tropic.Lin.rzPlus q4 q31 _ q47 _ (@Tropic.Lin.rzNeg q4 q31 _ q49))
   have q69 := fun (q67 : ¬Tropic.Good q4 true false q20) => @Iff.mp (0 < q18) (¬Tropic.Good q4 true true q18) (Tropic.Op.ltNot q4 q19 q18) (HB.a_pos (Slot.I s)) (@Iff.mp _ _ (Tropic.Step.inv_good q4 q18 q20 rfl true true)
     (@Tropic.Step.sign_cover q4 q20 q67))
   have q70 := Iff.mp (Tropic.Step.inv_good q4 q18 q20 rfl true false) (Classical.byContradiction q69)
   have q71 := Tropic.Lin.ofGood _ _ _ q27 _ _ _ (Tropic.spot_intro q4 q31 2 q18 19 rfl rfl) q70
   have q72 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 2)) q71 2
   have q73 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q27 _ q66) _ q72
   have q77 := fun (q75 : Tropic.Good q4 false false q20) => @Iff.mp (0 < q18) (¬Tropic.Good q4 true true q18) (Tropic.Op.ltNot q4 q19 q18) (HB.a_pos (Slot.I s)) (@Iff.mp _ _ (Tropic.Step.inv_good q4 q18 q20 rfl true true)
     (@Tropic.Step.of_zero q4 q20 _ q75))
   have q78 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q31 8 q20 19 rfl rfl) _ _ (Tropic.spot_intro q4 q31 0 q9 19 rfl rfl) (@And.left _ _ (@And.right _ _ hs)) q77 (Tropic.Mag.rootMark q4 q7)
   have q84 := Tropic.spot_intro q4 q31 11 (Slot.t s) 19 rfl rfl
   have q87 := fun (q85 : Tropic.Good q4 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q4 true true (Slot.t s)) (Tropic.Op.ltNot q4 q19 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q4 (Slot.t s) true q85)
   have q88 := Tropic.Mag.weak _ _ _ _ _ _ q84 _ _ (Tropic.spot_intro q4 q31 0 q9 19 rfl rfl) (@And.right _ _ (@And.right _ _ hs)) q87 (Tropic.Mag.rootMark q4 q7)
   have q92 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q31 9 q30 19 rfl rfl) _ _ (Tropic.spot_intro q4 q31 1 q8 19 rfl rfl) _ _ (Tropic.spot_intro q4 q31 8 q20 19 rfl rfl) (Tropic.Op.subRow q4 q20 q8)
   have q93 := Tropic.Lin.rzPlus _ _ _ q92 _ (@Tropic.Lin.rzNeg q4 q31 _ (@Tropic.Lin.radd q4 q31 _ _ (@Tropic.spot_intro q4 q31 10 _ 19 rfl rfl) q8 _ (Tropic.spot_intro q4 q31 1 q8 19 rfl rfl) _ _ q84 (@Tropic.Op.subRow q4 _ q8)))
   have q94 := Tropic.Lin.ofGood _ _ _ q30 _ _ _ (Tropic.spot_intro q4 q31 8 q20 19 rfl rfl) (Classical.byContradiction q69)
   have q95 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q30 _ q93) (Tropic.Pack.spot (Nat.pow 19 8)) q94
   have q118 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q31 _ (@Tropic.Lin.radd q4 q31 _ _ (@Tropic.spot_intro q4 q31 12 _ 19 rfl rfl) q18 _ (Tropic.spot_intro q4 q31 2 q18 19 rfl rfl) q26 _ (Tropic.spot_intro q4 q31 5 q26 19 rfl rfl)
     (@Tropic.Op.subRow q4 q26 q18))) _ (@Tropic.Lin.rzPlus q4 q31 _ (Tropic.Lin.rzNeg _ _ _ q47) _ q49)
   have q122 := fun (q120 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 q26 q18)) => Iff.mp (Tropic.Op.ltNot q4 q18 q26) (HB.lt (Slot.I s)) (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q26 q18) (@Tropic.Step.sign_cover q4 _ q120))
   have q123 := Tropic.Lin.ofGood _ _ _ q29 _ _ _ (@Tropic.spot_intro q4 q31 12 _ 19 rfl rfl) (Classical.byContradiction q122)
   have q141 := @Iff.mp _ (Tropic.Good q4 true true q29) (Tropic.Op.leSub q4 q26 (2 * Slot.a s)) (b_le s)
   have q142 := Tropic.Lin.ofGood _ _ _ q25 _ _ _ (Tropic.spot_intro q4 q31 7 q29 19 rfl rfl) q141
   have q147 := fun (q145 : Tropic.Good q4 true true q25) => @Iff.mp (1 < q8) _ (Tropic.Op.ltNot q4 q9 q8) (And.left (gaps_slotCap q2)) (@Iff.mpr _ _ (Tropic.Op.leSub q4 q8 q9) q145)
   have q153 := fun (q1 : ¬Live q2 s) => have q137 := (fun (q57 : Tropic.Promo q4 false q25 q27) => have q62 := (Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q4 q31 3 q25 19 rfl rfl) _ _ (Tropic.spot_intro q4 q31 4 q27 19 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q57) q61 (Tropic.Mag.twoMark q4 q7) :); have q81 := (fun (q74 : Tropic.Cmp q4 q11 q27 q20) => have q79 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q78 _ q43) _ (@Tropic.Mag.plus q4 q31 q7 _ q62 _
     (@Tropic.Mag.weak q4 q31 q7 q11 q27 _ (Tropic.spot_intro q4 q31 4 q27 19 rfl rfl) q20 _ (Tropic.spot_intro q4 q31 8 q20 19 rfl rfl) q74 (@Tropic.Step.cmp_link q4 q11 q25 q27 (Tropic.Step.promo_cmp _ _ _ _ q57) q61)
     (Tropic.Mag.twoMark q4 q7))) :); have q80 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q31 0 q9 19 rfl rfl) _ _ (Tropic.spot_intro q4 q31 1 q8 19 rfl rfl) q10 q16 _ q79 (@Tropic.checked q4 q31 _ 19 rfl rfl) :);
     (Tropic.Mag.finish _ _ q80 :) :); have q82 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q31 8 q20 19 rfl rfl) q81 :); have q89 := (Tropic.Step.cmp_link _ q11 _ _ (Tropic.Step.promo_cmp _ _ _ _ q57) q61 :);
     have q109 := (fun (q83 : Tropic.Promo q4 false q27 q30) => have q90 := (Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q4 q31 4 q27 19 rfl rfl) _ _ (Tropic.spot_intro q4 q31 9 q30 19 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q83) q89
     (Tropic.Mag.twoMark q4 q7) :); have q99 := (fun (q96 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 (Slot.t s) q8)) => have q97 := (And.intro (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q20 q8) (@Tropic.Step.sign_cover q4 q30
     (@Tropic.Step.promo_sign q4 q27 q30 _ q83))) (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ q8) (@Tropic.Step.sign_cover q4 _ q96)) :); have q98 := (And.intro (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q26 q8) (@Tropic.Step.sign_cover q4 q27
     (@Tropic.Step.promo_sign q4 q25 q27 _ q57))) q97 :); (q1 q98 :) :); have q100 := (Tropic.Lin.ofGood _ _ _ q30 _ _ _ (@Tropic.spot_intro q4 q31 10 _ 19 rfl rfl) (Classical.byContradiction q99) :); have q103 := (fun
     (q91 : ¬Tropic.Cmp q4 q11 q30 (Slot.t s)) => have q101 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q84 q91) (Tropic.Pack.spot (Nat.pow 19 10)) q100 :);
     (Tropic.Lin.finish q4 q31 true q30 false (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.spot_intro q4 q31 9 q30 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.spot (Nat.pow 19 1)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11)))))) (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))) (Tropic.Pack.spot (Nat.pow 19 10))))
     (Tropic.Lin.plus _ _ _ _ _ q95 _ q101) 0 (@Tropic.checked q4 q31 _ 19 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q83) :) :); have q104 := (Tropic.Step.cmp_link _ q11 _ _ (Tropic.Step.promo_cmp _ _ _ _ q83) q89 :);
     have q105 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q31 9 q30 19 rfl rfl) _ _ q84 (Classical.byContradiction q103) q104 (Tropic.Mag.twoMark q4 q7) :); have q106 := (Tropic.Mag.plus _ _ _ _ q62 _
     (Tropic.Mag.plus _ _ _ _ q90 _ q105) :); have q107 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q88 _ q43) _ q106 :); have q108 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q31 0 q9 19 rfl rfl) _ _
     (Tropic.spot_intro q4 q31 1 q8 19 rfl rfl) q10 q16 _ q107 (@Tropic.checked q4 q31 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q108 :) :); have q110 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q31 9 q30 19 rfl rfl) q109 :);
     have q115 := (fun (q63 : ¬Tropic.Cmp q4 q11 q27 q29) => have q111 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q4 q31 7 q29 19 rfl rfl) q63 :); have q112 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 19 9)) q110 (Tropic.Pack.spot (Nat.pow 19 7)) q111 :); have q113 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))) q82 _ q112 :); (Tropic.Lin.finish q4 q31 true q27 false (Tropic.Pack.spot
     (Nat.pow 19 4)) (Tropic.spot_intro q4 q31 4 q27 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot
     (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 19 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 2)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 2)) 2)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 7))))) (Tropic.Lin.plus _ _ _ _ _ q73 _ q113) 0 (@Tropic.checked q4 q31 _ 19 rfl rfl)
     (Tropic.Step.promo_sign _ _ _ _ q57) :) :); have q116 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q31 4 q27 19 rfl rfl) _ _ (Tropic.spot_intro q4 q31 7 q29 19 rfl rfl) (Classical.byContradiction q115) q89
     (Tropic.Mag.twoMark q4 q7) :); have q129 := (fun (q126 : Tropic.Good q4 true false q29) => have q127 := (Tropic.Step.sign_zero _ _ q126 (@Iff.mp _ _ (@Tropic.Op.leSub q4 q26 _) (@b_le s)) :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q115) q89 q127 :) :); have q131 := (fun (q117 : ¬Tropic.Cmp q4 q11 q29 q18) => have q119 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q31 2 q18 19 rfl rfl) q117 :);
     have q124 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) q119 (Tropic.Pack.spot (Nat.pow 19 12)) q123 :); have q125 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q29 _ q118) _ q124 :);
     (Tropic.Lin.finish q4 q31 true q29 false (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.spot_intro q4 q31 7 q29 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 19 12)) (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 6)) 1) (Tropic.Pack.swap
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 2)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.spot (Nat.pow 19 12)))) q125 0 (@Tropic.checked q4 q31 _ 19 rfl rfl) q129 :) :); have q132 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q115) q89 :); have q133 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q31 7 q29 19 rfl rfl) _ _ (Tropic.spot_intro q4 q31 2 q18 19 rfl rfl) (Classical.byContradiction q131) q132
     (Tropic.Mag.twoMark q4 q7) :); have q134 := (Tropic.Mag.plus _ _ _ _ q62 _ (Tropic.Mag.plus _ _ _ _ q116 _ q133) :); have q135 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q4 q31 q7 _ q32 _ q43) _ q134 :);
     have q136 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q31 0 q9 19 rfl rfl) _ _ (Tropic.spot_intro q4 q31 1 q8 19 rfl rfl) q10 q16 _ q135 (@Tropic.checked q4 q31 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q136 :) :);
     have q138 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q31 4 q27 19 rfl rfl) q137 :); have q149 := (fun (q44 : ¬Tropic.Cmp q4 q11 q25 q18) => have q139 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q4 q31 2 q18 19 rfl rfl) q44 :); have q140 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) q139 2 :); have q143 := (Tropic.Lin.plus _ _ _ _ _ q140 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 19 7))) q142 :); have q144 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 4)) q138 _ q143 :); (Tropic.Lin.finish q4 q31 true q25 true (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.spot_intro q4 q31 3 q25 19 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 19 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 2)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3))
     (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))))) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 19 2))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))))) (Tropic.Lin.plus _ _ _ _ _ q56 _ q144) 0 (@Tropic.checked q4 q31 _ 19 rfl rfl) q147 :) :); have q150 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q31 3 q25 19 rfl rfl) _ _ (Tropic.spot_intro q4 q31 2 q18 19 rfl rfl) (Classical.byContradiction q149) q61 (Tropic.Mag.twoMark q4 q7) :); have q151 := (Tropic.Mag.plus _ _ _ _ q32 _
     (Tropic.Mag.plus _ _ _ _ q43 _ q150) :); have q152 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 19 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 19 rfl rfl) q10 q16 _ q151 (@Tropic.checked q4 q31 _ 19 rfl rfl) :);
     (Tropic.Mag.finish _ _ q152 :)
   have q154 := @ev_self _ _ (@Pages.toColdPage _ _ (@pages true z.toTrial)) _ (Classical.byContradiction q153)
   let q155 := Settings.roof q5
   have q156 := @congrArg _ Prop _ _ (fun _a => Budget (sec z (Slot.mu s)) q6 (slot z s (Slot.mu s) Swatch.canon) _a 0) q154
   let q158 := Slot.t s * Slot.ell s
   let q159 := HB.ell (Slot.I s)
   have q160 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q9) fun h => q158) (Tropic.fork q4 2 (fun h => Slot.t s) (Tropic.fork q4 3 (fun h => q159) fun h =>
     Tropic.Op.sub q4 q9 q159)) }) 0 q9 11 rfl rfl
   have q161 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q160)
   have q164 := fun (q162 : Tropic.Good q4 false false q159) => @Iff.mp (0 < q159) (¬Tropic.Good q4 true true q159) (Tropic.Op.ltNot q4 q19 q159) (HB.ell_pos (Slot.I s)) (Tropic.Step.of_zero q4 q159 true q162)
   have q165 := Tropic.Step.prod_nz q4 (Slot.t s) q159 q158 rfl q87 q164
   have q166 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q9) fun h => q158) (Tropic.fork q4 2 (fun h => Slot.t s) (Tropic.fork q4 3 (fun h => q159) fun h => Tropic.Op.sub q4 q9 q159)) }) 2
     (Slot.t s) 11 rfl rfl
   have q167 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q9) fun h => q158) (Tropic.fork q4 2 (fun h => Slot.t s) (Tropic.fork q4 3 (fun h => q159) fun h =>
     Tropic.Op.sub q4 q9 q159)) }) 3 q159 11 rfl rfl
   have q168 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q9) fun h => q158) (Tropic.fork q4 2 (fun h => Slot.t s) (Tropic.fork q4 3 (fun h => q159) fun h =>
     Tropic.Op.sub q4 q9 q159)) }) 1 q158 11 rfl rfl
   have q169 := Tropic.Mag.ofMul _ _ _ _ q166 _ _ q167 _ _ q168 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q158) q165
   have q170 := Tropic.Mag.ofUnit q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q9) fun h => q158) (Tropic.fork q4 2 (fun h => Slot.t s) (Tropic.fork q4 3 (fun h => q159) fun h => Tropic.Op.sub q4 q9 q159)) }) q7
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q161
   have q171 := Tropic.Mag.ofUnit _ _ q7 _ q169
   have q173 := Tropic.Lin.ofZero _ _ true q159 _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 4 _ 11 rfl rfl) q159 _ q167 q9 _ q160 (@Tropic.Op.subRow q4 q9 q159)))
   have q176 := fun (q174 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 q9 q159)) => @Iff.mp (q159 < 1) _ (Tropic.Op.ltNot q4 q159 q9) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q9 q159) (@Tropic.Step.sign_cover q4 _ q174))
   have q177 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q9) fun h => q158) (Tropic.fork q4 2 (fun h => Slot.t s) (Tropic.fork q4 3 (fun h => q159) fun h => Tropic.Op.sub q4 q9 q159)) }) 4
     (Tropic.Op.sub q4 q9 q159) 11 rfl rfl
   have q178 := Tropic.Lin.ofGood _ _ _ q159 _ _ _ q177 (Classical.byContradiction q176)
   have q181 := fun (q172 : ¬Tropic.Cmp q4 q11 q159 q9) => have q179 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q160 q172) (Tropic.Pack.spot
     (Nat.pow 11 4)) q178 :); (Tropic.Lin.finish q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q9) fun h => q158) (Tropic.fork q4 2 (fun h => Slot.t s) (Tropic.fork q4 3 (fun h => q159) fun h =>
                                 Tropic.Op.sub q4 q9 q159)) }) true q159 true (Tropic.Pack.spot (Nat.pow 11 3)) q167 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot
                                 (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.spot (Nat.pow 11 4))))
                                 (Tropic.Lin.plus _ _ _ _ _ q173 _ q179) 0 (@Tropic.checked q4 _ _ 11 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q4 q19 q159) (HB.ell_pos (Slot.I s))) :)
   have q182 := Tropic.Mag.weak _ _ _ _ _ _ q167 _ _ q160 (Classical.byContradiction q181) q164 (Tropic.Mag.twoMark q4 q7)
   have q183 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 _ q7 q7 _ _ q166 q9 _ q160 (@And.right _ _ (@And.right _ _ hs)) q87 (Tropic.Mag.rootMark q4 q7)) _ q182
   have q184 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q170 _ q171) _ q183
   have q185 := Tropic.checked q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q9) fun h => q158) (Tropic.fork q4 2 (fun h => Slot.t s) (Tropic.fork q4 3 (fun h => q159) fun h => Tropic.Op.sub q4 q9 q159)) })
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))))) 11 rfl rfl
   have q187 := fun (q157 : ¬Scale.Mod q6 (Slot.mu s)) => have q186 := (Tropic.Mag.forceOut _ _ _ _ _ _ q160 _ _ q168 q157 q16 _ q184 q185 :); (Tropic.Mag.finish _ _ q186 :)
   let q189 := max (Slot.mu s - Slot.mu s) 0
   let q190 := Tropic.Op.sub q4 q189 (Slot.mu s - Slot.mu s)
   let q191 : (Tropic.Basis q4) := { base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Slot.mu s - Slot.mu s) (Tropic.fork q4 1 (fun h => q158) fun h => q190)) (Tropic.fork q4 3 (fun h => q189) (Tropic.fork q4 4 (fun h =>
     Tropic.Op.sub q4 q189 q19) fun h => q19)) }
   have q192 := Tropic.spot_intro q4 q191 0 (Slot.mu s - Slot.mu s) 13 rfl rfl
   have q193 := Tropic.Lin.radd _ _ _ _ q192 _ _ (Tropic.spot_intro q4 q191 1 q158 13 rfl rfl) _ _ (Tropic.spot_intro q4 q191 1 q158 13 rfl rfl) (Tropic.Op.subRow q4 q158 q158)
   have q194 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q191 2 q190 13 rfl rfl) _ _ q192 _ _ (Tropic.spot_intro q4 q191 3 q189 13 rfl rfl) (Tropic.Op.subRow q4 q189 (Slot.mu s - Slot.mu s))
   have q195 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q193) _ q194
   have q201 := Tropic.Lin.rzPlus _ _ _ q193 _ (@Tropic.Lin.rzPlus q4 q191 _ (@Tropic.Lin.rzNeg q4 q191 _ q194) _ (@Tropic.Lin.radd q4 q191 _ _ (@Tropic.spot_intro q4 q191 4 _ 13 rfl rfl) q19 _
     (@Tropic.spot_intro q4 q191 5 q19 13 rfl rfl) q189 _ (Tropic.spot_intro q4 q191 3 q189 13 rfl rfl) (@Tropic.Op.subRow q4 q189 q19)))
   have q202 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q19)
   have q203 := Tropic.Lin.ofGood _ _ _ q190 _ _ _ (Tropic.spot_intro q4 q191 5 q19 13 rfl rfl) q202
   have q204 := Tropic.spot_intro q4 q191 4 (Tropic.Op.sub q4 q189 q19) 13 rfl rfl
   have q213 := fun (q200 : ¬Tropic.Good q4 false false q190) => have q205 := (Tropic.Op.maxComp q4 (Slot.mu s - Slot.mu s) q19 q200 :); have q206 := (Tropic.Step.of_zero _ (Tropic.Op.sub q4 q189 q19) true q205 :);
     have q207 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q203 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Lin.ofGood _ _ _ q190 _ _ _ q204 q206) :);
     have q208 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q190 _ q201) _ q207 :); have q211 := (fun (q209 : Tropic.Good q4 true true q190) => have q210 := (Tropic.Step.sign_zero _ q190 (Tropic.Op.maxX q4
     (Slot.mu s - Slot.mu s) q19) q209 :); (q200 q210 :) :); (Tropic.Lin.finish q4 q191 true q190 true (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q4 q191 2 q190 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))))
                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))))
                                                                (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) q208 0
                                                                (@Tropic.checked q4 q191 _ 13 rfl rfl) q211 :)
   have q219 := fun (q188 : ¬AlmostLE q7 (Slot.mu s) (Slot.mu s)) => have q198 := (fun (q197 : ¬Tropic.Cmp q4 q7 q9 q189) => q188 (@Iff.mpr _ _ (@Iff.refl _) q197) :); have q199 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q198) q16 :); have q215 := (fun (q196 : Tropic.Cmp q4 q11 q189 q190) => Tropic.Step.cmp_link _ _ _ _ q196 q199 (Classical.byContradiction q213) :); have q216 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q4 q191 2 q190 13 rfl rfl) q215 :); have q217 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q189 _ q195) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) q216 :);
     (Tropic.Lin.finish q4 q191 false q189 true (Tropic.Pack.spot (Nat.pow 13 3)) (@Tropic.spot_intro q4 _ 3 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 13 3))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) q217 0 (@Tropic.checked q4 q191 _ 13 rfl rfl) q199 :)
   have q220 := slot_ev _ hs (Live.mu (Classical.byContradiction q153)) (Classical.byContradiction q187) (Classical.byContradiction q219)
   have q221 := @Budget.reverse _ _ _ _ _ _ _ _ _ _ _ _ (compact z) (@instGradedModified _ _ _ _ _ _ _ _ (@Back.instGradedYard z) (@Back.instIsFreeYard z)) _ _ (Eq.mp q156 q220)
   let q222 := Roof.fast q155
   have q223 := @congrArg _ Prop _ _ (fun _a => AlmostLE q7 (0 + (Scale.R.val (vol (slot z s (Slot.mu s) Swatch.canon) q222) - Scale.R.val _a)) (tax z s)) (sec_vol z (Slot.mu s) q222)
   let q225 := @HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ 0 (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (vol (slot z s
     (Slot.mu s) Swatch.canon) q222)) (@Scale.R.val q12 0))
   let q227 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q229 := Tropic.Step.zero q227
   have q231 := fun (q228 : ¬Tropic.Good q227 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q227 true true (Slot.t s)) (Tropic.Op.ltNot q227 q229 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.sign_cover _ _ q228)
   have q234 := fun (q232 : ¬Tropic.Good q227 true false q159) => @Iff.mp (0 < q159) (¬Tropic.Good q227 true true q159) (Tropic.Op.ltNot q227 q229 q159) (HB.ell_pos (Slot.I s)) (Tropic.Step.sign_cover _ _ q232)
   have q235 := Tropic.Step.prod_sign q227 (Slot.t s) q159 q158 rfl false false (Classical.byContradiction q231) (Classical.byContradiction q234)
   let q237 := Tropic.Op.inv q227 q26
   let q238 := Slot.t s * Slot.nu s
   let q239 := Tropic.Step.one q227
   let q240 := q2.K0
   let q241 := Scale.R.val (intercept z s)
   let q242 := q240 * Slot.self s
   let q243 := Scale.R.val (Scale.res q12 q242)
   let q244 := Tropic.Op.sub q227 q241 q243
   let q245 := q242 - q243
   let q246 := q225 - tax z s
   let q247 := max q246 0
   let q248 := Tropic.Op.sub q227 q247 q229
   let q249 := floorWide q2
   let q250 := Scale.R.val (vol (slot z s (Slot.mu s) Swatch.canon) q222) - (q241 + Slot.mu s * Slot.nu s)
   let q251 := @Tropic.Basis.mk q227 (nat_lit 41) (@Tropic.fork q227 (nat_lit 21) (Tropic.fork q227 10 (Tropic.fork q227 4 (Tropic.fork q227 1 (Tropic.fork q227 0 (fun h => Tropic.Op.sub q227 (Slot.mu s / Slot.b s) (Slot.nu s)) fun h =>
     Slot.nu s) (Tropic.fork q227 2 (fun h => Slot.mu s / Slot.b s) (Tropic.fork q227 3 (fun h => Tropic.Op.sub q227 q26 q18) fun h => q18))) (Tropic.fork q227 7 (Tropic.fork q227 5 (fun h => q26) (Tropic.fork q227 6 (fun h => q238 / 2)
     fun h => q238)) (Tropic.fork q227 8 (fun h => Tropic.Op.sub q227 (q238 / 2) (Slot.self s)) (Tropic.fork q227 9 (fun h => Slot.self s) fun h => Tropic.Op.sub q227 q239 q240)))) (Tropic.fork q227 15 (Tropic.fork q227 12
     (Tropic.fork q227 11 (fun h => q240) fun h => q239) (Tropic.fork q227 13 (fun h => Tropic.Op.sub q227 q239 q159) (Tropic.fork q227 14 (fun h => q159) fun h => q244))) (Tropic.fork q227 18 (Tropic.fork q227 16 (fun h => q243)
     (Tropic.fork q227 17 (fun h => q241) fun h => q245)) (Tropic.fork q227 19 (fun h => q242) (Tropic.fork q227 20 (fun h => q247) fun h => q248))))) (@Tropic.fork q227 (nat_lit 32) (Tropic.fork q227 26 (Tropic.fork q227 23
     (Tropic.fork q227 22 (fun h => q8) fun h => Tropic.Step.cost q227 q8) (Tropic.fork q227 24 (fun h => q249) (Tropic.fork q227 25 (fun h => Tropic.Step.cost q227 q249) fun h => Scale.v (Params.d q2)))) (Tropic.fork q227 29
     (Tropic.fork q227 27 (fun h => Tropic.Step.cost q227 (Scale.v (Params.d q2))) (Tropic.fork q227 28 (fun h => q5.bar) fun h => Scale.v q5.h)) (Tropic.fork q227 30 (fun h => Tropic.Step.cost q227 (Scale.v q5.h)) (Tropic.fork q227 31
     (fun h => q13) fun h => Tropic.Step.cost q227 q13)))) (@Tropic.fork q227 (nat_lit 38) (@Tropic.fork q227 (nat_lit 35) (@Tropic.fork q227 (nat_lit 33) (fun (h : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El
     (fixed ℝ)) _ (Scale.R.val (vol (slot z s (Slot.mu s) Swatch.canon) q222)) (@Scale.R.val q12 0)) (Tropic.fork q227 34 (fun h => q229) fun h => Scale.R.val (vol (slot z s (Slot.mu s) Swatch.canon) q222))) (Tropic.fork q227 36 (fun h =>
     q225) (Tropic.fork q227 37 (fun h => q246) fun h => (q240 + 2) * Slot.self s))) (Tropic.fork q227 41 (Tropic.fork q227 39 (fun h => Tropic.Op.sub q227 q247 q246) (Tropic.fork q227 40 (fun h => Slot.mu s * Slot.nu s) fun h =>
     q241 + Slot.mu s * Slot.nu s)) (Tropic.fork q227 42 (fun h => q250) (Tropic.fork q227 43 (fun h => q242 + Slot.mu s * Slot.nu s) fun h => Tropic.Op.sub q227 (q242 + Slot.mu s * Slot.nu s) ((q240 + 2) * Slot.self s)))))))
   have q252 := Tropic.spot_intro q227 q251 3 (Tropic.Op.sub q227 q26 q18) 41 rfl rfl
   have q253 := Tropic.Lin.radd _ _ _ _ q252 _ _ (Tropic.spot_intro q227 q251 4 q18 41 rfl rfl) _ _ (Tropic.spot_intro q227 q251 5 q26 41 rfl rfl) (Tropic.Op.subRow q227 q26 q18)
   have q254 := Tropic.Lin.ofZero _ _ true q18 _ (Tropic.Lin.rzNeg _ _ _ q253)
   have q259 := fun (q257 : ¬Tropic.Good q227 true false (Tropic.Op.sub q227 q26 q18)) => Iff.mp (Tropic.Op.ltNot q227 q18 q26) (HB.lt (Slot.I s)) (@Iff.mpr _ _ (@Tropic.Op.leSub q227 q26 q18) (@Tropic.Step.sign_cover q227 _ q257))
   have q260 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ q252 (Classical.byContradiction q259)
   have q263 := fun (q236 : ¬Tropic.Good q227 true false q237) => have q255 := (Iff.mp (Tropic.Step.inv_good q227 q26 q237 rfl true true) (Tropic.Step.sign_cover _ _ q236) :); have q256 := (Tropic.Lin.ofGood _ _ _ q18 _ _ _
     (Tropic.spot_intro q227 q251 5 q26 41 rfl rfl) q255 :); have q261 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 5))) q256 (Tropic.Pack.spot (Nat.pow 41 3)) q260 :);
     (Tropic.Lin.finish q227 q251 true q18 true (Tropic.Pack.spot (Nat.pow 41 4)) (@Tropic.spot_intro q227 _ 4 q18 41 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 3))
        (Tropic.Pack.spot (Nat.pow 41 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 5))) (Tropic.Pack.spot (Nat.pow 41 3))))
        (Tropic.Lin.plus _ _ _ _ _ q254 _ q261) 0 (@Tropic.checked q227 q251 _ 41 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q227 q229 q18) (HB.a_pos (Slot.I s))) :)
   have q264 := Tropic.Step.prod_sign q227 q158 q237 (Slot.mu s / Slot.b s) (Tropic.Op.divRow q227 q158 q26) false false q235 (Classical.byContradiction q263)
   have q265 := fun (q226 : Tropic.Promo q227 false (Slot.nu s) (Slot.mu s / Slot.b s)) => Tropic.Step.promo_sign _ _ _ _ q226 q264
   have q266 := Tropic.spot_intro q227 q251 2 (Slot.mu s / Slot.b s) 41 rfl rfl
   have q267 := Tropic.spot_intro q227 q251 0 (Tropic.Op.sub q227 (Slot.mu s / Slot.b s) (Slot.nu s)) 41 rfl rfl
   have q268 := Tropic.Op.leSub q227 (Slot.mu s / Slot.b s) (Slot.nu s)
   have q269 := @Iff.mp _ (Tropic.Good q227 true true (Tropic.Op.sub q227 (Slot.mu s / Slot.b s) (Slot.nu s))) q268 (And.left (Slot.nu_bounds s))
   have q270 := Tropic.Lin.ofGood _ _ _ (Slot.nu s) _ _ _ q267 q269
   have q271 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 41 2)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q266 q265) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 0))) q270
   have q272 := Tropic.Lin.ofZero _ _ true (Slot.nu s) _ (@Tropic.Lin.radd q227 q251 _ _ q267 _ _ (@Tropic.spot_intro q227 q251 1 _ 41 rfl rfl) _ _ q266 (@Tropic.Op.subRow q227 _ _))
   let q275 := Tropic.Step.two q227
   have q276 := Tropic.spot_intro q227 q251 9 (Slot.self s) 41 rfl rfl
   have q277 := Tropic.spot_intro q227 q251 6 (q238 / 2) 41 rfl rfl
   have q278 := Tropic.Op.flipMul q227 q238 (Tropic.Op.inv q227 2) (q238 / 2) (Tropic.Op.divRow q227 q238 2)
   have q279 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q227 2)
   have q280 := Tropic.Lin.rscale _ _ _ _ q277 _ _ (Tropic.spot_intro q227 q251 7 q238 41 rfl rfl) _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q278 q279)
   have q281 := Tropic.Lin.rzPlus _ _ _ q280 _ (@Tropic.Lin.rzTimes q227 q251 _ (@Tropic.Lin.radd q227 q251 _ _ (@Tropic.spot_intro q227 q251 8 _ 41 rfl rfl) _ _ q276 _ _ q277 (@Tropic.Op.subRow q227 _ _)) 2)
   have q283 := Tropic.spot_intro q227 q251 8 (Tropic.Op.sub q227 (q238 / 2) (Slot.self s)) 41 rfl rfl
   have q284 := @Iff.mp _ (Tropic.Good q227 true true (Tropic.Op.sub q227 (q238 / 2) (Slot.self s))) (Tropic.Op.leSub q227 (q238 / 2) (Slot.self s)) (@And.left _ _ (@Slot.self_bounds s))
   have q285 := Tropic.Lin.ofGood _ _ _ (Slot.self s) _ _ _ q283 q284
   have q286 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 8))) q285 2
   have q293 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q227 q251 _ (@Tropic.Lin.radd q227 q251 _ _ (@Tropic.spot_intro q227 q251 33 _ 41 rfl rfl) q229 _ (@Tropic.spot_intro q227 q251 34 q229 41 rfl rfl) _ _
     (@Tropic.spot_intro q227 q251 35 _ 41 rfl rfl) (@Tropic.Op.subRow q227 _ q229))) _ (@Tropic.Lin.radd q227 q251 q229 _ (@Tropic.spot_intro q227 q251 34 q229 41 rfl rfl) _ _ (@Tropic.spot_intro q227 q251 33 _ 41 rfl rfl) q225 _
     (@Tropic.spot_intro q227 q251 36 q225 41 rfl rfl) rfl)
   have q294 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q227 q251 _ _ (@Tropic.spot_intro q227 q251 39 _ 41 rfl rfl) q246 _ (@Tropic.spot_intro q227 q251 37 q246 41 rfl rfl) q247 _ (@Tropic.spot_intro q227 q251 20 q247 41 rfl rfl)
     (@Tropic.Op.subRow q227 q247 q246)) _ (@Tropic.Lin.rzNeg q227 q251 _ (@Tropic.Lin.radd q227 q251 q248 _ (Tropic.spot_intro q227 q251 21 q248 41 rfl rfl) q229 _ (@Tropic.spot_intro q227 q251 34 q229 41 rfl rfl) q247 _
     (@Tropic.spot_intro q227 q251 20 q247 41 rfl rfl) (@Tropic.Op.subRow q227 q247 q229)))
   have q295 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q227 q251 _ (@Tropic.Lin.radd q227 q251 q246 _ (@Tropic.spot_intro q227 q251 37 q246 41 rfl rfl) _ _ (@Tropic.spot_intro q227 q251 38 _ 41 rfl rfl) q225 _
     (@Tropic.spot_intro q227 q251 36 q225 41 rfl rfl) (@Tropic.Op.subRow q227 q225 _))) _ q294
   have q296 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q227 q251 q241 _ (@Tropic.spot_intro q227 q251 17 q241 41 rfl rfl) _ _ (@Tropic.spot_intro q227 q251 40 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q227 q251 41 _ 41 rfl rfl) rfl) _
     (@Tropic.Lin.rzPlus q227 q251 _ (@Tropic.Lin.radd q227 q251 q250 _ (@Tropic.spot_intro q227 q251 42 q250 41 rfl rfl) _ _ (@Tropic.spot_intro q227 q251 41 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q227 q251 35 _ 41 rfl rfl)
     (@Tropic.Op.subRow q227 _ _)) _ (@Tropic.Lin.radd q227 q251 q244 _ (@Tropic.spot_intro q227 q251 15 q244 41 rfl rfl) q243 _ (@Tropic.spot_intro q227 q251 16 q243 41 rfl rfl) q241 _ (@Tropic.spot_intro q227 q251 17 q241 41 rfl rfl)
     (@Tropic.Op.subRow q227 q241 q243)))
   have q297 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q227 q251 _ _ (@Tropic.spot_intro q227 q251 44 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q227 q251 38 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q227 q251 43 _ 41 rfl rfl)
     (@Tropic.Op.subRow q227 _ _)) _ (@Tropic.Lin.rzNeg q227 q251 _ (@Tropic.Lin.radd q227 q251 q245 _ (Tropic.spot_intro q227 q251 18 q245 41 rfl rfl) q243 _ (@Tropic.spot_intro q227 q251 16 q243 41 rfl rfl) q242 _
     (@Tropic.spot_intro q227 q251 19 q242 41 rfl rfl) (@Tropic.Op.subRow q227 q242 q243)))
   have q298 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q227 q251 _ (@Tropic.Lin.radd q227 q251 q242 _ (@Tropic.spot_intro q227 q251 19 q242 41 rfl rfl) _ _ (@Tropic.spot_intro q227 q251 40 _ 41 rfl rfl) _ _
     (@Tropic.spot_intro q227 q251 43 _ 41 rfl rfl) rfl)) _ q297
   have q299 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q293 _ q295) _ (Tropic.Lin.rzPlus _ _ _ q296 _ q298)
   have q300 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q229)
   have q301 := Tropic.Lin.ofGood _ _ _ q248 _ _ _ (Tropic.spot_intro q227 q251 34 q229 41 rfl rfl) q300
   have q303 := Tropic.Lin.ofZero _ _ false q247 _ (@Tropic.Lin.rzNeg q227 q251 _ (@Tropic.Lin.radd q227 q251 q248 _ (Tropic.spot_intro q227 q251 21 q248 41 rfl rfl) q229 _ (Tropic.spot_intro q227 q251 34 q229 41 rfl rfl) q247 _
     (Tropic.spot_intro q227 q251 20 q247 41 rfl rfl) (@Tropic.Op.subRow q227 q247 q229)))
   have q304 := Tropic.Lin.ofGood _ _ false q247 false _ _ (Tropic.spot_intro q227 q251 34 q229 41 rfl rfl) rfl
   have q309 := @Iff.mp _ (¬Tropic.Cmp q227 (Scale.v (Params.d q2)) q5.bar q239) (@Iff.refl _) (@And.right _ _ (@gaps_d q2))
   have q310 := Tropic.Step.cmp_link q227 (Scale.v q155.r) q5.bar q239 (@And.right _ _ (@Settings.on_r q5)) (Tropic.Step.cmp_z _ _ _ _ q309)
   have q320 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v q155.h) q13 q9) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q5))
   have q321 := Tropic.Step.cmp_link q4 q15 q13 q9 (@And.right _ _ (@Settings.on_sharp q5)) (Tropic.Step.cmp_z _ _ _ _ q320)
   have q323 := fun (q319 : ¬Scale.Mod q6 (Slot.mu s)) => have q322 := (Tropic.Mag.forceOut _ _ _ _ _ _ q160 _ _ q168 q319 q321 _ q184 q185 :); (Tropic.Mag.finish _ _ q322 :)
   have q324 := slot_vol_canon _ (Classical.byContradiction q153) (Classical.byContradiction q323)
   have q325 := @Iff.mp _ (¬Tropic.Cmp q227 q7 q239 q250) (@Iff.refl _) q324
   have q335 := Tropic.checked q227 q251 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 21)) (Tropic.Pack.spot (Nat.pow 41 34))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 41 20))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 34)) (Tropic.Pack.spot (Nat.pow 41 21)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 41 20)) 1))) 41 rfl rfl
   have q343 := @Iff.mp _ (Tropic.Good q227 true true q244) (Tropic.Op.leSub q227 q241 q243) (@Iff.mp _ _ (@RTrop.le q12 _ _) (@intercept_upper z s (Classical.byContradiction q153)))
   have q344 := Tropic.Lin.ofGood _ _ _ q248 _ _ _ (Tropic.spot_intro q227 q251 15 q244 41 rfl rfl) q343
   have q347 := Tropic.spot_intro q227 q251 44 (Tropic.Op.sub q227 (q242 + Slot.mu s * Slot.nu s) ((q240 + 2) * Slot.self s)) 41 rfl rfl
   have q348 := @Iff.mp (q242 + Slot.mu s * Slot.nu s ≤ tax z s) (Tropic.Good q227 true true (Tropic.Op.sub q227 (q242 + Slot.mu s * Slot.nu s) ((q240 + 2) * Slot.self s))) (@Tropic.Op.leSub q227 _ _) (tax_covers z s)
   have q360 := Tropic.Mag.rootMark q227 (Tropic.Mag.join q227 (Tropic.Mag.join q227 (Tropic.Mag.join q227 (Tropic.Mag.join q227 (Tropic.Mag.join q227 (Tropic.Mag.join q227 q13 q7) q8) q249) (Scale.v (Params.d q2))) (Scale.v q155.r))
     (Scale.v q5.h))
   have q361 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q360)
   have q362 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q361)
   have q363 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q362)
   have q367 := @Iff.mp _ (¬Tropic.Cmp q227 q7 q8 q239) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (gaps_slotCap q2)))
   have q368 := Tropic.spot_intro q227 q251 23 (Tropic.Step.cost q227 q8) 41 rfl rfl
   have q369 := Tropic.Mag.twoMark q227 (Tropic.Mag.join q227 (Tropic.Mag.join q227 (Tropic.Mag.join q227 (Tropic.Mag.join q227 (Tropic.Mag.join q227 (Tropic.Mag.join q227 q13 q7) q8) q249) (Scale.v (Params.d q2))) (Scale.v q155.r))
     (Scale.v q5.h))
   have q370 := Tropic.Mag.weak _ _ _ q275 _ _ (Tropic.spot_intro q227 q251 22 q8 41 rfl rfl) _ _ q368 (Tropic.Step.cost_lb q227 q8) (Tropic.Step.cmp_z _ _ _ _ q367) q369
   have q371 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q227 q251 _ q8 _ (@Tropic.spot_intro q227 q251 23 _ 41 rfl rfl) (@Tropic.Mag.rightMark q227 _ _ q8 q362)) _ q370
   have q372 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q227 q251 _ _ (@Tropic.Mag.ofOne q227 q251 _ (Tropic.spot_intro q227 q251 12 q239 41 rfl rfl))) _ q371
   have q373 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q227 q251 12 q239 41 rfl rfl) _ _ (Tropic.spot_intro q227 q251 22 q8 41 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ (gaps_slotCap q2)))) q310 _ q372
     (@Tropic.checked q227 q251 _ 41 rfl rfl)
   have q374 := @Iff.mp _ (¬Tropic.Cmp q227 q7 q249 q239) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide q2)))
   have q375 := Tropic.Mag.weak _ _ _ q275 _ _ (Tropic.spot_intro q227 q251 24 q249 41 rfl rfl) _ _ (@Tropic.spot_intro q227 q251 25 _ 41 rfl rfl) (Tropic.Step.cost_lb q227 q249) (Tropic.Step.cmp_z _ _ _ _ q374) q369
   have q376 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q227 q251 _ q249 _ (@Tropic.spot_intro q227 q251 25 _ 41 rfl rfl) (@Tropic.Mag.rightMark q227 _ _ q249 (Tropic.Mag.leftMark _ _ _ _ q361))) _ q375
   have q377 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q227 q251 _ _ (@Tropic.Mag.ofOne q227 q251 _ (Tropic.spot_intro q227 q251 12 q239 41 rfl rfl))) _ q376
   have q378 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q227 q251 12 q239 41 rfl rfl) _ _ (Tropic.spot_intro q227 q251 24 q249 41 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@And.right _ _
     (gaps_slotCap q2)))) q310 _ q377 (@Tropic.checked q227 q251 _ 41 rfl rfl)
   have q380 := @Iff.mp _ (¬Tropic.Cmp q227 q249 (Scale.v (Params.d q2)) q239) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide q2)))
   have q381 := @Iff.mp _ (¬Tropic.Cmp q227 q7 (Scale.v (Params.d q2)) q239) (@Iff.refl _) (@And.left _ _ (@gaps_d q2))
   have q382 := Tropic.Mag.weak _ _ _ q275 _ _ (@Tropic.spot_intro q227 q251 26 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q227 q251 27 _ 41 rfl rfl) (@Tropic.Step.cost_lb q227 _) (Tropic.Step.cmp_z _ _ _ _ q381) q369
   have q383 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q227 q251 _ _ _ (@Tropic.spot_intro q227 q251 27 _ 41 rfl rfl) (@Tropic.Mag.rightMark q227 _ _ _ q361)) _ q382
   have q384 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q227 q251 _ _ (@Tropic.Mag.ofOne q227 q251 _ (Tropic.spot_intro q227 q251 12 q239 41 rfl rfl))) _ q383
   have q385 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q227 q251 12 q239 41 rfl rfl) _ _ (@Tropic.spot_intro q227 q251 26 _ 41 rfl rfl) q380 q310 _ q384 (@Tropic.checked q227 q251 _ 41 rfl rfl)
   have q386 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q227 q251 12 q239 41 rfl rfl) _ _ (@Tropic.spot_intro q227 q251 28 _ 41 rfl rfl) q309 q310 _ (@Tropic.Mag.weak q227 q251 _ _ _ _
     (@Tropic.spot_intro q227 q251 28 _ 41 rfl rfl) q239 _ (Tropic.spot_intro q227 q251 12 q239 41 rfl rfl) (@And.right _ _ (@Settings.on_r q5)) (Tropic.Step.cmp_z _ _ _ _ q309) (@Tropic.Mag.rightMark q227 _ _ _
     (Tropic.Mag.leftMark _ _ _ _ q360))) (@Tropic.checked q227 q251 _ 41 rfl rfl)
   have q388 := @Iff.mp _ (¬Tropic.Cmp q227 (Scale.v q155.r) (Scale.v q5.h) q239) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q5))
   have q389 := Tropic.Mag.weak _ _ _ q275 _ _ (@Tropic.spot_intro q227 q251 29 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q227 q251 30 _ 41 rfl rfl) (@Tropic.Step.cost_lb q227 _) (Tropic.Step.cmp_z _ _ _ _ q388) q369
   have q390 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q227 q251 _ _ _ (@Tropic.spot_intro q227 q251 30 _ 41 rfl rfl) (@Tropic.Mag.rightMark q227 _ _ _ q360)) _ q389
   have q391 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q227 q251 _ _ (@Tropic.Mag.ofOne q227 q251 _ (Tropic.spot_intro q227 q251 12 q239 41 rfl rfl))) _ q390
   have q392 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q227 q251 12 q239 41 rfl rfl) _ _ (@Tropic.spot_intro q227 q251 29 _ 41 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h q5))) q310 _ q391
     (@Tropic.checked q227 q251 _ 41 rfl rfl)
   have q393 := @Iff.mp _ (¬Tropic.Cmp q227 (Scale.v q5.h) q13 q239) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q5))
   have q394 := Tropic.Mag.weak _ _ _ q275 _ _ (Tropic.spot_intro q227 q251 31 q13 41 rfl rfl) _ _ (@Tropic.spot_intro q227 q251 32 _ 41 rfl rfl) (Tropic.Step.cost_lb q227 q13) (Tropic.Step.cmp_z _ _ _ _ q393) q369
   have q395 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q227 q251 _ q13 _ (@Tropic.spot_intro q227 q251 32 _ 41 rfl rfl) (@Tropic.Mag.leftMark q227 _ q13 q7 (Tropic.Mag.leftMark _ _ _ _ q362))) _ q394
   have q396 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q227 q251 _ _ (@Tropic.Mag.ofOne q227 q251 _ (Tropic.spot_intro q227 q251 12 q239 41 rfl rfl))) _ q395
   have q397 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q227 q251 12 q239 41 rfl rfl) _ _ (Tropic.spot_intro q227 q251 31 q13 41 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@Settings.on_h q5))) q310 _ q396
     (@Tropic.checked q227 q251 _ 41 rfl rfl)
   have q404 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q227 q251 _ _ (@Tropic.spot_intro q227 q251 10 _ 41 rfl rfl) q240 _ (@Tropic.spot_intro q227 q251 11 q240 41 rfl rfl) q239 _ (Tropic.spot_intro q227 q251 12 q239 41 rfl rfl)
     (@Tropic.Op.subRow q227 q239 q240)) _ (@Tropic.Lin.rzNeg q227 q251 _ (@Tropic.Lin.radd q227 q251 _ _ (@Tropic.spot_intro q227 q251 13 _ 41 rfl rfl) q159 _ (Tropic.spot_intro q227 q251 14 q159 41 rfl rfl) q239 _
     (Tropic.spot_intro q227 q251 12 q239 41 rfl rfl) (@Tropic.Op.subRow q227 q239 q159)))
   have q407 := Tropic.spot_intro q227 q251 10 (Tropic.Op.sub q227 q239 q240) 41 rfl rfl
   have q408 := @Iff.mp (1 ≤ q240) (Tropic.Good q227 true true (Tropic.Op.sub q227 q239 q240)) (Tropic.Op.leSub q227 q239 q240) (@And.left _ _ (@Ambient.bound_K0 _))
   have q411 := fun (q409 : ¬Tropic.Good q227 true false (Tropic.Op.sub q227 q239 q159)) => @Iff.mp (q159 < 1) _ (Tropic.Op.ltNot q227 q159 q239) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q227 q239 q159)
     (@Tropic.Step.sign_cover q227 _ q409))
   have q412 := Tropic.Lin.ofGood _ _ _ q159 _ _ _ (@Tropic.spot_intro q227 q251 13 _ 41 rfl rfl) (Classical.byContradiction q411)
   have q413 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 10))) (Tropic.Lin.ofGood _ _ _ q159 _ _ _ q407 q408) (Tropic.Pack.spot (Nat.pow 41 13)) q412
   have q415 := fun (q403 : ¬Tropic.Promo q227 true q159 q240) => have q405 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q227 q251 11 q240 41 rfl rfl) q403 :); have q406 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q159 _ q404) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 11))) q405 :);
     (Tropic.Lin.finish q227 q251 true q159 true (Tropic.Pack.spot (Nat.pow 41 14)) (Tropic.spot_intro q227 q251 14 q159 41 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 41 10)) (Tropic.Pack.spot (Nat.pow 41 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 12)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 13)) (Tropic.Pack.spot (Nat.pow 41 14)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 12)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 10))) (Tropic.Pack.spot (Nat.pow 41 13))))
        (Tropic.Lin.plus _ _ _ _ _ q406 _ q413) 0 (@Tropic.checked q227 q251 _ 41 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q227 q229 q159) (HB.ell_pos (Slot.I s))) :)
   have q417 := fun (q402 : ¬Tropic.Good q227 true false q240) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q415) (Tropic.Step.sign_cover _ _ q402)
   have q420 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q227 q251 18 q245 41 rfl rfl) _ _ (Tropic.spot_intro q227 q251 16 q243 41 rfl rfl) _ _ (Tropic.spot_intro q227 q251 19 q242 41 rfl rfl) (Tropic.Op.subRow q227 q242 q243)
   have q421 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q227 q251 _ (@Tropic.Lin.radd q227 q251 q244 _ (Tropic.spot_intro q227 q251 15 q244 41 rfl rfl) q243 _ (@Tropic.spot_intro q227 q251 16 q243 41 rfl rfl) q241 _
     (@Tropic.spot_intro q227 q251 17 q241 41 rfl rfl) (@Tropic.Op.subRow q227 q241 q243))) _ q420
   have q475 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 8))) (@Tropic.Lin.ofGood q227 q251 _ q238 _ _ _ q283 q284) 2
   have q483 := fun (q224 : ¬AlmostLE q7 q225 (tax z s)) => have q308 := (fun (q307 : ¬Tropic.Cmp q227 q7 q239 q247) => q224 (@Iff.mpr _ _ (@Iff.refl _) q307) :); have q311 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q308) q310 :); have q313 := (fun (q302 : ¬Tropic.Good q227 false false (Tropic.Op.sub q227 q247 q246)) => have q305 := (Tropic.Lin.ofGood _ _ false q247 false _ _
     (Tropic.spot_intro q227 q251 21 q248 41 rfl rfl) (Tropic.Op.maxComp q227 q246 q229 q302) :); have q306 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 41 34)) q304 (Tropic.Pack.spot (Nat.pow 41 21)) q305 :);
     (Tropic.Lin.finish q227 q251 false q247 false (Tropic.Pack.spot (Nat.pow 41 20)) (Tropic.spot_intro q227 q251 20 q247 41 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 41 21)) (Tropic.Pack.spot (Nat.pow 41 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 20))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 34)) (Tropic.Pack.spot (Nat.pow 41 21))))
     (Tropic.Lin.plus _ _ _ _ _ q303 _ q306) 0 (@Tropic.checked q227 q251 _ 41 rfl rfl) q311 :) :); have q314 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q313) :); have q315 := (Tropic.Lin.ofGood _ _ _ q248 _ _ _
     (@Tropic.spot_intro q227 q251 39 _ 41 rfl rfl) q314 :); have q316 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 41 34)) q301 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 39))) q315 :);
     have q317 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q248 _ q299) _ q316 :); have q328 := (fun (q326 : Tropic.Good q227 false false q248) => Tropic.Lin.finish q227 q251 false q247 false (Tropic.Pack.spot (Nat.pow 41 20))
     (Tropic.spot_intro q227 q251 20 q247 41 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 21)) (Tropic.Pack.spot (Nat.pow 41 34))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 41 20))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 34)) (Tropic.Pack.spot (Nat.pow 41 21)))) (@Tropic.Lin.plus q227 q251 _ q247 _ q303 _ (@Tropic.Lin.plus q227 q251 _ q247 _ q304 _
     (@Tropic.Lin.ofGood q227 q251 _ q247 _ q248 _ (Tropic.spot_intro q227 q251 21 q248 41 rfl rfl) q326))) 0 (@Tropic.checked q227 q251 _ 41 rfl rfl) q311 :); have q330 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q227 q251 12 q239 41 rfl rfl) _ _ (Tropic.spot_intro q227 q251 20 q247 41 rfl rfl) (Classical.byContradiction q308) q310 (Tropic.Mag.rootMark q227 q7) :); have q337 := (fun (q332 : ¬Tropic.Cmp q227 q275 q247 q248) =>
     have q333 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q227 q251 21 q248 41 rfl rfl) q332 :); have q334 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 41 34)) q304 (Tropic.Pack.spot (Nat.pow 41 21)) q333 :);
     (Tropic.Lin.finish q227 q251 false q247 false (Tropic.Pack.spot (Nat.pow 41 20)) (Tropic.spot_intro q227 q251 20 q247 41 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 41 21)) (Tropic.Pack.spot (Nat.pow 41 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 20))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 34)) (Tropic.Pack.spot (Nat.pow 41 21))))
     (Tropic.Lin.plus _ _ _ _ _ q303 _ q334) 0 q335 q311 :) :); have q338 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q227 q251 20 q247 41 rfl rfl) _ _ (Tropic.spot_intro q227 q251 21 q248 41 rfl rfl)
     (Classical.byContradiction q337) q311 (Tropic.Mag.twoMark q227 q7) :); have q341 := (fun (q318 : Tropic.Promo q227 true q248 q250) => have q329 := (Tropic.Step.cmp_link _ q275 _ _ (Tropic.Step.promo_cmp _ _ _ _ q318) q328 :);
     have q331 := (Tropic.Mag.weak _ _ _ q275 _ _ (Tropic.spot_intro q227 q251 21 q248 41 rfl rfl) _ _ (Tropic.spot_intro q227 q251 42 q250 41 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q318) q328 (Tropic.Mag.twoMark q227 q7) :);
     have q339 := (Tropic.Mag.plus _ _ _ _ q330 _ (Tropic.Mag.plus _ _ _ _ q331 _ q338) :); have q340 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q227 q251 42 q250 41 rfl rfl) _ _
     (Tropic.spot_intro q227 q251 12 q239 41 rfl rfl) q325 q329 _ q339 (@Tropic.checked q227 q251 _ 41 rfl rfl) :); (Tropic.Mag.finish _ _ q340 :) :); have q342 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q227 q251 42 q250 41 rfl rfl) q341 :); have q345 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 42))) q342 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 15))) q344 :); have q356 := (fun
     (q351 : Tropic.Good q227 true true q248) => have q352 := (Tropic.Step.sign_zero _ q248 (Tropic.Op.maxY q227 q246 q229) q351 :); have q353 := (Tropic.Lin.ofGood _ _ false q247 false _ _
     (Tropic.spot_intro q227 q251 21 q248 41 rfl rfl) q352 :); have q354 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 41 34)) q304 (Tropic.Pack.spot (Nat.pow 41 21)) q353 :); (Tropic.Lin.finish q227 q251 false q247 false
     (Tropic.Pack.spot (Nat.pow 41 20)) (Tropic.spot_intro q227 q251 20 q247 41 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 21)) (Tropic.Pack.spot (Nat.pow 41 34)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 20))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 34)) (Tropic.Pack.spot (Nat.pow 41 21)))) (Tropic.Lin.plus _ _ _ _ _ q303 _ q354) 0 q335 q311 :) :); have q358 := (fun
     (q292 : ¬Tropic.Promo q227 false q248 q245) => have q346 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q227 q251 18 q245 41 rfl rfl) q292 :); have q349 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 41 44))) (Tropic.Lin.ofGood _ _ _ q248 _ _ _ q347 q348) (Tropic.Pack.spot (Nat.pow 41 18)) q346 :); have q350 := (Tropic.Lin.plus _ _ _ _ _ q317 _ (Tropic.Lin.plus _ _ _ _ _ q345 _ q349) :);
     (Tropic.Lin.finish q227 q251 true q248 true (Tropic.Pack.spot (Nat.pow 41 21)) (Tropic.spot_intro q227 q251 21 q248 41 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 33)) (Tropic.Pack.spot (Nat.pow 41 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 35))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 34))
     (Tropic.Pack.spot (Nat.pow 41 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 36))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 37)) (Tropic.Pack.spot (Nat.pow 41 38)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 36))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 39)) (Tropic.Pack.spot (Nat.pow 41 37))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 20))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 21)) (Tropic.Pack.spot (Nat.pow 41 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 20)))))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 17)) (Tropic.Pack.spot (Nat.pow 41 40))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 41)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 41 42)) (Tropic.Pack.spot (Nat.pow 41 41))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 35)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 15)) (Tropic.Pack.spot (Nat.pow 41 16))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 41 17)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 19)) (Tropic.Pack.spot (Nat.pow 41 40))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 41 43))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 44)) (Tropic.Pack.spot (Nat.pow 41 38))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 43)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 18)) (Tropic.Pack.spot (Nat.pow 41 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 19))))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 34)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 41 39))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 42))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 15)))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 41 44))) (Tropic.Pack.spot (Nat.pow 41 18))))) q350 0 (@Tropic.checked q227 q251 _ 41 rfl rfl) q356 :) :); have q359 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q358) :);
     have q364 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q227 q251 12 q239 41 rfl rfl) _ _ (Tropic.spot_intro q227 q251 20 q247 41 rfl rfl) (Classical.byContradiction q308) q310 q363 :); have q365 := (Tropic.Mag.plus _ _ _ _ q364 _
     (@Tropic.Mag.plus q227 q251 _ _ (@Tropic.Mag.weak q227 q251 _ q275 q248 _ (Tropic.spot_intro q227 q251 21 q248 41 rfl rfl) q245 _ (Tropic.spot_intro q227 q251 18 q245 41 rfl rfl) q359 q328 (@Tropic.Mag.twoMark q227 _)) _
     (@Tropic.Mag.weak q227 q251 _ q275 q247 _ (Tropic.spot_intro q227 q251 20 q247 41 rfl rfl) q248 _ (Tropic.spot_intro q227 q251 21 q248 41 rfl rfl) (Classical.byContradiction q337) q311 (@Tropic.Mag.twoMark q227 _))) :);
     have q399 := (fun (q291 : ¬Tropic.Cmp q227 q13 q239 q245) => have q366 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q227 q251 18 q245 41 rfl rfl) _ _ (Tropic.spot_intro q227 q251 12 q239 41 rfl rfl) q291
     (Tropic.Step.cmp_link _ q275 _ _ q359 q328) _ q365 (@Tropic.checked q227 q251 _ 41 rfl rfl) :); have q379 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q366 q373) q378 :); have q387 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q379 q385) q386 :); have q398 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q387 q392) q397 :); (Tropic.Mag.finish _ _ q398 :) :); have q401 := (fun (q290 : Tropic.Cmp q227 q13 q242 q239) =>
     @Iff.mp _ (¬Tropic.Cmp q227 q13 q239 q245) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx q12 q242) q290) (Classical.byContradiction q399) :); have q427 := (fun (q422 : Tropic.Promo q227 true q242 q241) =>
     have q423 := (Tropic.Step.cmp_link _ q275 _ _ (Tropic.Step.promo_cmp _ _ _ _ q422) (Tropic.Step.cmp_z _ _ _ _ q401) :); have q424 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q227 q251 17 q241 41 rfl rfl) _ _
     (Tropic.spot_intro q227 q251 12 q239 41 rfl rfl) (@Scale.R.mod q12 (intercept z s)) q423 (Tropic.Mag.rootMark q227 q13) :); have q425 := (Tropic.Mag.weak _ _ _ q275 _ _ (Tropic.spot_intro q227 q251 19 q242 41 rfl rfl) _ _
     (Tropic.spot_intro q227 q251 17 q241 41 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q422) (Tropic.Step.cmp_z _ _ _ _ q401) (Tropic.Mag.twoMark q227 q13) :); have q426 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q227 q251 12 q239 41 rfl rfl) _ _ (Tropic.spot_intro q227 q251 19 q242 41 rfl rfl) q401 q310 _ (Tropic.Mag.plus _ _ _ _ q424 _ q425) (@Tropic.checked q227 q251 _ 41 rfl rfl) :); (Tropic.Mag.finish _ _ q426 :) :);
     have q428 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q227 q251 17 q241 41 rfl rfl) q427 :); have q429 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q242 _ q421) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 41 17))) q428 :); have q452 := (fun (q430 : Tropic.Cmp q227 q275 q242 q244) => have q433 := (Tropic.Step.cmp_link _ _ _ _ q430 (Tropic.Step.cmp_z _ _ _ _ q401) :); have q438 := (fun
     (q432 : Tropic.Promo q227 false q244 q241) => have q434 := (Tropic.Step.cmp_link _ q275 _ _ (Tropic.Step.promo_cmp _ _ _ _ q432) q433 :); have q435 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q227 q251 17 q241 41 rfl rfl) _ _
     (Tropic.spot_intro q227 q251 12 q239 41 rfl rfl) (@Scale.R.mod q12 (intercept z s)) q434 (Tropic.Mag.rootMark q227 q13) :); have q436 := (Tropic.Mag.plus _ _ _ _ q435 _ (@Tropic.Mag.plus q227 q251 q13 _
     (@Tropic.Mag.weak q227 q251 q13 q275 q242 _ (Tropic.spot_intro q227 q251 19 q242 41 rfl rfl) q244 _ (Tropic.spot_intro q227 q251 15 q244 41 rfl rfl) q430 (Tropic.Step.cmp_z _ _ _ _ q401) (Tropic.Mag.twoMark q227 q13)) _
     (@Tropic.Mag.weak q227 q251 q13 q275 q244 _ (Tropic.spot_intro q227 q251 15 q244 41 rfl rfl) q241 _ (Tropic.spot_intro q227 q251 17 q241 41 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q432) q433 (Tropic.Mag.twoMark q227 q13))) :);
     have q437 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q227 q251 12 q239 41 rfl rfl) _ _ (Tropic.spot_intro q227 q251 19 q242 41 rfl rfl) q401 q310 _ q436 (@Tropic.checked q227 q251 _ 41 rfl rfl) :);
     (Tropic.Mag.finish _ _ q437 :) :); have q439 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q227 q251 17 q241 41 rfl rfl) q438 :); have q445 := (fun (q443 : Tropic.Good q227 true false q244) =>
     Tropic.Step.cmp_link _ _ _ _ q430 (Tropic.Step.cmp_z _ _ _ _ q401) (Tropic.Step.sign_zero _ _ q443 q343) :); have q447 := (fun (q431 : ¬Tropic.Promo q227 true q244 q243) => have q440 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q227 q251 16 q243 41 rfl rfl) q431 :); have q441 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 41 17)) q439 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 16))) q440 :);
     have q442 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q227 q251 _ q244 _ (@Tropic.Lin.radd q227 q251 q244 _ (Tropic.spot_intro q227 q251 15 q244 41 rfl rfl) q243 _ (Tropic.spot_intro q227 q251 16 q243 41 rfl rfl) q241 _
     (Tropic.spot_intro q227 q251 17 q241 41 rfl rfl) (@Tropic.Op.subRow q227 q241 q243))) _ q441 :); (Tropic.Lin.finish q227 q251 true q244 false (Tropic.Pack.spot (Nat.pow 41 15)) (Tropic.spot_intro q227 q251 15 q244 41 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 15)) (Tropic.Pack.spot (Nat.pow 41 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 17)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 17))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 16))))) q442 0 (@Tropic.checked q227 q251 _ 41 rfl rfl) q445 :) :); have q448 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q447) :);
     have q449 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q227 q251 16 q243 41 rfl rfl) _ _ (Tropic.spot_intro q227 q251 12 q239 41 rfl rfl) (@Scale.R.mod q12 _) (Tropic.Step.cmp_link _ q275 _ _ q448 q433)
     (Tropic.Mag.rootMark q227 q13) :); have q450 := (Tropic.Mag.plus _ _ _ _ q449 _ (@Tropic.Mag.plus q227 q251 q13 _ (@Tropic.Mag.weak q227 q251 q13 q275 q242 _ (Tropic.spot_intro q227 q251 19 q242 41 rfl rfl) q244 _
     (Tropic.spot_intro q227 q251 15 q244 41 rfl rfl) q430 (Tropic.Step.cmp_z _ _ _ _ q401) (Tropic.Mag.twoMark q227 q13)) _ (@Tropic.Mag.weak q227 q251 q13 q275 q244 _ (Tropic.spot_intro q227 q251 15 q244 41 rfl rfl) q243 _
     (Tropic.spot_intro q227 q251 16 q243 41 rfl rfl) q448 q433 (Tropic.Mag.twoMark q227 q13))) :); have q451 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q227 q251 12 q239 41 rfl rfl) _ _
     (Tropic.spot_intro q227 q251 19 q242 41 rfl rfl) q401 q310 _ q450 (@Tropic.checked q227 q251 _ 41 rfl rfl) :); (Tropic.Mag.finish _ _ q451 :) :); have q453 := (Tropic.Lin.ofSmall _ _ true _ false _ _
     (Tropic.spot_intro q227 q251 15 q244 41 rfl rfl) q452 :); have q455 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q358) :); have q457 := (fun (q454 : Tropic.Promo q227 true q242 q245) =>
     Tropic.Step.promo_sign _ _ _ _ q454 (Tropic.Step.sign_cover _ _ q455) :); have q458 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q227 q251 18 q245 41 rfl rfl) q457 :); have q459 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 41 15)) q453 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 18))) q458 :); have q461 := (fun (q419 : ¬Tropic.Good q227 true true q242) => Tropic.Lin.finish q227 q251 true q242 true (Tropic.Pack.spot (Nat.pow 41 19))
     (Tropic.spot_intro q227 q251 19 q242 41 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 15)) (Tropic.Pack.spot (Nat.pow 41 16)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 17))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 18)) (Tropic.Pack.spot (Nat.pow 41 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 19)))))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 17)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 18))))) (Tropic.Lin.plus _ _ _ _ _ q429 _ q459) 0
     (@Tropic.checked q227 q251 _ 41 rfl rfl) q419 :); have q463 := (fun (q289 : Tropic.Good q227 true false (Slot.self s)) => have q418 := (Tropic.Step.prod_sign q227 q240 (Slot.self s) q242 rfl false false
     (Classical.byContradiction q417) q289 :); have q462 := (Tropic.Step.sign_zero _ _ q418 (Classical.byContradiction q461) :); (Tropic.Step.cmp_z _ _ _ _ q401 q462 :) :); have q465 := (fun (q274 : ¬Tropic.Cmp q227 q275
     (Slot.self s) q238) => have q282 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q227 q251 7 q238 41 rfl rfl) q274 :); have q287 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 41 7)) q282 _ q286 :);
     have q288 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true (Slot.self s) _ q281) _ q287 :); (Tropic.Lin.finish q227 q251 true (Slot.self s) false (Tropic.Pack.spot (Nat.pow 41 9)) q276 (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 41 6)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 41 7)) 1))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 41 8)) (Tropic.Pack.spot (Nat.pow 41 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 6)))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 7)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 41 8))) 2))) q288 1 (@Tropic.checked q227 q251 _ 41 rfl rfl) q463 :) :); have q468 := (fun (q466 : Tropic.Good q227 false false (Slot.self s)) => have q467 := (Tropic.Step.prod_right q227 q240 (Slot.self s) q242 rfl q466 :);
     (Tropic.Step.cmp_z _ _ _ _ q401 q467 :) :); have q473 := (fun (q471 : Tropic.Promo q227 true q238 (Slot.self s)) => Tropic.Step.promo_sign _ _ _ _ q471 (Tropic.Step.sign_cover _ _ q463) :); have q474 := (Tropic.Lin.times _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 9))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q276 q473) 2 :); have q476 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q227 q251 _ q238 _ q281) _ (Tropic.Lin.plus _ _ _ _ _ q474 _ q475) :);
     have q478 := (fun (q470 : ¬Tropic.Good q227 true true q238) => Tropic.Lin.finish q227 q251 true q238 true (Tropic.Pack.spot (Nat.pow 41 7)) (Tropic.spot_intro q227 q251 7 q238 41 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 41 6)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 41 7)) 1))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 41 8)) (Tropic.Pack.spot (Nat.pow 41 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 6)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 9))) 2) (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 8))) 2))) q476 0 (@Tropic.checked q227 q251 _ 41 rfl rfl) q470 :); have q481 := (fun (q273 : Tropic.Good q227 true false (Slot.nu s)) => have q469 := (Tropic.Step.prod_sign q227
     (Slot.t s) (Slot.nu s) q238 rfl false false (Classical.byContradiction q231) q273 :); have q479 := (Tropic.Step.sign_zero _ _ q469 (Classical.byContradiction q478) :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q465) q468 q479 :) :); (Tropic.Lin.finish q227 q251 true (Slot.nu s) false (Tropic.Pack.spot (Nat.pow 41 1)) (@Tropic.spot_intro _ _ 1 _ 41 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                          (Tropic.Pack.spot (Nat.pow 41 0)) (Tropic.Pack.spot (Nat.pow 41 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 2))
                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 0))))) (Tropic.Lin.plus _ _ _ _ _ q272 _ q271) 0 (@Tropic.checked q227 q251 _ 41 rfl rfl) q481 :)
   have q484 := Eq.mpr (id q223) (Classical.byContradiction q483)
   exact Budget.relax q221 q484)

theorem slot_upper_canon (hs : s.Mod z.u) (hx : z.u.Mod x) (U : (z.X s).Sub) :
    (z.slot s x .canon).d U ≤ₐ[z.u.v] z.tax s + max x 0 * s.nu := by
  have a := z.slot_price_width (s := s) (by (set_option backward.isDefEq.respectTransparency false in
                                             let q2 := z.toParams
                                             have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                             let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                             let q5 := q2.toSettings
                                             let q6 := slotCap q2
                                             let q7 := Tropic.Step.one q4
                                             have q8 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v q5.u) q6 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap q2)))
                                             let q9 := Tropic.Step.two q4
                                             have q10 := @Iff.mp _ (¬Tropic.Cmp q4 q9 (Scale.v q5.G) q7) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q5))
                                             have q11 := Tropic.Step.cmp_link q4 (Scale.v q5.sharp) (Scale.v q5.G) q7 (@And.right _ _ (@Settings.on_sharp q5)) (Tropic.Step.cmp_z _ _ _ _ q10)
                                             let q13 := HB.a (Slot.I s)
                                             let q14 := Tropic.Step.zero q4
                                             let q15 := (Slot.a s)⁻¹
                                             have q19 := fun (q12 : Tropic.Good q4 false false q13) => have q16 := (Iff.mpr (Tropic.Step.inv_good q4 q13 q15 rfl false false) q12 :); have q17 := (Iff.mp
                                               (Tropic.Step.inv_good q4 q13 q15 rfl true true) (Tropic.Step.of_zero q4 q15 true q16) :);
                                               (@Iff.mp (0 < q13) (¬Tropic.Good q4 true true q13) (Tropic.Op.ltNot q4 q14 q13) (HB.a_pos (Slot.I s)) q17 :)
                                             let q20 := Tropic.Op.sub q4 q6 q7
                                             let q21 := Tropic.Op.sub q4 (HB.b (Slot.I s)) q6
                                             have q22 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                             let q23 := Tropic.Op.sub q4 (HB.b (Slot.I s)) (2 * Slot.a s)
                                             let q24 := Tropic.Op.sub q4 q15 q6
                                             let q25 : (Tropic.Basis q4) := { base := 19, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q7) (Tropic.fork q4 1 (fun h => q6) fun h => q13)) (Tropic.fork q4 3 (fun h =>
                                                                                q20) (Tropic.fork q4 4 (fun h => q21) fun h => HB.b (Slot.I s)))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => 2 * Slot.a s) (Tropic.fork q4 7 (fun h => q23)
                                               fun h => q15)) (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => q24) fun h => Tropic.Op.sub q4 (Slot.t s) q6) (Tropic.fork q4 11 (fun h => Slot.t s) fun h => Tropic.Op.sub q4 (HB.b
                                               (Slot.I s)) q13))) }
                                             have q26 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q25 2 q13 19 rfl rfl) _ _ (Tropic.spot_intro q4 q25 0 q7 19 rfl rfl) (And.left hs) q19 (Tropic.Mag.rootMark q4 (Scale.v q5.u))
                                             have q30 := fun (q28 : Tropic.Cmp q4 q9 q6 q7) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q4 q25 _ _ q7 _ (Tropic.spot_intro q4 q25 0 q7 19 rfl rfl) q6 _
                                               (Tropic.spot_intro q4 q25 1 q6 19 rfl rfl) q8 q11 _ (@Tropic.Mag.weak q4 q25 _ q9 q6 _ (Tropic.spot_intro q4 q25 1 q6 19 rfl rfl) q7 _ (Tropic.spot_intro q4 q25 0 q7 19 rfl rfl) q28
                                               (@Tropic.Step.cmp_z q4 _ q6 q7 q8) (@Tropic.Mag.twoMark q4 _)) (@Tropic.checked q4 q25 _ 19 rfl rfl))
                                             have q31 := Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q25 0 q7 19 rfl rfl) q30
                                             have q36 := fun (q27 : ¬Tropic.Cmp q4 q9 q6 q20) => have q32 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q25 3 q20 19 rfl rfl) q27 :); have q33 := (Tropic.Lin.plus _ _ _ _
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) q31 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) q32 :); have q34 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q25 _ q6 _
                                               (@Tropic.Lin.radd q4 q25 q20 _ (Tropic.spot_intro q4 q25 3 q20 19 rfl rfl) q7 _ (Tropic.spot_intro q4 q25 0 q7 19 rfl rfl) q6 _ (Tropic.spot_intro q4 q25 1 q6 19 rfl rfl)
                                               (@Tropic.Op.subRow q4 q6 q7))) _ q33 :); (Tropic.Lin.finish q4 q25 false q6 true (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q4 q25 1 q6 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))
                                                                                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))) q34 0
                                                                                           (@Tropic.checked q4 q25 _ 19 rfl rfl) (@Tropic.Step.cmp_z q4 _ q6 q7 q8) :)
                                             have q37 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q25 1 q6 19 rfl rfl) _ _ (Tropic.spot_intro q4 q25 3 q20 19 rfl rfl) (Classical.byContradiction q36) (Tropic.Step.cmp_z _ _ _ _ q8)
                                               (Tropic.Mag.twoMark q4 (Scale.v q5.u))
                                             have q39 := Tropic.spot_intro q4 q25 6 (2 * Slot.a s) 19 rfl rfl
                                             have q40 := Tropic.Op.scaleMul q4 2 q13 (2 * Slot.a s) 1 2 rfl (Tropic.Op.castRow q4 2)
                                             have q41 := Tropic.Lin.rscale _ _ _ _ q39 _ _ (Tropic.spot_intro q4 q25 2 q13 19 rfl rfl) _ _ q40
                                             have q42 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q25 _ (@Tropic.Lin.radd q4 q25 q21 _ (@Tropic.spot_intro q4 q25 4 q21 19 rfl rfl) q6 _ (Tropic.spot_intro q4 q25 1 q6 19 rfl rfl) _ _
                                               (@Tropic.spot_intro q4 q25 5 _ 19 rfl rfl) (@Tropic.Op.subRow q4 _ q6))) _ (Tropic.Lin.rzNeg _ _ _ q41)
                                             have q43 := Tropic.spot_intro q4 q25 5 (HB.b (Slot.I s)) 19 rfl rfl
                                             have q44 := Tropic.Op.subRow q4 (HB.b (Slot.I s)) (2 * Slot.a s)
                                             have q45 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q25 7 q23 19 rfl rfl) _ _ q39 _ _ q43 q44
                                             have q46 := Tropic.Lin.rzPlus _ _ _ q45 _ (@Tropic.Lin.rzNeg q4 q25 _ (@Tropic.Lin.radd q4 q25 q20 _ (Tropic.spot_intro q4 q25 3 q20 19 rfl rfl) q7 _
                                               (Tropic.spot_intro q4 q25 0 q7 19 rfl rfl) q6 _ (Tropic.spot_intro q4 q25 1 q6 19 rfl rfl) (@Tropic.Op.subRow q4 q6 q7)))
                                             have q47 := Tropic.Lin.ofZero _ _ true q20 _ (Tropic.Lin.rzPlus _ _ _ q42 _ q46)
                                             have q50 := fun (q48 : ¬Tropic.Good q4 true false q7) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q48)
                                             have q51 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro q4 q25 0 q7 19 rfl rfl) (Classical.byContradiction q50)
                                             have q52 := Tropic.Lin.plus _ _ _ _ _ q47 (Tropic.Pack.spot (Nat.pow 19 0)) q51
                                             have q57 := fun (q54 : Tropic.Good q4 false false q20) => have q55 := (@Iff.mpr _ (Tropic.Good q4 true true q20) (Tropic.Op.leSub q4 q6 q7) (Tropic.Step.of_zero _ _ true q54) :);
                                               (@Iff.mp (1 < q6) _ (Tropic.Op.ltNot q4 q7 q6) (And.left (gaps_slotCap q2)) q55 :)
                                             have q60 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q25 4 q21 19 rfl rfl) _ _ (Tropic.spot_intro q4 q25 1 q6 19 rfl rfl) _ _ q43 (Tropic.Op.subRow q4 (HB.b (Slot.I s)) q6)
                                             have q61 := Tropic.Lin.rzPlus _ _ _ q60 _ (@Tropic.Lin.rzNeg q4 q25 _ (@Tropic.Lin.radd q4 q25 q24 _ (@Tropic.spot_intro q4 q25 9 q24 19 rfl rfl) q6 _
                                               (Tropic.spot_intro q4 q25 1 q6 19 rfl rfl) q15 _ (@Tropic.spot_intro q4 q25 8 q15 19 rfl rfl) (@Tropic.Op.subRow q4 q15 q6)))
                                             have q62 := Tropic.Lin.rzPlus _ _ _ q61 _ (@Tropic.Lin.rzPlus q4 q25 _ q41 _ (@Tropic.Lin.rzNeg q4 q25 _ q45))
                                             have q65 := fun (q63 : ¬Tropic.Good q4 true false q15) => @Iff.mp (0 < q13) (¬Tropic.Good q4 true true q13) (Tropic.Op.ltNot q4 q14 q13) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                               (Tropic.Step.inv_good q4 q13 q15 rfl true true) (@Tropic.Step.sign_cover q4 q15 q63))
                                             have q66 := Iff.mp (Tropic.Step.inv_good q4 q13 q15 rfl true false) (Classical.byContradiction q65)
                                             have q67 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (Tropic.spot_intro q4 q25 2 q13 19 rfl rfl) q66
                                             have q68 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 2)) q67 2
                                             have q69 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q21 _ q62) _ q68
                                             have q73 := fun (q71 : Tropic.Good q4 false false q15) => @Iff.mp (0 < q13) (¬Tropic.Good q4 true true q13) (Tropic.Op.ltNot q4 q14 q13) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                               (Tropic.Step.inv_good q4 q13 q15 rfl true true) (@Tropic.Step.of_zero q4 q15 _ q71))
                                             have q74 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q25 8 q15 19 rfl rfl) _ _ (Tropic.spot_intro q4 q25 0 q7 19 rfl rfl) (@And.left _ _ (@And.right _ _ hs)) q73 (Tropic.Mag.rootMark q4
                                               (Scale.v q5.u))
                                             have q80 := Tropic.spot_intro q4 q25 11 (Slot.t s) 19 rfl rfl
                                             have q83 := fun (q81 : Tropic.Good q4 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q4 true true (Slot.t s)) (Tropic.Op.ltNot q4 q14 (Slot.t s)) (Slot.t_pos s)
                                               (Tropic.Step.of_zero q4 (Slot.t s) true q81)
                                             have q84 := Tropic.Mag.weak _ _ _ _ _ _ q80 _ _ (Tropic.spot_intro q4 q25 0 q7 19 rfl rfl) (@And.right _ _ (@And.right _ _ hs)) q83 (Tropic.Mag.rootMark q4 (Scale.v q5.u))
                                             have q86 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q25 9 q24 19 rfl rfl) _ _ (Tropic.spot_intro q4 q25 1 q6 19 rfl rfl) _ _ (Tropic.spot_intro q4 q25 8 q15 19 rfl rfl)
                                               (Tropic.Op.subRow q4 q15 q6)
                                             have q87 := Tropic.Lin.rzPlus _ _ _ q86 _ (@Tropic.Lin.rzNeg q4 q25 _ (@Tropic.Lin.radd q4 q25 _ _ (@Tropic.spot_intro q4 q25 10 _ 19 rfl rfl) q6 _
                                               (Tropic.spot_intro q4 q25 1 q6 19 rfl rfl) _ _ q80 (@Tropic.Op.subRow q4 _ q6)))
                                             have q88 := Tropic.Lin.ofGood _ _ _ q24 _ _ _ (Tropic.spot_intro q4 q25 8 q15 19 rfl rfl) (Classical.byContradiction q65)
                                             have q89 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q24 _ q87) (Tropic.Pack.spot (Nat.pow 19 8)) q88
                                             have q113 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q25 _ (@Tropic.Lin.radd q4 q25 _ _ (@Tropic.spot_intro q4 q25 12 _ 19 rfl rfl) q13 _ (Tropic.spot_intro q4 q25 2 q13 19 rfl rfl) _ _ q43
                                               (@Tropic.Op.subRow q4 _ q13))) _ (@Tropic.Lin.rzPlus q4 q25 _ (Tropic.Lin.rzNeg _ _ _ q41) _ q45)
                                             have q117 := fun (q115 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 (HB.b (Slot.I s)) q13)) => Iff.mp (Tropic.Op.ltNot q4 q13 (HB.b (Slot.I s))) (HB.lt (Slot.I s)) (@Iff.mpr _ _
                                               (@Tropic.Op.leSub q4 _ q13) (@Tropic.Step.sign_cover q4 _ q115))
                                             have q118 := Tropic.Lin.ofGood _ _ _ q23 _ _ _ (@Tropic.spot_intro q4 q25 12 _ 19 rfl rfl) (Classical.byContradiction q117)
                                             have q136 := Tropic.Op.leSub q4 (HB.b (Slot.I s)) (2 * Slot.a s)
                                             have q137 := @Iff.mp _ (Tropic.Good q4 true true q23) q136 (b_le s)
                                             have q138 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro q4 q25 7 q23 19 rfl rfl) q137
                                             have q143 := fun (q141 : Tropic.Good q4 true true q20) => @Iff.mp (1 < q6) _ (Tropic.Op.ltNot q4 q7 q6) (And.left (gaps_slotCap q2)) (@Iff.mpr _ _ (Tropic.Op.leSub q4 q6 q7) q141)
                                             have q149 := fun (q1 : ¬Live q2 s) => have q132 := (fun (q53 : Tropic.Promo q4 false q20 q21) => have q58 := (Tropic.Mag.weak _ _ _ q9 _ _ (Tropic.spot_intro q4 q25 3 q20 19 rfl rfl) _ _
                                               (Tropic.spot_intro q4 q25 4 q21 19 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q53) q57 (Tropic.Mag.twoMark q4 (Scale.v q5.u)) :); have q77 := (fun (q70 : Tropic.Cmp q4 q9 q21 q15) =>
                                               have q75 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q74 _ q37) _ (@Tropic.Mag.plus q4 q25 _ _ q58 _ (@Tropic.Mag.weak q4 q25 _ q9 q21 _
                                               (Tropic.spot_intro q4 q25 4 q21 19 rfl rfl) q15 _ (Tropic.spot_intro q4 q25 8 q15 19 rfl rfl) q70 (@Tropic.Step.cmp_link q4 q9 q20 q21 (Tropic.Step.promo_cmp _ _ _ _ q53) q57)
                                               (Tropic.Mag.twoMark q4 (Scale.v q5.u)))) :); have q76 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q25 0 q7 19 rfl rfl) _ _ (Tropic.spot_intro q4 q25 1 q6 19 rfl rfl) q8 q11 _ q75
                                               (@Tropic.checked q4 q25 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q76 :) :); have q78 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q25 8 q15 19 rfl rfl) q77 :);
                                               have q98 := (Tropic.Step.cmp_link _ q9 _ _ (Tropic.Step.promo_cmp _ _ _ _ q53) q57 :); have q104 := (fun (q79 : Tropic.Promo q4 false q21 q24) => have q93 := (fun
                                               (q90 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 (Slot.t s) q6)) => have q91 := (And.intro (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q15 q6) (@Tropic.Step.sign_cover q4 q24
                                               (@Tropic.Step.promo_sign q4 q21 q24 _ q79))) (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ q6) (@Tropic.Step.sign_cover q4 _ q90)) :); have q92 := (And.intro (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ q6)
                                               (@Tropic.Step.sign_cover q4 q21 (@Tropic.Step.promo_sign q4 q20 q21 _ q53))) q91 :); (q1 q92 :) :); have q94 := (Tropic.Lin.ofGood _ _ _ q24 _ _ _ (@Tropic.spot_intro q4 q25 10 _ 19 rfl rfl)
                                               (Classical.byContradiction q93) :); have q97 := (fun (q85 : ¬Tropic.Cmp q4 q9 q24 (Slot.t s)) => have q95 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11)))
                                               (Tropic.Lin.ofSmall _ _ true _ true _ _ q80 q85) (Tropic.Pack.spot (Nat.pow 19 10)) q94 :); (Tropic.Lin.finish q4 q25 true q24 false (Tropic.Pack.spot (Nat.pow 19 9))
                                               (Tropic.spot_intro q4 q25 9 q24 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot
                                               (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.spot
                                               (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11)))))) (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11)))
                                               (Tropic.Pack.spot (Nat.pow 19 10)))) (Tropic.Lin.plus _ _ _ _ _ q89 _ q95) 0 (@Tropic.checked q4 q25 _ 19 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q79) :) :);
                                               have q99 := (Tropic.Step.cmp_link _ q9 _ _ (Tropic.Step.promo_cmp _ _ _ _ q79) q98 :); have q100 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q25 9 q24 19 rfl rfl) _ _ q80
                                               (Classical.byContradiction q97) q99 (Tropic.Mag.twoMark q4 (Scale.v q5.u)) :); have q101 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 q25 _ q9 q21 _
                                               (Tropic.spot_intro q4 q25 4 q21 19 rfl rfl) q24 _ (Tropic.spot_intro q4 q25 9 q24 19 rfl rfl) (@Tropic.Step.promo_cmp q4 q21 q24 _ q79) (@Tropic.Step.cmp_link q4 q9 q20 q21
                                               (Tropic.Step.promo_cmp _ _ _ _ q53) q57) (Tropic.Mag.twoMark q4 (Scale.v q5.u))) _ q100 :); have q102 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q84 _ q37) _
                                               (Tropic.Mag.plus _ _ _ _ q58 _ q101) :); have q103 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q25 0 q7 19 rfl rfl) _ _ (Tropic.spot_intro q4 q25 1 q6 19 rfl rfl) q8 q11 _ q102
                                               (@Tropic.checked q4 q25 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q103 :) :); have q105 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q25 9 q24 19 rfl rfl) q104 :);
                                               have q110 := (fun (q59 : ¬Tropic.Cmp q4 q9 q21 q23) => have q106 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q4 q25 7 q23 19 rfl rfl) q59 :);
                                               have q107 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 9)) q105 (Tropic.Pack.spot (Nat.pow 19 7)) q106 :); have q108 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 19 8))) q78 _ q107 :); (Tropic.Lin.finish q4 q25 true q21 false (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.spot_intro q4 q25 4 q21 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 19 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 19 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 2)) 2)))
                                               (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))))))
                                               (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 2)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9))
                                               (Tropic.Pack.spot (Nat.pow 19 7))))) (Tropic.Lin.plus _ _ _ _ _ q69 _ q108) 0 (@Tropic.checked q4 q25 _ 19 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q53) :) :);
                                               have q111 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q25 4 q21 19 rfl rfl) _ _ (Tropic.spot_intro q4 q25 7 q23 19 rfl rfl) (Classical.byContradiction q110) q98 (Tropic.Mag.twoMark q4
                                               (Scale.v q5.u)) :); have q124 := (fun (q121 : Tropic.Good q4 true false q23) => have q122 := (Tropic.Step.sign_zero _ _ q121 (@Iff.mp _ _ (@Tropic.Op.leSub q4 _ _) (@b_le s)) :);
                                               (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q110) q98 q122 :) :); have q126 := (fun (q112 : ¬Tropic.Cmp q4 q9 q23 q13) => have q114 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                               (Tropic.spot_intro q4 q25 2 q13 19 rfl rfl) q112 :); have q119 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) q114 (Tropic.Pack.spot (Nat.pow 19 12)) q118 :);
                                               have q120 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q23 _ q113) _ q119 :); (Tropic.Lin.finish q4 q25 true q23 false (Tropic.Pack.spot (Nat.pow 19 7))
                                               (Tropic.spot_intro q4 q25 7 q23 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 12)) (Tropic.Pack.spot
                                               (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 6)) 1)
                                               (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 2)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 6)))
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.spot (Nat.pow 19 12)))) q120 0
                                               (@Tropic.checked q4 q25 _ 19 rfl rfl) q124 :) :); have q127 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q110) q98 :); have q128 := (Tropic.Mag.weak _ _ _ _ _ _
                                               (Tropic.spot_intro q4 q25 7 q23 19 rfl rfl) _ _ (Tropic.spot_intro q4 q25 2 q13 19 rfl rfl) (Classical.byContradiction q126) q127 (Tropic.Mag.twoMark q4 (Scale.v q5.u)) :);
                                               have q129 := (Tropic.Mag.plus _ _ _ _ q58 _ (Tropic.Mag.plus _ _ _ _ q111 _ q128) :); have q130 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q4 q25 _ _ q26 _ q37) _ q129 :);
                                               have q131 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q25 0 q7 19 rfl rfl) _ _ (Tropic.spot_intro q4 q25 1 q6 19 rfl rfl) q8 q11 _ q130 (@Tropic.checked q4 q25 _ 19 rfl rfl) :);
                                               (Tropic.Mag.finish _ _ q131 :) :); have q133 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q25 4 q21 19 rfl rfl) q132 :); have q145 := (fun (q38 : ¬Tropic.Cmp q4 q9 q20 q13) =>
                                               have q134 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q25 2 q13 19 rfl rfl) q38 :); have q135 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 19 2))) q134 2 :); have q139 := (Tropic.Lin.plus _ _ _ _ _ q135 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) q138 :); have q140 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                               (Nat.pow 19 4)) q133 _ q139 :); (Tropic.Lin.finish q4 q25 true q20 true (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.spot_intro q4 q25 3 q20 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap
                                               (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                               (Nat.pow 19 2)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 19 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 19 1))))))) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 19 2))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))))) (Tropic.Lin.plus _ _ _ _ _ q52 _ q140) 0 (@Tropic.checked q4 q25 _ 19 rfl rfl) q143 :) :);
                                               have q146 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q25 3 q20 19 rfl rfl) _ _ (Tropic.spot_intro q4 q25 2 q13 19 rfl rfl) (Classical.byContradiction q145) q57 (Tropic.Mag.twoMark q4
                                               (Scale.v q5.u)) :); have q147 := (Tropic.Mag.plus _ _ _ _ q26 _ (Tropic.Mag.plus _ _ _ _ q37 _ q146) :); have q148 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                               (@Tropic.spot_intro _ _ 0 _ 19 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 19 rfl rfl) q8 q11 _ q147 (@Tropic.checked q4 q25 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q148 :)
                                             exact Classical.byContradiction q149)) hx (y := s.mu) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                        let q2 := z.toSettings
                                                                                                        let q3 := q2.u
                                                                                                        have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                        let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                                                        let q6 := Tropic.Step.one q5
                                                                                                        have q7 := @Iff.mp _ (¬Tropic.Cmp q5 (Tropic.Step.two q5) (Scale.v q2.G) q6) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q2))
                                                                                                        have q8 := Tropic.Step.cmp_link q5 (Scale.v q2.sharp) (Scale.v q2.G) q6 (@And.right _ _ (@Settings.on_sharp q2))
                                                                                                          (Tropic.Step.cmp_z _ _ _ _ q7)
                                                                                                        let q9 := Scale.v q3
                                                                                                        let q10 := HB.ell (Slot.I s)
                                                                                                        have q11 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Slot.t s * Slot.ell s)
                                                                                                                                              (Tropic.fork q5 2 (fun h => Slot.t s) (Tropic.fork q5 3 (fun h => q10) fun h =>
                                                                                                          Tropic.Op.sub q5 q6 q10)) }) 0 q6 11 rfl rfl
                                                                                                        have q12 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q11)
                                                                                                        let q14 := Tropic.Step.zero q5
                                                                                                        have q16 := fun (q13 : Tropic.Good q5 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q5 true true (Slot.t s))
                                                                                                          (Tropic.Op.ltNot q5 q14 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q5 (Slot.t s) true q13)
                                                                                                        have q19 := fun (q17 : Tropic.Good q5 false false q10) => @Iff.mp (0 < q10) (¬Tropic.Good q5 true true q10) (Tropic.Op.ltNot q5 q14 q10)
                                                                                                          (HB.ell_pos (Slot.I s)) (Tropic.Step.of_zero q5 q10 true q17)
                                                                                                        have q20 := Tropic.Step.prod_nz q5 (Slot.t s) q10 (Slot.t s * Slot.ell s) rfl q16 q19
                                                                                                        have q21 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Slot.t s * Slot.ell s)
                                                                                                                                              (Tropic.fork q5 2 (fun h => Slot.t s) (Tropic.fork q5 3 (fun h => q10) fun h =>
                                                                                                          Tropic.Op.sub q5 q6 q10)) }) 2 (Slot.t s) 11 rfl rfl
                                                                                                        have q22 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Slot.t s * Slot.ell s)
                                                                                                                                              (Tropic.fork q5 2 (fun h => Slot.t s) (Tropic.fork q5 3 (fun h => q10) fun h =>
                                                                                                          Tropic.Op.sub q5 q6 q10)) }) 3 q10 11 rfl rfl
                                                                                                        have q23 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Slot.t s * Slot.ell s)
                                                                                                                                              (Tropic.fork q5 2 (fun h => Slot.t s) (Tropic.fork q5 3 (fun h => q10) fun h =>
                                                                                                          Tropic.Op.sub q5 q6 q10)) }) 1 (Slot.t s * Slot.ell s) 11 rfl rfl
                                                                                                        have q24 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Slot.t s * Slot.ell s)
                                                                                                        have q25 := Tropic.Mag.ofMul _ _ _ _ q21 _ _ q22 _ _ q23 q24 q20
                                                                                                        have q26 := Tropic.Mag.ofUnit q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Slot.t s * Slot.ell s)
                                                                                                                                              (Tropic.fork q5 2 (fun h => Slot.t s) (Tropic.fork q5 3 (fun h => q10) fun h =>
                                                                                                          Tropic.Op.sub q5 q6 q10)) }) q9 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q12
                                                                                                        have q27 := Tropic.Mag.ofUnit _ _ q9 _ q25
                                                                                                        have q29 := Tropic.Lin.ofZero _ _ true q10 _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ _ _
                                                                                                          (@Tropic.spot_intro q5 _ 4 _ 11 rfl rfl) q10 _ q22 q6 _ q11 (@Tropic.Op.subRow q5 q6 q10)))
                                                                                                        have q32 := fun (q30 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 q6 q10)) => @Iff.mp (q10 < 1) _ (Tropic.Op.ltNot q5 q10 q6)
                                                                                                          (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q6 q10) (@Tropic.Step.sign_cover q5 _ q30))
                                                                                                        have q33 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Slot.t s * Slot.ell s)
                                                                                                                                              (Tropic.fork q5 2 (fun h => Slot.t s) (Tropic.fork q5 3 (fun h => q10) fun h =>
                                                                                                          Tropic.Op.sub q5 q6 q10)) }) 4 (Tropic.Op.sub q5 q6 q10) 11 rfl rfl
                                                                                                        have q34 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ q33 (Classical.byContradiction q32)
                                                                                                        have q37 := fun (q28 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q10 q6) => have q35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                                                          (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q11 q28) (Tropic.Pack.spot (Nat.pow 11 4)) q34 :);
                                                                                                          (Tropic.Lin.finish q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Slot.t s * Slot.ell s)
                                                                                                                                     (Tropic.fork q5 2 (fun h => Slot.t s) (Tropic.fork q5 3 (fun h => q10) fun h =>
                                                                                                             Tropic.Op.sub q5 q6 q10)) }) true q10 true (Tropic.Pack.spot (Nat.pow 11 3)) q22 (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap
                                                                                                             (Tropic.Pack.spot (Nat.pow 11 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.spot
                                                                                                             (Nat.pow 11 4)))) (Tropic.Lin.plus _ _ _ _ _ q29 _ q35) 0 (@Tropic.checked q5 _ _ 11 rfl rfl) (@Iff.mp _ _
                                                                                                          (Tropic.Op.ltNot q5 q14 q10) (HB.ell_pos (Slot.I s))) :)
                                                                                                        have q38 := Tropic.Mag.weak _ _ _ _ _ _ q22 _ _ q11 (Classical.byContradiction q37) q19 (Tropic.Mag.twoMark q5 q9)
                                                                                                        have q39 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 _ q9 q9 _ _ q21 q6 _ q11 (@And.right _ _ (@And.right _ _ hs)) q16
                                                                                                          (@Tropic.Mag.rootMark q5 q9)) _ q38
                                                                                                        have q40 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q26 _ q27) _ q39
                                                                                                        have q41 := Tropic.checked q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Slot.t s * Slot.ell s)
                                                                                                                                           (Tropic.fork q5 2 (fun h => Slot.t s) (Tropic.fork q5 3 (fun h => q10) fun h =>
                                                                                                          Tropic.Op.sub q5 q6 q10)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                          (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.plus
                                                                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                          (Nat.pow 11 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                          (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                          (Nat.pow 11 3))))))) 11 rfl rfl
                                                                                                        have q43 := fun (q1 : ¬Scale.Mod q3 (Slot.mu s)) => have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _ q23 q1 q8 _ q40 q41 :);
                                                                                                          (Tropic.Mag.finish _ _ q42 :)
                                                                                                        exact Classical.byContradiction q43)) z.worn_canon
  have b := (z.slot_critical hs).comp a
  rw [Hom.id_comp] at b
  have c : max 0 (x-s.mu) * s.nu ≤ max x 0 * s.nu :=
    mul_le_mul_of_nonneg_right (by (set_option backward.isDefEq.respectTransparency false in
                                    let q2 := max 0 (x - Slot.mu s)
                                    have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                    let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                    let q5 := Slot.t s * Slot.ell s
                                    let q6 := Tropic.Op.sub q4 q2 (max x 0)
                                    let q7 := Tropic.Step.zero q4
                                    let q8 : (Tropic.Basis q4) := { base := 17, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => x - Slot.mu s) fun h => q5) (Tropic.fork q4 2 (fun h => x) (Tropic.fork q4 3 (fun h =>
                                                                      Tropic.Op.sub q4 q2 (x - Slot.mu s)) fun h => q2))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Tropic.Op.sub q4 (max x 0) x) (Tropic.fork q4 6 (fun h => max x 0)
                                      fun h => q6)) (Tropic.fork q4 8 (fun h => Tropic.Op.sub q4 q2 q7) (Tropic.fork q4 9 (fun h => q7) fun h => Tropic.Op.sub q4 (max x 0) q7))) }
                                    have q9 := Tropic.spot_intro q4 q8 0 (x - Slot.mu s) 17 rfl rfl
                                    have q10 := Tropic.Lin.radd _ _ _ _ q9 _ _ (Tropic.spot_intro q4 q8 1 q5 17 rfl rfl) _ _ (Tropic.spot_intro q4 q8 2 x 17 rfl rfl) (Tropic.Op.subRow q4 x q5)
                                    have q11 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q4 q8 3 _ 17 rfl rfl) _ _ q9 _ _ (Tropic.spot_intro q4 q8 4 q2 17 rfl rfl) (Tropic.Op.subRow q4 q2 (x - Slot.mu s))
                                    have q12 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q10) _ q11
                                    have q13 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q8 _ (@Tropic.Lin.radd q4 q8 _ _ (@Tropic.spot_intro q4 q8 5 _ 17 rfl rfl) x _ (Tropic.spot_intro q4 q8 2 x 17 rfl rfl) _ _
                                      (@Tropic.spot_intro q4 q8 6 _ 17 rfl rfl) (@Tropic.Op.subRow q4 _ x))) _ (@Tropic.Lin.rzNeg q4 q8 _ (@Tropic.Lin.radd q4 q8 q6 _ (@Tropic.spot_intro q4 q8 7 q6 17 rfl rfl) _ _
                                      (@Tropic.spot_intro q4 q8 6 _ 17 rfl rfl) q2 _ (Tropic.spot_intro q4 q8 4 q2 17 rfl rfl) (@Tropic.Op.subRow q4 q2 _)))
                                    have q14 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzPlus _ _ _ q12 _ q13)
                                    have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q8 _ (@Tropic.Lin.radd q4 q8 _ _ (@Tropic.spot_intro q4 q8 10 _ 17 rfl rfl) q7 _ (@Tropic.spot_intro q4 q8 9 q7 17 rfl rfl) _ _
                                      (@Tropic.spot_intro q4 q8 6 _ 17 rfl rfl) (@Tropic.Op.subRow q4 _ q7))) _ (@Tropic.Lin.rzNeg q4 q8 _ (@Tropic.Lin.radd q4 q8 q6 _ (Tropic.spot_intro q4 q8 7 q6 17 rfl rfl) _ _
                                      (@Tropic.spot_intro q4 q8 6 _ 17 rfl rfl) q2 _ (Tropic.spot_intro q4 q8 4 q2 17 rfl rfl) (@Tropic.Op.subRow q4 q2 _)))
                                    have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q8 _ _ (@Tropic.spot_intro q4 q8 8 _ 17 rfl rfl) q7 _ (@Tropic.spot_intro q4 q8 9 q7 17 rfl rfl) q2 _ (Tropic.spot_intro q4 q8 4 q2 17 rfl rfl)
                                      (@Tropic.Op.subRow q4 q2 q7)) _ q16
                                    have q19 := Tropic.Lin.ofGood _ _ true q6 false _ _ (@Tropic.spot_intro q4 q8 10 _ 17 rfl rfl) (Tropic.Op.maxY q4 x q7)
                                    have q37 := Tropic.Lin.ofGood _ _ true q5 false _ _ (@Tropic.spot_intro q4 q8 5 _ 17 rfl rfl) (Tropic.Op.maxX q4 x q7)
                                    have q42 := fun (q40 : Tropic.Good q4 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q4 true true (Slot.t s)) (Tropic.Op.ltNot q4 q7 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q4
                                      (Slot.t s) true q40)
                                    let q44 := HB.ell (Slot.I s)
                                    have q46 := fun (q43 : Tropic.Good q4 false false q44) => @Iff.mp (0 < q44) (¬Tropic.Good q4 true true q44) (Tropic.Op.ltNot q4 q7 q44) (HB.ell_pos (Slot.I s)) (Tropic.Step.of_zero q4 q44 true q43)
                                    have q47 := Tropic.Step.prod_nz q4 (Slot.t s) q44 q5 rfl q42 q46
                                    have q50 := fun (q48 : Tropic.Good q4 false false (Slot.a s)⁻¹) => @Iff.mp (0 < HB.a (Slot.I s)) (¬Tropic.Good q4 true true (HB.a (Slot.I s))) (Tropic.Op.ltNot q4 q7 (HB.a (Slot.I s))) (HB.a_pos
                                      (Slot.I s)) (@Iff.mp _ _ (@Tropic.Step.inv_good q4 _ _ rfl _ _) (@Tropic.Step.of_zero q4 _ _ q48))
                                    have q53 := fun (q51 : ¬Tropic.Good q4 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q4 true true (Slot.t s)) (Tropic.Op.ltNot q4 q7 (Slot.t s)) (Slot.t_pos s)
                                      (Tropic.Step.sign_cover _ _ q51)
                                    have q56 := fun (q54 : ¬Tropic.Good q4 true false q44) => @Iff.mp (0 < q44) (¬Tropic.Good q4 true true q44) (Tropic.Op.ltNot q4 q7 q44) (HB.ell_pos (Slot.I s)) (Tropic.Step.sign_cover _ _ q54)
                                    have q57 := Tropic.Step.prod_sign q4 (Slot.t s) q44 q5 rfl false false (Classical.byContradiction q53) (Classical.byContradiction q56)
                                    have q60 := fun (q58 : ¬Tropic.Good q4 true false (Slot.a s)⁻¹) => @Iff.mp (0 < HB.a (Slot.I s)) (¬Tropic.Good q4 true true (HB.a (Slot.I s))) (Tropic.Op.ltNot q4 q7 (HB.a (Slot.I s))) (HB.a_pos
                                      (Slot.I s)) (@Iff.mp _ _ (@Tropic.Step.inv_good q4 _ _ rfl _ _) (@Tropic.Step.sign_cover q4 _ q58))
                                    have q61 := Tropic.Step.prod_sign q4 q5 ((Slot.a s)⁻¹) (Slot.mu s / Slot.a s) (Tropic.Op.divRow q4 q5 (HB.a (Slot.I s))) false false q57 (Classical.byContradiction q60)
                                    have q64 := fun (q39 : Tropic.Good q4 true true q5) => have q62 := (Tropic.Step.prod_sign q4 q5 ((Slot.a s)⁻¹) (Slot.mu s / Slot.a s) (Tropic.Op.divRow q4 q5 (HB.a (Slot.I s))) true false q39
                                      (Classical.byContradiction q60) :); (Tropic.Step.prod_nz _ q5 _ (Slot.mu s / Slot.a s) (Tropic.Op.divRow q4 q5 (HB.a (Slot.I s))) q47 q50 (Tropic.Step.sign_zero _ _ q61 q62) :)
                                    have q66 := fun (q1 : ¬q2 ≤ max x 0) => have q23 := (fun (q22 : Tropic.Good q4 true true q6) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q2 _) q22) :); have q25 := (fun (q15 : ¬Tropic.Cmp q4
                                      (Tropic.Step.two q4) q6 (Tropic.Op.sub q4 q2 q7)) => have q18 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q4 q8 8 _ 17 rfl rfl) q15 :); have q20 := (Tropic.Lin.plus _ _ _ _
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))) q18 (Tropic.Pack.spot (Nat.pow 17 10)) q19 :); have q21 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q17) _ q20 :);
                                      (Tropic.Lin.finish q4 q8 true q6 true (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.spot_intro q4 q8 7 q6 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                      (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.spot (Nat.pow 17 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                      (Tropic.Pack.spot (Nat.pow 17 10)) (Tropic.Pack.spot (Nat.pow 17 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                      (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.spot
                                      (Nat.pow 17 10)))) q21 0 (@Tropic.checked q4 q8 _ 17 rfl rfl) q23 :) :); have q28 := (fun (q26 : Tropic.Good q4 false false q6) => have q27 := (@Iff.mpr _ (Tropic.Good q4 true true q6)
                                      (Tropic.Op.leSub q4 q2 (max x 0)) (Tropic.Step.of_zero _ _ true q26) :); (q1 q27 :) :); have q29 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q25) q28 :);
                                      have q30 := (Tropic.Step.of_zero _ (Tropic.Op.sub q4 q2 (x - Slot.mu s)) true (Tropic.Op.maxComp q4 q7 (x - Slot.mu s) q29) :); have q31 := (Tropic.Lin.ofGood _ _ _ q5 _ _ _
                                      (@Tropic.spot_intro q4 q8 3 _ 17 rfl rfl) q30 :); have q32 := (Tropic.Lin.plus _ _ _ _ _ q14 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))) q31 :); have q35 := (fun
                                      (q33 : ¬Tropic.Good q4 true false q6) => q1 (@Iff.mpr _ _ (Tropic.Op.leSub q4 q2 (max x 0)) (@Tropic.Step.sign_cover q4 q6 q33)) :); have q36 := (Tropic.Lin.ofGood _ _ _ q5 _ _ _
                                      (Tropic.spot_intro q4 q8 7 q6 17 rfl rfl) (Classical.byContradiction q35) :); have q38 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 5)) q37 (Tropic.Pack.spot (Nat.pow 17 7)) q36 :);
                                      (Tropic.Lin.finish q4 q8 true q5 true (Tropic.Pack.spot (Nat.pow 17 1)) (@Tropic.spot_intro _ _ 1 _ 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                         (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                         (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 7)))) (Tropic.Lin.plus _ _ _ _ _ q32 _ q38) 0 (@Tropic.checked q4 q8 _ 17 rfl rfl) q64 :)
                                    exact Classical.byContradiction q66)) s.nu_pos.le
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := z.toSettings
   let q3 := Scale.v q2.u
   let q4 := Roof.fast (Settings.roof q2)
   let q5 := Scale.R.val (Bundle.d (slot z s x Swatch.canon) U q4)
   let q6 := tax z s + max x 0 * Slot.nu s
   let q7 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (Bundle.d (sec z (Slot.mu s)) U q4)) (@Scale.R.val q2.G 0)
   have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q9 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
   have q10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q11 := q5 - q6
   let q12 := max q11 0
   let q13 := Tropic.Op.sub q9 q12 (Tropic.Step.zero q9)
   let q14 := max (q5 - (Scale.R.val (Bundle.d (sec z (Slot.mu s)) U q4) + (max 0 (x - Slot.mu s) * Slot.nu s + tax z s))) 0
   let q15 := Tropic.Step.one q9
   let q16 : (Tropic.Basis q9) := { base := 37, env := Tropic.fork q9 8 (Tropic.fork q9 3 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q7) fun h => Tropic.Step.zero q9) (Tropic.fork q9 2 (fun h => Scale.R.val (Bundle.d (sec z
                                      (Slot.mu s)) U q4)) fun h => (z.K0 + 2) * Slot.self s)) (Tropic.fork q9 5 (Tropic.fork q9 4 (fun h => max x 0 * Slot.nu s) fun h => q6) (Tropic.fork q9 6 (fun h => q11) (Tropic.fork q9 7 (fun h => q5)
                                      fun h => Tropic.Op.sub q9 q12 q11)))) (Tropic.fork q9 13 (Tropic.fork q9 10 (Tropic.fork q9 9 (fun h => q12) fun h => q13) (Tropic.fork q9 11 (fun h => max 0 (x - Slot.mu s) * Slot.nu s)
     (Tropic.fork q9 12 (fun h => max 0 (x - Slot.mu s) * Slot.nu s + tax z s) fun h => Scale.R.val (Bundle.d (sec z (Slot.mu s)) U q4) + (max 0 (x - Slot.mu s) * Slot.nu s + tax z s)))) (Tropic.fork q9 15 (Tropic.fork q9 14 (fun h =>
     q5 - (Scale.R.val (Bundle.d (sec z (Slot.mu s)) U q4) + (max 0 (x - Slot.mu s) * Slot.nu s + tax z s))) fun h => Tropic.Op.sub q9 q14 (q5 - (Scale.R.val (Bundle.d (sec z (Slot.mu s)) U q4) + (max 0
     (x - Slot.mu s) * Slot.nu s + tax z s)))) (Tropic.fork q9 16 (fun h => q14) (Tropic.fork q9 17 (fun h => Tropic.Op.sub q9 (max 0 (x - Slot.mu s) * Slot.nu s) (max x 0 * Slot.nu s)) fun h => q15)))) }
   have q17 := Tropic.spot_intro q9 q16 1 (Tropic.Step.zero q9) 37 rfl rfl
   have q18 := Tropic.spot_intro q9 q16 2 (Scale.R.val (Bundle.d (sec z (Slot.mu s)) U q4)) 37 rfl rfl
   have q19 := Tropic.Op.subRow q9 (Scale.R.val (Bundle.d (sec z (Slot.mu s)) U q4)) (Tropic.Step.zero q9)
   have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q16 0 q7 37 rfl rfl) _ _ q17 _ _ q18 q19
   have q21 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzNeg _ _ _ q20)
   have q22 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q9))
   have q23 := @Iff.mp _ (Tropic.Good q9 true true (Scale.R.val (Bundle.d (sec z (Slot.mu s)) U q4))) (@RTrop.le _ _ _) (@sec_upper z (Slot.mu s) U q4)
   have q24 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 1)) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q17 q22) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q18 q23)
   have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q16 _ (@Tropic.Lin.radd q9 q16 _ _ (@Tropic.spot_intro q9 q16 3 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q9 q16 4 _ 37 rfl rfl) q6 _
     (@Tropic.spot_intro q9 q16 5 q6 37 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q9 q16 _ (@Tropic.Lin.radd q9 q16 q11 _ (@Tropic.spot_intro q9 q16 6 q11 37 rfl rfl) q6 _ (@Tropic.spot_intro q9 q16 5 q6 37 rfl rfl) q5 _
     (@Tropic.spot_intro q9 q16 7 q5 37 rfl rfl) (@Tropic.Op.subRow q9 q5 q6)))
   have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q16 _ (@Tropic.Lin.radd q9 q16 q13 _ (Tropic.spot_intro q9 q16 10 q13 37 rfl rfl) _ _ q17 q12 _ (@Tropic.spot_intro q9 q16 9 q12 37 rfl rfl) (@Tropic.Op.subRow q9 q12 _))) _
     (@Tropic.Lin.radd q9 q16 _ _ (@Tropic.spot_intro q9 q16 11 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q9 q16 3 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q9 q16 12 _ 37 rfl rfl) rfl)
   have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q9 q16 _ _ (@Tropic.spot_intro q9 q16 8 _ 37 rfl rfl) q11 _ (@Tropic.spot_intro q9 q16 6 q11 37 rfl rfl) q12 _ (@Tropic.spot_intro q9 q16 9 q12 37 rfl rfl)
     (@Tropic.Op.subRow q9 q12 q11)) _ q27
   have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q16 _ (@Tropic.Lin.radd q9 q16 _ _ (@Tropic.spot_intro q9 q16 15 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q9 q16 14 _ 37 rfl rfl) q14 _ (@Tropic.spot_intro q9 q16 16 q14 37 rfl rfl)
     (@Tropic.Op.subRow q9 q14 _))) _ (@Tropic.Lin.rzPlus q9 q16 _ q20 _ (@Tropic.Lin.radd q9 q16 _ _ (@Tropic.spot_intro q9 q16 17 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q9 q16 4 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q9 q16 11 _ 37 rfl rfl)
     (@Tropic.Op.subRow q9 _ _)))
   have q30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q9 q16 _ (@Tropic.Lin.radd q9 q16 _ _ q18 _ _ (@Tropic.spot_intro q9 q16 12 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q9 q16 13 _ 37 rfl rfl) rfl) _ (@Tropic.Lin.radd q9 q16 _ _
     (@Tropic.spot_intro q9 q16 14 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q9 q16 13 _ 37 rfl rfl) q5 _ (@Tropic.spot_intro q9 q16 7 q5 37 rfl rfl) (@Tropic.Op.subRow q9 q5 _))) _ q29
   have q31 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q26 _ q28) _ q30
   have q33 := Tropic.Lin.ofZero _ _ false q12 _ (@Tropic.Lin.rzNeg q9 q16 _ (@Tropic.Lin.radd q9 q16 q13 _ (Tropic.spot_intro q9 q16 10 q13 37 rfl rfl) _ _ q17 q12 _ (Tropic.spot_intro q9 q16 9 q12 37 rfl rfl)
     (@Tropic.Op.subRow q9 q12 _)))
   have q34 := Tropic.Lin.ofGood _ _ false q12 false _ _ q17 rfl
   have q40 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
   let q41 := q2.bar
   have q42 := @Iff.mp _ (¬Tropic.Cmp q9 q3 q41 q15) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
   have q43 := Tropic.Step.cmp_link q9 (Scale.v q2.r) q41 q15 (And.left q40) (Tropic.Step.cmp_z _ _ _ _ q42)
   have q50 := @Iff.mp _ (¬Tropic.Cmp q9 q3 q15 q14) (@Iff.refl _) (@Budget.change _ _ _ _ _ _ _ _ _ _ _ _ _ (@compact z) (@instGradedModified _ _ _ _ _ _ _ _ (@Back.instGradedYard z) (@Back.instIsFreeYard z)) _ b U)
   let q54 := Tropic.Step.two q9
   have q61 := Tropic.checked q9 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 10)) (Tropic.Pack.spot (Nat.pow 37 1))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 37 9))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 1)) (Tropic.Pack.spot (Nat.pow 37 10)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 9)) 1))) 37 rfl rfl
   have q72 := Tropic.spot_intro q9 q16 17 (Tropic.Op.sub q9 (max 0 (x - Slot.mu s) * Slot.nu s) (max x 0 * Slot.nu s)) 37 rfl rfl
   have q73 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 (max 0 (x - Slot.mu s) * Slot.nu s) (max x 0 * Slot.nu s))) (@Tropic.Op.leSub q9 _ _) c
   have q75 := Tropic.Lin.ofGood _ _ true q13 false _ _ (@Tropic.spot_intro q9 q16 15 _ 37 rfl rfl) (@Tropic.Op.maxX q9 _ _)
   have q87 := fun (q1 : ¬AlmostLE q3 q5 q6) => have q39 := (fun (q38 : ¬Tropic.Cmp q9 q3 q15 q12) => q1 (@Iff.mpr _ _ (@Iff.refl _) q38) :); have q44 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q39) q43 :); have q46 := (fun
     (q32 : ¬Tropic.Good q9 false false (Tropic.Op.sub q9 q12 q11)) => have q35 := (Tropic.Op.maxComp q9 q11 (Tropic.Step.zero q9) q32 :); have q36 := (Tropic.Lin.ofGood _ _ false q12 false _ _
     (Tropic.spot_intro q9 q16 10 q13 37 rfl rfl) q35 :); have q37 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 1)) q34 (Tropic.Pack.spot (Nat.pow 37 10)) q36 :); (Tropic.Lin.finish q9 q16 false q12 false (Tropic.Pack.spot
     (Nat.pow 37 9)) (Tropic.spot_intro q9 q16 9 q12 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 10)) (Tropic.Pack.spot (Nat.pow 37 1))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 37 9))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 1)) (Tropic.Pack.spot (Nat.pow 37 10)))) (Tropic.Lin.plus _ _ _ _ _ q33 _ q37) 0 (@Tropic.checked q9 q16 _ 37 rfl rfl) q44 :) :);
     have q47 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q46) :); have q48 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _ (@Tropic.spot_intro q9 q16 8 _ 37 rfl rfl) q47 :); have q53 := (fun (q51 : Tropic.Good q9 false false q13) =>
     Tropic.Lin.finish q9 q16 false q12 false (Tropic.Pack.spot (Nat.pow 37 9)) (Tropic.spot_intro q9 q16 9 q12 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 10))
     (Tropic.Pack.spot (Nat.pow 37 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 9))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 1)) (Tropic.Pack.spot (Nat.pow 37 10)))) (@Tropic.Lin.plus q9 q16 _ q12 _ q33 _
     (@Tropic.Lin.plus q9 q16 _ q12 _ q34 _ (@Tropic.Lin.ofGood q9 q16 _ q12 _ q13 _ (Tropic.spot_intro q9 q16 10 q13 37 rfl rfl) q51))) 0 (@Tropic.checked q9 q16 _ 37 rfl rfl) q44 :); have q56 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q9 q16 18 q15 37 rfl rfl) _ _ (Tropic.spot_intro q9 q16 9 q12 37 rfl rfl) (Classical.byContradiction q39) q43 (Tropic.Mag.rootMark q9 q3) :); have q63 := (fun (q58 : ¬Tropic.Cmp q9 q54 q12 q13) =>
     have q59 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q16 10 q13 37 rfl rfl) q58 :); have q60 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 1)) q34 (Tropic.Pack.spot (Nat.pow 37 10)) q59 :);
     (Tropic.Lin.finish q9 q16 false q12 false (Tropic.Pack.spot (Nat.pow 37 9)) (Tropic.spot_intro q9 q16 9 q12 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 10))
     (Tropic.Pack.spot (Nat.pow 37 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 9))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 1)) (Tropic.Pack.spot (Nat.pow 37 10)))) (Tropic.Lin.plus _ _ _ _ _ q33 _ q60) 0 q61 q44 :) :);
     have q64 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q16 9 q12 37 rfl rfl) _ _ (Tropic.spot_intro q9 q16 10 q13 37 rfl rfl) (Classical.byContradiction q63) q44 (Tropic.Mag.twoMark q9 q3) :); have q67 := (fun
     (q49 : Tropic.Promo q9 true q13 q14) => have q55 := (Tropic.Step.cmp_link _ q54 _ _ (Tropic.Step.promo_cmp _ _ _ _ q49) q53 :); have q57 := (Tropic.Mag.weak _ _ _ q54 _ _ (Tropic.spot_intro q9 q16 10 q13 37 rfl rfl) _ _
     (Tropic.spot_intro q9 q16 16 q14 37 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q49) q53 (Tropic.Mag.twoMark q9 q3) :); have q65 := (Tropic.Mag.plus _ _ _ _ q56 _ (Tropic.Mag.plus _ _ _ _ q57 _ q64) :);
     have q66 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q16 16 q14 37 rfl rfl) _ _ (Tropic.spot_intro q9 q16 18 q15 37 rfl rfl) q50 q55 _ q65 (@Tropic.checked q9 q16 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ q66 :) :);
     have q68 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q16 16 q14 37 rfl rfl) q67 :); have q69 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 8))) q48 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 37 16))) q68 :); have q70 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q31) _ q69 :); have q82 := (fun (q77 : Tropic.Good q9 true true q13) => have q78 := (Tropic.Step.sign_zero _ q13 (Tropic.Op.maxY q9 q11
     (Tropic.Step.zero q9)) q77 :); have q79 := (Tropic.Lin.ofGood _ _ false q12 false _ _ (Tropic.spot_intro q9 q16 10 q13 37 rfl rfl) q78 :); have q80 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 1)) q34 (Tropic.Pack.spot
     (Nat.pow 37 10)) q79 :); (Tropic.Lin.finish q9 q16 false q12 false (Tropic.Pack.spot (Nat.pow 37 9)) (Tropic.spot_intro q9 q16 9 q12 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 37 10)) (Tropic.Pack.spot (Nat.pow 37 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 9))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 1)) (Tropic.Pack.spot (Nat.pow 37 10))))
     (Tropic.Lin.plus _ _ _ _ _ q33 _ q80) 0 q61 q44 :) :); have q84 := (fun (q25 : ¬Tropic.Promo q9 true q13 q7) => have q71 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q16 0 q7 37 rfl rfl) q25 :);
     have q74 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0))) q71 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 17))) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q72 q73) :); have q76 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 37 15)) q75 _ q74 :); (Tropic.Lin.finish q9 q16 true q13 true (Tropic.Pack.spot (Nat.pow 37 10)) (Tropic.spot_intro q9 q16 10 q13 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 3)) (Tropic.Pack.spot (Nat.pow 37 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 5))))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 6)) (Tropic.Pack.spot (Nat.pow 37 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 37 8)) (Tropic.Pack.spot (Nat.pow 37 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 10)) (Tropic.Pack.spot
     (Nat.pow 37 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 11)) (Tropic.Pack.spot (Nat.pow 37 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 12)))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 2)) (Tropic.Pack.spot (Nat.pow 37 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 13)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 37 14)) (Tropic.Pack.spot (Nat.pow 37 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 15))
     (Tropic.Pack.spot (Nat.pow 37 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 16))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.spot (Nat.pow 37 1))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 37 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 17)) (Tropic.Pack.spot (Nat.pow 37 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 11)))))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 16))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 15)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 17)))))) (Tropic.Lin.plus _ _ _ _ _ q70 _ q76) 0 (@Tropic.checked q9 q16 _ 37 rfl rfl) q82 :) :); have q85 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q84) :);
     (Tropic.Lin.finish q9 q16 true q7 true (Tropic.Pack.spot (Nat.pow 37 0)) (@Tropic.spot_intro _ _ 0 _ 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0))
        (Tropic.Pack.spot (Nat.pow 37 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2)))))
        (Tropic.Lin.plus _ _ _ _ _ q21 _ q24) 0 (@Tropic.checked q9 q16 _ 37 rfl rfl) q85 :)
   exact Classical.byContradiction q87)

end Station
end OAI.NumberTheory.RankCircuits.Square
