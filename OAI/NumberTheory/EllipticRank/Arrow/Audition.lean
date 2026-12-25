-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.FQ.Mill
public import OAI.NumberTheory.EllipticRank.FQ.Good
public import OAI.NumberTheory.EllipticRank.FQ.Bounded

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FQ.Mill
open OAI.NumberTheory.RankCircuits NSA Growth

set_option synthInstance.maxSize 4096

open HX Obj
attribute [local implicit_reducible] Knobs.prod

variable {z : Input} (m : Mill z)
variable {a b : z.Reg} {x : z.Ore a} {f : z.Map a b}

/-- Fee upper bounds on all good worlds (through negligible error)
give an exact rank upper bound, by Oracle evaluation.
See also `le_dim_image` (lower). -/
theorem dim_image_le (hx : z.Fine x) {c : z.G.R}
    (h : ∀ w, z.Good w → z.feeMap x f w ≤ₐ[z.G.v] c.val) :
    ((m.ingot x).image f).dim ≤ c := by
  have hh := z.eval_le Oracle.master (z.feeMap_bounded x f) h
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := Input.instLightGMarks z
   let q3 := Zone.dim (Zone.image (m.ingot x) f)
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Scale.R.val q3
   let q8 := Tropic.Op.sub q6 q7 (Scale.R.val c)
   have q9 := Tropic.spot_intro q6 ({ base := 17, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Oracle.master.eval (Input.feeMap z x f) - q7) fun h => Tropic.Step.one q6) (Tropic.fork q6 2 (fun h => q8) fun h =>
                                        Scale.R.val c)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q7) fun h => Oracle.master.eval (Input.feeMap z x f) - Scale.R.val c) (Tropic.fork q6 6 (fun h => Oracle.master.eval (Input.feeMap z x f))
     (Tropic.fork q6 7 (fun h => Tropic.Op.sub q6 (max (Oracle.master.eval (Input.feeMap z x f) - Scale.R.val c) 0) (Oracle.master.eval (Input.feeMap z x f) - Scale.R.val c)) fun h => max (Oracle.master.eval
     (Input.feeMap z x f) - Scale.R.val c) 0))) }) 2 q8 17 rfl rfl
   have q10 := Tropic.spot_intro q6 ({ base := 17, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Oracle.master.eval (Input.feeMap z x f) - q7) fun h => Tropic.Step.one q6) (Tropic.fork q6 2 (fun h => q8) fun h =>
                                         Scale.R.val c)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q7) fun h => Oracle.master.eval (Input.feeMap z x f) - Scale.R.val c) (Tropic.fork q6 6 (fun h => Oracle.master.eval
     (Input.feeMap z x f)) (Tropic.fork q6 7 (fun h => Tropic.Op.sub q6 (max (Oracle.master.eval (Input.feeMap z x f) - Scale.R.val c) 0) (Oracle.master.eval (Input.feeMap z x f) - Scale.R.val c)) fun h => max (Oracle.master.eval
     (Input.feeMap z x f) - Scale.R.val c) 0))) }) 3 (Scale.R.val c) 17 rfl rfl
   have q11 := Tropic.spot_intro q6 ({ base := 17, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Oracle.master.eval (Input.feeMap z x f) - q7) fun h => Tropic.Step.one q6) (Tropic.fork q6 2 (fun h => q8) fun h =>
                                         Scale.R.val c)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q7) fun h => Oracle.master.eval (Input.feeMap z x f) - Scale.R.val c) (Tropic.fork q6 6 (fun h => Oracle.master.eval
     (Input.feeMap z x f)) (Tropic.fork q6 7 (fun h => Tropic.Op.sub q6 (max (Oracle.master.eval (Input.feeMap z x f) - Scale.R.val c) 0) (Oracle.master.eval (Input.feeMap z x f) - Scale.R.val c)) fun h => max (Oracle.master.eval
     (Input.feeMap z x f) - Scale.R.val c) 0))) }) 4 q7 17 rfl rfl
   have q12 := Tropic.Lin.radd _ _ _ _ q9 _ _ q10 _ _ q11 (Tropic.Op.subRow q6 q7 (Scale.R.val c))
   have q13 := Tropic.Op.subRow q6 (Oracle.master.eval (Input.feeMap z x f)) (Scale.R.val c)
   have q14 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q6 _ 5 _ 17 rfl rfl) _ _ q10 _ _ (@Tropic.spot_intro q6 _ 6 _ 17 rfl rfl) q13
   have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q12) _ q14
   have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 _ _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 7 _ 17 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 5 _ 17 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 8 _ 17 rfl rfl)
     (@Tropic.Op.subRow q6 _ _))) _ (@Tropic.Lin.rzNeg q6 _ _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 0 _ 17 rfl rfl) q7 _ q11 _ _ (@Tropic.spot_intro q6 _ 6 _ 17 rfl rfl) (@Tropic.Op.subRow q6 _ q7)))
   have q17 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q15 _ q16)
   let q22 := Tropic.Step.two q6
   have q34 := Tropic.spot_intro q6 ({ base := 17, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Oracle.master.eval (Input.feeMap z x f) - q7) fun h => Tropic.Step.one q6) (Tropic.fork q6 2 (fun h => q8) fun h =>
                                         Scale.R.val c)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q7) fun h => Oracle.master.eval (Input.feeMap z x f) - Scale.R.val c) (Tropic.fork q6 6 (fun h => Oracle.master.eval
     (Input.feeMap z x f)) (Tropic.fork q6 7 (fun h => Tropic.Op.sub q6 (max (Oracle.master.eval (Input.feeMap z x f) - Scale.R.val c) 0) (Oracle.master.eval (Input.feeMap z x f) - Scale.R.val c)) fun h => max (Oracle.master.eval
     (Input.feeMap z x f) - Scale.R.val c) 0))) }) 8 (max (Oracle.master.eval (Input.feeMap z x f) - Scale.R.val c) 0) 17 rfl rfl
   have q35 := Tropic.spot_intro q6 ({ base := 17, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Oracle.master.eval (Input.feeMap z x f) - q7) fun h => Tropic.Step.one q6) (Tropic.fork q6 2 (fun h => q8) fun h =>
                                         Scale.R.val c)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q7) fun h => Oracle.master.eval (Input.feeMap z x f) - Scale.R.val c) (Tropic.fork q6 6 (fun h => Oracle.master.eval
     (Input.feeMap z x f)) (Tropic.fork q6 7 (fun h => Tropic.Op.sub q6 (max (Oracle.master.eval (Input.feeMap z x f) - Scale.R.val c) 0) (Oracle.master.eval (Input.feeMap z x f) - Scale.R.val c)) fun h => max (Oracle.master.eval
     (Input.feeMap z x f) - Scale.R.val c) 0))) }) 1 (Tropic.Step.one q6) 17 rfl rfl
   have q36 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v z.G) (Tropic.Step.one q6) (max (Oracle.master.eval (Input.feeMap z x f) - Scale.R.val c) 0)) (@Iff.refl _) hh
   have q37 := Tropic.checked q6 ({ base := 17, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Oracle.master.eval (Input.feeMap z x f) - q7) fun h => Tropic.Step.one q6) (Tropic.fork q6 2 (fun h => q8) fun h =>
                                      Scale.R.val c)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q7) fun h => Oracle.master.eval (Input.feeMap z x f) - Scale.R.val c) (Tropic.fork q6 6 (fun h => Oracle.master.eval (Input.feeMap z x f))
     (Tropic.fork q6 7 (fun h => Tropic.Op.sub q6 (max (Oracle.master.eval (Input.feeMap z x f) - Scale.R.val c) 0) (Oracle.master.eval (Input.feeMap z x f) - Scale.R.val c)) fun h => max (Oracle.master.eval
     (Input.feeMap z x f) - Scale.R.val c) 0))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 17 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))))) 17 rfl rfl
   have q41 := Tropic.spot_intro q6 ({ base := 17, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Oracle.master.eval (Input.feeMap z x f) - q7) fun h => Tropic.Step.one q6) (Tropic.fork q6 2 (fun h => q8) fun h =>
                                         Scale.R.val c)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q7) fun h => Oracle.master.eval (Input.feeMap z x f) - Scale.R.val c) (Tropic.fork q6 6 (fun h => Oracle.master.eval
     (Input.feeMap z x f)) (Tropic.fork q6 7 (fun h => Tropic.Op.sub q6 (max (Oracle.master.eval (Input.feeMap z x f) - Scale.R.val c) 0) (Oracle.master.eval (Input.feeMap z x f) - Scale.R.val c)) fun h => max (Oracle.master.eval
     (Input.feeMap z x f) - Scale.R.val c) 0))) }) 7 (Tropic.Op.sub q6 (max (Oracle.master.eval (Input.feeMap z x f) - Scale.R.val c) 0) (Oracle.master.eval (Input.feeMap z x f) - Scale.R.val c)) 17 rfl rfl
   have q42 := Tropic.Op.maxX q6 (Oracle.master.eval (Input.feeMap z x f) - Scale.R.val c) (Tropic.Step.zero q6)
   have q43 := Tropic.spot_intro q6 ({ base := 17, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Oracle.master.eval (Input.feeMap z x f) - q7) fun h => Tropic.Step.one q6) (Tropic.fork q6 2 (fun h => q8) fun h =>
                                         Scale.R.val c)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q7) fun h => Oracle.master.eval (Input.feeMap z x f) - Scale.R.val c) (Tropic.fork q6 6 (fun h => Oracle.master.eval
     (Input.feeMap z x f)) (Tropic.fork q6 7 (fun h => Tropic.Op.sub q6 (max (Oracle.master.eval (Input.feeMap z x f) - Scale.R.val c) 0) (Oracle.master.eval (Input.feeMap z x f) - Scale.R.val c)) fun h => max (Oracle.master.eval
     (Input.feeMap z x f) - Scale.R.val c) 0))) }) 0 (Oracle.master.eval (Input.feeMap z x f) - q7) 17 rfl rfl
   have q51 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v z.G) (Tropic.Step.one q6) (Oracle.master.eval (Input.feeMap z x f) - q7)) (@Iff.refl _) (@fee_ingot _ m _ _ hx b f)
   have q53 := Tropic.checked q6 ({ base := 17, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Oracle.master.eval (Input.feeMap z x f) - q7) fun h => Tropic.Step.one q6) (Tropic.fork q6 2 (fun h => q8) fun h =>
                                      Scale.R.val c)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q7) fun h => Oracle.master.eval (Input.feeMap z x f) - Scale.R.val c) (Tropic.fork q6 6 (fun h => Oracle.master.eval (Input.feeMap z x f))
     (Tropic.fork q6 7 (fun h => Tropic.Op.sub q6 (max (Oracle.master.eval (Input.feeMap z x f) - Scale.R.val c) 0) (Oracle.master.eval (Input.feeMap z x f) - Scale.R.val c)) fun h => max (Oracle.master.eval
     (Input.feeMap z x f) - Scale.R.val c) 0))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 17 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))))) 17 rfl rfl
   have q55 := fun (q1 : ¬q3 ≤ c) => have q21 := (fun (q19 : Tropic.Good q6 false false q8) => have q20 := (@Iff.mpr _ (Tropic.Good q6 true true q8) (Tropic.Op.leSub q6 q7 (Scale.R.val c)) (Tropic.Step.of_zero _ _ true q19) :); (q1 (Iff.mpr
     (@RTrop.le z.G q3 c) q20) :) :); have q28 := (fun (q25 : q7 = Scale.R.val c) => have q26 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q7 _) q25) :); have q27 := (@Iff.mpr _ (Tropic.Good q6 true true q8)
     (Tropic.Op.leSub q6 q7 (Scale.R.val c)) q26 :); (q1 (Iff.mpr (@RTrop.le z.G q3 c) q27) :) :); have q29 := (Tropic.Op.impApp _ _ (@Scale.R.gap z.G q3 c) (Iff.mpr (@Iff.refl _) q28) :); have q31 := (fun (q24 : ¬Tropic.Cmp q6
     (Scale.v z.G) (Tropic.Step.one q6) q8) => @Iff.mp _ (¬¬Grow (Scale.v z.G) 1 (q7 - Scale.R.val c)) (@Iff.refl _) q29 (@Iff.mpr _ _ (@Iff.refl _) q24) :); have q32 := (Tropic.Mag.weak _ _ _ _ _ _
     (@Tropic.spot_intro q6 _ 1 _ 17 rfl rfl) _ _ q9 (Classical.byContradiction q31) (@Tropic.Step.cmp_z q6 _ _ _ (@Iff.mp _ _ (@Iff.refl _) (@fee_ingot z m a x hx b f))) (Tropic.Mag.rootMark q6 (Scale.v z.G)) :); have q39 := (fun
     (q18 : Tropic.Promo q6 true q8 (max (Oracle.master.eval (Input.feeMap z x f) - Scale.R.val c) 0)) => have q23 := (Tropic.Step.cmp_link _ q22 _ _ (@Tropic.Step.promo_cmp q6 q8 _ _ q18) q21 :); have q33 := (Tropic.Mag.plus _ _ _ _ q32 _
     (@Tropic.Mag.weak q6 _ _ q22 q8 _ q9 _ _ (@Tropic.spot_intro q6 _ 8 _ 17 rfl rfl) (@Tropic.Step.promo_cmp q6 q8 _ _ q18) q21 (@Tropic.Mag.twoMark q6 _)) :); have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ q35 q36 q23 _ q33 q37 :);
     (Tropic.Mag.finish _ _ q38 :) :); have q40 := (Tropic.Lin.plus _ _ _ _ _ q17 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q34 q39) :); have q47 := (fun (q45 : Tropic.Good q6 true true q8) =>
     q1 (@Iff.mpr _ _ (@RTrop.le z.G q3 c) (@Iff.mpr _ _ (Tropic.Op.leSub q6 q7 (Scale.R.val c)) q45)) :); have q49 := (fun (q4 : ¬Tropic.Promo q6 false q8 (Oracle.master.eval (Input.feeMap z x f) - q7)) =>
     have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Lin.ofGood _ _ true q8 false _ _ q41 q42) (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q43 q4) :); (Tropic.Lin.finish q6
     ({ base := 17, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Oracle.master.eval (Input.feeMap z x f) - q7) fun h => Tropic.Step.one q6) (Tropic.fork q6 2 (fun h => q8) fun h => Scale.R.val c)) (Tropic.fork q6 5
     (Tropic.fork q6 4 (fun h => q7) fun h => Oracle.master.eval (Input.feeMap z x f) - Scale.R.val c) (Tropic.fork q6 6 (fun h => Oracle.master.eval (Input.feeMap z x f)) (Tropic.fork q6 7 (fun h => Tropic.Op.sub q6 (max
     (Oracle.master.eval (Input.feeMap z x f) - Scale.R.val c) 0) (Oracle.master.eval (Input.feeMap z x f) - Scale.R.val c)) fun h => max (Oracle.master.eval (Input.feeMap z x f) - Scale.R.val c) 0))) }) true q8 true (Tropic.Pack.spot
     (Nat.pow 17 2)) (@Tropic.spot_intro q6 _ 2 q8 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.spot
     (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6)))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8)))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Lin.plus _ _ _ _ _ q40 _ q44) 0 (@Tropic.checked q6 _ _ 17 rfl rfl) q47 :) :); have q50 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q49) :);
     have q52 := (Tropic.Mag.plus _ _ _ _ q32 _ (@Tropic.Mag.weak q6 _ _ q22 q8 _ q9 _ _ q43 q50 q21 (@Tropic.Mag.twoMark q6 _)) :); have q54 := (Tropic.Mag.forceOut _ _ _ _ _ _ q43 _ _ q35 q51
     (Tropic.Step.cmp_link _ q22 _ _ q50 q21) _ q52 q53 :); (Tropic.Mag.finish _ _ q54 :)
   exact Classical.byContradiction q55)

theorem le_dim_image (hx : z.Fine x) {c : z.G.R}
    (h : ∀ w, z.Good w → c.val ≤ₐ[z.G.v] z.feeMap x f w) :
    c ≤ ((m.ingot x).image f).dim := by
  have hh := z.le_eval Oracle.master (z.feeMap_bounded x f) h
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := Input.instLightGMarks z
   let q3 := Zone.dim (Zone.image (m.ingot x) f)
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Scale.R.val q3
   let q8 := Tropic.Op.sub q6 (Scale.R.val c) q7
   have q9 := Tropic.spot_intro q6 ({ base := 17, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Oracle.master.eval (Input.feeMap z x f) - q7) fun h => Tropic.Step.one q6) (Tropic.fork q6 2 (fun h => q8) fun h => q7))
                                        (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Scale.R.val c) fun h => Scale.R.val c - Oracle.master.eval (Input.feeMap z x f)) (Tropic.fork q6 6 (fun h => Oracle.master.eval (Input.feeMap z x f))
     (Tropic.fork q6 7 (fun h => Tropic.Op.sub q6 (max (Scale.R.val c - Oracle.master.eval (Input.feeMap z x f)) 0) (Scale.R.val c - Oracle.master.eval (Input.feeMap z x f))) fun h => max (Scale.R.val c - Oracle.master.eval
     (Input.feeMap z x f)) 0))) }) 2 q8 17 rfl rfl
   have q10 := Tropic.spot_intro q6 ({ base := 17, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Oracle.master.eval (Input.feeMap z x f) - q7) fun h => Tropic.Step.one q6) (Tropic.fork q6 2 (fun h => q8) fun h =>
                                         q7)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Scale.R.val c) fun h => Scale.R.val c - Oracle.master.eval (Input.feeMap z x f)) (Tropic.fork q6 6 (fun h => Oracle.master.eval
     (Input.feeMap z x f)) (Tropic.fork q6 7 (fun h => Tropic.Op.sub q6 (max (Scale.R.val c - Oracle.master.eval (Input.feeMap z x f)) 0) (Scale.R.val c - Oracle.master.eval (Input.feeMap z x f))) fun h => max
     (Scale.R.val c - Oracle.master.eval (Input.feeMap z x f)) 0))) }) 3 q7 17 rfl rfl
   have q11 := Tropic.spot_intro q6 ({ base := 17, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Oracle.master.eval (Input.feeMap z x f) - q7) fun h => Tropic.Step.one q6) (Tropic.fork q6 2 (fun h => q8) fun h =>
                                         q7)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Scale.R.val c) fun h => Scale.R.val c - Oracle.master.eval (Input.feeMap z x f)) (Tropic.fork q6 6 (fun h => Oracle.master.eval
     (Input.feeMap z x f)) (Tropic.fork q6 7 (fun h => Tropic.Op.sub q6 (max (Scale.R.val c - Oracle.master.eval (Input.feeMap z x f)) 0) (Scale.R.val c - Oracle.master.eval (Input.feeMap z x f))) fun h => max
     (Scale.R.val c - Oracle.master.eval (Input.feeMap z x f)) 0))) }) 4 (Scale.R.val c) 17 rfl rfl
   have q12 := Tropic.Lin.radd _ _ _ _ q9 _ _ q10 _ _ q11 (Tropic.Op.subRow q6 (Scale.R.val c) q7)
   have q13 := Tropic.Op.subRow q6 (Scale.R.val c) (Oracle.master.eval (Input.feeMap z x f))
   have q14 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q6 _ 5 _ 17 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 6 _ 17 rfl rfl) _ _ q11 q13
   have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q12) _ q14
   have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 _ _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 7 _ 17 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 5 _ 17 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 8 _ 17 rfl rfl)
     (@Tropic.Op.subRow q6 _ _))) _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 0 _ 17 rfl rfl) q7 _ q10 _ _ (@Tropic.spot_intro q6 _ 6 _ 17 rfl rfl) (@Tropic.Op.subRow q6 _ q7))
   have q17 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q15 _ q16)
   let q22 := Tropic.Step.two q6
   have q34 := Tropic.spot_intro q6 ({ base := 17, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Oracle.master.eval (Input.feeMap z x f) - q7) fun h => Tropic.Step.one q6) (Tropic.fork q6 2 (fun h => q8) fun h =>
                                         q7)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Scale.R.val c) fun h => Scale.R.val c - Oracle.master.eval (Input.feeMap z x f)) (Tropic.fork q6 6 (fun h => Oracle.master.eval
     (Input.feeMap z x f)) (Tropic.fork q6 7 (fun h => Tropic.Op.sub q6 (max (Scale.R.val c - Oracle.master.eval (Input.feeMap z x f)) 0) (Scale.R.val c - Oracle.master.eval (Input.feeMap z x f))) fun h => max
     (Scale.R.val c - Oracle.master.eval (Input.feeMap z x f)) 0))) }) 8 (max (Scale.R.val c - Oracle.master.eval (Input.feeMap z x f)) 0) 17 rfl rfl
   have q35 := Tropic.spot_intro q6 ({ base := 17, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Oracle.master.eval (Input.feeMap z x f) - q7) fun h => Tropic.Step.one q6) (Tropic.fork q6 2 (fun h => q8) fun h =>
                                         q7)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Scale.R.val c) fun h => Scale.R.val c - Oracle.master.eval (Input.feeMap z x f)) (Tropic.fork q6 6 (fun h => Oracle.master.eval
     (Input.feeMap z x f)) (Tropic.fork q6 7 (fun h => Tropic.Op.sub q6 (max (Scale.R.val c - Oracle.master.eval (Input.feeMap z x f)) 0) (Scale.R.val c - Oracle.master.eval (Input.feeMap z x f))) fun h => max
     (Scale.R.val c - Oracle.master.eval (Input.feeMap z x f)) 0))) }) 1 (Tropic.Step.one q6) 17 rfl rfl
   have q36 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v z.G) (Tropic.Step.one q6) (max (Scale.R.val c - Oracle.master.eval (Input.feeMap z x f)) 0)) (@Iff.refl _) hh
   have q37 := Tropic.checked q6 ({ base := 17, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Oracle.master.eval (Input.feeMap z x f) - q7) fun h => Tropic.Step.one q6) (Tropic.fork q6 2 (fun h => q8) fun h => q7))
                                      (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Scale.R.val c) fun h => Scale.R.val c - Oracle.master.eval (Input.feeMap z x f)) (Tropic.fork q6 6 (fun h => Oracle.master.eval (Input.feeMap z x f))
     (Tropic.fork q6 7 (fun h => Tropic.Op.sub q6 (max (Scale.R.val c - Oracle.master.eval (Input.feeMap z x f)) 0) (Scale.R.val c - Oracle.master.eval (Input.feeMap z x f))) fun h => max (Scale.R.val c - Oracle.master.eval
     (Input.feeMap z x f)) 0))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))))) 17 rfl rfl
   have q41 := Tropic.spot_intro q6 ({ base := 17, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Oracle.master.eval (Input.feeMap z x f) - q7) fun h => Tropic.Step.one q6) (Tropic.fork q6 2 (fun h => q8) fun h =>
                                         q7)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Scale.R.val c) fun h => Scale.R.val c - Oracle.master.eval (Input.feeMap z x f)) (Tropic.fork q6 6 (fun h => Oracle.master.eval
     (Input.feeMap z x f)) (Tropic.fork q6 7 (fun h => Tropic.Op.sub q6 (max (Scale.R.val c - Oracle.master.eval (Input.feeMap z x f)) 0) (Scale.R.val c - Oracle.master.eval (Input.feeMap z x f))) fun h => max
     (Scale.R.val c - Oracle.master.eval (Input.feeMap z x f)) 0))) }) 7 (Tropic.Op.sub q6 (max (Scale.R.val c - Oracle.master.eval (Input.feeMap z x f)) 0) (Scale.R.val c - Oracle.master.eval (Input.feeMap z x f))) 17 rfl rfl
   have q42 := Tropic.Op.maxX q6 (Scale.R.val c - Oracle.master.eval (Input.feeMap z x f)) (Tropic.Step.zero q6)
   have q43 := Tropic.spot_intro q6 ({ base := 17, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Oracle.master.eval (Input.feeMap z x f) - q7) fun h => Tropic.Step.one q6) (Tropic.fork q6 2 (fun h => q8) fun h =>
                                         q7)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Scale.R.val c) fun h => Scale.R.val c - Oracle.master.eval (Input.feeMap z x f)) (Tropic.fork q6 6 (fun h => Oracle.master.eval
     (Input.feeMap z x f)) (Tropic.fork q6 7 (fun h => Tropic.Op.sub q6 (max (Scale.R.val c - Oracle.master.eval (Input.feeMap z x f)) 0) (Scale.R.val c - Oracle.master.eval (Input.feeMap z x f))) fun h => max
     (Scale.R.val c - Oracle.master.eval (Input.feeMap z x f)) 0))) }) 0 (Oracle.master.eval (Input.feeMap z x f) - q7) 17 rfl rfl
   have q51 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v z.G) (Tropic.Step.one q6) (Oracle.master.eval (Input.feeMap z x f) - q7)) (@Iff.refl _) (@fee_ingot _ m _ _ hx b f)
   have q53 := Tropic.checked q6 ({ base := 17, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Oracle.master.eval (Input.feeMap z x f) - q7) fun h => Tropic.Step.one q6) (Tropic.fork q6 2 (fun h => q8) fun h => q7))
                                      (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Scale.R.val c) fun h => Scale.R.val c - Oracle.master.eval (Input.feeMap z x f)) (Tropic.fork q6 6 (fun h => Oracle.master.eval (Input.feeMap z x f))
     (Tropic.fork q6 7 (fun h => Tropic.Op.sub q6 (max (Scale.R.val c - Oracle.master.eval (Input.feeMap z x f)) 0) (Scale.R.val c - Oracle.master.eval (Input.feeMap z x f))) fun h => max (Scale.R.val c - Oracle.master.eval
     (Input.feeMap z x f)) 0))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))))) 17 rfl rfl
   have q55 := fun (q1 : ¬c ≤ q3) => have q21 := (fun (q19 : Tropic.Good q6 false false q8) => have q20 := (@Iff.mpr _ (Tropic.Good q6 true true q8) (Tropic.Op.leSub q6 (Scale.R.val c) q7) (Tropic.Step.of_zero _ _ true q19) :); (q1 (Iff.mpr
     (@RTrop.le z.G c q3) q20) :) :); have q28 := (fun (q25 : Scale.R.val c = q7) => have q26 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ q7) q25) :); have q27 := (@Iff.mpr _ (Tropic.Good q6 true true q8)
     (Tropic.Op.leSub q6 (Scale.R.val c) q7) q26 :); (q1 (Iff.mpr (@RTrop.le z.G c q3) q27) :) :); have q29 := (Tropic.Op.impApp _ _ (@Scale.R.gap z.G c q3) (Iff.mpr (@Iff.refl _) q28) :); have q31 := (fun (q24 : ¬Tropic.Cmp q6
     (Scale.v z.G) (Tropic.Step.one q6) q8) => @Iff.mp _ (¬¬Grow (Scale.v z.G) 1 (Scale.R.val c - q7)) (@Iff.refl _) q29 (@Iff.mpr _ _ (@Iff.refl _) q24) :); have q32 := (Tropic.Mag.weak _ _ _ _ _ _
     (@Tropic.spot_intro q6 _ 1 _ 17 rfl rfl) _ _ q9 (Classical.byContradiction q31) (@Tropic.Step.cmp_z q6 _ _ _ (@Iff.mp _ _ (@Iff.refl _) (@fee_ingot z m a x hx b f))) (Tropic.Mag.rootMark q6 (Scale.v z.G)) :); have q39 := (fun
     (q18 : Tropic.Promo q6 true q8 (max (Scale.R.val c - Oracle.master.eval (Input.feeMap z x f)) 0)) => have q23 := (Tropic.Step.cmp_link _ q22 _ _ (@Tropic.Step.promo_cmp q6 q8 _ _ q18) q21 :); have q33 := (Tropic.Mag.plus _ _ _ _ q32 _
     (@Tropic.Mag.weak q6 _ _ q22 q8 _ q9 _ _ (@Tropic.spot_intro q6 _ 8 _ 17 rfl rfl) (@Tropic.Step.promo_cmp q6 q8 _ _ q18) q21 (@Tropic.Mag.twoMark q6 _)) :); have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ q35 q36 q23 _ q33 q37 :);
     (Tropic.Mag.finish _ _ q38 :) :); have q40 := (Tropic.Lin.plus _ _ _ _ _ q17 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q34 q39) :); have q47 := (fun (q45 : Tropic.Good q6 true true q8) =>
     q1 (@Iff.mpr _ _ (@RTrop.le z.G c q3) (@Iff.mpr _ _ (Tropic.Op.leSub q6 (Scale.R.val c) q7) q45)) :); have q49 := (fun (q4 : ¬Tropic.Promo q6 true q8 (Oracle.master.eval (Input.feeMap z x f) - q7)) =>
     have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Lin.ofGood _ _ true q8 false _ _ q41 q42) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q43 q4) :);
     (Tropic.Lin.finish q6 ({ base := 17, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Oracle.master.eval (Input.feeMap z x f) - q7) fun h => Tropic.Step.one q6) (Tropic.fork q6 2 (fun h => q8) fun h => q7))
                                (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Scale.R.val c) fun h => Scale.R.val c - Oracle.master.eval (Input.feeMap z x f)) (Tropic.fork q6 6 (fun h => Oracle.master.eval (Input.feeMap z x f))
     (Tropic.fork q6 7 (fun h => Tropic.Op.sub q6 (max (Scale.R.val c - Oracle.master.eval (Input.feeMap z x f)) 0) (Scale.R.val c - Oracle.master.eval (Input.feeMap z x f))) fun h => max (Scale.R.val c - Oracle.master.eval
     (Input.feeMap z x f)) 0))) }) true q8 true (Tropic.Pack.spot (Nat.pow 17 2)) (@Tropic.spot_intro q6 _ 2 q8 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot
     (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 17 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6)))))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))))) (Tropic.Lin.plus _ _ _ _ _ q40 _ q44) 0 (@Tropic.checked q6 _ _ 17 rfl rfl) q47 :) :);
     have q50 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q49) :); have q52 := (Tropic.Mag.plus _ _ _ _ q32 _ (@Tropic.Mag.weak q6 _ _ q22 q8 _ q9 _ _ q43 q50 q21 (@Tropic.Mag.twoMark q6 _)) :);
     have q54 := (Tropic.Mag.forceOut _ _ _ _ _ _ q43 _ _ q35 q51 (Tropic.Step.cmp_link _ q22 _ _ q50 q21) _ q52 q53 :); (Tropic.Mag.finish _ _ q54 :)
   exact Classical.byContradiction q55)

end OAI.NumberTheory.EllipticRank.FQ.Mill
