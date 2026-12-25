-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.FQ.Forge.Method
public import OAI.NumberTheory.EllipticRank.FQ.Forge.Exchange
public import OAI.NumberTheory.EllipticRank.FQ.Forge.Join

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096

open Classical

namespace Assign

variable {F : Frame} {X : Material F}

theorem add_claim (p : Assign X) (v : V F) (g : (letters F).Guard) (c)
    (h : p.probe v c ≤ p.panel v g) :
    p.panel v (g ∪ {c}) ≤ p.panel v g :=
  (p.panel_union v g {c}).le.trans (Test.add_le.mpr ⟨le_rfl,by simpa⟩)

end Assign

variable {z : Input} {a : Target (abc z)} {r : Sensor a}

namespace Firing

variable (ω : Oracle.Eye) (v : Mode z)

theorem close (hr : (stock z).sense r)
    {d} (hd : z.G.Tiny d) {x : Expr a} (hx : (stock z).Good x) :
    charge ω v {see r 0 x} ≤ charge ω v {see r d x} := by
  have h := Budget.see_ok hr z.G.mod_zero hx
  have k := Budget.see_ok hr hd.mod hx
  have hp := (free_back ω v h).ok
  refine le_trans ?_ (hp.le k)
  have t : z.G.Tiny (gap v |d|) := by (set_option backward.isDefEq.respectTransparency false in
                                       let q2 := gap v |d|
                                       have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                       let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                       let q6 := Tropic.Step.two q5
                                       let q7 := Tropic.Op.sub q5 |q2| |(|d|)|
                                       let q9 := Tropic.Op.sub q5 |d| d
                                       let q10 := Tropic.Op.sub q5 |q2| q2
                                       let q11 := Tropic.Op.neg q5 d
                                       let q12 := Tropic.Op.sub q5 |d| q11
                                       let q13 := Tropic.Op.sub q5 |(|d|)| |d|
                                       let q14 : (Tropic.Basis q5) := { base := 39, env := Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => d) fun h => q7) (Tropic.fork q5 2 (fun h => q9) fun h => q10))
                                                                          (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => q2) fun h => |q2|) (Tropic.fork q5 6 (fun h => q11) fun h => Tropic.Step.zero q5))) (Tropic.fork q5 11 (Tropic.fork q5 9
                                         (Tropic.fork q5 8 (fun h => q12) fun h => |d|) (Tropic.fork q5 10 (fun h => q13) fun h => |(|d|)|)) (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h => Tropic.Step.one q5) fun h => Tropic.Op.neg q5 q2)
                                         (Tropic.fork q5 14 (fun h => Tropic.Op.sub q5 |q2| (Tropic.Op.neg q5 q2)) (Tropic.fork q5 15 (fun h => Tropic.Op.neg q5 |d|) fun h => Tropic.Op.sub q5 |(|d|)| (Tropic.Op.neg q5 |d|))))) }
                                       have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q14 3 q10 39 rfl rfl) _ _ (Tropic.spot_intro q5 q14 4 q2 39 rfl rfl) _ _ (Tropic.spot_intro q5 q14 5 (|q2|) 39 rfl rfl) (Tropic.Op.subRow q5
                                         (|q2|) q2)
                                       have q16 := Tropic.spot_intro q5 q14 7 (Tropic.Step.zero q5) 39 rfl rfl
                                       have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q14 6 q11 39 rfl rfl) _ _ (Tropic.spot_intro q5 q14 0 d 39 rfl rfl) _ _ q16 (Tropic.Op.negRow q5 d)
                                       have q18 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q15) _ (Tropic.Lin.rzNeg _ _ _ q17)
                                       have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q14 8 q12 39 rfl rfl) _ _ (Tropic.spot_intro q5 q14 6 q11 39 rfl rfl) _ _ (Tropic.spot_intro q5 q14 9 (|d|) 39 rfl rfl) (Tropic.Op.subRow q5
                                         (|d|) q11)
                                       have q20 := Tropic.Lin.rzPlus _ _ _ q19 _ (@Tropic.Lin.rzPlus q5 q14 _ (@Tropic.Lin.radd q5 q14 q13 _ (@Tropic.spot_intro q5 q14 10 q13 39 rfl rfl) _ _ (Tropic.spot_intro q5 q14 9 (|d|) 39 rfl rfl) _ _
                                         (@Tropic.spot_intro q5 q14 11 _ 39 rfl rfl) (@Tropic.Op.subRow q5 _ _)) _ (@Tropic.Lin.radd q5 q14 q7 _ (@Tropic.spot_intro q5 q14 1 q7 39 rfl rfl) _ _ (@Tropic.spot_intro q5 q14 11 _ 39 rfl rfl) _ _
                                         (Tropic.spot_intro q5 q14 5 (|q2|) 39 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
                                       have q21 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q20)
                                       have q23 := Tropic.spot_intro q5 q14 12 (Tropic.Step.one q5) 39 rfl rfl
                                       have q26 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v z.G) (Tropic.Step.one q5) d) (Iff.refl (¬Grow (Scale.v z.G) 1 d)) hd
                                       have q40 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q14 _ (@Tropic.Lin.radd q5 q14 q9 _ (Tropic.spot_intro q5 q14 2 q9 39 rfl rfl) d _ (Tropic.spot_intro q5 q14 0 d 39 rfl rfl) _ _
                                         (Tropic.spot_intro q5 q14 9 (|d|) 39 rfl rfl) (@Tropic.Op.subRow q5 _ d))) _ q19
                                       have q41 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q17) _ q40
                                       have q42 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Step.zero q5)
                                       have q43 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ q16 (Tropic.Step.of_zero _ _ true q42)
                                       have q44 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q41) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7))) q43
                                       have q48 := Tropic.spot_intro q5 q14 13 (Tropic.Op.neg q5 q2) 39 rfl rfl
                                       have q49 := Tropic.Lin.radd _ _ _ _ q48 _ _ (Tropic.spot_intro q5 q14 4 q2 39 rfl rfl) _ _ q16 (Tropic.Op.negRow q5 q2)
                                       have q50 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q15) _ (@Tropic.Lin.rzNeg q5 q14 _ (@Tropic.Lin.radd q5 q14 _ _ (@Tropic.spot_intro q5 q14 14 _ 39 rfl rfl) _ _ q48 _ _
                                         (Tropic.spot_intro q5 q14 5 (|q2|) 39 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
                                       have q51 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q5 q14 _ (@Tropic.Lin.radd q5 q14 q13 _ (@Tropic.spot_intro q5 q14 10 q13 39 rfl rfl) _ _ (Tropic.spot_intro q5 q14 9 (|d|) 39 rfl rfl) _ _
                                         (@Tropic.spot_intro q5 q14 11 _ 39 rfl rfl) (@Tropic.Op.subRow q5 _ _)) 2) _ (@Tropic.Lin.rzTimes q5 q14 _ (@Tropic.Lin.radd q5 q14 q7 _ (@Tropic.spot_intro q5 q14 1 q7 39 rfl rfl) _ _
                                         (@Tropic.spot_intro q5 q14 11 _ 39 rfl rfl) _ _ (Tropic.spot_intro q5 q14 5 (|q2|) 39 rfl rfl) (@Tropic.Op.subRow q5 _ _)) 2)
                                       have q52 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q5 q14 _ (@Tropic.Lin.radd q5 q14 q9 _ (Tropic.spot_intro q5 q14 2 q9 39 rfl rfl) d _ (Tropic.spot_intro q5 q14 0 d 39 rfl rfl) _ _
                                         (Tropic.spot_intro q5 q14 9 (|d|) 39 rfl rfl) (@Tropic.Op.subRow q5 _ d)) 2) _ q51
                                       have q53 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q49 _ q50) _ q52
                                       have q54 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ q16 (Tropic.Step.of_zero _ _ false q42)
                                       have q66 := Tropic.Lin.ofGood _ _ true q10 false _ _ (@Tropic.spot_intro q5 q14 14 _ 39 rfl rfl) (Tropic.Op.maxY q5 q2 (Tropic.Op.neg q5 q2))
                                       have q69 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q14 _ (@Tropic.Lin.radd q5 q14 q9 _ (Tropic.spot_intro q5 q14 2 q9 39 rfl rfl) d _ (Tropic.spot_intro q5 q14 0 d 39 rfl rfl) _ _
                                         (Tropic.spot_intro q5 q14 9 (|d|) 39 rfl rfl) (@Tropic.Op.subRow q5 _ d))) _ (@Tropic.Lin.rzNeg q5 q14 _ q19)
                                       have q70 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q14 _ (@Tropic.Lin.radd q5 q14 q13 _ (Tropic.spot_intro q5 q14 10 q13 39 rfl rfl) _ _ (Tropic.spot_intro q5 q14 9 (|d|) 39 rfl rfl) _ _
                                         (@Tropic.spot_intro q5 q14 11 _ 39 rfl rfl) (@Tropic.Op.subRow q5 _ _))) _ (@Tropic.Lin.radd q5 q14 _ _ (@Tropic.spot_intro q5 q14 16 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q5 q14 15 _ 39 rfl rfl) _ _
                                         (@Tropic.spot_intro q5 q14 11 _ 39 rfl rfl) (@Tropic.Op.subRow q5 _ _))
                                       have q71 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q14 _ (@Tropic.Lin.radd q5 q14 _ _ (@Tropic.spot_intro q5 q14 15 _ 39 rfl rfl) _ _ (Tropic.spot_intro q5 q14 9 (|d|) 39 rfl rfl) _ _ q16
                                         (@Tropic.Op.negRow q5 _))) _ q70
                                       have q72 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q17 _ q69) _ q71
                                       have q73 := Tropic.Lin.ofGood _ _ true q13 false _ _ (Tropic.spot_intro q5 q14 2 q9 39 rfl rfl) (Tropic.Op.maxX q5 d q11)
                                       have q74 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q72) (Tropic.Pack.spot (Nat.pow 39 2)) q73
                                       have q75 := Tropic.Lin.ofGood _ _ true q13 false _ _ (Tropic.spot_intro q5 q14 8 q12 39 rfl rfl) (Tropic.Op.maxY q5 d q11)
                                       have q76 := Tropic.spot_intro q5 q14 16 (Tropic.Op.sub q5 |(|d|)| (Tropic.Op.neg q5 |d|)) 39 rfl rfl
                                       have q83 := fun (q68 : ¬Tropic.Good q5 false false q13) => have q77 := (Tropic.Step.of_zero _ (Tropic.Op.sub q5 |(|d|)| (Tropic.Op.neg q5 |d|)) true (Tropic.Op.maxComp _ _ _ q68) :);
                                         have q78 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 8)) q75 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 16))) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q76 q77) :); have q81 := (fun
                                         (q79 : Tropic.Good q5 true true q13) => have q80 := (Tropic.Step.sign_zero _ q13 (Tropic.Op.maxX q5 (|d|) (Tropic.Op.neg q5 |d|)) q79 :); (q68 q80 :) :);
                                         (Tropic.Lin.finish q5 q14 true q13 true (Tropic.Pack.spot (Nat.pow 39 10)) (Tropic.spot_intro q5 q14 10 q13 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 6)) (Tropic.Pack.spot (Nat.pow 39 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 2)) (Tropic.Pack.spot (Nat.pow 39 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 9))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 8)) (Tropic.Pack.spot (Nat.pow 39 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 9))))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 15)) (Tropic.Pack.spot (Nat.pow 39 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 10)) (Tropic.Pack.spot (Nat.pow 39 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 11))))) (Tropic.Pack.plus
                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 16)) (Tropic.Pack.spot (Nat.pow 39 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 11))))))) (Tropic.Pack.spot (Nat.pow 39 2)))
                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 16))))) (Tropic.Lin.plus _ _ _ _ _ q74 _ q78) 0 (@Tropic.checked q5 q14 _ 39 rfl rfl) q81 :)
                                       have q84 := Tropic.Step.of_zero _ _ true (byContradiction q83)
                                       have q85 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q5 q14 10 q13 39 rfl rfl) q84
                                       have q86 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 10))) q85 2
                                       have q87 := @Iff.mp _ (Tropic.Good q5 true true q7) (Tropic.Op.leSub q5 (|q2|) (|(|d|)|)) (@gap_cases z v (|d|))
                                       have q88 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q5 q14 1 q7 39 rfl rfl) q87
                                       have q89 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 1))) q88 2
                                       have q112 := Tropic.Lin.rzPlus _ _ _ q17 _ (@Tropic.Lin.rzPlus q5 q14 _ (@Tropic.Lin.radd q5 q14 q9 _ (Tropic.spot_intro q5 q14 2 q9 39 rfl rfl) d _ (Tropic.spot_intro q5 q14 0 d 39 rfl rfl) _ _
                                         (Tropic.spot_intro q5 q14 9 (|d|) 39 rfl rfl) (@Tropic.Op.subRow q5 _ d)) _ (@Tropic.Lin.rzNeg q5 q14 _ q19))
                                       have q113 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ q16 (Tropic.Step.of_zero _ _ false q42)
                                       have q114 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q112) (Tropic.Pack.spot (Nat.pow 39 7)) q113
                                       have q135 := Tropic.Lin.ofGood _ _ false q2 true _ _ (Tropic.spot_intro q5 q14 10 q13 39 rfl rfl) (byContradiction q83)
                                       have q143 := Tropic.checked q5 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.spot (Nat.pow 39 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 39 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 1))))))) 39 rfl rfl
                                       have q150 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ q16 (Tropic.Step.of_zero _ _ false q42)
                                       have q160 := Tropic.Lin.ofGood _ _ true q7 false _ _ (Tropic.spot_intro q5 q14 3 q10 39 rfl rfl) (Tropic.Op.maxX q5 q2 (Tropic.Op.neg q5 q2))
                                       have q161 := Tropic.Lin.ofGood _ _ true q7 false _ _ (@Tropic.spot_intro q5 q14 14 _ 39 rfl rfl) (Tropic.Op.maxY q5 q2 (Tropic.Op.neg q5 q2))
                                       have q162 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 3)) q160 (Tropic.Pack.spot (Nat.pow 39 14)) q161
                                       have q165 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q5 q14 10 q13 39 rfl rfl) q84
                                       have q166 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 10))) q165 2
                                       have q186 := Tropic.checked q5 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.spot (Nat.pow 39 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 39 1)))))) 39 rfl rfl
                                       have q188 := fun (q1 : ¬Scale.Tiny z.G q2) => have q25 := (fun (q24 : ¬Tropic.Cmp q5 (Scale.v z.G) (Tropic.Step.one q5) q2) => q1 (@Iff.mpr _ _ (@Iff.refl _) q24) :);
                                         have q27 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q25) (Tropic.Step.cmp_z _ _ _ _ q26) :); have q29 := (fun (q22 : Tropic.Cmp q5 q6 q2 d) => have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                         (Tropic.spot_intro q5 q14 0 d 39 rfl rfl) _ _ q23 (@Iff.mp _ _ (@Iff.refl _) hd) (Tropic.Step.cmp_link _ _ _ _ q22 q27) _ (@Tropic.Mag.plus q5 q14 _ _ (@Tropic.Mag.weak q5 q14 _ _ _ _ q23 q2 _
                                         (Tropic.spot_intro q5 q14 4 q2 39 rfl rfl) (byContradiction q25) (Tropic.Step.cmp_z _ _ _ _ q26) (@Tropic.Mag.rootMark q5 _)) _ (@Tropic.Mag.weak q5 q14 _ q6 q2 _
                                         (Tropic.spot_intro q5 q14 4 q2 39 rfl rfl) d _ (Tropic.spot_intro q5 q14 0 d 39 rfl rfl) q22 q27 (@Tropic.Mag.twoMark q5 _))) (@Tropic.checked q5 q14 _ 39 rfl rfl) :);
                                         (Tropic.Mag.finish _ _ q28 :) :); have q30 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q14 0 d 39 rfl rfl) q29 :); have q31 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                         (Tropic.Pack.spot (Nat.pow 39 7))) (Tropic.Lin.ofGood _ _ false q2 true _ _ q16 rfl) (Tropic.Pack.spot (Nat.pow 39 0)) q30 :); have q35 := (Tropic.Mag.weak _ _ _ _ _ _ q23 _ _
                                         (Tropic.spot_intro q5 q14 4 q2 39 rfl rfl) (byContradiction q25) (Tropic.Step.cmp_z _ _ _ _ q26) (Tropic.Mag.rootMark q5 (Scale.v z.G)) :); have q108 := (fun (q32 : Tropic.Cmp q5 q6 q2 q10) =>
                                         have q38 := (fun (q33 : Tropic.Cmp q5 q6 q10 d) => have q34 := (Tropic.Step.cmp_link _ _ _ _ q33 (Tropic.Step.cmp_link _ _ _ _ q32 q27) :); have q36 := (Tropic.Mag.plus _ _ _ _ q35 _
                                         (@Tropic.Mag.plus q5 q14 _ _ (@Tropic.Mag.weak q5 q14 _ q6 q2 _ (Tropic.spot_intro q5 q14 4 q2 39 rfl rfl) q10 _ (Tropic.spot_intro q5 q14 3 q10 39 rfl rfl) q32 q27 (@Tropic.Mag.twoMark q5 _)) _
                                         (@Tropic.Mag.weak q5 q14 _ q6 q10 _ (Tropic.spot_intro q5 q14 3 q10 39 rfl rfl) d _ (Tropic.spot_intro q5 q14 0 d 39 rfl rfl) q33 (Tropic.Step.cmp_link _ _ _ _ q32 q27)
                                         (@Tropic.Mag.twoMark q5 _))) :); have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q14 0 d 39 rfl rfl) _ _ q23 q26 q34 _ q36 (@Tropic.checked q5 q14 _ 39 rfl rfl) :);
                                         (Tropic.Mag.finish _ _ q37 :) :); have q59 := (fun (q55 : Tropic.Promo q5 true q10 d) => have q56 := (Tropic.Step.cmp_link _ q6 _ _ (Tropic.Step.promo_cmp _ _ _ _ q55)
                                         (Tropic.Step.cmp_link _ _ _ _ q32 q27) :); have q57 := (Tropic.Mag.plus _ _ _ _ q35 _ (@Tropic.Mag.plus q5 q14 _ _ (@Tropic.Mag.weak q5 q14 _ q6 q2 _ (Tropic.spot_intro q5 q14 4 q2 39 rfl rfl) q10 _
                                         (Tropic.spot_intro q5 q14 3 q10 39 rfl rfl) q32 q27 (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q14 _ q6 q10 _ (Tropic.spot_intro q5 q14 3 q10 39 rfl rfl) d _
                                         (Tropic.spot_intro q5 q14 0 d 39 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q55) (Tropic.Step.cmp_link _ _ _ _ q32 q27) (@Tropic.Mag.twoMark q5 _))) :); have q58 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                         (Tropic.spot_intro q5 q14 0 d 39 rfl rfl) _ _ q23 q26 q56 _ q57 (@Tropic.checked q5 q14 _ 39 rfl rfl) :); (Tropic.Mag.finish _ _ q58 :) :); have q60 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                         (Tropic.spot_intro q5 q14 0 d 39 rfl rfl) q59 :); have q61 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 0))) q60 2 :); have q62 := (Tropic.Lin.plus _ _ _ _
                                         (Tropic.Pack.spot (Nat.pow 39 7)) q54 _ q61 :); have q63 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q53) _ q62 :); have q93 := (fun (q91 : Tropic.Good q5 true true q10) =>
                                         have q92 := (Tropic.Step.sign_zero _ q10 (Tropic.Op.maxX q5 q2 (Tropic.Op.neg q5 q2)) q91 :); (Tropic.Step.cmp_link _ _ _ _ q32 q27 q92 :) :); have q95 := (fun (q47 : ¬Tropic.Cmp q5 q6 q10 q9) =>
                                         have q64 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q14 2 q9 39 rfl rfl) q47 :); have q65 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 39 2))) q64 2 :); have q67 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 14)) q66 _ q65 :); have q90 := (Tropic.Lin.plus _ _ _ _ _ q67 _ (Tropic.Lin.plus _ _ _ _ _ q86 _ q89) :);
                                         (Tropic.Lin.finish q5 q14 true q10 true (Tropic.Pack.spot (Nat.pow 39 3)) (Tropic.spot_intro q5 q14 3 q10 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 13)) (Tropic.Pack.spot (Nat.pow 39 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 3)) (Tropic.Pack.spot (Nat.pow 39 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 5))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 14)) (Tropic.Pack.spot (Nat.pow 39 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 5))))))) (Tropic.Pack.plus (Tropic.Pack.times
                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 2)) (Tropic.Pack.spot (Nat.pow 39 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 9)))) 2) (Tropic.Pack.plus (Tropic.Pack.times
                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 10)) (Tropic.Pack.spot (Nat.pow 39 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 11)))) 2) (Tropic.Pack.times
                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 1)) (Tropic.Pack.spot (Nat.pow 39 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 5)))) 2)))) (Tropic.Pack.plus
                                         (Tropic.Pack.spot (Nat.pow 39 7)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 0))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 14))
                                         (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 10))) 2) (Tropic.Pack.times
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 1))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q63 _ q90) 0 (@Tropic.checked q5 q14 _ 39 rfl rfl) q93 :) :); have q96 := (Tropic.Step.cmp_link _ _ _ _
                                         (byContradiction q95) (Tropic.Step.cmp_link _ _ _ _ q32 q27) :); have q97 := (Tropic.Step.of_zero _ q12 true (Tropic.Op.maxComp q5 d q11 q96) :); have q98 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _
                                         (Tropic.spot_intro q5 q14 8 q12 39 rfl rfl) q97 :); have q103 := (fun (q100 : Tropic.Good q5 true true q9) => have q101 := (Tropic.Step.sign_zero _ q9 (Tropic.Op.maxX q5 d q11) q100 :);
                                         (Tropic.Step.cmp_link _ _ _ _ (byContradiction q95) (Tropic.Step.cmp_link _ _ _ _ q32 q27) q101 :) :); have q105 := (fun (q39 : ¬Tropic.Promo q5 false q9 d) =>
                                         have q45 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q14 0 d 39 rfl rfl) q39 :); have q46 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 0)) q45 2 :);
                                         have q99 := (Tropic.Lin.plus _ _ _ _ _ q46 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 8))) q98 :); (Tropic.Lin.finish q5 q14 true q9 true (Tropic.Pack.spot (Nat.pow 39 2))
                                         (Tropic.spot_intro q5 q14 2 q9 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 6))
                                         (Tropic.Pack.spot (Nat.pow 39 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 2))
                                         (Tropic.Pack.spot (Nat.pow 39 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 8)) (Tropic.Pack.spot (Nat.pow 39 6)))
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 9)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 0)) 2)
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 8))))) (Tropic.Lin.plus _ _ _ _ _ q44 _ q99) 0 (@Tropic.checked q5 q14 _ 39 rfl rfl) q103 :) :); have q106 := (Tropic.Step.promo_cmp _ _ _ _
                                         (byContradiction q105) :); have q107 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q14 0 d 39 rfl rfl) _ _ (Tropic.spot_intro q5 q14 3 q10 39 rfl rfl) q38
                                         (Tropic.Step.cmp_link _ q6 _ _ q106 q96) _ (@Tropic.Mag.plus q5 q14 q6 _ (@Tropic.Mag.weak q5 q14 q6 q6 q10 _ (Tropic.spot_intro q5 q14 3 q10 39 rfl rfl) q9 _
                                         (Tropic.spot_intro q5 q14 2 q9 39 rfl rfl) (byContradiction q95) (Tropic.Step.cmp_link _ _ _ _ q32 q27) (@Tropic.Mag.rootMark q5 q6)) _ (@Tropic.Mag.weak q5 q14 q6 q6 q9 _
                                         (Tropic.spot_intro q5 q14 2 q9 39 rfl rfl) d _ (Tropic.spot_intro q5 q14 0 d 39 rfl rfl) q106 q96 (@Tropic.Mag.rootMark q5 q6))) (@Tropic.checked q5 q14 _ 39 rfl rfl) :);
                                         (Tropic.Mag.finish _ _ q107 :) :); have q109 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q14 3 q10 39 rfl rfl) q108 :); have q132 := (fun (q110 : Tropic.Cmp q5 q6 q2 q12) =>
                                         have q119 := (fun (q117 : ¬Tropic.Good q5 false false q9) => Tropic.Step.cmp_link _ _ _ _ q110 q27 (Tropic.Op.maxComp q5 d q11 q117) :); have q120 := (Tropic.Step.of_zero _ _ true
                                         (byContradiction q119) :); have q121 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q5 q14 2 q9 39 rfl rfl) q120 :); have q125 := (fun (q123 : Tropic.Good q5 true true q12) =>
                                         have q124 := (Tropic.Step.sign_zero _ q12 (Tropic.Op.maxY q5 d q11) q123 :); (Tropic.Step.cmp_link _ _ _ _ q110 q27 q124 :) :); have q127 := (fun (q111 : ¬Tropic.Promo q5 true q12 d) =>
                                         have q115 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q14 0 d 39 rfl rfl) q111 :); have q116 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 39 0))) q115 2 :); have q122 := (Tropic.Lin.plus _ _ _ _ _ q116 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2))) q121 :); (Tropic.Lin.finish q5 q14 true q12 true (Tropic.Pack.spot
                                         (Nat.pow 39 8)) (Tropic.spot_intro q5 q14 8 q12 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 6))
                                         (Tropic.Pack.spot (Nat.pow 39 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 2)) (Tropic.Pack.spot
                                         (Nat.pow 39 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 8)) (Tropic.Pack.spot (Nat.pow 39 6)))
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 9))))))) (Tropic.Pack.spot (Nat.pow 39 7))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 0))) 2)
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2))))) (Tropic.Lin.plus _ _ _ _ _ q114 _ q122) 0 (@Tropic.checked q5 q14 _ 39 rfl rfl) q125 :) :); have q128 := (Tropic.Step.promo_cmp _ _ _ _
                                         (byContradiction q127) :); have q129 := (Tropic.Step.cmp_link _ q6 _ _ q128 (Tropic.Step.cmp_link _ _ _ _ q110 q27) :); have q130 := (Tropic.Mag.plus _ _ _ _ q35 _ (@Tropic.Mag.plus q5 q14 _ _
                                         (@Tropic.Mag.weak q5 q14 _ q6 q12 _ (Tropic.spot_intro q5 q14 8 q12 39 rfl rfl) d _ (Tropic.spot_intro q5 q14 0 d 39 rfl rfl) q128 (Tropic.Step.cmp_link _ _ _ _ q110 q27)
                                         (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q14 _ q6 q2 _ (Tropic.spot_intro q5 q14 4 q2 39 rfl rfl) q12 _ (Tropic.spot_intro q5 q14 8 q12 39 rfl rfl) q110 q27 (@Tropic.Mag.twoMark q5 _))) :);
                                         have q131 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q14 0 d 39 rfl rfl) _ _ q23 q26 q129 _ q130 (@Tropic.checked q5 q14 _ 39 rfl rfl) :); (Tropic.Mag.finish _ _ q131 :) :);
                                         have q133 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q14 8 q12 39 rfl rfl) q132 :); have q134 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 3)) q109
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 8))) q133 :); have q140 := (fun (q8 : ¬Tropic.Cmp q5 q6 q2 q7) => have q136 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                         (Tropic.spot_intro q5 q14 1 q7 39 rfl rfl) q8 :); have q137 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 10))) q135 (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 39 1))) q136 :); have q138 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q21 _ q31) _ (Tropic.Lin.plus _ _ _ _ _ q134 _ q137) :); (Tropic.Lin.finish q5 q14 false q2 true
                                         (Tropic.Pack.spot (Nat.pow 39 4)) (@Tropic.spot_intro q5 _ 4 q2 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 3)) (Tropic.Pack.spot (Nat.pow 39 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.spot (Nat.pow 39 6)) (Tropic.Pack.spot (Nat.pow 39 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                         (Nat.pow 39 8)) (Tropic.Pack.spot (Nat.pow 39 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 10))
                                         (Tropic.Pack.spot (Nat.pow 39 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 1)) (Tropic.Pack.spot (Nat.pow 39 11)))
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 5))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7))) (Tropic.Pack.spot (Nat.pow 39 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.spot (Nat.pow 39 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 39 1)))))) q138 0 (@Tropic.checked q5 q14 _ 39 rfl rfl) q27 :) :); have q141 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q140) q27 :); have q145 := (fun (q3 : Tropic.Cmp q5 q6 q7 d) =>
                                         have q142 := (Tropic.Mag.plus _ _ _ _ q35 _ (@Tropic.Mag.plus q5 q14 _ _ (@Tropic.Mag.weak q5 q14 _ q6 q2 _ (Tropic.spot_intro q5 q14 4 q2 39 rfl rfl) q7 _ (Tropic.spot_intro q5 q14 1 q7 39 rfl rfl)
                                         (byContradiction q140) q27 (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q14 _ q6 q7 _ (Tropic.spot_intro q5 q14 1 q7 39 rfl rfl) d _ (Tropic.spot_intro q5 q14 0 d 39 rfl rfl) q3 q141
                                         (@Tropic.Mag.twoMark q5 _))) :); have q144 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q14 0 d 39 rfl rfl) _ _ q23 q26 (Tropic.Step.cmp_link _ _ _ _ q3 q141) _ q142 q143 :);
                                         (Tropic.Mag.finish _ _ q144 :) :); have q155 := (fun (q151 : Tropic.Promo q5 true q7 d) => have q152 := (Tropic.Step.cmp_link _ q6 _ _ (Tropic.Step.promo_cmp _ _ _ _ q151) q141 :);
                                         have q153 := (Tropic.Mag.plus _ _ _ _ q35 _ (@Tropic.Mag.plus q5 q14 _ _ (@Tropic.Mag.weak q5 q14 _ q6 q2 _ (Tropic.spot_intro q5 q14 4 q2 39 rfl rfl) q7 _ (Tropic.spot_intro q5 q14 1 q7 39 rfl rfl)
                                         (byContradiction q140) q27 (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q14 _ q6 q7 _ (Tropic.spot_intro q5 q14 1 q7 39 rfl rfl) d _ (Tropic.spot_intro q5 q14 0 d 39 rfl rfl)
                                         (Tropic.Step.promo_cmp _ _ _ _ q151) q141 (@Tropic.Mag.twoMark q5 _))) :); have q154 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q14 0 d 39 rfl rfl) _ _ q23 q26 q152 _ q153 q143 :);
                                         (Tropic.Mag.finish _ _ q154 :) :); have q156 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q14 0 d 39 rfl rfl) q155 :); have q157 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                                         (Tropic.Pack.spot (Nat.pow 39 0))) q156 2 :); have q158 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 7)) q150 _ q157 :); have q159 := (Tropic.Lin.plus _ _ _ _ _
                                         (@Tropic.Lin.ofZero q5 q14 _ q7 _ q53) _ q158 :); have q170 := (fun (q168 : Tropic.Good q5 true false q7) => Tropic.Step.cmp_link _ _ _ _ (byContradiction q140) q27
                                         (Tropic.Step.sign_zero _ _ q168 q87) :); have q172 := (fun (q149 : ¬Tropic.Cmp q5 q6 q7 q9) => have q163 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q14 2 q9 39 rfl rfl) q149 :);
                                         have q164 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2))) q163 2 :); have q167 := (Tropic.Lin.plus _ _ _ _ _ q162 _ (Tropic.Lin.plus _ _ _ _ _ q164 _ q166) :);
                                         (Tropic.Lin.finish q5 q14 true q7 false (Tropic.Pack.spot (Nat.pow 39 1)) (Tropic.spot_intro q5 q14 1 q7 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 13)) (Tropic.Pack.spot (Nat.pow 39 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 3)) (Tropic.Pack.spot (Nat.pow 39 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 5))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 14)) (Tropic.Pack.spot (Nat.pow 39 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 5))))))) (Tropic.Pack.plus (Tropic.Pack.times
                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 2)) (Tropic.Pack.spot (Nat.pow 39 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 9)))) 2) (Tropic.Pack.plus (Tropic.Pack.times
                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 10)) (Tropic.Pack.spot (Nat.pow 39 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 11)))) 2) (Tropic.Pack.times
                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 1)) (Tropic.Pack.spot (Nat.pow 39 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 5)))) 2)))) (Tropic.Pack.plus
                                         (Tropic.Pack.spot (Nat.pow 39 7)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 0))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 3)) (Tropic.Pack.spot
                                         (Nat.pow 39 14))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 10))) 2))))
                                         (Tropic.Lin.plus _ _ _ _ _ q159 _ q167) 1 (@Tropic.checked q5 q14 _ 39 rfl rfl) q170 :) :); have q173 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q172) q141 :);
                                         have q174 := (Tropic.Step.of_zero _ q12 true (Tropic.Op.maxComp q5 d q11 q173) :); have q175 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q5 q14 8 q12 39 rfl rfl) q174 :);
                                         have q180 := (fun (q177 : Tropic.Good q5 true true q9) => have q178 := (Tropic.Step.sign_zero _ q9 (Tropic.Op.maxX q5 d q11) q177 :); (Tropic.Step.cmp_link _ _ _ _
                                         (byContradiction q172) q141 q178 :) :); have q182 := (fun (q146 : ¬Tropic.Promo q5 false q9 d) => have q147 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q14 0 d 39 rfl rfl) q146 :);
                                         have q148 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 0)) q147 2 :); have q176 := (Tropic.Lin.plus _ _ _ _ _ q148 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 8))) q175 :);
                                         (Tropic.Lin.finish q5 q14 true q9 true (Tropic.Pack.spot (Nat.pow 39 2)) (Tropic.spot_intro q5 q14 2 q9 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 6)) (Tropic.Pack.spot (Nat.pow 39 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 2)) (Tropic.Pack.spot (Nat.pow 39 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 9))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.spot (Nat.pow 39 8)) (Tropic.Pack.spot (Nat.pow 39 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 9)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7)))) (Tropic.Pack.plus
                                         (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 0)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 8))))) (Tropic.Lin.plus _ _ _ _ _ q44 _ q176) 0
                                         (@Tropic.checked q5 q14 _ 39 rfl rfl) q180 :) :); have q183 := (Tropic.Step.promo_cmp _ _ _ _ (byContradiction q182) :); have q184 := (Tropic.Mag.weak _ _ _ q6 _ _
                                         (Tropic.spot_intro q5 q14 2 q9 39 rfl rfl) _ _ (Tropic.spot_intro q5 q14 0 d 39 rfl rfl) q183 q173 (Tropic.Mag.rootMark q5 q6) :); have q185 := (Tropic.Mag.weak _ _ _ _ _ _
                                         (Tropic.spot_intro q5 q14 1 q7 39 rfl rfl) _ _ (Tropic.spot_intro q5 q14 2 q9 39 rfl rfl) (byContradiction q172) q141 (Tropic.Mag.rootMark q5 q6) :); have q187 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                         (Tropic.spot_intro q5 q14 0 d 39 rfl rfl) _ _ (Tropic.spot_intro q5 q14 1 q7 39 rfl rfl) q145 (Tropic.Step.cmp_link _ q6 _ _ q183 q173) _ (Tropic.Mag.plus _ _ _ _ q184 _ q185) q186 :);
                                         (Tropic.Mag.finish _ _ q187 :)
                                       exact byContradiction q188)
  have n : 0 ≤ gap v |d| := by (suffices q0 : ∀ (capture : Frame), ∀ (x16 : Option capture.K.V), ∀ {x17 : ℝ}, @LE.le ℝ _ 0 (@DFunLike.coe (ℝ →+ ℝ) ℝ (fun x => ℝ) _ (δ x16) (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ x17)) from (by
                                   set_option backward.isDefEq.respectTransparency false in
                                   have q10 := @internal_abs ℝ Real.linearOrder Real.instAddGroup d
                                   have q18 := fun (q11 : ShelfModel.Stage) => have q16 := (fun (q12 : ShelfModel.Sample → ℝ) (q13 : Rep q11 d q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ q12
                                     (@Transfer.Prog.models_empty q11) q13 :); have q15 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ (fixed ℝ) _ q14 (@Transfer.tr_std q11 Type ℝ) :); (Transfer.doneBase q11 _ q15 :) :);
                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 Type ℝ) q16 :)
                                   have q36 := fun (q1 : ShelfModel.Stage) => have q34 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q32 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Option (q2
                                     (q4.run i)).K.V) (q6 : Rep q4.stage v q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q4.stage) (@Transfer.tr_std q4.stage ℝ 0) :);
                                     have q21 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                                     have q22 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ q5 q21 q6 :); have q30 := (fun (q7 : ShelfModel.Sample → ℝ) (q8 : Rep q4.stage d q7) =>
                                     have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ q7 (@Transfer.Prog.models_empty q4.stage) q8 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q18) _ q19 :);
                                     have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (|d|) _ (fun i => |q7 i|) q22 (Transfer.rep_rewrite _ _ _ q10 _ _ q20) :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _
                                     (@gap._proof_1 z v (|d|)) _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (gap v |d|) _ (fun i => DFunLike.coe (δ (q5 i)) |q7 i|) q9 q24 :);
                                     have q26 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q25 :); have q28 := (fun (q27 : ShelfModel.Sample) => @q0 (q2 (q4.run q27)) (q5 q27) (q7 q27) :); (Transfer.doneBase q4.stage _
                                     (Transfer.finish _ _ q26 q28) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage Type ℝ) q30 :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
                                     (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q34 :)
                                   exact Transfer.doneClose _ _ q36); clear v close d hd k hp t; intro capture v d); exact δ_nn _ (abs_nonneg _)
  refine Song.tiny ω (good_panel _ _ hp.1 h) (good_panel _ _ hp.1 k) t n ?_
  generalize hS : ({see r 0 x} : Guard (abc z)) = S, hT : ({see r d x} : Guard (abc z)) = T
  (suffices q0 : ∀ (capture : Frame) {a : (letters capture).Target} {r : (letters capture).Sensor a} {x : Alphabet.Expr (letters capture) a} (S : Finset (Alphabet.Claim
     (letters capture))), {{ target := a, sensor := r, offset := 0, expr := x }} = S → ∀ {d : ℝ} (T : Finset (Alphabet.Claim (letters capture))), {{ target := a, sensor := r, offset := d, expr := x }} = T → ∀ (v : Option capture.K.V)
     (capture_1 : Finite (FiniteEnum.Seq (roots S))), Assign.panel (racked v (roots S)) v S ≤ Test.shift (Assign.panel (racked v (roots S)) v T) (DFunLike.coe (δ v) |d|) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed Frame
      let q5 := fun (ρ : PUnit.{1}) => Frame
      let q8 := fun (ρ : PUnit.{1}) => Alphabet
      let q9 := fixed Alphabet
      let q11 := fun (ρ : Sigma q8) => ρ.2.Target
      let q15 := targets (abc z)
      let q18 := fun (ρ : Sigma q11) => ρ.1.2.Sensor ρ.2
      let q31 := fun (ρ : Sigma q8) => Alphabet.Claim ρ.2
      let q32 := claims (abc z)
      let q34 := fun (ρ : (_ : PUnit.{1}) × Type 1) => Finset ρ.2
      let q38 := HFinset q32
      have q39 := @HFinset.instSingletonEl._proof_1 q32 (see r 0 x)
      have q60 := @HFinset.instSingletonEl._proof_1 q32 (see r d x)
      let q80 := root S
      let q88 := HFinset (keys (abc z))
      let q91 := FiniteEnum.idx q80
      let q97 := fun (ρ : Sigma q5) => Option ρ.2.K.V
      have q99 := @Bed.pi._proof_2 z _ (@room._proof_1 z q80) (shelf v q80)
      have q109 := @room._proof_1 z q80
      let q111 := fun (ρ : Sigma q97) => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))
      let q112 := room v q80
      let q118 := fun (ρ : Sigma q5) => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))
      let q121 := fun (ρ : (ρ : Sigma q118) × Assign ρ.2) => Option ρ.1.1.2.K.V
      let q125 := fun (ρ : Sigma q111) => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A
      let q129 := fun (ρ : Sigma q125) => Test (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A
      have q131 := @internal_abs ℝ Real.linearOrder Real.instAddGroup d
      have q139 := fun (q132 : ShelfModel.Stage) => have q137 := (fun (q133 : ShelfModel.Sample → ℝ) (q134 : Rep q132 d q133) => have q135 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ q133
        (@Transfer.Prog.models_empty q132) q134 :); have q136 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ (fixed ℝ) _ q135 (@Transfer.tr_std q132 Type ℝ) :); (Transfer.doneBase q132 _ q136 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q132 Type ℝ) q137 :)
      have q170 := fun (q1 : ShelfModel.Stage) => have q168 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q6 := (Transfer.Prog.models_push _ q5 q4 _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q6 :); have q10 := (Transfer.Prog.models_push _ q8 q9 _ (abc z) _ (fun i => letters (q2 i)) (@Transfer.Prog.models_empty q1) q7 :); have q166 := (fun (q12 : Reidx q1)
        (q13 : (i : ShelfModel.Sample) → (letters (q2 (q12.run i))).Target) (q14 : Rep q12.stage a q13) => have q16 := (Transfer.Prog.models_push _ q8 q9 _ (abc z) _ (fun i => letters (q2 (q12.run i)))
        (@Transfer.Prog.models_empty q12.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q9 (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) q5 q4 _ z.f _ _ (@Transfer.Prog.models_empty q12.stage)
        (@Rep.reidx q1 q4 _ z.f q2 q3 q12))) :); have q17 := (Transfer.Prog.models_push _ q11 q15 _ a _ q13 q16 q14 :); have q164 := (fun (q19 : Reidx q12.stage) (q20 : (i : ShelfModel.Sample) → (letters (q2 (q12.run (q19.run i)))).Sensor
        (q13 (q19.run i))) (q21 : Rep q19.stage r q20) => have q22 := (Transfer.Prog.models_push _ q5 q4 _ z.f _ (fun i => q2 (q12.run (q19.run i))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx q3 q12) q19) :);
        have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q22 :); have q24 := (Transfer.Prog.models_push _ q8 q9 _ (abc z) _ (fun i => letters (q2 (q12.run (q19.run i)))) (@Transfer.Prog.models_empty q19.stage) q23 :);
        have q25 := (Transfer.Prog.models_push _ q11 q15 _ a _ (fun i => q13 (q19.run i)) q24 (Rep.reidx q14 q19) :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q25 :); have q163 := (fun
        (q27 : Reidx q19.stage) (q28 : (i : ShelfModel.Sample) → Alphabet.Expr (letters (q2 (q12.run (q19.run (q27.run i))))) (q13 (q19.run (q27.run i)))) (q29 : Rep q27.stage x q28) => have q30 := (Transfer.Prog.models_push _ q8 q9 _
        (abc z) _ (fun i => letters (q2 (q12.run (q19.run (q27.run i))))) (@Transfer.Prog.models_empty q27.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q9 (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) q5 q4 _ z.f _ _
        (@Transfer.Prog.models_empty q27.stage) (@Rep.reidx _ q4 _ z.f _ (Rep.reidx (Rep.reidx q3 q12) q19) q27))) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q32 _ (fun i => Alphabet.Claim
        (letters (q2 (q12.run (q19.run (q27.run i)))))) (@Transfer.Prog.models_empty q27.stage) (Transfer.Prog.rep_readType _ q31 _ _ q30) :); have q161 := (fun (q35 : Reidx q27.stage) (q36 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim
        (letters (q2 (q12.run (q19.run (q27.run (q35.run i)))))))) (q37 : Rep q35.stage S q36) => have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) q5 q4 _ z.f _ _
        (@Transfer.Prog.models_empty q35.stage) (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ (Rep.reidx (Rep.reidx q3 q12) q19) q27) q35)) :); have q41 := (Transfer.Prog.models_push _ q8 q9 _ (abc z) _ (fun i => letters (q2 (q12.run
        (q19.run (q27.run (q35.run i)))))) (@Transfer.Prog.models_empty q35.stage) q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q32 _ (fun i => Alphabet.Claim (letters (q2 (q12.run
        (q19.run (q27.run (q35.run i))))))) (@Transfer.Prog.models_empty q35.stage) (Transfer.Prog.rep_readType _ q31 _ _ q41) :); have q43 := (Transfer.Prog.models_push _ q18 (sensors a) _ r _ (fun i => q20 (q27.run (q35.run i)))
        (@Transfer.Prog.models_push _ _ q11 q15 _ a _ _ q41 (@Rep.reidx _ q15 _ a _ (@Rep.reidx _ q15 _ a _ (Rep.reidx q14 q19) q27) q35)) (@Rep.reidx _ _ _ r _ (@Rep.reidx _ _ _ r q20 q21 q27) q35) :);
        have q44 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) q43 (@Transfer.tr_std q35.stage ℝ 0) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) (exprs a) _ x _
        (fun i => q28 (q35.run i)) q44 (@Rep.reidx _ _ _ x q28 q29 q35) :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (@see._proof_1 (abc z) a r 0 x) _ q45 :); have q47 := (@Transfer.Prog.models_push q35.stage ((_ : PUnit.{1}) × Type 1)
        (fun ρ => ρ.2) q32 (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty q32) (see r 0 x) (fun i => ⟨PUnit.unit, Alphabet.Claim (letters (q2 (q12.run (q19.run (q27.run (q35.run i))))))⟩)
        (fun i => { target := q13 (q19.run (q27.run (q35.run i))), sensor := q20 (q27.run (q35.run i)), offset := 0, expr := q28 (q35.run i) }) q42 q46 :); have q48 := (Transfer.tr_eq _ _ _ _ _ _
        (Transfer.Prog.rep_read _ _ _ _ _ q39 _ q47) q37 :); have q160 := (fun (q49 : Reidx q35.stage)
        (q50 : ∀ (i : ShelfModel.Sample), {{ target := q13 (q19.run (q27.run (q35.run (q49.run i)))), sensor := q20 (q27.run (q35.run (q49.run i))), offset := 0, expr := q28 (q35.run (q49.run i)) }} = q36 (q49.run i)) =>
        have q53 := (Transfer.Prog.models_push _ q5 q4 _ z.f _ (fun i => q2 (q12.run (q19.run (q27.run (q35.run (q49.run i)))))) (@Transfer.Prog.models_empty q49.stage) (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _
        (@Rep.reidx _ q4 _ z.f _ (Rep.reidx (Rep.reidx q3 q12) q19) q27) q35) q49) :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q53 :); have q55 := (Transfer.Prog.models_push _ q8 q9 _ (abc z) _ (fun i => letters (q2
        (q12.run (q19.run (q27.run (q35.run (q49.run i))))))) (@Transfer.Prog.models_empty q49.stage) q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q32 _ (fun i => Alphabet.Claim (letters
        (q2 (q12.run (q19.run (q27.run (q35.run (q49.run i)))))))) (@Transfer.Prog.models_empty q49.stage) (Transfer.Prog.rep_readType _ q31 _ _ q55) :); have q158 := (fun (q51 : ShelfModel.Sample → ℝ) (q52 : Rep q49.stage d q51) =>
        have q156 := (fun (q57 : Reidx q49.stage) (q58 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (letters (q2 (q12.run (q19.run (q27.run (q35.run (q49.run (q57.run i)))))))))) (q59 : Rep q57.stage T q58) => have q61 := (Rep.reidx
        (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ (Rep.reidx (Rep.reidx q3 q12) q19) q27) q35) q49) q57 :); have q62 := (Transfer.Prog.models_push _ q5 q4 _ z.f _ (fun i => q2 (q12.run (q19.run (q27.run
        (q35.run (q49.run (q57.run i))))))) (@Transfer.Prog.models_empty q57.stage) q61 :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q62 :); have q64 := (Transfer.Prog.models_push _ q8 q9 _ (abc z) _ (fun i =>
        letters (q2 (q12.run (q19.run (q27.run (q35.run (q49.run (q57.run i)))))))) (@Transfer.Prog.models_empty q57.stage) q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q32 _ (fun i =>
        Alphabet.Claim (letters (q2 (q12.run (q19.run (q27.run (q35.run (q49.run (q57.run i))))))))) (@Transfer.Prog.models_empty q57.stage) (Transfer.Prog.rep_readType _ q31 _ _ q64) :); have q66 := (Rep.reidx (@Rep.reidx _ q15 _ a _
        (@Rep.reidx _ q15 _ a _ (@Rep.reidx _ q15 _ a _ (Rep.reidx q14 q19) q27) q35) q49) q57 :); have q67 := (Transfer.Prog.models_push _ q11 q15 _ a _ (fun i => q13 (q19.run (q27.run (q35.run (q49.run (q57.run i)))))) q64 q66 :);
        have q68 := (Rep.reidx (@Rep.reidx _ _ _ r _ (@Rep.reidx _ _ _ r _ (@Rep.reidx _ _ _ r q20 q21 q27) q35) q49) q57 :); have q69 := (Transfer.Prog.models_push _ q18 (sensors a) _ r _ (fun i => q20 (q27.run (q35.run (q49.run
        (q57.run i))))) q67 q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ (fun i => q51 (q57.run i)) q69 (Rep.reidx q52 q57) :); have q71 := (Transfer.Prog.models_push _ (fun ρ =>
        Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) (exprs a) _ x _ (fun i => q28 (q35.run (q49.run (q57.run i)))) q70 (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q28 q29 q35) q49) q57) :);
        have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (@see._proof_1 (abc z) a r d x) _ q71 :); have q73 := (@Transfer.Prog.models_push q57.stage ((_ : PUnit.{1}) × Type 1) (fun ρ => ρ.2) q32 (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1)
        (GermKit.U.standard (Type 1)) Transfer.Prog.empty q32) (see r d x) (fun i => ⟨PUnit.unit, Alphabet.Claim (letters (q2 (q12.run (q19.run (q27.run (q35.run (q49.run (q57.run i))))))))⟩) (fun i =>
        { target := q13 (q19.run (q27.run (q35.run (q49.run (q57.run i))))), sensor := q20 (q27.run (q35.run (q49.run (q57.run i)))), offset := q51 (q57.run i), expr := q28 (q35.run (q49.run (q57.run i))) }) q65 q72 :);
        have q74 := (Transfer.tr_eq _ _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q60 _ q73) q59 :); have q155 := (fun (q75 : Reidx q57.stage)
        (q76 : ∀ (i : ShelfModel.Sample), {{ target := q13 (q19.run (q27.run (q35.run (q49.run (q57.run (q75.run i)))))), sensor := q20 (q27.run (q35.run (q49.run (q57.run (q75.run i))))), offset := q51 (q57.run (q75.run i)), expr := q28
                                               (q35.run (q49.run (q57.run (q75.run i)))) }} = q58 (q75.run i)) => have q153 := (fun (q77 : Reidx q75.stage) (q78 : (i : ShelfModel.Sample) → Option (q2 (q12.run (q19.run (q27.run (q35.run
        (q49.run (q57.run (q75.run (q77.run i))))))))).K.V) (q79 : Rep q77.stage v q78) => have q81 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) q5 q4 _ z.f _ _
        (@Transfer.Prog.models_empty q77.stage) (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ q61 q75) q77)) :); have q82 := (Transfer.Prog.models_push _ q8 q9 _ (abc z) _ (fun i => letters (q2 (q12.run (q19.run (q27.run (q35.run
        (q49.run (q57.run (q75.run (q77.run i)))))))))) (@Transfer.Prog.models_empty q77.stage) q81 :); have q83 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Key ρ.2) _ _ q82 :); have q84 := (Transfer.Prog.models_push _ (fun ρ =>
        Type 1) (GermKit.U.standard (Type 1)) _ (keys (abc z)) _ (fun i => Alphabet.Key (letters (q2 (q12.run (q19.run (q27.run (q35.run (q49.run (q57.run (q75.run (q77.run i))))))))))) (@Transfer.Prog.models_empty q77.stage) q83 :);
        have q85 := (Rep.reidx (@Rep.reidx _ q38 _ S _ (@Rep.reidx _ q38 _ S _ (@Rep.reidx _ q38 _ S q36 q37 q49) q57) q75) q77 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim (letters ρ.2))) q38 _ S _
        (fun i => q36 (q49.run (q57.run (q75.run (q77.run i))))) (@Transfer.Prog.models_push _ (PUnit.{1}) q5 q4 _ z.f _ _ (@Transfer.Prog.models_empty q77.stage) (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ q61 q75) q77)) q85 :);
        have q87 := (Transfer.Prog.rep_read _ _ _ _ _ (@root._proof_1 z S) _ q86 :); have q89 := (@Transfer.Prog.models_push q77.stage ((_ : PUnit.{1}) × Type 1) q34 q88 (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard
        (Type 1)) Transfer.Prog.empty (keys (abc z))) q80 (fun i => ⟨PUnit.unit, Alphabet.Key (letters (q2 (q12.run (q19.run (q27.run (q35.run (q49.run (q57.run (q75.run (q77.run i))))))))))⟩) (fun i => roots (q36 (q49.run (q57.run (q75.run
        (q77.run i)))))) q84 q87 :); have q90 := (Transfer.Prog.rep_readType _ (fun ρ => FiniteEnum.Seq ρ.2) _ _ q89 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q91 _ (fun i => FiniteEnum.Seq
        (roots (q36 (q49.run (q57.run (q75.run (q77.run i))))))) (@Transfer.Prog.models_empty q77.stage) q90 :); have q93 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q92 :); have q140 := (Rep.reidx (Rep.reidx
        (Rep.reidx q52 q57) q75) q77 :); have q151 : (∀ (q94 : Reidx q77.stage), (∀ (i : ShelfModel.Sample), Finite (FiniteEnum.Seq (roots (q36 (q49.run (q57.run (q75.run (q77.run
                                           (q94.run i))))))))) → Transfer.Need q94.stage ShelfModel.Stage.first (Transfer.Prog.readProp ((_ : Sigma q129) × ℝ) (fun ρ => ρ.fst.fst.snd ≤ Test.shift ρ.fst.snd ρ.snd) (Transfer.Prog.push
                                           (Sigma q129) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push (Sigma q125) q129 (songs q112 v) (Transfer.Prog.push (Sigma q111) q125 (songs q112 v) (Transfer.Prog.push (Sigma q97) q111 (beds z)
                                           (Transfer.Prog.push (Sigma q5) q97 (modes z) (Transfer.Prog.push PUnit.{1} q5 q4 Transfer.Prog.empty z.f) v) q112) (panel (back v S) v S)) (panel (back v S) v T)) (gap v |d|)))) := (fun
        (q94 : Reidx q77.stage) (q95 : ∀ (i : ShelfModel.Sample), Finite (FiniteEnum.Seq (roots (q36 (q49.run (q57.run (q75.run (q77.run (q94.run i))))))))) => have q96 := (Transfer.Prog.models_push _ q5 q4 _ z.f _ (fun i => q2 (q12.run
        (q19.run (q27.run (q35.run (q49.run (q57.run (q75.run (q77.run (q94.run i)))))))))) (@Transfer.Prog.models_empty q94.stage) (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ q61 q75) q77) q94) :);
        have q98 := (Transfer.Prog.models_push _ q97 (modes z) _ v _ (fun i => q78 (q94.run i)) q96 (@Rep.reidx _ _ _ v q78 q79 q94) :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (keys
        (abc z)) _ (fun i => Alphabet.Key (letters (q2 (q12.run (q19.run (q27.run (q35.run (q49.run (q57.run (q75.run (q77.run (q94.run i)))))))))))) (@Transfer.Prog.models_empty q94.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) q8 q9 _ _ _ _ (@Transfer.Prog.models_empty q94.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q9 (abc._proof_1 z) _ q96))) :); let q101 := (fun i => roots (q36 (q49.run (q57.run (q75.run (q77.run
        (q94.run i)))))) :); have q102 := (Transfer.Prog.rep_read _ _ _ _ _ (@root._proof_1 z S) _ (@Transfer.Prog.models_push _ _ _ q38 _ S _ _ q96 (@Rep.reidx _ q38 _ S _ q85 q94)) :); have q103 := (@Transfer.Prog.models_push q94.stage
        ((_ : PUnit.{1}) × Type 1) q34 q88 (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty (keys (abc z))) q80 (fun i => ⟨PUnit.unit, Alphabet.Key (letters (q2 (q12.run (q19.run (q27.run
        (q35.run (q49.run (q57.run (q75.run (q77.run (q94.run i)))))))))))⟩) q101 q100 q102 :); have q104 := (Transfer.Prog.rep_readType _ (fun ρ => FiniteEnum.Seq ρ.2) _ _ q103 :); have q105 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q91 _ (fun i => FiniteEnum.Seq (roots (q36 (q49.run (q57.run (q75.run (q77.run (q94.run i)))))))) q96 q104 :); have q106 := (@Transfer.Prog.models_assumeProof q94.stage ((_ : Sigma q5) × Type) (fun ρ =>
        Finite ρ.2) _ (Transfer.Prog.push (Sigma q5) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} q5 q4 Transfer.Prog.empty z.f) q91) (@room._proof_1 z q80) (fun i => ⟨⟨PUnit.unit, q2 (q12.run (q19.run (q27.run
        (q35.run (q49.run (q57.run (q75.run (q77.run (q94.run i)))))))))⟩, FiniteEnum.Seq (roots (q36 (q49.run (q57.run (q75.run (q77.run (q94.run i)))))))⟩) q95 q105 :); have q107 := (@Transfer.Prog.models_push q94.stage (Sigma q97)
        (fun ρ => Finset (Alphabet.Key (letters ρ.1.2))) q88 (Transfer.Prog.push (Sigma q5) q97 (modes z) (Transfer.Prog.push PUnit.{1} q5 q4 Transfer.Prog.empty z.f) v) q80 (fun i => ⟨⟨PUnit.unit, q2 (q12.run (q19.run (q27.run (q35.run
        (q49.run (q57.run (q75.run (q77.run (q94.run i)))))))))⟩, q78 (q94.run i)⟩) q101 q98 q102 :); have q108 := (Transfer.Prog.rep_read _ _ _ _ _ (@shelf._proof_1 z v q80) _ q107 :); have q110 := (@Transfer.Prog.models_push q94.stage
        ({ ρ : (_ : Sigma q5) × Type // Finite ρ.2 }) (fun ρ => ρ.1.2 → Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) (Arr q91 (beds z)) (Transfer.Prog.assumeProof ((_ : Sigma q5) × Type) (fun ρ => Finite ρ.2) (HFinite q91)
        (Transfer.Prog.push (Sigma q5) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} q5 q4 Transfer.Prog.empty z.f) q91) q109) (shelf v q80) (fun i => ⟨⟨⟨PUnit.unit, q2 (q12.run (q19.run (q27.run (q35.run (q49.run
        (q57.run (q75.run (q77.run (q94.run i)))))))))⟩, FiniteEnum.Seq (roots (q36 (q49.run (q57.run (q75.run (q77.run (q94.run i)))))))⟩, q95 i⟩) (fun i => tray (q78 (q94.run i)) (roots (q36 (q49.run (q57.run (q75.run (q77.run
        (q94.run i)))))))) q106 q108 :); have q115 := (fun (q113 : ShelfModel.Sample) => Bed.pi._proof_1 (⟨⟨⟨⟨PUnit.unit, q2 (q12.run (q19.run (q27.run (q35.run (q49.run (q57.run (q75.run (q77.run (q94.run q113)))))))))⟩, FiniteEnum.Seq
        (roots (q36 (q49.run (q57.run (q75.run (q77.run (q94.run q113)))))))⟩, q95 q113⟩, tray (q78 (q94.run q113)) (roots (q36 (q49.run (q57.run (q75.run (q77.run (q94.run q113)))))))⟩) :);
        have q116 := (@Transfer.Prog.models_push q94.stage (Sigma q97) q111 (beds z) (Transfer.Prog.push (Sigma q5) q97 (modes z) (Transfer.Prog.push PUnit.{1} q5 q4 Transfer.Prog.empty z.f) v) q112 (fun i => ⟨⟨PUnit.unit, q2 (q12.run
        (q19.run (q27.run (q35.run (q49.run (q57.run (q75.run (q77.run (q94.run i)))))))))⟩, q78 (q94.run i)⟩) (fun (i : ShelfModel.Sample) => @Slab.pi (Catalog.Slot (Catalog.tokens (q2 (q12.run (q19.run (q27.run (q35.run (q49.run (q57.run
        (q75.run (q77.run (q94.run i)))))))))).C)) (Catalog.Sym (Catalog.tokens (q2 (q12.run (q19.run (q27.run (q35.run (q49.run (q57.run (q75.run (q77.run (q94.run i)))))))))).C)) (FiniteEnum.Seq (roots (q36 (q49.run (q57.run (q75.run
        (q77.run (q94.run i)))))))) (Fintype.ofFinite (FiniteEnum.Seq (roots (q36 (q49.run (q57.run (q75.run (q77.run (q94.run i))))))))) (tray (q78 (q94.run i)) (roots (q36 (q49.run (q57.run (q75.run (q77.run (q94.run i))))))))) q98
        (Transfer.Prog.rep_read _ _ _ _ _ q99 _ q110) :); have q117 := (Transfer.Prog.rep_read _ _ _ _ _ (@rack._proof_1 z v q80) _ q107 :); have q119 := (@Transfer.Prog.models_push q94.stage (Sigma q5) q118 (beds z)
        (Transfer.Prog.push PUnit.{1} q5 q4 Transfer.Prog.empty z.f) q112 (fun i => ⟨PUnit.unit, q2 (q12.run (q19.run (q27.run (q35.run (q49.run (q57.run (q75.run (q77.run (q94.run i)))))))))⟩) (fun (i : ShelfModel.Sample) => @Slab.pi
        (Catalog.Slot (Catalog.tokens (q2 (q12.run (q19.run (q27.run (q35.run (q49.run (q57.run (q75.run (q77.run (q94.run i)))))))))).C)) (Catalog.Sym (Catalog.tokens (q2 (q12.run (q19.run (q27.run (q35.run (q49.run (q57.run (q75.run
        (q77.run (q94.run i)))))))))).C)) (FiniteEnum.Seq (roots (q36 (q49.run (q57.run (q75.run (q77.run (q94.run i)))))))) (Fintype.ofFinite (FiniteEnum.Seq (roots (q36 (q49.run (q57.run (q75.run (q77.run (q94.run i))))))))) (tray (q78
        (q94.run i)) (roots (q36 (q49.run (q57.run (q75.run (q77.run (q94.run i))))))))) q96 (Transfer.Prog.rep_read _ _ _ _ _ q99 _ q110) :); have q120 := (@Transfer.Prog.models_push q94.stage (Sigma q118) (fun ρ => Assign ρ.2)
        (firings q112) (Transfer.Prog.push (Sigma q5) q118 (beds z) (Transfer.Prog.push PUnit.{1} q5 q4 Transfer.Prog.empty z.f) q112) (back v S) (fun (i : ShelfModel.Sample) => @Sigma.mk (Sigma q5) q118 (⟨PUnit.unit, q2 (q12.run (q19.run
        (q27.run (q35.run (q49.run (q57.run (q75.run (q77.run (q94.run i)))))))))⟩) (@Slab.pi (Catalog.Slot (Catalog.tokens (q2 (q12.run (q19.run (q27.run (q35.run (q49.run (q57.run (q75.run (q77.run (q94.run i)))))))))).C)) (Catalog.Sym
        (Catalog.tokens (q2 (q12.run (q19.run (q27.run (q35.run (q49.run (q57.run (q75.run (q77.run (q94.run i)))))))))).C)) (FiniteEnum.Seq (roots (q36 (q49.run (q57.run (q75.run (q77.run (q94.run i)))))))) (Fintype.ofFinite
        (FiniteEnum.Seq (roots (q36 (q49.run (q57.run (q75.run (q77.run (q94.run i))))))))) (tray (q78 (q94.run i)) (roots (q36 (q49.run (q57.run (q75.run (q77.run (q94.run i)))))))))) (fun i => racked (q78 (q94.run i)) (roots (q36 (q49.run
        (q57.run (q75.run (q77.run (q94.run i)))))))) q119 q117 :); have q122 := (Transfer.Prog.models_push _ q121 (modes z) _ v _ (fun i => q78 (q94.run i)) q120 (@Rep.reidx _ _ _ v q78 q79 q94) :);
        have q123 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim (letters ρ.1.1.1.2))) q38 _ S _ (fun i => q36 (q49.run (q57.run (q75.run (q77.run (q94.run i)))))) q122 (@Rep.reidx _ q38 _ S _ q85 q94) :);
        have q124 := (Transfer.Prog.rep_read _ _ _ _ _ (@panel._proof_1 z q112 (back v S) v S) _ q123 :); have q126 := (@Transfer.Prog.models_push q94.stage (Sigma q111) q125 (songs q112 v) (Transfer.Prog.push (Sigma q97) q111 (beds z)
        (Transfer.Prog.push (Sigma q5) q97 (modes z) (Transfer.Prog.push PUnit.{1} q5 q4 Transfer.Prog.empty z.f) v) q112) (panel (back v S) v S) (fun (i : ShelfModel.Sample) => @Sigma.mk (Sigma q97) q111 (⟨⟨PUnit.unit, q2 (q12.run (q19.run
        (q27.run (q35.run (q49.run (q57.run (q75.run (q77.run (q94.run i)))))))))⟩, q78 (q94.run i)⟩) (@Slab.pi (Catalog.Slot (Catalog.tokens (q2 (q12.run (q19.run (q27.run (q35.run (q49.run (q57.run (q75.run (q77.run
        (q94.run i)))))))))).C)) (Catalog.Sym (Catalog.tokens (q2 (q12.run (q19.run (q27.run (q35.run (q49.run (q57.run (q75.run (q77.run (q94.run i)))))))))).C)) (FiniteEnum.Seq (roots (q36 (q49.run (q57.run (q75.run (q77.run
        (q94.run i)))))))) (Fintype.ofFinite (FiniteEnum.Seq (roots (q36 (q49.run (q57.run (q75.run (q77.run (q94.run i))))))))) (tray (q78 (q94.run i)) (roots (q36 (q49.run (q57.run (q75.run (q77.run (q94.run i)))))))))) (fun i =>
        Assign.panel (racked (q78 (q94.run i)) (roots (q36 (q49.run (q57.run (q75.run (q77.run (q94.run i)))))))) (q78 (q94.run i)) (q36 (q49.run (q57.run (q75.run (q77.run (q94.run i))))))) q116 q124 :);
        have q127 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim (letters ρ.1.1.1.2))) q38 _ T _ (fun i => q58 (q75.run (q77.run (q94.run i)))) q122 (@Rep.reidx _ q38 _ T _ (@Rep.reidx _ q38 _ T _
        (@Rep.reidx _ q38 _ T q58 q59 q75) q77) q94) :); have q128 := (Transfer.Prog.rep_read _ _ _ _ _ (@panel._proof_1 z q112 (back v S) v T) _ q127 :); have q130 := (@Transfer.Prog.models_push q94.stage (Sigma q125) q129 (songs q112 v)
        (Transfer.Prog.push (Sigma q111) q125 (songs q112 v) (Transfer.Prog.push (Sigma q97) q111 (beds z) (Transfer.Prog.push (Sigma q5) q97 (modes z) (Transfer.Prog.push PUnit.{1} q5 q4 Transfer.Prog.empty z.f) v) q112) (panel
        (back v S) v S)) (panel (back v S) v T) (fun (i : ShelfModel.Sample) => @Sigma.mk (Sigma q111) q125 (@Sigma.mk (Sigma q97) q111 (⟨⟨PUnit.unit, q2 (q12.run (q19.run (q27.run (q35.run (q49.run (q57.run (q75.run (q77.run
        (q94.run i)))))))))⟩, q78 (q94.run i)⟩) (@Slab.pi (Catalog.Slot (Catalog.tokens (q2 (q12.run (q19.run (q27.run (q35.run (q49.run (q57.run (q75.run (q77.run (q94.run i)))))))))).C)) (Catalog.Sym (Catalog.tokens (q2 (q12.run (q19.run
        (q27.run (q35.run (q49.run (q57.run (q75.run (q77.run (q94.run i)))))))))).C)) (FiniteEnum.Seq (roots (q36 (q49.run (q57.run (q75.run (q77.run (q94.run i)))))))) (Fintype.ofFinite (FiniteEnum.Seq (roots (q36 (q49.run (q57.run
        (q75.run (q77.run (q94.run i))))))))) (tray (q78 (q94.run i)) (roots (q36 (q49.run (q57.run (q75.run (q77.run (q94.run i)))))))))) (Assign.panel (racked (q78 (q94.run i)) (roots (q36 (q49.run (q57.run (q75.run (q77.run
        (q94.run i)))))))) (q78 (q94.run i)) (q36 (q49.run (q57.run (q75.run (q77.run (q94.run i)))))))) (fun i => Assign.panel (racked (q78 (q94.run i)) (roots (q36 (q49.run (q57.run (q75.run (q77.run (q94.run i)))))))) (q78 (q94.run i))
        (q58 (q75.run (q77.run (q94.run i))))) q126 q128 :); have q141 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ (fun i => q51 (q57.run (q75.run (q77.run (q94.run i))))) (@Transfer.Prog.models_empty q94.stage)
        (Rep.reidx q140 q94) :); have q142 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q139) _ q141 :); have q143 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (|d|) _ (fun i => |q51 (q57.run (q75.run (q77.run
        (q94.run i))))|) q98 (Transfer.rep_rewrite _ _ _ q131 _ _ q142) :); have q144 := (Transfer.Prog.rep_read _ _ _ _ _ (@gap._proof_1 z v (|d|)) _ q143 :); have q145 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (gap v |d|) _
        (fun i => DFunLike.coe (δ (q78 (q94.run i))) |q51 (q57.run (q75.run (q77.run (q94.run i))))|) q130 q144 :); have q146 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.1.2 ≤ Test.shift ρ.1.2 ρ.2) _ _ q145 :); have q149 := (fun
        (q147 : ShelfModel.Sample) => q0 _ _ (q50 (q57.run (q75.run (q77.run (q94.run q147))))) _ (q76 (q77.run (q94.run q147))) (q78 (q94.run q147)) (q95 q147) :); (Transfer.doneBase q94.stage _ (Transfer.finish _ _ q146 q149) :) :);
        (Transfer.dischargeProof _ _ _ (id (@room._proof_1 z q80)) _ (Transfer.tr_fact (IsHFinite q91) _ q93) q151 :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) q5 q4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ z.f _ q61 q75))) q153 :) :); (Transfer.dischargeProof _ _ _ hT _ q74 q155 :) :); (Transfer.discharge _ _ q38 _ _
        (Transfer.Prog.rep_readType _ q34 _ _ q56) q156 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q49.stage Type ℝ) q158 :) :); (Transfer.dischargeProof _ _ _ hS _ q48 q160 :) :); (Transfer.discharge _ _ q38 _ _
        (Transfer.Prog.rep_readType _ q34 _ _ q33) q161 :) :); (Transfer.discharge _ _ (exprs a) _ _ q26 q163 :) :); (Transfer.discharge _ _ (sensors a) _ _ (Transfer.Prog.rep_readType _ q18 _ _ q17) q164 :) :);
        (Transfer.discharge _ _ q15 _ _ (Transfer.Prog.rep_readType _ q11 _ _ q10) q166 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q168 :)
      exact Transfer.doneClose _ _ q170); clear a r v close hr d hd x hx h k hp t n S T hS hT; intro capture a r x S hS d T hT v capture)
  subst hS hT
  simp only [Assign.panel_single,Assign.probe,Test.pull_shift,← ping_shift]
  exact Test.pull_mono (ping_mono _ _ (by grind)) _

end Firing

namespace Lab

variable (L : Lab z)

set_option maxHeartbeats 4000000 in
/-- Market laws hold simultaneously, including integrated hot (linear inequalities). -/
def market : Market (stock z) where
  cost := L.cost
  legalCost := L.legal_cost
  cost_empty := by unfold cost; simp [Firing.empty,Method.zero]
  mono hh l := L.mono (hh.down l) hh fun _ => Firing.mono _ _ hh l
  null := by
    intro g hg a r hr d md
    apply L.compare (hg.sup (Budget.see_ok hr md ((stock z).good_zero))) hg
    (suffices q0 : ∀ (capture : Frame) {g : Finset (Alphabet.Claim (letters capture))} {a : (letters capture).Target} {r : (letters capture).Sensor a} {d : ℝ} (v : Option capture.K.V) (x : Slab (Catalog.Sym (Catalog.tokens capture.C)))
       (p : Assign x), Assign.panel p v (g ∪ {{ target := a, sensor := r, offset := d, expr := 0 }}) ≤ Assign.panel p v g from (by
        set_option backward.isDefEq.respectTransparency false in
        let q8 := claims (abc z)
        let q14 := HFinset q8
        let q51 : (Guard (abc z)) := {see r d 0}
        let q52 := g ⊔ q51
        have q96 := fun (q1 : ShelfModel.Stage) => have q94 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q2 i))
          (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q6 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q8 _ (fun i =>
          Alphabet.Claim (letters (q2 i))) (@Transfer.Prog.models_empty q1) q7 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q9 :); have q93 := (fun (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → Finset
          (Alphabet.Claim (letters (q2 (q11.run i))))) (q13 : Rep q11.stage g q12) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q2 (q11.run i)))
          (@Transfer.Prog.models_empty q11.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q11.stage)
          (@Rep.reidx q1 _ _ z.f q2 q3 q11))) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.Target) _ _ q15 :); have q91 := (fun (q17 : Reidx q11.stage) (q18 : (i : ShelfModel.Sample) → (letters (q2 (q11.run
          (q17.run i)))).Target) (q19 : Rep q17.stage a q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q11.run (q17.run i))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx
          (Rep.reidx q3 q11) q17) :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q2 (q11.run
          (q17.run i)))) (@Transfer.Prog.models_empty q17.stage) q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) (targets (abc z)) _ a _ q18 q22 q19 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2.Sensor ρ.2) _ _ q23 :); have q90 := (fun (q25 : Reidx q17.stage) (q26 : (i : ShelfModel.Sample) → (letters (q2 (q11.run (q17.run (q25.run i))))).Sensor (q18 (q25.run i))) (q27 : Rep q25.stage r q26) => have q88 := (fun
          (q28 : ShelfModel.Sample → ℝ) (q29 : Rep q25.stage d q28) => have q82 := (fun (q30 : Mode z) (q31 : Reidx q25.stage) (q32 : (i : ShelfModel.Sample) → Option (q2 (q11.run (q17.run (q25.run (q31.run i))))).K.V)
          (q33 : Rep q31.stage q30 q32) => have q34 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q11) q17) q25) q31 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q11.run (q17.run
          (q25.run (q31.run i))))) (@Transfer.Prog.models_empty q31.stage) q34 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) _ _ q35 :); have q80 := (fun (q37 : Bed z)
          (q38 : Reidx q31.stage) (q39 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q2 (q11.run (q17.run (q25.run (q31.run (q38.run i)))))).C))) (q40 : Rep q38.stage q37 q39) => have q41 := (Transfer.Prog.models_push _
          (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q11.run (q17.run (q25.run (q31.run (q38.run i)))))) (@Transfer.Prog.models_empty q38.stage) (@Rep.reidx _ _ _ z.f _ q34 q38) :); have q42 := (Transfer.Prog.models_push _
          (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) _ q37 _ q39 q41 q40 :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => Assign ρ.2) _ _ q42 :); have q57 := (Rep.reidx (@Rep.reidx _ q14 _ g _
          (@Rep.reidx _ q14 _ g _ (@Rep.reidx _ q14 _ g q12 q13 q17) q25) q31) q38 :); have q78 := (fun (q44 : Firing q37) (q45 : Reidx q38.stage) (q46 : (i : ShelfModel.Sample) → Assign (q39 (q45.run i))) (q47 : Rep q45.stage q44 q46) =>
          have q48 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q11.run (q17.run (q25.run (q31.run (q38.run (q45.run i))))))) (@Transfer.Prog.models_empty q45.stage) (@Rep.reidx _ _ _ z.f _
          (@Rep.reidx _ _ _ z.f _ q34 q38) q45) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ q30 _ (fun i => q32 (q38.run (q45.run i))) q48 (Rep.reidx (@Rep.reidx _ _ _ q30 q32 q33 q38) q45) :);
          have q50 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z) _ q37 _ (fun i => q39 (q45.run i)) q49 (@Rep.reidx _ _ _ q37 q39 q40 q45) :); have q53 := (Transfer.Prog.models_push _
          (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) _ q37 _ (fun i => q39 (q45.run i)) q48 (@Rep.reidx _ _ _ q37 q39 q40 q45) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Assign ρ.2)
          (firings q37) _ q44 _ q46 q53 q47 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.1.2.K.V) (modes z) _ q30 _ (fun i => q32 (q38.run (q45.run i))) q54 (Rep.reidx (@Rep.reidx _ _ _ q30 q32 q33 q38) q45) :);
          have q56 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q8 _ (fun i => Alphabet.Claim (letters (q2 (q11.run (q17.run (q25.run (q31.run (q38.run (q45.run i)))))))))
          (@Transfer.Prog.models_empty q45.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q45.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _
          (abc._proof_1 z) _ q48))) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q14 _ g _ (fun i => q12 (q17.run (q25.run (q31.run (q38.run (q45.run i)))))) q56 (Rep.reidx q57 q45) :); have q59 := (Rep.reidx
          (@Rep.reidx _ _ _ a _ (@Rep.reidx _ _ _ a _ (@Rep.reidx _ _ _ a q18 q19 q25) q31) q38) q45 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q2 (q11.run (q17.run
          (q25.run (q31.run (q38.run (q45.run i)))))))) (@Transfer.Prog.models_empty q45.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _ q48) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Target) (targets
          (abc z)) _ a _ (fun i => q18 (q25.run (q31.run (q38.run (q45.run i))))) q60 q59 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2.Sensor ρ.2) (sensors a) _ r _ (fun i => q26 (q31.run (q38.run (q45.run i)))) q61
          (@Rep.reidx _ _ _ r _ (@Rep.reidx _ _ _ r _ (@Rep.reidx _ _ _ r q26 q27 q31) q38) q45) :); have q63 := (Rep.reidx (Rep.reidx (Rep.reidx q29 q31) q38) q45 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _
          (fun i => q28 (q31.run (q38.run (q45.run i)))) q62 q63 :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _ (@instZeroExpr._proof_1 (abc z) a) _ q61 :); have q66 := (Transfer.Prog.models_push _ (fun ρ =>
          Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) (exprs a) _ 0 _ (fun i => 0) q64 q65 :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (@see._proof_1 (abc z) a r d 0) _ q66 :); have q68 := (@Transfer.Prog.models_push q45.stage
          ((_ : PUnit.{1}) × Type 1) (fun ρ => ρ.2) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty q8) (see r d 0) (fun i => ⟨PUnit.unit, Alphabet.Claim (letters (q2 (q11.run (q17.run
          (q25.run (q31.run (q38.run (q45.run i))))))))⟩) (fun i => { target := q18 (q25.run (q31.run (q38.run (q45.run i)))), sensor := q26 (q31.run (q38.run (q45.run i))), offset := q28 (q31.run (q38.run
                                                                        (q45.run i))), expr := 0 }) q56 q67 :); have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instSingletonEl._proof_1 q8 (see r d 0)) _ q68 :);
          have q70 := (@Transfer.Prog.models_push q45.stage ((ρ : (_ : PUnit.{1}) × Type 1) × Finset ρ.2) (fun ρ => Finset ρ.1.2) q14 (Transfer.Prog.push ((_ : PUnit.{1}) × Type 1) (fun ρ => Finset ρ.2) q14
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty q8) g) q51 (fun i => ⟨⟨PUnit.unit, Alphabet.Claim (letters (q2 (q11.run (q17.run (q25.run (q31.run (q38.run (q45.run i))))))))⟩, q12
          (q17.run (q25.run (q31.run (q38.run (q45.run i)))))⟩) (fun i => {{ target := q18 (q25.run (q31.run (q38.run (q45.run i)))), sensor := q26 (q31.run (q38.run (q45.run i))), offset := q28 (q31.run (q38.run
                                                                               (q45.run i))), expr := 0 }}) q58 q69 :); have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instUnionEl._proof_1 q8 g q51) _ q70 :);
          have q72 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim (letters ρ.1.1.1.2))) q14 _ q52 _ (fun i => q12 (q17.run (q25.run (q31.run (q38.run
          (q45.run i))))) ∪ {{ target := q18 (q25.run (q31.run (q38.run (q45.run i)))), sensor := q26 (q31.run (q38.run (q45.run i))), offset := q28 (q31.run (q38.run (q45.run i))), expr := 0 }}) q55 q71 :);
          have q73 := (Transfer.Prog.rep_read _ _ _ _ _ (@Firing.panel._proof_1 z q37 q44 q30 q52) _ q72 :); have q74 := (@Transfer.Prog.models_push ((q45.stage : ShelfModel.Stage) :)
          ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (((fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) : ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym
          (Catalog.tokens ρ.1.2.C)) → Type 1)) :) (((songs q37 q30) : Obj) :) (((Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z) (Transfer.Prog.push
          ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q30) q37) : (Transfer.Prog.Env
          ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))))) :) (((Firing.panel q44 q30 q52) : (Song q37 q30)) :) (((fun i => ⟨⟨⟨PUnit.unit, q2 (q11.run (q17.run (q25.run (q31.run (q38.run
          (q45.run i))))))⟩, q32 (q38.run (q45.run i))⟩, q39 (q45.run i)⟩) : (ShelfModel.Sample → (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C)))) :) (((fun i => Assign.panel (q46 i) (q32
          (q38.run (q45.run i))) (q12 (q17.run (q25.run (q31.run (q38.run (q45.run i))))) ∪ {{ target := q18 (q25.run (q31.run (q38.run (q45.run i)))), sensor := q26 (q31.run (q38.run (q45.run i))), offset := q28 (q31.run (q38.run
                                                                                                 (q45.run i))), expr := 0 }})) : ((i : ShelfModel.Sample) → Test (Clock.ports (q2 (q11.run (q17.run (q25.run (q31.run (q38.run
          (q45.run i))))))).K (q32 (q38.run (q45.run i)))) (q39 (q45.run i)).A)) :) q50 q73 :); have q75 := (Transfer.Prog.rep_read _ _ _ _ _ (@Firing.panel._proof_1 z q37 q44 q30 g) _ (@Transfer.Prog.models_push _ _ _ q14 _ g _ _ q55
          (Rep.reidx q57 q45)) :); have q76 := (@Transfer.Prog.models_push q45.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A)
          (fun ρ => Test (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A) (songs q37 q30) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Test
          (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (songs q37 q30) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z) (Transfer.Prog.push
          ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q30) q37) (Firing.panel q44 q30 q52)) (Firing.panel q44 q30 g) (fun i =>
          ⟨⟨⟨⟨PUnit.unit, q2 (q11.run (q17.run (q25.run (q31.run (q38.run (q45.run i))))))⟩, q32 (q38.run (q45.run i))⟩, q39 (q45.run i)⟩, Assign.panel (q46 i) (q32 (q38.run (q45.run i))) (q12 (q17.run (q25.run (q31.run (q38.run
          (q45.run i))))) ∪ {{ target := q18 (q25.run (q31.run (q38.run (q45.run i)))), sensor := q26 (q31.run (q38.run (q45.run i))), offset := q28 (q31.run (q38.run (q45.run i))), expr := 0 }})⟩) (fun i => Assign.panel (q46 i) (q32
          (q38.run (q45.run i))) (q12 (q17.run (q25.run (q31.run (q38.run (q45.run i))))))) q74 q75 :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q76 :) :); (@Transfer.tr_all q38.stage (firings q37) (fun i => Assign (q39 i))
          (fun p => Firing.panel p q30 q52 ≤ Firing.panel p q30 g) (fun i p => Assign.panel p (q32 (q38.run i)) (q12 (q17.run (q25.run (q31.run
          (q38.run i)))) ∪ {{ target := q18 (q25.run (q31.run (q38.run i))), sensor := q26 (q31.run (q38.run i)), offset := q28 (q31.run (q38.run i)), expr := 0 }}) ≤ Assign.panel p (q32 (q38.run i)) (q12 (q17.run (q25.run (q31.run
          (q38.run i)))))) q43 q78 :) :); (Transfer.tr_all (beds z) _ (fun x => ∀ (p : Firing x), Firing.panel p q30 q52 ≤ Firing.panel p q30 g) (fun i x => ∀ (p : Assign x), Assign.panel p (q32 i) (q12 (q17.run (q25.run
          (q31.run i))) ∪ {{ target := q18 (q25.run (q31.run i)), sensor := q26 (q31.run i), offset := q28 (q31.run i), expr := 0 }}) ≤ Assign.panel p (q32 i) (q12 (q17.run (q25.run (q31.run i))))) q36 q80 :) :);
          have q83 := (Transfer.tr_all (modes z) _ (fun v => ∀ (x : Bed z) (p : Firing x), Firing.panel p v q52 ≤ Firing.panel p v g) (fun i v => ∀ (x : Slab (Catalog.Sym (Catalog.tokens (q2 (q11.run (q17.run (q25.run i)))).C)))
          (p : Assign x), Assign.panel p v (q12 (q17.run (q25.run i)) ∪ {{ target := q18 (q25.run i), sensor := q26 i, offset := q28 i, expr := 0 }}) ≤ Assign.panel p v (q12 (q17.run (q25.run i)))) (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx q3 q11) q17) q25))) q82 :); have q86 := (fun (q84 : ShelfModel.Sample) => @q0 (q2 (q11.run
          (q17.run (q25.run q84)))) (q12 (q17.run (q25.run q84))) (q18 (q25.run q84)) (q26 q84) (q28 q84) :); (Transfer.doneBase q25.stage _ (Transfer.finish _ _ q83 q86) :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q25.stage Type ℝ) q88 :) :); (Transfer.discharge _ _ (sensors a) _ _ q24 q90 :) :); (Transfer.discharge _ _ (targets (abc z)) _ _ q16 q91 :) :); (Transfer.discharge _ _ q14 _ _ q10 q93 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q94 :)
        exact Transfer.doneClose _ _ q96); clear g hg a r hr d md; intro capture g a r d)
    intro v x p; apply Assign.add_claim
    unfold Assign.probe; simp
    exact Test.pull_const ..
  diff := by
    intro g hg a r d x y i j
    obtain ⟨hr,md,hx⟩ := ((stock z).safe_see ..).mp (hg.2 _ i)
    obtain ⟨_,_,hy⟩ := ((stock z).safe_see ..).mp (hg.2 _ j)
    apply L.compare (hg.sup (Budget.see_ok hr md (hx.sub hy))) hg
    (suffices q0 : ∀ (capture : Frame), ∀ {x21 : (letters capture).Target}, ∀ {x22 : (letters capture).Sensor x21}, (SensorOk x22) → ∀ {x24 : Finset (Alphabet.Claim
       (letters capture))}, ∀ {x25 : ℝ}, ∀ {x26 : Alphabet.Expr (letters capture) x21}, ({ target := x21, sensor := x22, offset := x25, expr := x26 } ∈ x24) → ∀ {x28 : Alphabet.Expr (letters capture) x21}, ({ target := x21, sensor := x22, offset := x25, expr := x28 } ∈ x24) → ∀ (v : Option capture.K.V), ∀ (x31 : Slab
       (Catalog.Sym (Catalog.tokens capture.C))), ∀ (p : Assign x31), @LE.le (Test (Clock.ports capture.K v) x31.A) _ (@Assign.panel capture x31 p v (@Union.union (Finset (Alphabet.Claim (letters capture))) _ x24 (@singleton (Alphabet.Claim
       (letters capture)) (Finset (Alphabet.Claim (letters capture))) _ (@Alphabet.Claim.mk (letters capture) x21 x22 x25 (@HSub.hSub (Alphabet.Expr (letters capture) x21) (Alphabet.Expr (letters capture) x21) (Alphabet.Expr
       (letters capture) x21) (@instHSub (Alphabet.Expr (letters capture) x21) (@DFinsupp.instSub (Alphabet.Key (letters capture)) (fun k => (letters capture).Coef k.tag x21) (fun i =>
       ((letters capture).group i.tag x21).toAddGroup))) x26 x28))))) (Assign.panel p v x24) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := fixed Frame
        let q5 := fun (ρ : PUnit.{1}) => Frame
        let q8 := fun (ρ : PUnit.{1}) => Alphabet
        let q9 := fixed Alphabet
        let q11 := fun (ρ : Sigma q8) => ρ.2.Target
        let q15 := targets (abc z)
        let q18 := fun (ρ : Sigma q11) => ρ.1.2.Sensor ρ.2
        let q23 := fun (ρ : Sigma q5) => (letters ρ.2).Target
        let q30 := fun (ρ : Sigma q8) => Alphabet.Claim ρ.2
        let q31 := claims (abc z)
        let q33 := fun (ρ : (_ : PUnit.{1}) × Type 1) => Finset ρ.2
        let q37 := HFinset q31
        let q43 := fun (ρ : Sigma q11) => Alphabet.Expr ρ.1.2 ρ.2
        let q47 := exprs a
        let q56 := fun (ρ : (_ : Sigma q18) × ℝ) => Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2
        let q91 := fun (ρ : Sigma q5) => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))
        let q104 := fun (ρ : (ρ : Sigma q5) × Option ρ.2.K.V) => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))
        let q106 := see r d (x - y)
        let q107 : (Guard (abc z)) := {q106}
        let q108 := g ⊔ q107
        let q135 := fun (ρ : Sigma q104) => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A
        let q138 := fun (ρ : Sigma q135) => Test (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A
        have q170 := fun (q1 : ShelfModel.Stage) => have q168 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q6 := (Transfer.Prog.models_push _ q5 q4 _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q6 :); have q10 := (Transfer.Prog.models_push _ q8 q9 _ (abc z) _ (fun i => letters (q2 i)) (@Transfer.Prog.models_empty q1) q7 :); have q166 := (fun (q12 : Reidx q1)
          (q13 : (i : ShelfModel.Sample) → (letters (q2 (q12.run i))).Target) (q14 : Rep q12.stage a q13) => have q16 := (Transfer.Prog.models_push _ q8 q9 _ (abc z) _ (fun i => letters (q2 (q12.run i)))
          (@Transfer.Prog.models_empty q12.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q9 (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) q5 q4 _ z.f _ _ (@Transfer.Prog.models_empty q12.stage)
          (@Rep.reidx q1 q4 _ z.f q2 q3 q12))) :); have q17 := (Transfer.Prog.models_push _ q11 q15 _ a _ q13 q16 q14 :); have q164 := (fun (q19 : Reidx q12.stage) (q20 : (i : ShelfModel.Sample) → (letters (q2 (q12.run (q19.run i)))).Sensor
          (q13 (q19.run i))) (q21 : Rep q19.stage r q20) => have q22 := (Transfer.Prog.models_push _ q5 q4 _ z.f _ (fun i => q2 (q12.run (q19.run i))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx q3 q12) q19) :);
          have q24 := (Transfer.Prog.models_push _ q23 q15 _ a _ (fun i => q13 (q19.run i)) q22 (Rep.reidx q14 q19) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => (letters ρ.1.2).Sensor ρ.2) (sensors a) _ r _ q20 q24 q21 :);
          have q26 := (Transfer.Prog.tr_readProp _ (fun ρ => SensorOk ρ.2) _ _ q25 :); have q162 := (fun (q27 : Reidx q19.stage) (q28 : ∀ (i : ShelfModel.Sample), SensorOk (q20 (q27.run i))) =>
          have q29 := (Transfer.Prog.models_push _ q8 q9 _ (abc z) _ (fun i => letters (q2 (q12.run (q19.run (q27.run i))))) (@Transfer.Prog.models_empty q27.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q9 (abc._proof_1 z) _
          (@Transfer.Prog.models_push _ (PUnit.{1}) q5 q4 _ z.f _ _ (@Transfer.Prog.models_empty q27.stage) (@Rep.reidx _ q4 _ z.f _ (Rep.reidx (Rep.reidx q3 q12) q19) q27))) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type 1)
          (GermKit.U.standard (Type 1)) _ q31 _ (fun i => Alphabet.Claim (letters (q2 (q12.run (q19.run (q27.run i)))))) (@Transfer.Prog.models_empty q27.stage) (Transfer.Prog.rep_readType _ q30 _ _ q29) :); have q160 := (fun
          (q34 : Reidx q27.stage) (q35 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (letters (q2 (q12.run (q19.run (q27.run (q34.run i)))))))) (q36 : Rep q34.stage g q35) => have q40 := (Transfer.Prog.rep_read _ _ _ _ _
          (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) q5 q4 _ z.f _ _ (@Transfer.Prog.models_empty q34.stage) (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ (Rep.reidx (Rep.reidx q3 q12) q19) q27) q34)) :);
          have q41 := (Transfer.Prog.models_push _ q8 q9 _ (abc z) _ (fun i => letters (q2 (q12.run (q19.run (q27.run (q34.run i)))))) (@Transfer.Prog.models_empty q34.stage) q40 :); have q42 := (Transfer.Prog.models_push _ q11 q15 _ a _
          (fun i => q13 (q19.run (q27.run (q34.run i)))) q41 (@Rep.reidx _ q15 _ a _ (@Rep.reidx _ q15 _ a _ (Rep.reidx q14 q19) q27) q34) :); have q158 := (fun (q38 : ShelfModel.Sample → ℝ) (q39 : Rep q34.stage d q38) => have q156 := (fun
          (q44 : Reidx q34.stage) (q45 : (i : ShelfModel.Sample) → Alphabet.Expr (letters (q2 (q12.run (q19.run (q27.run (q34.run (q44.run i))))))) (q13 (q19.run (q27.run (q34.run (q44.run i)))))) (q46 : Rep q44.stage x q45) =>
          have q48 := (Transfer.Prog.models_push _ q5 q4 _ z.f _ (fun i => q2 (q12.run (q19.run (q27.run (q34.run (q44.run i)))))) (@Transfer.Prog.models_empty q44.stage) (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _
          (@Rep.reidx _ q4 _ z.f _ (Rep.reidx (Rep.reidx q3 q12) q19) q27) q34) q44) :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q48 :); have q50 := (Transfer.Prog.models_push _ q8 q9 _ (abc z) _ (fun i => letters
          (q2 (q12.run (q19.run (q27.run (q34.run (q44.run i))))))) (@Transfer.Prog.models_empty q44.stage) q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q31 _ (fun i => Alphabet.Claim
          (letters (q2 (q12.run (q19.run (q27.run (q34.run (q44.run i)))))))) (@Transfer.Prog.models_empty q44.stage) (Transfer.Prog.rep_readType _ q30 _ _ q50) :); have q52 := (Transfer.Prog.models_push _ q33 q37 _ g _ (fun i => q35
          (q44.run i)) q51 (@Rep.reidx _ q37 _ g q35 q36 q44) :); have q53 := (Transfer.Prog.models_push _ q11 q15 _ a _ (fun i => q13 (q19.run (q27.run (q34.run (q44.run i))))) q50 (@Rep.reidx _ q15 _ a _ (@Rep.reidx _ q15 _ a _
          (@Rep.reidx _ q15 _ a _ (Rep.reidx q14 q19) q27) q34) q44) :); have q54 := (Transfer.Prog.models_push _ q18 (sensors a) _ r _ (fun i => q20 (q27.run (q34.run (q44.run i)))) q53 (@Rep.reidx _ _ _ r _ (@Rep.reidx _ _ _ r _
          (@Rep.reidx _ _ _ r q20 q21 q27) q34) q44) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ (fun i => q38 (q44.run i)) q54 (Rep.reidx q39 q44) :);
          have q57 := (Transfer.Prog.models_push _ q56 q47 _ x _ q45 q55 q46 :); have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (@see._proof_1 (abc z) a r d x) _ q57 :); have q59 := (@Transfer.Prog.models_push q44.stage (Sigma q33) (fun ρ =>
          ρ.1.2) q31 (Transfer.Prog.push ((_ : PUnit.{1}) × Type 1) q33 q37 (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty q31) g) (see r d x) (fun i => ⟨⟨PUnit.unit, Alphabet.Claim
          (letters (q2 (q12.run (q19.run (q27.run (q34.run (q44.run i)))))))⟩, q35 (q44.run i)⟩) (fun i =>
          { target := q13 (q19.run (q27.run (q34.run (q44.run i)))), sensor := q20 (q27.run (q34.run (q44.run i))), offset := q38 (q44.run i), expr := q45 i }) q52 q58 :); have q60 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.2 ∈ ρ.1.2) _ _ q59 :); have q155 := (fun (q61 : Reidx q44.stage)
          (q62 : (∀ (i : ShelfModel.Sample), { target := q13 (q19.run (q27.run (q34.run (q44.run (q61.run i))))), sensor := q20 (q27.run (q34.run (q44.run (q61.run i)))), offset := q38 (q44.run (q61.run i)), expr := q45 (q61.run i) } ∈ q35
          (q44.run (q61.run i)) :)) => have q63 := (Rep.reidx (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ (Rep.reidx (Rep.reidx q3 q12) q19) q27) q34) q44) q61 :);
          have q64 := (Transfer.Prog.models_push _ q5 q4 _ z.f _ (fun i => q2 (q12.run (q19.run (q27.run (q34.run (q44.run (q61.run i))))))) (@Transfer.Prog.models_empty q61.stage) q63 :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _
          (abc._proof_1 z) _ q64 :); have q66 := (Transfer.Prog.models_push _ q8 q9 _ (abc z) _ (fun i => letters (q2 (q12.run (q19.run (q27.run (q34.run (q44.run (q61.run i)))))))) (@Transfer.Prog.models_empty q61.stage) q65 :);
          have q67 := (Rep.reidx (@Rep.reidx _ q15 _ a _ (@Rep.reidx _ q15 _ a _ (@Rep.reidx _ q15 _ a _ (Rep.reidx q14 q19) q27) q34) q44) q61 :); have q68 := (Transfer.Prog.models_push _ q11 q15 _ a _ (fun i => q13 (q19.run (q27.run
          (q34.run (q44.run (q61.run i)))))) q66 q67 :); have q75 := (Rep.reidx (@Rep.reidx _ _ _ r _ (@Rep.reidx _ _ _ r _ (@Rep.reidx _ _ _ r q20 q21 q27) q34) q44) q61 :); have q153 := (fun (q69 : Reidx q61.stage)
          (q70 : (i : ShelfModel.Sample) → Alphabet.Expr (letters (q2 (q12.run (q19.run (q27.run (q34.run (q44.run (q61.run (q69.run i))))))))) (q13 (q19.run (q27.run (q34.run (q44.run (q61.run (q69.run i))))))))
          (q71 : Rep q69.stage y q70) => have q72 := (Transfer.Prog.models_push _ q8 q9 _ (abc z) _ (fun i => letters (q2 (q12.run (q19.run (q27.run (q34.run (q44.run (q61.run (q69.run i))))))))) (@Transfer.Prog.models_empty q69.stage)
          (@Transfer.Prog.rep_read _ _ _ _ _ q9 (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) q5 q4 _ z.f _ _ (@Transfer.Prog.models_empty q69.stage) (@Rep.reidx _ q4 _ z.f _ q63 q69))) :);
          have q73 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q31 _ (fun i => Alphabet.Claim (letters (q2 (q12.run (q19.run (q27.run (q34.run (q44.run (q61.run (q69.run i))))))))))
          (@Transfer.Prog.models_empty q69.stage) (Transfer.Prog.rep_readType _ q30 _ _ q72) :); have q74 := (Transfer.Prog.models_push _ q33 q37 _ g _ (fun i => q35 (q44.run (q61.run (q69.run i)))) q73 (@Rep.reidx _ q37 _ g _
          (@Rep.reidx _ q37 _ g _ (@Rep.reidx _ q37 _ g q35 q36 q44) q61) q69) :); have q76 := (Transfer.Prog.models_push _ q18 (sensors a) _ r _ (fun i => q20 (q27.run (q34.run (q44.run (q61.run (q69.run i))))))
          (@Transfer.Prog.models_push _ _ q11 q15 _ a _ _ q72 (@Rep.reidx _ q15 _ a _ q67 q69)) (Rep.reidx q75 q69) :); have q77 := (Rep.reidx (Rep.reidx (Rep.reidx q39 q44) q61) q69 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
          (fixed ℝ) _ d _ (fun i => q38 (q44.run (q61.run (q69.run i)))) q76 q77 :); have q79 := (Transfer.Prog.models_push _ q56 q47 _ y _ q70 q78 q71 :); have q80 := (Transfer.Prog.rep_read _ _ _ _ _ (@see._proof_1
          (abc z) a r d y) _ q79 :); have q81 := (@Transfer.Prog.models_push q69.stage (Sigma q33) (fun ρ => ρ.1.2) q31 (Transfer.Prog.push ((_ : PUnit.{1}) × Type 1) q33 q37 (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1)
          (GermKit.U.standard (Type 1)) Transfer.Prog.empty q31) g) (see r d y) (fun i => ⟨⟨PUnit.unit, Alphabet.Claim (letters (q2 (q12.run (q19.run (q27.run (q34.run (q44.run (q61.run (q69.run i)))))))))⟩, q35 (q44.run (q61.run
          (q69.run i)))⟩) (fun i => { target := q13 (q19.run (q27.run (q34.run (q44.run (q61.run (q69.run i)))))), sensor := q20 (q27.run (q34.run (q44.run (q61.run (q69.run i))))), offset := q38 (q44.run (q61.run
                                        (q69.run i))), expr := q70 i }) q74 q80 :); have q82 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q81 :); have q152 := (fun (q83 : Reidx q69.stage)
          (q84 : (∀ (i : ShelfModel.Sample), { target := q13 (q19.run (q27.run (q34.run (q44.run (q61.run (q69.run (q83.run i))))))), sensor := q20 (q27.run (q34.run (q44.run (q61.run (q69.run (q83.run i)))))), offset := q38 (q44.run
                                                 (q61.run (q69.run (q83.run i)))), expr := q70 (q83.run i) } ∈ q35 (q44.run (q61.run (q69.run (q83.run i)))) :)) => have q85 := (Transfer.Prog.rep_readType _ (fun ρ => Option ρ.2.K.V) _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) q5 q4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ q63 q69) q83)) :); have q113 := (Rep.reidx (@Rep.reidx _ q37 _ g _ (@Rep.reidx _ q37 _ g _
          (@Rep.reidx _ q37 _ g q35 q36 q44) q61) q69) q83 :); have q145 := (fun (q86 : Mode z) (q87 : Reidx q83.stage) (q88 : (i : ShelfModel.Sample) → Option (q2 (q12.run (q19.run (q27.run (q34.run (q44.run (q61.run (q69.run (q83.run
          (q87.run i)))))))))).K.V) (q89 : Rep q87.stage q86 q88) => have q90 := (Transfer.Prog.models_push _ q5 q4 _ z.f _ (fun i => q2 (q12.run (q19.run (q27.run (q34.run (q44.run (q61.run (q69.run (q83.run (q87.run i))))))))))
          (@Transfer.Prog.models_empty q87.stage) (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ q63 q69) q83) q87) :); have q122 := (Rep.reidx (@Rep.reidx _ q47 _ x _ (@Rep.reidx _ q47 _ x _
          (@Rep.reidx _ q47 _ x q45 q46 q61) q69) q83) q87 :); have q143 := (fun (q92 : Bed z) (q93 : Reidx q87.stage) (q94 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q2 (q12.run (q19.run (q27.run (q34.run (q44.run
          (q61.run (q69.run (q83.run (q87.run (q93.run i))))))))))).C))) (q95 : Rep q93.stage q92 q94) => have q96 := (Rep.reidx (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ q63 q69) q83) q87) q93 :);
          have q97 := (Transfer.Prog.models_push _ q5 q4 _ z.f _ (fun i => q2 (q12.run (q19.run (q27.run (q34.run (q44.run (q61.run (q69.run (q83.run (q87.run (q93.run i))))))))))) (@Transfer.Prog.models_empty q93.stage) q96 :);
          have q98 := (Transfer.Prog.models_push _ q91 (beds z) _ q92 _ q94 q97 q95 :); have q99 := (Transfer.Prog.rep_readType _ (fun ρ => Assign ρ.2) _ _ q98 :); have q116 := (Rep.reidx (@Rep.reidx _ q15 _ a _ (@Rep.reidx _ q15 _ a _
          (@Rep.reidx _ q15 _ a _ q67 q69) q83) q87) q93 :); have q141 := (fun (q100 : Firing q92) (q101 : Reidx q93.stage) (q102 : (i : ShelfModel.Sample) → Assign (q94 (q101.run i))) (q103 : Rep q101.stage q100 q102) =>
          have q105 := (Transfer.Prog.models_push _ q104 (beds z) _ q92 _ (fun i => q94 (q101.run i)) (@Transfer.Prog.models_push _ _ _ _ _ q86 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) q5 q4 _ z.f _ _ (@Transfer.Prog.models_empty _)
          (@Rep.reidx _ q4 _ z.f _ q96 q101)) (@Rep.reidx _ _ _ q86 _ (@Rep.reidx _ _ _ q86 q88 q89 q93) q101)) (@Rep.reidx _ _ _ q92 q94 q95 q101) :); have q109 := (Transfer.Prog.models_push _ (fun ρ => Assign ρ.2)
          (firings q92) _ q100 _ q102 (@Transfer.Prog.models_push _ _ q91 _ _ q92 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) q5 q4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ z.f _ q96 q101))
          (@Rep.reidx _ _ _ q92 q94 q95 q101)) q103 :); have q110 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.1.2.K.V) (modes z) _ q86 _ (fun i => q88 (q93.run (q101.run i))) q109 (@Rep.reidx _ _ _ q86 _
          (@Rep.reidx _ _ _ q86 q88 q89 q93) q101) :); have q111 := (Transfer.Prog.models_push _ q8 q9 _ (abc z) _ (fun i => letters (q2 (q12.run (q19.run (q27.run (q34.run (q44.run (q61.run (q69.run (q83.run (q87.run (q93.run
          (q101.run i))))))))))))) (@Transfer.Prog.models_empty q101.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q9 (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) q5 q4 _ z.f _ _ (@Transfer.Prog.models_empty q101.stage)
          (@Rep.reidx _ q4 _ z.f _ q96 q101))) :); have q112 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q31 _ (fun i => Alphabet.Claim (letters (q2 (q12.run (q19.run (q27.run (q34.run (q44.run (q61.run
          (q69.run (q83.run (q87.run (q93.run (q101.run i)))))))))))))) (@Transfer.Prog.models_empty q101.stage) (Transfer.Prog.rep_readType _ q30 _ _ q111) :); have q114 := (Rep.reidx (Rep.reidx (Rep.reidx q113 q87) q93) q101 :);
          have q115 := (Transfer.Prog.models_push _ q33 q37 _ g _ (fun i => q35 (q44.run (q61.run (q69.run (q83.run (q87.run (q93.run (q101.run i)))))))) q112 q114 :); have q117 := (Transfer.Prog.models_push _ q11 q15 _ a _ (fun i => q13
          (q19.run (q27.run (q34.run (q44.run (q61.run (q69.run (q83.run (q87.run (q93.run (q101.run i))))))))))) q111 (Rep.reidx q116 q101) :); have q118 := (Rep.reidx (@Rep.reidx _ _ _ r _ (@Rep.reidx _ _ _ r _ (@Rep.reidx _ _ _ r _
          (Rep.reidx q75 q69) q83) q87) q93) q101 :); have q119 := (Transfer.Prog.models_push _ q18 (sensors a) _ r _ (fun i => q20 (q27.run (q34.run (q44.run (q61.run (q69.run (q83.run (q87.run (q93.run (q101.run i)))))))))) q117 q118 :);
          have q120 := (Rep.reidx (@Rep.reidx _ _ _ d _ (@Rep.reidx _ _ _ d _ (@Rep.reidx _ _ _ d _ q77 q83) q87) q93) q101 :); have q121 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ (fun i => q38 (q44.run (q61.run (q69.run
          (q83.run (q87.run (q93.run (q101.run i)))))))) q119 q120 :); have q123 := (Transfer.Prog.models_push _ q43 q47 _ x _ (fun i => q45 (q61.run (q69.run (q83.run (q87.run (q93.run (q101.run i))))))) q117 (Rep.reidx
          (Rep.reidx q122 q93) q101) :); have q124 := (Rep.reidx (@Rep.reidx _ q47 _ y _ (@Rep.reidx _ q47 _ y _ (@Rep.reidx _ q47 _ y q70 q71 q83) q87) q93) q101 :); have q125 := (Transfer.Prog.models_push _ (fun ρ =>
          Alphabet.Expr ρ.1.1.2 ρ.1.2) q47 _ y _ (fun i => q70 (q83.run (q87.run (q93.run (q101.run i))))) q123 q124 :); have q126 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubExpr._proof_1 (abc z) a x y) _ q125 :);
          have q127 := (Transfer.Prog.models_push _ q56 q47 _ (x - y) _ (fun i => q45 (q61.run (q69.run (q83.run (q87.run (q93.run (q101.run i)))))) - q70 (q83.run (q87.run (q93.run (q101.run i))))) q121 q126 :);
          have q128 := (Transfer.Prog.rep_read _ _ _ _ _ (@see._proof_1 (abc z) a r d (x - y)) _ q127 :); have q129 := (@Transfer.Prog.models_push q101.stage ((_ : PUnit.{1}) × Type 1) (fun ρ => ρ.2) q31
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty q31) q106 (fun i => ⟨PUnit.unit, Alphabet.Claim (letters (q2 (q12.run (q19.run (q27.run (q34.run (q44.run (q61.run (q69.run (q83.run
          (q87.run (q93.run (q101.run i)))))))))))))⟩) (fun i => { target := q13 (q19.run (q27.run (q34.run (q44.run (q61.run (q69.run (q83.run (q87.run (q93.run (q101.run i)))))))))), sensor := q20 (q27.run (q34.run (q44.run (q61.run
                                                                     (q69.run (q83.run (q87.run (q93.run (q101.run i))))))))), offset := q38 (q44.run (q61.run (q69.run (q83.run (q87.run (q93.run (q101.run i))))))), expr := q45 (q61.run
                                                                     (q69.run (q83.run (q87.run (q93.run (q101.run i)))))) - q70 (q83.run (q87.run (q93.run (q101.run i)))) }) q112 q128 :); have q130 := (Transfer.Prog.rep_read _ _ _ _ _
          (@HFinset.instSingletonEl._proof_1 q31 q106) _ q129 :); have q131 := (@Transfer.Prog.models_push q101.stage (Sigma q33) (fun ρ => Finset ρ.1.2) q37 (Transfer.Prog.push ((_ : PUnit.{1}) × Type 1) q33 q37
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty q31) g) q107 (fun i => ⟨⟨PUnit.unit, Alphabet.Claim (letters (q2 (q12.run (q19.run (q27.run (q34.run (q44.run (q61.run (q69.run
          (q83.run (q87.run (q93.run (q101.run i)))))))))))))⟩, q35 (q44.run (q61.run (q69.run (q83.run (q87.run (q93.run (q101.run i)))))))⟩) (fun i =>
          {{ target := q13 (q19.run (q27.run (q34.run (q44.run (q61.run (q69.run (q83.run (q87.run (q93.run (q101.run i)))))))))), sensor := q20 (q27.run (q34.run (q44.run (q61.run (q69.run (q83.run (q87.run (q93.run
               (q101.run i))))))))), offset := q38 (q44.run (q61.run (q69.run (q83.run (q87.run (q93.run (q101.run i))))))), expr := q45 (q61.run (q69.run (q83.run (q87.run (q93.run (q101.run i)))))) - q70 (q83.run (q87.run (q93.run
          (q101.run i)))) }}) q115 q130 :); have q132 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instUnionEl._proof_1 q31 g q107) _ q131 :); have q133 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim
          (letters ρ.1.1.1.2))) q37 _ q108 _ (fun i => q35 (q44.run (q61.run (q69.run (q83.run (q87.run (q93.run
          (q101.run i))))))) ∪ {{ target := q13 (q19.run (q27.run (q34.run (q44.run (q61.run (q69.run (q83.run (q87.run (q93.run (q101.run i)))))))))), sensor := q20 (q27.run (q34.run (q44.run (q61.run (q69.run (q83.run (q87.run (q93.run
                                    (q101.run i))))))))), offset := q38 (q44.run (q61.run (q69.run (q83.run (q87.run (q93.run (q101.run i))))))), expr := q45 (q61.run (q69.run (q83.run (q87.run (q93.run (q101.run i)))))) - q70 (q83.run
          (q87.run (q93.run (q101.run i)))) }}) q110 q132 :); have q134 := (Transfer.Prog.rep_read _ _ _ _ _ (@Firing.panel._proof_1 z q92 q100 q86 q108) _ q133 :); have q136 := (@Transfer.Prog.models_push
          ((q101.stage : ShelfModel.Stage) :) (Sigma q104) ((q135 : (Sigma q104 → Type 1)) :) (((songs q92 q86) : Obj) :) (((Transfer.Prog.push ((ρ : Sigma q5) × Option ρ.2.K.V) q104 (beds z) (Transfer.Prog.push (Sigma q5) (fun ρ =>
          Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} q5 q4 Transfer.Prog.empty z.f) q86) q92) : (Transfer.Prog.Env (Sigma q104))) :) (((Firing.panel q100 q86 q108) : (Song q92 q86)) :) (((fun i => ⟨⟨⟨PUnit.unit, q2 (q12.run
          (q19.run (q27.run (q34.run (q44.run (q61.run (q69.run (q83.run (q87.run (q93.run (q101.run i)))))))))))⟩, q88 (q93.run (q101.run i))⟩, q94 (q101.run i)⟩) : (ShelfModel.Sample → Sigma q104)) :) (((fun i => Assign.panel (q102 i)
          (q88 (q93.run (q101.run i))) (q35 (q44.run (q61.run (q69.run (q83.run (q87.run (q93.run
          (q101.run i))))))) ∪ {{ target := q13 (q19.run (q27.run (q34.run (q44.run (q61.run (q69.run (q83.run (q87.run (q93.run (q101.run i)))))))))), sensor := q20 (q27.run (q34.run (q44.run (q61.run (q69.run (q83.run (q87.run (q93.run
                                    (q101.run i))))))))), offset := q38 (q44.run (q61.run (q69.run (q83.run (q87.run (q93.run (q101.run i))))))), expr := q45 (q61.run (q69.run (q83.run (q87.run (q93.run (q101.run i)))))) - q70 (q83.run
          (q87.run (q93.run (q101.run i)))) }})) : ((i : ShelfModel.Sample) → Test (Clock.ports (q2 (q12.run (q19.run (q27.run (q34.run (q44.run (q61.run (q69.run (q83.run (q87.run (q93.run (q101.run i)))))))))))).K (q88 (q93.run
          (q101.run i)))) (q94 (q101.run i)).A)) :) q105 q134 :); have q137 := (Transfer.Prog.rep_read _ _ _ _ _ (@Firing.panel._proof_1 z q92 q100 q86 g) _ (@Transfer.Prog.models_push _ _ _ q37 _ g _ _ q110 q114) :);
          have q139 := (@Transfer.Prog.models_push q101.stage (Sigma q135) q138 (songs q92 q86) (Transfer.Prog.push (Sigma q104) q135 (songs q92 q86) (Transfer.Prog.push ((ρ : Sigma q5) × Option ρ.2.K.V) q104 (beds z) (Transfer.Prog.push
          (Sigma q5) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} q5 q4 Transfer.Prog.empty z.f) q86) q92) (Firing.panel q100 q86 q108)) (Firing.panel q100 q86 g) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q12.run (q19.run (q27.run
          (q34.run (q44.run (q61.run (q69.run (q83.run (q87.run (q93.run (q101.run i)))))))))))⟩, q88 (q93.run (q101.run i))⟩, q94 (q101.run i)⟩, Assign.panel (q102 i) (q88 (q93.run (q101.run i))) (q35 (q44.run (q61.run (q69.run (q83.run
          (q87.run (q93.run (q101.run i))))))) ∪ {{ target := q13 (q19.run (q27.run (q34.run (q44.run (q61.run (q69.run (q83.run (q87.run (q93.run (q101.run i)))))))))), sensor := q20 (q27.run (q34.run (q44.run (q61.run (q69.run (q83.run
                                                      (q87.run (q93.run (q101.run i))))))))), offset := q38 (q44.run (q61.run (q69.run (q83.run (q87.run (q93.run (q101.run i))))))), expr := q45 (q61.run (q69.run (q83.run (q87.run (q93.run
                                                      (q101.run i)))))) - q70 (q83.run (q87.run (q93.run (q101.run i)))) }})⟩) (fun i => Assign.panel (q102 i) (q88 (q93.run (q101.run i))) (q35 (q44.run (q61.run (q69.run (q83.run (q87.run
          (q93.run (q101.run i))))))))) q136 q137 :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q139 :) :); (@Transfer.tr_all q93.stage (firings q92) (fun i => Assign (q94 i)) (fun p =>
          Firing.panel p q86 q108 ≤ Firing.panel p q86 g) (fun i p => Assign.panel p (q88 (q93.run i)) (q35 (q44.run (q61.run (q69.run (q83.run (q87.run
          (q93.run i)))))) ∪ {{ target := q13 (q19.run (q27.run (q34.run (q44.run (q61.run (q69.run (q83.run (q87.run (q93.run i))))))))), sensor := q20 (q27.run (q34.run (q44.run (q61.run (q69.run (q83.run (q87.run
                                  (q93.run i)))))))), offset := q38 (q44.run (q61.run (q69.run (q83.run (q87.run (q93.run i)))))), expr := q45 (q61.run (q69.run (q83.run (q87.run (q93.run i))))) - q70 (q83.run (q87.run
          (q93.run i))) }}) ≤ Assign.panel p (q88 (q93.run i)) (q35 (q44.run (q61.run (q69.run (q83.run (q87.run (q93.run i)))))))) q99 q141 :) :); (Transfer.tr_all (beds z) _ (fun x =>
          ∀ (p : Firing x), Firing.panel p q86 q108 ≤ Firing.panel p q86 g) (fun i x => ∀ (p : Assign x), Assign.panel p (q88 i) (q35 (q44.run (q61.run (q69.run (q83.run
          (q87.run i))))) ∪ {{ target := q13 (q19.run (q27.run (q34.run (q44.run (q61.run (q69.run (q83.run (q87.run i)))))))), sensor := q20 (q27.run (q34.run (q44.run (q61.run (q69.run (q83.run (q87.run i))))))), offset := q38 (q44.run
                                 (q61.run (q69.run (q83.run (q87.run i))))), expr := q45 (q61.run (q69.run (q83.run (q87.run i)))) - q70 (q83.run (q87.run i)) }}) ≤ Assign.panel p (q88 i) (q35 (q44.run (q61.run (q69.run (q83.run
          (q87.run i))))))) (Transfer.Prog.rep_readType _ q91 _ _ q90) q143 :) :); have q146 := (Transfer.tr_all (modes z) _ (fun v => ∀ (x : Bed z) (p : Firing x), Firing.panel p v q108 ≤ Firing.panel p v g) (fun i v => ∀ (x : Slab
          (Catalog.Sym (Catalog.tokens (q2 (q12.run (q19.run (q27.run (q34.run (q44.run (q61.run (q69.run (q83.run i))))))))).C))) (p : Assign x), Assign.panel p v (q35 (q44.run (q61.run (q69.run
          (q83.run i)))) ∪ {{ target := q13 (q19.run (q27.run (q34.run (q44.run (q61.run (q69.run (q83.run i))))))), sensor := q20 (q27.run (q34.run (q44.run (q61.run (q69.run (q83.run i)))))), offset := q38 (q44.run (q61.run (q69.run
                                (q83.run i)))), expr := q45 (q61.run (q69.run (q83.run i))) - q70 (q83.run i) }}) ≤ Assign.panel p v (q35 (q44.run (q61.run (q69.run (q83.run i)))))) q85 q145 :); have q150 := (fun
          (q147 : ShelfModel.Sample) => have q148 := (q28 (q34.run (q44.run (q61.run (q69.run (q83.run q147))))) :); (q0 _ q148 (q62 (q69.run (q83.run q147))) (q84 q147) :) :); (Transfer.doneBase q83.stage _
          (Transfer.finish _ _ q146 q150) :) :); (Transfer.dischargeProof _ _ _ j _ q82 q152 :) :); (Transfer.discharge _ _ q47 _ _ (Transfer.Prog.rep_readType _ q43 _ _ q68) q153 :) :); (Transfer.dischargeProof _ _ _ i _ q60 q155 :) :);
          (Transfer.discharge _ _ q47 _ _ (Transfer.Prog.rep_readType _ q43 _ _ q42) q156 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q34.stage Type ℝ) q158 :) :); (Transfer.discharge _ _ q37 _ _
          (Transfer.Prog.rep_readType _ q33 _ _ q32) q160 :) :); (Transfer.dischargeProof _ _ _ (And.right hr) _ q26 q162 :) :); (Transfer.discharge _ _ (sensors a) _ _ (Transfer.Prog.rep_readType _ q18 _ _ q17) q164 :) :);
          (Transfer.discharge _ _ q15 _ _ (Transfer.Prog.rep_readType _ q11 _ _ q10) q166 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q168 :)
        exact Transfer.doneClose _ _ q170); rename_i qc1 qc0; clear g hg a r d x y i j hr md hx qc1 qc0 hy; intro capture a r s g d x i y j)
    intro v u p; apply Assign.add_claim
    unfold Assign.probe; dsimp
    rw [map_sub]
    exact (s.additive v).sub (p.probe_le v g i) (p.probe_le v g j)
  earlier := by
    intro g hg a r d e x i me l
    obtain ⟨hr,_,hx⟩ := ((stock z).safe_see ..).mp (hg.2 _ i)
    apply L.compare (hg.sup (Budget.see_ok hr me hx)) hg
    (suffices q0 : ∀ (capture : Frame) {g : Finset (Alphabet.Claim
       (letters capture))} {a : (letters capture).Target} {r : (letters capture).Sensor a} {d : ℝ} {x : Alphabet.Expr (letters capture) a}, { target := a, sensor := r, offset := d, expr := x } ∈ g → ∀ {e : ℝ}, e ≤ d → ∀ (v : Option capture.K.V)
       (x_1 : Slab (Catalog.Sym (Catalog.tokens capture.C))) (p : Assign x_1), Assign.panel p v (g ∪ {{ target := a, sensor := r, offset := e, expr := x }}) ≤ Assign.panel p v g from (by
        set_option backward.isDefEq.respectTransparency false in
        let q6 := fun (ρ : PUnit.{1}) => Alphabet
        let q7 := fixed Alphabet
        let q10 := claims (abc z)
        let q12 := fun (ρ : (_ : PUnit.{1}) × Type 1) => Finset ρ.2
        let q16 := HFinset q10
        let q18 := fun (ρ : Sigma q6) => ρ.2.Target
        let q22 := targets (abc z)
        let q27 := fun (ρ : Sigma q18) => ρ.1.2.Sensor ρ.2
        let q61 := fun (ρ : (_ : PUnit.{1}) × Frame) => Option ρ.2.K.V
        let q70 := fun (ρ : (_ : PUnit.{1}) × Frame) => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))
        let q79 := fun (ρ : Sigma q61) => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))
        let q81 : (Guard (abc z)) := {see r e x}
        let q82 := g ⊔ q81
        have q89 := @HFinset.instSingletonEl._proof_1 q10 (see r e x)
        let q106 := fun (ρ : Sigma q79) => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A
        let q109 := fun (ρ : Sigma q106) => Test (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A
        have q136 := fun (q1 : ShelfModel.Stage) => have q134 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q4 :); have q8 := (Transfer.Prog.models_push _ q6 q7 _ (abc z) _ (fun i => letters (q2 i))
          (@Transfer.Prog.models_empty q1) q5 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q8 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q10 _ (fun i =>
          Alphabet.Claim (letters (q2 i))) (@Transfer.Prog.models_empty q1) q9 :); have q132 := (fun (q13 : Reidx q1) (q14 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (letters (q2 (q13.run i))))) (q15 : Rep q13.stage g q14) =>
          have q17 := (Transfer.Prog.models_push _ q6 q7 _ (abc z) _ (fun i => letters (q2 (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q7 (abc._proof_1 z) _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q13.stage) (@Rep.reidx q1 _ _ z.f q2 q3 q13))) :); have q130 := (fun (q19 : Reidx q13.stage) (q20 : (i : ShelfModel.Sample) → (letters (q2 (q13.run (q19.run i)))).Target)
          (q21 : Rep q19.stage a q20) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q13.run (q19.run i))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx q3 q13) q19) :);
          have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q23 :); have q25 := (Transfer.Prog.models_push _ q6 q7 _ (abc z) _ (fun i => letters (q2 (q13.run (q19.run i)))) (@Transfer.Prog.models_empty q19.stage) q24 :);
          have q26 := (Transfer.Prog.models_push _ q18 q22 _ a _ q20 q25 q21 :); have q128 := (fun (q28 : Reidx q19.stage) (q29 : (i : ShelfModel.Sample) → (letters (q2 (q13.run (q19.run (q28.run i))))).Sensor (q20 (q28.run i)))
          (q30 : Rep q28.stage r q29) => have q33 := (Transfer.Prog.models_push _ q6 q7 _ (abc z) _ (fun i => letters (q2 (q13.run (q19.run (q28.run i))))) (@Transfer.Prog.models_empty q28.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q7
          (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q28.stage) (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx q3 q13) q19) q28))) :);
          have q34 := (Transfer.Prog.models_push _ q18 q22 _ a _ (fun i => q20 (q28.run i)) q33 (@Rep.reidx _ q22 _ a q20 q21 q28) :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q34 :);
          have q126 := (fun (q31 : ShelfModel.Sample → ℝ) (q32 : Rep q28.stage d q31) => have q125 := (fun (q36 : Reidx q28.stage) (q37 : (i : ShelfModel.Sample) → Alphabet.Expr (letters (q2 (q13.run (q19.run (q28.run (q36.run i)))))) (q20
          (q28.run (q36.run i)))) (q38 : Rep q36.stage x q37) => have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q36.stage)
          (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx q3 q13) q19) q28) q36)) :); have q40 := (Transfer.Prog.models_push _ q6 q7 _ (abc z) _ (fun i => letters (q2 (q13.run (q19.run (q28.run (q36.run i))))))
          (@Transfer.Prog.models_empty q36.stage) q39 :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q10 _
          (fun i => Alphabet.Claim (letters (q2 (q13.run (q19.run (q28.run (q36.run i))))))) (@Transfer.Prog.models_empty q36.stage) q41 :); have q43 := (Transfer.Prog.models_push _ q12 q16 _ g _ (fun i => q14 (q19.run (q28.run
          (q36.run i)))) q42 (@Rep.reidx _ q16 _ g _ (@Rep.reidx _ q16 _ g _ (@Rep.reidx _ q16 _ g q14 q15 q19) q28) q36) :); have q44 := (Transfer.Prog.models_push _ q27 (sensors a) _ r _ (fun i => q29 (q36.run i))
          (@Transfer.Prog.models_push _ _ q18 q22 _ a _ _ q40 (@Rep.reidx _ q22 _ a _ (@Rep.reidx _ q22 _ a q20 q21 q28) q36)) (@Rep.reidx _ _ _ r q29 q30 q36) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _
          (fun i => q31 (q36.run i)) q44 (Rep.reidx q32 q36) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) (exprs a) _ x _ q37 q45 q38 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _
          (@see._proof_1 (abc z) a r d x) _ q46 :); have q48 := (@Transfer.Prog.models_push q36.stage (Sigma q12) (fun ρ => ρ.1.2) q10 (Transfer.Prog.push ((_ : PUnit.{1}) × Type 1) q12 q16 (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1)
          (GermKit.U.standard (Type 1)) Transfer.Prog.empty q10) g) (see r d x) (fun i => ⟨⟨PUnit.unit, Alphabet.Claim (letters (q2 (q13.run (q19.run (q28.run (q36.run i))))))⟩, q14 (q19.run (q28.run (q36.run i)))⟩) (fun i =>
          { target := q20 (q28.run (q36.run i)), sensor := q29 (q36.run i), offset := q31 (q36.run i), expr := q37 i }) q43 q47 :); have q49 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q48 :); have q124 := (fun
          (q50 : Reidx q36.stage) (q51 : (∀ (i : ShelfModel.Sample), { target := q20 (q28.run (q36.run (q50.run i))), sensor := q29 (q36.run (q50.run i)), offset := q31 (q36.run (q50.run i)), expr := q37 (q50.run i) } ∈ q14 (q19.run
          (q28.run (q36.run (q50.run i)))) :)) => have q86 := (Rep.reidx (@Rep.reidx _ q16 _ g _ (@Rep.reidx _ q16 _ g _ (@Rep.reidx _ q16 _ g q14 q15 q19) q28) q36) q50 :); have q122 := (fun (q52 : ShelfModel.Sample → ℝ)
          (q53 : Rep q50.stage e q52) => have q54 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ e _ q52 (@Transfer.Prog.models_empty q50.stage) q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _
          (fun i => q31 (q36.run (q50.run i))) q54 (Rep.reidx (Rep.reidx q32 q36) q50) :); have q56 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q55 :); have q121 := (fun (q57 : Reidx q50.stage)
          (q58 : ∀ (i : ShelfModel.Sample), q52 (q57.run i) ≤ q31 (q36.run (q50.run (q57.run i)))) => have q59 := (Rep.reidx (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (Rep.reidx
          (Rep.reidx q3 q13) q19) q28) q36) q50) q57 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q13.run (q19.run (q28.run (q36.run (q50.run (q57.run i)))))))
          (@Transfer.Prog.models_empty q57.stage) q59 :); have q90 := (Rep.reidx (@Rep.reidx _ q22 _ a _ (@Rep.reidx _ q22 _ a _ (@Rep.reidx _ q22 _ a q20 q21 q28) q36) q50) q57 :); have q116 := (fun (q62 : Mode z) (q63 : Reidx q57.stage)
          (q64 : (i : ShelfModel.Sample) → Option (q2 (q13.run (q19.run (q28.run (q36.run (q50.run (q57.run (q63.run i)))))))).K.V) (q65 : Rep q63.stage q62 q64) => have q94 := (Rep.reidx (@Rep.reidx _ _ _ r _ (@Rep.reidx _ _ _ r _
          (@Rep.reidx _ _ _ r q29 q30 q36) q50) q57) q63 :); have q114 := (fun (q66 : Bed z) (q67 : Reidx q63.stage) (q68 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q2 (q13.run (q19.run (q28.run (q36.run (q50.run
          (q57.run (q63.run (q67.run i))))))))).C))) (q69 : Rep q67.stage q66 q68) => have q71 := (Transfer.Prog.models_push _ q70 (beds z) _ q66 _ q68 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _)
          (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ q59 q63) q67)) q69 :); have q72 := (Transfer.Prog.rep_readType _ (fun ρ => Assign ρ.2) _ _ q71 :); have q87 := (Rep.reidx (Rep.reidx (Rep.reidx q86 q57) q63) q67 :);
          have q96 := (Rep.reidx (Rep.reidx (Rep.reidx q53 q57) q63) q67 :); have q98 := (Rep.reidx (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q37 q38 q50) q57) q63) q67 :); have q112 := (fun (q73 : Firing q66)
          (q74 : Reidx q67.stage) (q75 : (i : ShelfModel.Sample) → Assign (q68 (q74.run i))) (q76 : Rep q74.stage q73 q75) => have q77 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q13.run (q19.run
          (q28.run (q36.run (q50.run (q57.run (q63.run (q67.run (q74.run i)))))))))) (@Transfer.Prog.models_empty q74.stage) (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ q59 q63) q67) q74) :);
          have q78 := (Transfer.Prog.models_push _ q61 (modes z) _ q62 _ (fun i => q64 (q67.run (q74.run i))) q77 (@Rep.reidx _ _ _ q62 _ (@Rep.reidx _ _ _ q62 q64 q65 q67) q74) :); have q80 := (Transfer.Prog.models_push _ q79
          (beds z) _ q66 _ (fun i => q68 (q74.run i)) q78 (@Rep.reidx _ _ _ q66 q68 q69 q74) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Assign ρ.2) (firings q66) _ q73 _ q75 (@Transfer.Prog.models_push _ _ q70 _ _ q66 _ _ q77
          (@Rep.reidx _ _ _ q66 q68 q69 q74)) q76 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.1.2.K.V) (modes z) _ q62 _ (fun i => q64 (q67.run (q74.run i))) q83 (Rep.reidx (@Rep.reidx _ _ _ q62 q64 q65 q67) q74) :);
          have q85 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q10 _ (fun i => Alphabet.Claim (letters (q2 (q13.run (q19.run (q28.run (q36.run (q50.run (q57.run (q63.run (q67.run (q74.run i))))))))))))
          (@Transfer.Prog.models_empty q74.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) q6 q7 _ _ _ _ (@Transfer.Prog.models_empty q74.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q7
          (abc._proof_1 z) _ q77))) :); have q88 := (Transfer.Prog.models_push _ q12 q16 _ g _ (fun i => q14 (q19.run (q28.run (q36.run (q50.run (q57.run (q63.run (q67.run (q74.run i))))))))) q85 (Rep.reidx q87 q74) :);
          have q91 := (Rep.reidx (Rep.reidx (Rep.reidx q90 q63) q67) q74 :); have q92 := (Transfer.Prog.models_push _ q6 q7 _ (abc z) _ (fun i => letters (q2 (q13.run (q19.run (q28.run (q36.run (q50.run (q57.run (q63.run (q67.run
          (q74.run i))))))))))) (@Transfer.Prog.models_empty q74.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q7 (abc._proof_1 z) _ q77) :); have q93 := (Transfer.Prog.models_push _ q18 q22 _ a _ (fun i => q20 (q28.run (q36.run (q50.run
          (q57.run (q63.run (q67.run (q74.run i)))))))) q92 q91 :); have q95 := (Transfer.Prog.models_push _ q27 (sensors a) _ r _ (fun i => q29 (q36.run (q50.run (q57.run (q63.run (q67.run (q74.run i))))))) q93 (Rep.reidx
          (Rep.reidx q94 q67) q74) :); have q97 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ e _ (fun i => q52 (q57.run (q63.run (q67.run (q74.run i))))) q95 (Rep.reidx q96 q74) :); have q99 := (Transfer.Prog.models_push _
          (fun ρ => Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) (exprs a) _ x _ (fun i => q37 (q50.run (q57.run (q63.run (q67.run (q74.run i)))))) q97 (Rep.reidx q98 q74) :); have q100 := (Transfer.Prog.rep_read _ _ _ _ _ (@see._proof_1
          (abc z) a r e x) _ q99 :); have q101 := (@Transfer.Prog.models_push q74.stage ((_ : PUnit.{1}) × Type 1) (fun ρ => ρ.2) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty q10)
          (see r e x) (fun i => ⟨PUnit.unit, Alphabet.Claim (letters (q2 (q13.run (q19.run (q28.run (q36.run (q50.run (q57.run (q63.run (q67.run (q74.run i)))))))))))⟩) (fun i =>
          { target := q20 (q28.run (q36.run (q50.run (q57.run (q63.run (q67.run (q74.run i))))))), sensor := q29 (q36.run (q50.run (q57.run (q63.run (q67.run (q74.run i)))))), offset := q52 (q57.run (q63.run (q67.run
              (q74.run i)))), expr := q37 (q50.run (q57.run (q63.run (q67.run (q74.run i))))) }) q85 q100 :); have q102 := (@Transfer.Prog.models_push q74.stage (Sigma q12) (fun ρ => Finset ρ.1.2) q16 (Transfer.Prog.push
          ((_ : PUnit.{1}) × Type 1) q12 q16 (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty q10) g) q81 (fun i => ⟨⟨PUnit.unit, Alphabet.Claim (letters (q2 (q13.run (q19.run (q28.run
          (q36.run (q50.run (q57.run (q63.run (q67.run (q74.run i)))))))))))⟩, q14 (q19.run (q28.run (q36.run (q50.run (q57.run (q63.run (q67.run (q74.run i))))))))⟩) (fun i =>
          {{ target := q20 (q28.run (q36.run (q50.run (q57.run (q63.run (q67.run (q74.run i))))))), sensor := q29 (q36.run (q50.run (q57.run (q63.run (q67.run (q74.run i)))))), offset := q52 (q57.run (q63.run (q67.run
               (q74.run i)))), expr := q37 (q50.run (q57.run (q63.run (q67.run (q74.run i))))) }}) q88 (Transfer.Prog.rep_read _ _ _ _ _ q89 _ q101) :); have q103 := (Transfer.Prog.rep_read _ _ _ _ _
          (@HFinset.instUnionEl._proof_1 q10 g q81) _ q102 :); have q104 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim (letters ρ.1.1.1.2))) q16 _ q82 _ (fun i => q14 (q19.run (q28.run (q36.run (q50.run (q57.run (q63.run
          (q67.run (q74.run i)))))))) ∪ {{ target := q20 (q28.run (q36.run (q50.run (q57.run (q63.run (q67.run (q74.run i))))))), sensor := q29 (q36.run (q50.run (q57.run (q63.run (q67.run (q74.run i)))))), offset := q52 (q57.run (q63.run
                                             (q67.run (q74.run i)))), expr := q37 (q50.run (q57.run (q63.run (q67.run (q74.run i))))) }}) q84 q103 :); have q105 := (Transfer.Prog.rep_read _ _ _ _ _
          (@Firing.panel._proof_1 z q66 q73 q62 q82) _ q104 :); have q107 := (@Transfer.Prog.models_push ((q74.stage : ShelfModel.Stage) :) (Sigma q79) ((q106 : (Sigma q79 → Type 1)) :) (((songs q66 q62) : Obj) :) (((Transfer.Prog.push
          (Sigma q61) q79 (beds z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) q61 (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q62) q66) : (Transfer.Prog.Env (Sigma q79))) :)
          (((Firing.panel q73 q62 q82) : (Song q66 q62)) :) (((fun i => ⟨⟨⟨PUnit.unit, q2 (q13.run (q19.run (q28.run (q36.run (q50.run (q57.run (q63.run (q67.run (q74.run i)))))))))⟩, q64 (q67.run (q74.run i))⟩, q68
          (q74.run i)⟩) : (ShelfModel.Sample → Sigma q79)) :) (((fun i => Assign.panel (q75 i) (q64 (q67.run (q74.run i))) (q14 (q19.run (q28.run (q36.run (q50.run (q57.run (q63.run (q67.run
          (q74.run i)))))))) ∪ {{ target := q20 (q28.run (q36.run (q50.run (q57.run (q63.run (q67.run (q74.run i))))))), sensor := q29 (q36.run (q50.run (q57.run (q63.run (q67.run (q74.run i)))))), offset := q52 (q57.run (q63.run (q67.run
                                    (q74.run i)))), expr := q37 (q50.run (q57.run (q63.run (q67.run (q74.run i))))) }})) : ((i : ShelfModel.Sample) → Test (Clock.ports (q2 (q13.run (q19.run (q28.run (q36.run (q50.run (q57.run (q63.run
          (q67.run (q74.run i)))))))))).K (q64 (q67.run (q74.run i)))) (q68 (q74.run i)).A)) :) q80 q105 :); have q108 := (Transfer.Prog.rep_read _ _ _ _ _ (@Firing.panel._proof_1 z q66 q73 q62 g) _
          (@Transfer.Prog.models_push _ _ _ q16 _ g _ _ q84 (Rep.reidx q87 q74)) :); have q110 := (@Transfer.Prog.models_push q74.stage (Sigma q106) q109 (songs q66 q62) (Transfer.Prog.push (Sigma q79) q106 (songs q66 q62)
          (Transfer.Prog.push (Sigma q61) q79 (beds z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) q61 (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q62) q66) (Firing.panel q73 q62 q82))
          (Firing.panel q73 q62 g) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q13.run (q19.run (q28.run (q36.run (q50.run (q57.run (q63.run (q67.run (q74.run i)))))))))⟩, q64 (q67.run (q74.run i))⟩, q68 (q74.run i)⟩, Assign.panel (q75 i) (q64 (q67.run
          (q74.run i))) (q14 (q19.run (q28.run (q36.run (q50.run (q57.run (q63.run (q67.run
          (q74.run i)))))))) ∪ {{ target := q20 (q28.run (q36.run (q50.run (q57.run (q63.run (q67.run (q74.run i))))))), sensor := q29 (q36.run (q50.run (q57.run (q63.run (q67.run (q74.run i)))))), offset := q52 (q57.run (q63.run (q67.run
                                    (q74.run i)))), expr := q37 (q50.run (q57.run (q63.run (q67.run (q74.run i))))) }})⟩) (fun i => Assign.panel (q75 i) (q64 (q67.run (q74.run i))) (q14 (q19.run (q28.run (q36.run (q50.run (q57.run (q63.run
          (q67.run (q74.run i)))))))))) q107 q108 :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q110 :) :); (Transfer.tr_all (firings q66) _ (fun p => Firing.panel p q62 q82 ≤ Firing.panel p q62 g) (fun i p => Assign.panel p
          (q64 (q67.run i)) (q14 (q19.run (q28.run (q36.run (q50.run (q57.run (q63.run
          (q67.run i))))))) ∪ {{ target := q20 (q28.run (q36.run (q50.run (q57.run (q63.run (q67.run i)))))), sensor := q29 (q36.run (q50.run (q57.run (q63.run (q67.run i))))), offset := q52 (q57.run (q63.run (q67.run i))), expr := q37
                                   (q50.run (q57.run (q63.run (q67.run i)))) }}) ≤ Assign.panel p (q64 (q67.run i)) (q14 (q19.run (q28.run (q36.run (q50.run (q57.run (q63.run (q67.run i))))))))) q72 q112 :) :); (Transfer.tr_all (beds z) _
          (fun x => ∀ (p : Firing x), Firing.panel p q62 q82 ≤ Firing.panel p q62 g) (fun i x => ∀ (p : Assign x), Assign.panel p (q64 i) (q14 (q19.run (q28.run (q36.run (q50.run (q57.run
          (q63.run i)))))) ∪ {{ target := q20 (q28.run (q36.run (q50.run (q57.run (q63.run i))))), sensor := q29 (q36.run (q50.run (q57.run (q63.run i)))), offset := q52 (q57.run (q63.run i)), expr := q37 (q50.run (q57.run
          (q63.run i))) }}) ≤ Assign.panel p (q64 i) (q14 (q19.run (q28.run (q36.run (q50.run (q57.run (q63.run i)))))))) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _
          (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ q59 q63))) q114 :) :); have q117 := (Transfer.tr_all (modes z) _ (fun v => ∀ (x : Bed z) (p : Firing x), Firing.panel p v q82 ≤ Firing.panel p v g) (fun i v => ∀ (x : Slab
          (Catalog.Sym (Catalog.tokens (q2 (q13.run (q19.run (q28.run (q36.run (q50.run (q57.run i))))))).C))) (p : Assign x), Assign.panel p v (q14 (q19.run (q28.run (q36.run (q50.run
          (q57.run i))))) ∪ {{ target := q20 (q28.run (q36.run (q50.run (q57.run i)))), sensor := q29 (q36.run (q50.run (q57.run i))), offset := q52 (q57.run i), expr := q37 (q50.run (q57.run i)) }}) ≤ Assign.panel p v (q14 (q19.run
          (q28.run (q36.run (q50.run (q57.run i))))))) (Transfer.Prog.rep_readType _ q61 _ _ q60) q116 :); have q119 := (fun (q118 : ShelfModel.Sample) => q0 _ (q51 (q57.run q118)) (q58 q118) :); (Transfer.doneBase q57.stage _
          (Transfer.finish _ _ q117 q119) :) :); (Transfer.dischargeProof _ _ _ l _ q56 q121 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q50.stage Type ℝ) q122 :) :); (Transfer.dischargeProof _ _ _ i _ q49 q124 :) :);
          (Transfer.discharge _ _ (exprs a) _ _ q35 q125 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28.stage Type ℝ) q126 :) :); (Transfer.discharge _ _ (sensors a) _ _
          (Transfer.Prog.rep_readType _ q27 _ _ q26) q128 :) :); (Transfer.discharge _ _ q22 _ _ (Transfer.Prog.rep_readType _ q18 _ _ q17) q130 :) :); (Transfer.discharge _ _ q16 _ _ (Transfer.Prog.rep_readType _ q12 _ _ q11) q132 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q134 :)
        exact Transfer.doneClose _ _ q136); rename_i qc0; clear g hg a r d e x i me l hr qc0 hx; intro capture g a r d x i e l)
    intro v u p; apply Assign.add_claim
    exact (Test.pull_mono (ping_mono r _ l) _).trans (p.probe_le v g i)
  close := by
    intro a r hr d hd x hx
    exact L.mono (Budget.see_ok hr z.G.mod_zero hx) (Budget.see_ok hr hd.mod hx)
      (fun _ => Firing.close _ _ hr hd hx)
  triangle := by
    intro g h hg hh U i
    rw [cost_add L hg (hh.cut U)]
    apply Method.mono _ _ (legal_charge _ (hg.sup hh)) (fun _ => Firing.triangle _ _ hg hh i)
    have plus {f g : Mode z → z.G.R} (hf : Legal f) (hg : Legal g) :
        Legal (fun v => f v + g v) := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Scale.legal_add J) (Plot.app (hf J) ‹Plot x›)) (Plot.app (hg J) ‹Plot x›)
    exact plus (legal_charge _ hg) (legal_charge _ (hh.cut U))
  separate := by
    intro g h hg hh U i j
    rw [L.cost_add hg hh]; unfold cost
    simp [Firing.separate _ _ hg hh i j]
  move := by
    intro g hg f d md
    unfold cost; simp [Firing.move _ _ _ hg md]
  shear := by
    intro g hg f i _ d md hd
    exact ⟨L.mono (Firing.ok_plus _ _ hg md) hg (fun _ => Firing.shear_plus _ _ f i hg md hd),
      L.mono (Firing.ok_minus _ _ hg md) hg (fun _ => Firing.shear_minus _ _ f i hg md hd)⟩

/-- Thus full Engine input. -/
abbrev motor : Motor (stock z) z.sig where
  toMarket := L.market
  toLayout := layout z
  wire := by
    intro a b f g hg x i
    obtain ⟨_,_,hx⟩ := ((stock z).safe_see ..).mp (hg.2 _ i)
    apply L.compare (hg.sup (Budget.see_ok ((layout z).sense_eye _) z.G.mod_zero
      (hx.map _ (fun _ _ _ => trivial)))) hg
    (suffices q0 : ∀ (capture : Frame) {g : Finset (Alphabet.Claim
       (letters capture))} (capture_1 : Shape capture.g) {x : Alphabet.Expr (letters capture)
                                                            (port capture capture_1)}, { target := port capture capture_1, sensor := eye capture capture_1, offset := 0, expr := x } ∈ g → ∀ (capture_2 : Shape capture.g)
       (f : Shape.Hom capture_1 capture_2) (v : Option capture.K.V) (x_1 : Slab (Catalog.Sym (Catalog.tokens capture.C))) (p : Assign x_1), Assign.panel p v
       (g ∪ {{ target := port capture capture_2, sensor := eye capture capture_2, offset := 0, expr := DFunLike.coe (Alphabet.Expr.map (route capture (have this := f; this))) x }}) ≤ Assign.panel p v g from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := fun (ρ : PUnit.{1}) => Frame
        let q7 := fun (ρ : PUnit.{1}) => Alphabet
        let q10 := claims (abc z)
        let q12 := fun (ρ : (_ : PUnit.{1}) × Type 1) => Finset ρ.2
        let q16 := HFinset q10
        let q23 := fun (ρ : Sigma q4) => Shape ρ.2.g
        let q26 := fun (ρ : Sigma q7) => ρ.2.Target
        let q27 := targets (abc z)
        let q28 := layout z
        let q29 := q28.port a
        let q35 := exprs q29
        let q43 := fun (ρ : Sigma q26) => ρ.1.2.Sensor ρ.2
        let q58 := fun (ρ : Sigma q23) => Shape ρ.1.2.g
        let q66 := fun (ρ : Sigma q4) => Option ρ.2.K.V
        let q75 := fun (ρ : Sigma q4) => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))
        let q84 := fun (ρ : Sigma q66) => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))
        let q86 := q28.port b
        let q87 := WireMap.map (q28.route f) x
        let q88 := see (q28.eye b) 0 q87
        let q89 : (Guard (abc z)) := {q88}
        let q90 := g ⊔ q89
        have q106 := @WireMap.map._proof_1 (abc z) q29 q86 (q28.route f) x
        let q126 := fun (ρ : Sigma q84) => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A
        let q129 := fun (ρ : Sigma q126) => Test (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A
        have q154 := fun (q1 : ShelfModel.Stage) => have q152 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q5 := (Transfer.Prog.models_push _ q4 (fixed Frame) _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q5 :); have q8 := (Transfer.Prog.models_push _ q7 (fixed Alphabet) _ (abc z) _ (fun i => letters (q2 i)) (@Transfer.Prog.models_empty q1) q6 :);
          have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q8 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q10 _ (fun i => Alphabet.Claim (letters (q2 i)))
          (@Transfer.Prog.models_empty q1) q9 :); have q150 := (fun (q13 : Reidx q1) (q14 : (i : ShelfModel.Sample) → Finset (Alphabet.Claim (letters (q2 (q13.run i))))) (q15 : Rep q13.stage g q14) => have q148 := (fun
          (q17 : Reidx q13.stage) (q18 : (i : ShelfModel.Sample) → Shape (q2 (q13.run (q17.run i))).g) (q19 : Rep q17.stage a.val q18) => have q20 := (Transfer.Prog.models_push _ q4 (fixed Frame) _ z.f _ (fun i => q2 (q13.run (q17.run i)))
          (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx q3 q13) q17) :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q20 :); have q22 := (Transfer.Prog.models_push _ q7 (fixed Alphabet) _ (abc z) _
          (fun i => letters (q2 (q13.run (q17.run i)))) (@Transfer.Prog.models_empty q17.stage) q21 :); have q24 := (Transfer.Prog.models_push _ q23 (Input.shapes z) _ a.val _ q18 q20 q19 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _
          (@socket._proof_1 z a) _ q24 :); have q30 := (@Transfer.Prog.models_push q17.stage (Sigma q7) q26 q27 (Transfer.Prog.push PUnit.{1} q7 (fixed Alphabet) Transfer.Prog.empty (abc z)) q29 (fun i => ⟨PUnit.unit, letters (q2 (q13.run
          (q17.run i)))⟩) (fun i => port (q2 (q13.run (q17.run i))) (q18 i)) q22 q25 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q30 :); have q147 := (fun (q32 : Reidx q17.stage)
          (q33 : (i : ShelfModel.Sample) → Alphabet.Expr (letters (q2 (q13.run (q17.run (q32.run i))))) (port (q2 (q13.run (q17.run (q32.run i)))) (q18 (q32.run i)))) (q34 : Rep q32.stage x q33) =>
          have q36 := (Transfer.Prog.models_push _ q7 (fixed Alphabet) _ (abc z) _ (fun i => letters (q2 (q13.run (q17.run (q32.run i))))) (@Transfer.Prog.models_empty q32.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _
          (@Transfer.Prog.models_push _ (PUnit.{1}) q4 _ _ z.f _ _ (@Transfer.Prog.models_empty q32.stage) (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx q3 q13) q17) q32))) :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Alphabet.Claim ρ.2) _ _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q10 _ (fun i => Alphabet.Claim (letters (q2 (q13.run (q17.run (q32.run i))))))
          (@Transfer.Prog.models_empty q32.stage) q37 :); have q39 := (Transfer.Prog.models_push _ q12 q16 _ g _ (fun i => q14 (q17.run (q32.run i))) q38 (@Rep.reidx _ q16 _ g _ (@Rep.reidx _ q16 _ g q14 q15 q17) q32) :);
          have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@socket._proof_1 z a) _ (@Transfer.Prog.models_push _ _ q23 _ _ a.val _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) q4 _ _ z.f _ _ (@Transfer.Prog.models_empty q32.stage)
          (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx q3 q13) q17) q32)) (@Rep.reidx _ _ _ a.val q18 q19 q32)) :); have q41 := (@Transfer.Prog.models_push q32.stage (Sigma q7) q26 q27 (Transfer.Prog.push PUnit.{1} q7
          (fixed Alphabet) Transfer.Prog.empty (abc z)) q29 (fun i => ⟨PUnit.unit, letters (q2 (q13.run (q17.run (q32.run i))))⟩) (fun i => port (q2 (q13.run (q17.run (q32.run i)))) (q18 (q32.run i))) q36 q40 :);
          have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (@seeAll._proof_1 z a) _ (@Transfer.Prog.models_push _ _ q23 _ _ a.val _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) q4 _ _ z.f _ _ (@Transfer.Prog.models_empty q32.stage)
          (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx q3 q13) q17) q32)) (@Rep.reidx _ _ _ a.val q18 q19 q32)) :); have q44 := (@Transfer.Prog.models_push q32.stage (Sigma q26) q43 (sensors q29) (Transfer.Prog.push (Sigma q7) q26 q27
          (Transfer.Prog.push PUnit.{1} q7 (fixed Alphabet) Transfer.Prog.empty (abc z)) q29) (q28.eye a) (fun i => ⟨⟨PUnit.unit, letters (q2 (q13.run (q17.run (q32.run i))))⟩, port (q2 (q13.run (q17.run (q32.run i)))) (q18 (q32.run i))⟩)
          (fun i => eye (q2 (q13.run (q17.run (q32.run i)))) (q18 (q32.run i))) q41 q42 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) q44 (@Transfer.tr_std q32.stage ℝ 0) :);
          have q46 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) q35 _ x _ q33 q45 q34 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (@see._proof_1 (abc z) q29 (q28.eye a) 0 x) _ q46 :);
          have q48 := (@Transfer.Prog.models_push q32.stage (Sigma q12) (fun ρ => ρ.1.2) q10 (Transfer.Prog.push ((_ : PUnit.{1}) × Type 1) q12 q16 (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard
          (Type 1)) Transfer.Prog.empty q10) g) (see (q28.eye a) 0 x) (fun i => ⟨⟨PUnit.unit, Alphabet.Claim (letters (q2 (q13.run (q17.run (q32.run i)))))⟩, q14 (q17.run (q32.run i))⟩) (fun i =>
          { target := port (q2 (q13.run (q17.run (q32.run i)))) (q18 (q32.run i)), sensor := eye (q2 (q13.run (q17.run (q32.run i)))) (q18 (q32.run i)), offset := 0, expr := q33 i }) q39 q47 :); have q49 := (Transfer.Prog.tr_readProp _
          (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q48 :); have q146 := (fun (q50 : Reidx q32.stage)
          (q51 : (∀ (i : ShelfModel.Sample), { target := port (q2 (q13.run (q17.run (q32.run (q50.run i))))) (q18 (q32.run (q50.run i))), sensor := eye (q2 (q13.run (q17.run (q32.run (q50.run i))))) (q18 (q32.run
                                                 (q50.run i))), offset := 0, expr := q33 (q50.run i) } ∈ q14 (q17.run (q32.run (q50.run i))) :)) => have q52 := (Transfer.Prog.rep_readType _ q23 _ _ (@Transfer.Prog.models_push _
          (PUnit.{1}) q4 _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx q3 q13) q17) q32) q50)) :); have q144 := (fun (q53 : Reidx q50.stage)
          (q54 : (i : ShelfModel.Sample) → Shape (q2 (q13.run (q17.run (q32.run (q50.run (q53.run i)))))).g) (q55 : Rep q53.stage b.val q54) => have q56 := (Transfer.Prog.models_push _ q4 (fixed Frame) _ z.f _ (fun i => q2 (q13.run (q17.run
          (q32.run (q50.run (q53.run i)))))) (@Transfer.Prog.models_empty q53.stage) (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx q3 q13) q17) q32) q50) q53) :);
          have q57 := (Transfer.Prog.models_push _ q23 (Input.shapes z) _ a.val _ (fun i => q18 (q32.run (q50.run (q53.run i)))) q56 (@Rep.reidx _ _ _ a.val _ (@Rep.reidx _ _ _ a.val _ (@Rep.reidx _ _ _ a.val q18 q19 q32) q50) q53) :);
          have q59 := (Transfer.Prog.models_push _ q58 (Input.shapes z) _ b.val _ q54 q57 q55 :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q59 :); have q94 := (Rep.reidx (@Rep.reidx _ q16 _ g _
          (@Rep.reidx _ q16 _ g _ (@Rep.reidx _ q16 _ g q14 q15 q17) q32) q50) q53 :); have q142 := (fun (q61 : Reidx q53.stage) (q62 : (i : ShelfModel.Sample) → Shape.Hom (q18 (q32.run (q50.run (q53.run (q61.run i))))) (q54 (q61.run i)))
          (q63 : Rep q61.stage f q62) => have q64 := (Rep.reidx (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx q3 q13) q17) q32) q50) q53) q61 :); have q65 := (Transfer.Prog.models_push _ q4
          (fixed Frame) _ z.f _ (fun i => q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run i))))))) (@Transfer.Prog.models_empty q61.stage) q64 :); have q107 := (Rep.reidx (@Rep.reidx _ _ _ a.val _ (@Rep.reidx _ _ _ a.val _
          (@Rep.reidx _ _ _ a.val q18 q19 q32) q50) q53) q61 :); have q136 := (fun (q67 : Mode z) (q68 : Reidx q61.stage) (q69 : (i : ShelfModel.Sample) → Option (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run
          (q68.run i)))))))).K.V) (q70 : Rep q68.stage q67 q69) => have q116 := (Rep.reidx (@Rep.reidx _ q35 _ x _ (@Rep.reidx _ q35 _ x _ (@Rep.reidx _ q35 _ x q33 q34 q50) q53) q61) q68 :); have q134 := (fun (q71 : Bed z)
          (q72 : Reidx q68.stage) (q73 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run i))))))))).C))) (q74 : Rep q72.stage q71 q73) =>
          have q76 := (Transfer.Prog.models_push _ q75 (beds z) _ q71 _ q73 (@Transfer.Prog.models_push _ (PUnit.{1}) q4 _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ q64 q68) q72)) q74 :);
          have q77 := (Transfer.Prog.rep_readType _ (fun ρ => Assign ρ.2) _ _ q76 :); have q95 := (Rep.reidx (Rep.reidx (Rep.reidx q94 q61) q68) q72 :);
          have q132 : (∀ (q78 : Firing q71), ∀ (q79 : Reidx q72.stage), ∀ (q80 : (i : ShelfModel.Sample) → Assign (q73 (q79.run i))), (Rep q79.stage q78 q80) → @Transfer.Tr q79.stage (Transfer.Prog.readProp (Sigma q129) (fun ρ =>
            ρ.fst.snd ≤ ρ.snd) (Transfer.Prog.push (Sigma q126) q129 (songs q71 q67) (Transfer.Prog.push (Sigma q84) q126 (songs q71 q67) (Transfer.Prog.push (Sigma q66) q84 (beds z) (Transfer.Prog.push (Sigma q4) q66 (modes z)
            (Transfer.Prog.push PUnit.{1} q4 (fixed Frame) Transfer.Prog.empty z.f) q67) q71) (Firing.panel q78 q67 q90)) (Firing.panel q78 q67 g))) (fun (x112 : ShelfModel.Sample) => @LE.le (@q126 (@Sigma.fst (Sigma q84) q126 (@Sigma.fst
            (Sigma q126) q129 (@Sigma.mk (Sigma q126) q129 (@Sigma.mk (Sigma q84) q126 (⟨⟨⟨PUnit.unit, q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x112)))))))))⟩, q69 (q72.run (q79.run x112))⟩, q73
            (q79.run x112)⟩) (@Assign.panel (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x112)))))))))) (q73 (q79.run x112)) (q80 x112) (q69 (q72.run (q79.run x112))) (@Union.union (Finset
            (Alphabet.Claim (letters (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x112))))))))))))) _ (q14 (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x112)))))))))
            (@singleton (Alphabet.Claim (letters (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x112)))))))))))) (Finset (Alphabet.Claim (letters (q2 (q13.run (q17.run (q32.run (q50.run (q53.run
            (q61.run (q68.run (q72.run (q79.run x112))))))))))))) _ (@Alphabet.Claim.mk (letters (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x112))))))))))) (port (q2 (q13.run (q17.run (q32.run
            (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x112)))))))))) (q54 (q61.run (q68.run (q72.run (q79.run x112)))))) (eye (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x112))))))))))
            (q54 (q61.run (q68.run (q72.run (q79.run x112)))))) 0 (@DFunLike.coe (@AddMonoidHom (Alphabet.Expr (letters (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x112))))))))))) (port (q2 (q13.run
            (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x112)))))))))) (q18 (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x112)))))))))) (Alphabet.Expr (letters (q2 (q13.run (q17.run (q32.run
            (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x112))))))))))) (port (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x112)))))))))) (q54 (q61.run (q68.run (q72.run
            (q79.run x112))))))) _ _) (Alphabet.Expr (letters (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x112))))))))))) (port (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run
            (q72.run (q79.run x112)))))))))) (q18 (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x112)))))))))) (fun x => Alphabet.Expr (letters (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run
            (q79.run x112))))))))))) (port (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x112)))))))))) (q54 (q61.run (q68.run (q72.run (q79.run x112))))))) _ (Alphabet.Expr.map (route (q2 (q13.run
            (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x112)))))))))) (have this := q62 (q68.run (q72.run (q79.run x112))); this))) (q33 (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x112)))))))))))))
            (Assign.panel (q80 x112) (q69 (q72.run (q79.run x112))) (q14 (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x112)))))))))))))) _ (@Sigma.snd (Sigma q84) q126 (@Sigma.fst (Sigma q126) q129 (@Sigma.mk
            (Sigma q126) q129 (@Sigma.mk (Sigma q84) q126 (⟨⟨⟨PUnit.unit, q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x112)))))))))⟩, q69 (q72.run (q79.run x112))⟩, q73 (q79.run x112)⟩) (@Assign.panel
            (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x112)))))))))) (q73 (q79.run x112)) (q80 x112) (q69 (q72.run (q79.run x112))) (@Union.union (Finset (Alphabet.Claim (letters (q2 (q13.run
            (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x112))))))))))))) _ (q14 (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x112))))))))) (@singleton (Alphabet.Claim (letters (q2
            (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x112)))))))))))) (Finset (Alphabet.Claim (letters (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run
            (q79.run x112))))))))))))) _ (@Alphabet.Claim.mk (letters (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x112))))))))))) (port (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run
            (q68.run (q72.run (q79.run x112)))))))))) (q54 (q61.run (q68.run (q72.run (q79.run x112)))))) (eye (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x112)))))))))) (q54 (q61.run (q68.run
            (q72.run (q79.run x112)))))) 0 (@DFunLike.coe (@AddMonoidHom (Alphabet.Expr (letters (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x112))))))))))) (port (q2 (q13.run (q17.run (q32.run
            (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x112)))))))))) (q18 (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x112)))))))))) (Alphabet.Expr (letters (q2 (q13.run (q17.run (q32.run (q50.run (q53.run
            (q61.run (q68.run (q72.run (q79.run x112))))))))))) (port (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x112)))))))))) (q54 (q61.run (q68.run (q72.run (q79.run x112))))))) _ _)
            (Alphabet.Expr (letters (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x112))))))))))) (port (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run
            (q79.run x112)))))))))) (q18 (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x112)))))))))) (fun x => Alphabet.Expr (letters (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run
            (q79.run x112))))))))))) (port (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x112)))))))))) (q54 (q61.run (q68.run (q72.run (q79.run x112))))))) _ (Alphabet.Expr.map (route (q2 (q13.run
            (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x112)))))))))) (have this := q62 (q68.run (q72.run (q79.run x112))); this))) (q33 (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x112)))))))))))))
            (Assign.panel (q80 x112) (q69 (q72.run (q79.run x112))) (q14 (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x112))))))))))))) (@Sigma.snd (Sigma q126) q129 (@Sigma.mk (Sigma q126) q129 (@Sigma.mk
            (Sigma q84) q126 (⟨⟨⟨PUnit.unit, q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x112)))))))))⟩, q69 (q72.run (q79.run x112))⟩, q73 (q79.run x112)⟩) (@Assign.panel (q2 (q13.run (q17.run
            (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x112)))))))))) (q73 (q79.run x112)) (q80 x112) (q69 (q72.run (q79.run x112))) (@Union.union (Finset (Alphabet.Claim (letters (q2 (q13.run (q17.run (q32.run (q50.run
            (q53.run (q61.run (q68.run (q72.run (q79.run x112))))))))))))) _ (q14 (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x112))))))))) (@singleton (Alphabet.Claim (letters (q2 (q13.run (q17.run (q32.run
            (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x112)))))))))))) (Finset (Alphabet.Claim (letters (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x112))))))))))))) _ (@Alphabet.Claim.mk
            (letters (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x112))))))))))) (port (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x112)))))))))) (q54
            (q61.run (q68.run (q72.run (q79.run x112)))))) (eye (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x112)))))))))) (q54 (q61.run (q68.run (q72.run (q79.run x112)))))) 0 (@DFunLike.coe
            (@AddMonoidHom (Alphabet.Expr (letters (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x112))))))))))) (port (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run
            (q79.run x112)))))))))) (q18 (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x112)))))))))) (Alphabet.Expr (letters (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run
            (q79.run x112))))))))))) (port (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x112)))))))))) (q54 (q61.run (q68.run (q72.run (q79.run x112))))))) _ _) (Alphabet.Expr (letters (q2 (q13.run
            (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x112))))))))))) (port (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x112)))))))))) (q18 (q32.run (q50.run (q53.run
            (q61.run (q68.run (q72.run (q79.run x112)))))))))) (fun x => Alphabet.Expr (letters (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x112))))))))))) (port (q2 (q13.run (q17.run (q32.run
            (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x112)))))))))) (q54 (q61.run (q68.run (q72.run (q79.run x112))))))) _ (Alphabet.Expr.map (route (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run
            (q79.run x112)))))))))) (have this := q62 (q68.run (q72.run (q79.run x112))); this))) (q33 (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x112))))))))))))) (Assign.panel (q80 x112) (q69 (q72.run (q79.run x112))) (q14
            (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x112)))))))))))))) := (fun (q78 : Firing q71) (q79 : Reidx q72.stage) (q80 : (i : ShelfModel.Sample) → Assign (q73 (q79.run i)))
          (q81 : Rep q79.stage q78 q80) => have q82 := (Transfer.Prog.models_push _ q4 (fixed Frame) _ z.f _ (fun i => q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run i))))))))))
          (@Transfer.Prog.models_empty q79.stage) (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ q64 q68) q72) q79) :); have q83 := (Transfer.Prog.models_push _ q66 (modes z) _ q67 _ (fun i => q69 (q72.run
          (q79.run i))) q82 (@Rep.reidx _ _ _ q67 _ (@Rep.reidx _ _ _ q67 q69 q70 q72) q79) :); have q85 := (Transfer.Prog.models_push _ q84 (beds z) _ q71 _ (fun i => q73 (q79.run i)) q83 (@Rep.reidx _ _ _ q71 q73 q74 q79) :);
          have q91 := (Transfer.Prog.models_push _ (fun ρ => Assign ρ.2) (firings q71) _ q78 _ q80 (@Transfer.Prog.models_push _ _ q75 _ _ q71 _ _ q82 (@Rep.reidx _ _ _ q71 q73 q74 q79)) q81 :); have q92 := (Transfer.Prog.models_push _
          (fun ρ => Option ρ.1.1.2.K.V) (modes z) _ q67 _ (fun i => q69 (q72.run (q79.run i))) q91 (Rep.reidx (@Rep.reidx _ _ _ q67 q69 q70 q72) q79) :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard
          (Type 1)) _ q10 _ (fun i => Alphabet.Claim (letters (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run i)))))))))))) (@Transfer.Prog.models_empty q79.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) q7 _ _ _ _ _ (@Transfer.Prog.models_empty q79.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _ q82))) :); have q96 := (Transfer.Prog.models_push _ q12 q16 _ g _ (fun i => q14
          (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run i))))))))) q93 (Rep.reidx q95 q79) :); have q97 := (Rep.reidx (@Rep.reidx _ _ _ b.val _ (@Rep.reidx _ _ _ b.val _
          (@Rep.reidx _ _ _ b.val q54 q55 q61) q68) q72) q79 :); have q98 := (Transfer.Prog.models_push _ q23 (Input.shapes z) _ b.val _ (fun i => q54 (q61.run (q68.run (q72.run (q79.run i))))) q82 q97 :);
          have q99 := (Transfer.Prog.rep_read _ _ _ _ _ (@socket._proof_1 z b) _ q98 :); let q100 := (fun i => port (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run i)))))))))) (q54 (q61.run (q68.run
          (q72.run (q79.run i))))) :); have q101 := (Transfer.Prog.models_push _ q7 (fixed Alphabet) _ (abc z) _ (fun i => letters (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run i)))))))))))
          (@Transfer.Prog.models_empty q79.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _ q82) :); have q102 := (@Transfer.Prog.models_push q79.stage (Sigma q7) q26 q27 (Transfer.Prog.push PUnit.{1} q7
          (fixed Alphabet) Transfer.Prog.empty (abc z)) q86 (fun i => ⟨PUnit.unit, letters (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run i))))))))))⟩) q100 q101 q99 :);
          have q103 := (Transfer.Prog.rep_read _ _ _ _ _ (@seeAll._proof_1 z b) _ q98 :); have q104 := (@Transfer.Prog.models_push q79.stage (Sigma q26) q43 (sensors q86) (Transfer.Prog.push (Sigma q7) q26 q27
          (Transfer.Prog.push PUnit.{1} q7 (fixed Alphabet) Transfer.Prog.empty (abc z)) q86) (q28.eye b) (fun i => ⟨⟨PUnit.unit, letters (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run
          (q79.run i))))))))))⟩, port (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run i)))))))))) (q54 (q61.run (q68.run (q72.run (q79.run i)))))⟩) (fun i => eye (q2 (q13.run (q17.run (q32.run (q50.run
          (q53.run (q61.run (q68.run (q72.run (q79.run i)))))))))) (q54 (q61.run (q68.run (q72.run (q79.run i)))))) q102 q103 :); have q105 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) q104
          (@Transfer.tr_std q79.stage ℝ 0) :); have q108 := (Rep.reidx (Rep.reidx (Rep.reidx q107 q68) q72) q79 :); have q109 := (Transfer.Prog.models_push _ q23 (Input.shapes z) _ a.val _ (fun i => q18 (q32.run (q50.run (q53.run (q61.run
          (q68.run (q72.run (q79.run i)))))))) q82 q108 :); have q110 := (Transfer.Prog.rep_read _ _ _ _ _ (@socket._proof_1 z a) _ q109 :); have q111 := (@Transfer.Prog.models_push q79.stage (Sigma q7) q26 q27
          (Transfer.Prog.push PUnit.{1} q7 (fixed Alphabet) Transfer.Prog.empty (abc z)) q29 (fun i => ⟨PUnit.unit, letters (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run i))))))))))⟩) (fun i => port
          (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run i)))))))))) (q18 (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run i))))))))) q101 q110 :);
          have q112 := (@Transfer.Prog.models_push q79.stage (Sigma q26) (fun ρ => ρ.1.2.Target) q27 (Transfer.Prog.push (Sigma q7) q26 q27 (Transfer.Prog.push PUnit.{1} q7 (fixed Alphabet) Transfer.Prog.empty (abc z)) q29) q86 (fun i =>
          ⟨⟨PUnit.unit, letters (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run i))))))))))⟩, port (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run i)))))))))) (q18
          (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run i))))))))⟩) q100 q111 q99 :); have q113 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) (Input.Map z a b) _ f _ (fun i => q62 (q68.run (q72.run
          (q79.run i)))) (@Transfer.Prog.models_push _ _ q58 _ _ b.val _ _ q109 q97) (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f q62 q63 q68) q72) q79) :); have q114 := (Transfer.Prog.rep_read _ _ _ _ _
          (@patch._proof_1 z a b f) _ q113 :); have q115 := (@Transfer.Prog.models_push q79.stage ((ρ : Sigma q26) × ρ.1.2.Target) (fun ρ => Alphabet.WireMap ρ.1.1.2 ρ.1.2 ρ.2) (maps q29 q86) (Transfer.Prog.push (Sigma q26) (fun ρ =>
          ρ.1.2.Target) q27 (Transfer.Prog.push (Sigma q7) q26 q27 (Transfer.Prog.push PUnit.{1} q7 (fixed Alphabet) Transfer.Prog.empty (abc z)) q29) q86) (q28.route f) (fun i => ⟨⟨⟨PUnit.unit, letters (q2 (q13.run (q17.run (q32.run
          (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run i))))))))))⟩, port (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run i)))))))))) (q18 (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run
          (q79.run i))))))))⟩, port (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run i)))))))))) (q54 (q61.run (q68.run (q72.run (q79.run i)))))⟩) (fun i => route (q2 (q13.run (q17.run (q32.run (q50.run
          (q53.run (q61.run (q68.run (q72.run (q79.run i)))))))))) (have this := q62 (q68.run (q72.run (q79.run i))); this)) q112 q114 :); have q117 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) q35 _ x _
          (fun i => q33 (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run i))))))) q115 (Rep.reidx (Rep.reidx q116 q72) q79) :); have q118 := (@Transfer.Prog.models_push q79.stage ((_ : Sigma q43) × ℝ) (fun ρ =>
          Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) (exprs q86) (Transfer.Prog.push (Sigma q43) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push (Sigma q26) q43 (sensors q86) (Transfer.Prog.push (Sigma q7) q26 q27 (Transfer.Prog.push PUnit.{1} q7
          (fixed Alphabet) Transfer.Prog.empty (abc z)) q86) (q28.eye b)) 0) q87 (fun i => ⟨⟨⟨⟨PUnit.unit, letters (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run i))))))))))⟩, port (q2 (q13.run (q17.run
          (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run i)))))))))) (q54 (q61.run (q68.run (q72.run (q79.run i)))))⟩, eye (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run i)))))))))) (q54
          (q61.run (q68.run (q72.run (q79.run i)))))⟩, 0⟩) (fun i => DFunLike.coe (Alphabet.Expr.map (route (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run i)))))))))) (have this := q62 (q68.run (q72.run
          (q79.run i))); this))) (q33 (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run i)))))))) q105 (Transfer.Prog.rep_read _ _ _ _ _ q106 _ q117) :); have q119 := (Transfer.Prog.rep_read _ _ _ _ _ (@see._proof_1 (abc z) q86
          (q28.eye b) 0 q87) _ q118 :); have q120 := (@Transfer.Prog.models_push q79.stage ((_ : PUnit.{1}) × Type 1) (fun ρ => ρ.2) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard
          (Type 1)) Transfer.Prog.empty q10) q88 (fun i => ⟨PUnit.unit, Alphabet.Claim (letters (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run i)))))))))))⟩) (fun (x137 : ShelfModel.Sample) =>
          @Alphabet.Claim.mk (letters (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x137))))))))))) (port (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run
          (q79.run x137)))))))))) (q54 (q61.run (q68.run (q72.run (q79.run x137)))))) (eye (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x137)))))))))) (q54 (q61.run (q68.run (q72.run
          (q79.run x137)))))) 0 (@DFunLike.coe (@AddMonoidHom (Alphabet.Expr (letters (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x137))))))))))) (port (q2 (q13.run (q17.run (q32.run (q50.run
          (q53.run (q61.run (q68.run (q72.run (q79.run x137)))))))))) (q18 (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x137)))))))))) (Alphabet.Expr (letters (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run
          (q68.run (q72.run (q79.run x137))))))))))) (port (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x137)))))))))) (q54 (q61.run (q68.run (q72.run (q79.run x137))))))) _ _) (Alphabet.Expr (letters
          (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x137))))))))))) (port (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x137)))))))))) (q18 (q32.run (q50.run
          (q53.run (q61.run (q68.run (q72.run (q79.run x137)))))))))) (fun x => Alphabet.Expr (letters (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x137))))))))))) (port (q2 (q13.run (q17.run (q32.run
          (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x137)))))))))) (q54 (q61.run (q68.run (q72.run (q79.run x137))))))) _ (Alphabet.Expr.map (route (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run
          (q79.run x137)))))))))) (have this := q62 (q68.run (q72.run (q79.run x137))); this))) (q33 (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x137))))))))) q93 q119 :); have q121 := (Transfer.Prog.rep_read _ _ _ _ _
          (@HFinset.instSingletonEl._proof_1 q10 q88) _ q120 :); have q122 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.2) q16 _ q89 _ (fun (x139 : ShelfModel.Sample) => @singleton (Alphabet.Claim (letters (q2 (q13.run (q17.run
          (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x139)))))))))))) (Finset (Alphabet.Claim (letters (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x139))))))))))))) _
          (@Alphabet.Claim.mk (letters (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x139))))))))))) (port (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run
          (q79.run x139)))))))))) (q54 (q61.run (q68.run (q72.run (q79.run x139)))))) (eye (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x139)))))))))) (q54 (q61.run (q68.run (q72.run
          (q79.run x139)))))) 0 (@DFunLike.coe (@AddMonoidHom (Alphabet.Expr (letters (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x139))))))))))) (port (q2 (q13.run (q17.run (q32.run (q50.run
          (q53.run (q61.run (q68.run (q72.run (q79.run x139)))))))))) (q18 (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x139)))))))))) (Alphabet.Expr (letters (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run
          (q68.run (q72.run (q79.run x139))))))))))) (port (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x139)))))))))) (q54 (q61.run (q68.run (q72.run (q79.run x139))))))) _ _) (Alphabet.Expr (letters
          (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x139))))))))))) (port (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x139)))))))))) (q18 (q32.run (q50.run
          (q53.run (q61.run (q68.run (q72.run (q79.run x139)))))))))) (fun x => Alphabet.Expr (letters (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x139))))))))))) (port (q2 (q13.run (q17.run (q32.run
          (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x139)))))))))) (q54 (q61.run (q68.run (q72.run (q79.run x139))))))) _ (Alphabet.Expr.map (route (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run
          (q79.run x139)))))))))) (have this := q62 (q68.run (q72.run (q79.run x139))); this))) (q33 (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x139)))))))))) q96 q121 :); have q123 := (Transfer.Prog.rep_read _ _ _ _ _
          (@HFinset.instUnionEl._proof_1 q10 g q89) _ q122 :); have q124 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim (letters ρ.1.1.1.2))) q16 _ q90 _ (fun (x141 : ShelfModel.Sample) => @Union.union (Finset
          (Alphabet.Claim (letters (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x141))))))))))))) _ (q14 (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x141)))))))))
          (@singleton (Alphabet.Claim (letters (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x141)))))))))))) (Finset (Alphabet.Claim (letters (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run
          (q68.run (q72.run (q79.run x141))))))))))))) _ (@Alphabet.Claim.mk (letters (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x141))))))))))) (port (q2 (q13.run (q17.run (q32.run (q50.run
          (q53.run (q61.run (q68.run (q72.run (q79.run x141)))))))))) (q54 (q61.run (q68.run (q72.run (q79.run x141)))))) (eye (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x141)))))))))) (q54 (q61.run
          (q68.run (q72.run (q79.run x141)))))) 0 (@DFunLike.coe (@AddMonoidHom (Alphabet.Expr (letters (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x141))))))))))) (port (q2 (q13.run (q17.run
          (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x141)))))))))) (q18 (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x141)))))))))) (Alphabet.Expr (letters (q2 (q13.run (q17.run (q32.run (q50.run
          (q53.run (q61.run (q68.run (q72.run (q79.run x141))))))))))) (port (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x141)))))))))) (q54 (q61.run (q68.run (q72.run (q79.run x141))))))) _ _)
          (Alphabet.Expr (letters (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x141))))))))))) (port (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x141))))))))))
          (q18 (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x141)))))))))) (fun x => Alphabet.Expr (letters (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x141))))))))))) (port (q2
          (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x141)))))))))) (q54 (q61.run (q68.run (q72.run (q79.run x141))))))) _ (Alphabet.Expr.map (route (q2 (q13.run (q17.run (q32.run (q50.run (q53.run
          (q61.run (q68.run (q72.run (q79.run x141)))))))))) (have this := q62 (q68.run (q72.run (q79.run x141))); this))) (q33 (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x141))))))))))) q92 q123 :);
          have q125 := (Transfer.Prog.rep_read _ _ _ _ _ (@Firing.panel._proof_1 z q71 q78 q67 q90) _ q124 :); have q127 := (@Transfer.Prog.models_push q79.stage (Sigma q84) q126 (songs q71 q67) (Transfer.Prog.push (Sigma q66) q84 (beds z)
          (Transfer.Prog.push (Sigma q4) q66 (modes z) (Transfer.Prog.push PUnit.{1} q4 (fixed Frame) Transfer.Prog.empty z.f) q67) q71) (Firing.panel q78 q67 q90) (fun i => ⟨⟨⟨PUnit.unit, q2 (q13.run (q17.run (q32.run (q50.run (q53.run
          (q61.run (q68.run (q72.run (q79.run i)))))))))⟩, q69 (q72.run (q79.run i))⟩, q73 (q79.run i)⟩) (fun (x144 : ShelfModel.Sample) => @Assign.panel (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run
          (q79.run x144)))))))))) (q73 (q79.run x144)) (q80 x144) (q69 (q72.run (q79.run x144))) (@Union.union (Finset (Alphabet.Claim (letters (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run
          (q79.run x144))))))))))))) _ (q14 (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x144))))))))) (@singleton (Alphabet.Claim (letters (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run
          (q72.run (q79.run x144)))))))))))) (Finset (Alphabet.Claim (letters (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x144))))))))))))) _ (@Alphabet.Claim.mk (letters (q2 (q13.run (q17.run
          (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x144))))))))))) (port (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x144)))))))))) (q54 (q61.run (q68.run (q72.run
          (q79.run x144)))))) (eye (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x144)))))))))) (q54 (q61.run (q68.run (q72.run (q79.run x144)))))) 0 (@DFunLike.coe (@AddMonoidHom (Alphabet.Expr
          (letters (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x144))))))))))) (port (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x144)))))))))) (q18 (q32.run
          (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x144)))))))))) (Alphabet.Expr (letters (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x144))))))))))) (port (q2 (q13.run (q17.run (q32.run
          (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x144)))))))))) (q54 (q61.run (q68.run (q72.run (q79.run x144))))))) _ _) (Alphabet.Expr (letters (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run
          (q79.run x144))))))))))) (port (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x144)))))))))) (q18 (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x144)))))))))) (fun x =>
          Alphabet.Expr (letters (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x144))))))))))) (port (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x144))))))))))
          (q54 (q61.run (q68.run (q72.run (q79.run x144))))))) _ (Alphabet.Expr.map (route (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x144)))))))))) (have this := q62 (q68.run (q72.run
          (q79.run x144))); this))) (q33 (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x144)))))))))))) q85 q125 :); have q128 := (Transfer.Prog.rep_read _ _ _ _ _ (@Firing.panel._proof_1 z q71 q78 q67 g) _
          (@Transfer.Prog.models_push _ _ _ q16 _ g _ _ q92 (Rep.reidx q95 q79)) :); have q130 := (@Transfer.Prog.models_push q79.stage (Sigma q126) q129 (songs q71 q67) (Transfer.Prog.push (Sigma q84) q126 (songs q71 q67)
          (Transfer.Prog.push (Sigma q66) q84 (beds z) (Transfer.Prog.push (Sigma q4) q66 (modes z) (Transfer.Prog.push PUnit.{1} q4 (fixed Frame) Transfer.Prog.empty z.f) q67) q71) (Firing.panel q78 q67 q90)) (Firing.panel q78 q67 g) (fun
          (x147 : ShelfModel.Sample) => @Sigma.mk (Sigma q84) q126 (⟨⟨⟨PUnit.unit, q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x147)))))))))⟩, q69 (q72.run (q79.run x147))⟩, q73 (q79.run x147)⟩)
          (@Assign.panel (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x147)))))))))) (q73 (q79.run x147)) (q80 x147) (q69 (q72.run (q79.run x147))) (@Union.union (Finset (Alphabet.Claim (letters (q2
          (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x147))))))))))))) _ (q14 (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x147))))))))) (@singleton (Alphabet.Claim (letters
          (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x147)))))))))))) (Finset (Alphabet.Claim (letters (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run
          (q79.run x147))))))))))))) _ (@Alphabet.Claim.mk (letters (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x147))))))))))) (port (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run
          (q68.run (q72.run (q79.run x147)))))))))) (q54 (q61.run (q68.run (q72.run (q79.run x147)))))) (eye (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x147)))))))))) (q54 (q61.run (q68.run (q72.run
          (q79.run x147)))))) 0 (@DFunLike.coe (@AddMonoidHom (Alphabet.Expr (letters (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x147))))))))))) (port (q2 (q13.run (q17.run (q32.run (q50.run
          (q53.run (q61.run (q68.run (q72.run (q79.run x147)))))))))) (q18 (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x147)))))))))) (Alphabet.Expr (letters (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run
          (q68.run (q72.run (q79.run x147))))))))))) (port (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x147)))))))))) (q54 (q61.run (q68.run (q72.run (q79.run x147))))))) _ _) (Alphabet.Expr (letters
          (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x147))))))))))) (port (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x147)))))))))) (q18 (q32.run (q50.run
          (q53.run (q61.run (q68.run (q72.run (q79.run x147)))))))))) (fun x => Alphabet.Expr (letters (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x147))))))))))) (port (q2 (q13.run (q17.run (q32.run
          (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x147)))))))))) (q54 (q61.run (q68.run (q72.run (q79.run x147))))))) _ (Alphabet.Expr.map (route (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run
          (q79.run x147)))))))))) (have this := q62 (q68.run (q72.run (q79.run x147))); this))) (q33 (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run x147))))))))))))) (fun i => Assign.panel (q80 i) (q69 (q72.run (q79.run i))) (q14
          (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run (q79.run i)))))))))) q127 q128 :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q130 :) :); (@Transfer.tr_all q72.stage (firings q71) (fun i => Assign
          (q73 i)) (fun p => Firing.panel p q67 q90 ≤ Firing.panel p q67 g) (fun i p => Assign.panel p (q69 (q72.run i)) (q14 (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run
          (q72.run i))))))) ∪ {{ target := port (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run (q72.run i))))))))) (q54 (q61.run (q68.run (q72.run i)))), sensor := eye (q2 (q13.run (q17.run (q32.run (q50.run (q53.run
                                   (q61.run (q68.run (q72.run i))))))))) (q54 (q61.run (q68.run (q72.run i)))), offset := 0, expr := DFunLike.coe (Alphabet.Expr.map (route (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run
                                   (q72.run i))))))))) (have this := q62 (q68.run (q72.run i)); this))) (q33 (q50.run (q53.run (q61.run (q68.run (q72.run i)))))) }}) ≤ Assign.panel p (q69 (q72.run i)) (q14 (q17.run (q32.run (q50.run
          (q53.run (q61.run (q68.run (q72.run i))))))))) q77 q132 :) :); (Transfer.tr_all (beds z) _ (fun x => ∀ (p : Firing x), Firing.panel p q67 q90 ≤ Firing.panel p q67 g) (fun i x => ∀ (p : Assign x), Assign.panel p (q69 i) (q14
          (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run i)))))) ∪ {{ target := port (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run i)))))))) (q54 (q61.run (q68.run i))), sensor := eye (q2 (q13.run (q17.run
                                                                               (q32.run (q50.run (q53.run (q61.run (q68.run i)))))))) (q54 (q61.run (q68.run i))), offset := 0, expr := DFunLike.coe (Alphabet.Expr.map (route (q2 (q13.run
                                                                               (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run i)))))))) (have this := q62 (q68.run i); this))) (q33 (q50.run (q53.run (q61.run
          (q68.run i))))) }}) ≤ Assign.panel p (q69 i) (q14 (q17.run (q32.run (q50.run (q53.run (q61.run (q68.run i)))))))) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) q4 _ _ z.f _ _
          (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ q64 q68))) q134 :) :); have q137 := (Transfer.tr_all (modes z) _ (fun v => ∀ (x : Bed z) (p : Firing x), Firing.panel p v q90 ≤ Firing.panel p v g) (fun i v => ∀ (x : Slab
          (Catalog.Sym (Catalog.tokens (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run i))))))).C))) (p : Assign x), Assign.panel p v (q14 (q17.run (q32.run (q50.run (q53.run
          (q61.run i))))) ∪ {{ target := port (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run i))))))) (q54 (q61.run i)), sensor := eye (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run i))))))) (q54
                                 (q61.run i)), offset := 0, expr := DFunLike.coe (Alphabet.Expr.map (route (q2 (q13.run (q17.run (q32.run (q50.run (q53.run (q61.run i))))))) (have this := q62 i; this))) (q33 (q50.run (q53.run
          (q61.run i)))) }}) ≤ Assign.panel p v (q14 (q17.run (q32.run (q50.run (q53.run (q61.run i))))))) (Transfer.Prog.rep_readType _ q66 _ _ q65) q136 :); have q140 := (fun (q138 : ShelfModel.Sample) => q0 _ _ (q51 (q53.run
          (q61.run q138))) (q54 (q61.run q138)) (q62 q138) :); (Transfer.doneBase q61.stage _ (Transfer.finish _ _ q137 q140) :) :); (Transfer.discharge _ _ (Input.Map z a b) _ _ q60 q142 :) :); (Transfer.discharge _ _
          (Input.shapes z) _ _ q52 q144 :) :); (Transfer.dischargeProof _ _ _ i _ q49 q146 :) :); (Transfer.discharge _ _ q35 _ _ q31 q147 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) q4 _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q13))) q148 :) :); (Transfer.discharge _ _ q16 _ _ (Transfer.Prog.rep_readType _ q12 _ _ q11) q150 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q152 :)
        exact Transfer.doneClose _ _ q154); clear f g hg x i hx; intro capture g capture x i capture f)
    intro v u p; apply Assign.add_claim
    unfold Assign.probe; dsimp
    rw [Assign.render_map]
    refine le_trans ?_ (p.probe_le v g i)
    have h := Test.pull_mono (ping_wire v (d:=0) f) (p.render x)
    rw [Test.pull_pull] at h; exact h
