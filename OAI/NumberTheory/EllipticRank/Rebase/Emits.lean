-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Rebase.Shade

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

open HX.Obj
namespace Span
attribute [local implicit_reducible] sheets
variable {z : Plates true} [Rooted z] (b : Span z)

variable {s p q x y m n A}
variable (hs : b.paper.Live s) (hp : b.paper.Has p) (hq : b.paper.Seat q)
variable (hx : b.paper.Width x) (hy : b.paper.Width y)
variable (hm : b.paper.Valid m) (hn : b.paper.Valid n)
variable (ha : b.paper.CheapB A) (g : b.paper.FliesB s p m n A)
include hs hp hx hy ha

theorem muted {e} (he : b.paper.Seat e)
    (k : z.Sky s p (z.vertical p (z.powMat p e) * z.atPrime p A))
    {f : b.paper.Y₂ s p ⟶ₕ b.paper.Y₂ s p}
    (h : Sends (b.ry₂ s p) (b.ry₂ s p)
      (z.air.fly₂ s p (z.vertical p (z.powMat p e) * z.atPrime p A)) f)
    {o} {u v : (b.paper.Y₂ s p).El o} (w : u.pair v ∈ₕ b.paper.shadow s p x y A) :
    f u = b.paper.ver₂ s p (b.paper.powMat p e) v := by
  have x' : b.paper.Wide (x+b.paper.floorWide) := by (set_option backward.isDefEq.respectTransparency false in
                                                      rename_i qi1
                                                      let q2 := (paper b).toParams
                                                      let q3 := Params.floorWide q2
                                                      let q4 := x + q3
                                                      have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                      let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                      let q7 := Tropic.Op.sub q6 q3 q4
                                                      let q8 := Tropic.Step.one q6
                                                      have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                      let q10 := Params.d q2
                                                      let q11 := Scale.v q10
                                                      let q12 : (Tropic.Basis q6) := { base := 15, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => x) fun h => q3) (Tropic.fork q6 2 (fun h => q4) (Tropic.fork q6 3
                                                                                         (fun h => q7) fun h => Tropic.Op.sub q6 q3 q8))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => q8) fun h => Tropic.Op.inv q6 2) (Tropic.fork q6 7
                                                        (fun h => Tropic.Step.cost q6 q3) (Tropic.fork q6 8 (fun h => q11) fun h => Tropic.Step.cost q6 q11))) }
                                                      have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q12 0 x 15 rfl rfl) _ _ (Tropic.spot_intro q6 q12 1 q3 15 rfl rfl) _ _ (Tropic.spot_intro q6 q12 2 q4 15 rfl rfl) (@Eq.refl
                                                        (NSA.Obj.El (fixed ℝ)) q4)
                                                      have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q12 3 q7 15 rfl rfl) _ _ (Tropic.spot_intro q6 q12 2 q4 15 rfl rfl) _ _ (Tropic.spot_intro q6 q12 1 q3 15 rfl rfl)
                                                        (Tropic.Op.subRow q6 q3 q4)
                                                      have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ (Tropic.Lin.rzNeg _ _ _ q14)
                                                      have q16 := Tropic.Lin.ofGood _ _ true q7 false _ _ (Tropic.spot_intro q6 q12 0 x 15 rfl rfl) (@And.left _ _ hx)
                                                      have q17 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q15) (Tropic.Pack.spot (Nat.pow 15 0)) q16
                                                      have q20 := Tropic.spot_intro q6 q12 6 (Tropic.Op.inv q6 2) 15 rfl rfl
                                                      have q21 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q6 2)
                                                      have q22 := Tropic.Lin.rscale _ _ _ _ q20 _ _ (Tropic.spot_intro q6 q12 5 q8 15 rfl rfl) _ _ q21
                                                      have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q12 _ (@Tropic.Lin.radd q6 q12 _ _ (@Tropic.spot_intro q6 q12 4 _ 15 rfl rfl) q8 _
                                                        (@Tropic.spot_intro q6 q12 5 q8 15 rfl rfl) q3 _ (Tropic.spot_intro q6 q12 1 q3 15 rfl rfl) (@Tropic.Op.subRow q6 q3 q8))) _ (Tropic.Lin.rzNeg _ _ _ q22)
                                                      have q24 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ q23
                                                      have q25 := Tropic.Lin.ofGood _ _ true q4 false _ _ (Tropic.spot_intro q6 q12 0 x 15 rfl rfl) (@And.left _ _ hx)
                                                      have q26 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q24) (Tropic.Pack.spot (Nat.pow 15 0)) q25
                                                      have q29 := fun (q27 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q3 q8)) => @Iff.mp (1 < q3) _ (Tropic.Op.ltNot q6 q8 q3) (@And.left _ _ (@Params.gaps_floorWide q2)) (@Iff.mpr _ _
                                                        (@Tropic.Op.leSub q6 q3 q8) (@Tropic.Step.sign_cover q6 _ q27))
                                                      have q30 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ (@Tropic.spot_intro q6 q12 4 _ 15 rfl rfl) (Classical.byContradiction q29)
                                                      have q33 := fun (q31 : ¬Tropic.Good q6 true false (Tropic.Op.inv q6 2)) => Tropic.Op.scalePos _ _ _ _ q21 (Tropic.Step.sign_cover _ _ q31)
                                                      have q34 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ q20 (Classical.byContradiction q33)
                                                      have q35 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 6)) q34 2
                                                      have q36 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 4)) q30 _ q35
                                                      have q38 := fun (q19 : ¬Tropic.Good q6 true false q4) => Tropic.Lin.finish q6 q12 true q4 false (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.spot_intro q6 q12 2 q4 15 rfl rfl)
                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1)))
                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot
                                                        (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 6)) 2) (Tropic.Pack.swap
                                                        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 5)) 1)))))) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.times (Tropic.Pack.spot
                                                        (Nat.pow 15 6)) 2))) (Tropic.Lin.plus _ _ _ _ _ q26 _ q36) 0 (@Tropic.checked q6 q12 _ 15 rfl rfl) q19
                                                      let q40 := Tropic.Step.two q6
                                                      let q41 := q2.toSettings
                                                      have q42 := @Iff.mp _ (¬Tropic.Cmp q6 q40 (Scale.v q41.G) q8) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                                      have q43 := Tropic.Step.cmp_link q6 (Scale.v q41.sharp) (Scale.v q41.G) q8 (@And.right _ _ (@And.right _ _ (@Settings.on_G _))) (Tropic.Step.cmp_z _ _ _ _ q42)
                                                      have q44 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q12 _ _ (@Tropic.Mag.ofOne q6 q12 _ (Tropic.spot_intro q6 q12 5 q8 15 rfl rfl))) _ (@Tropic.Mag.marked q6 q12 _ q3 _
                                                        (@Tropic.spot_intro q6 q12 7 _ 15 rfl rfl) (@Tropic.Mag.rightMark q6 _ q11 q3 (@Tropic.Mag.rootMark q6 _)))
                                                      have q45 := @Iff.mp _ (¬Tropic.Cmp q6 (Params.slotCap q2) q3 q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                      have q46 := Tropic.spot_intro q6 q12 7 (Tropic.Step.cost q6 q3) 15 rfl rfl
                                                      have q47 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 q11 q3)
                                                      have q48 := Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q6 q12 1 q3 15 rfl rfl) _ _ q46 (Tropic.Step.cost_lb q6 q3) (Tropic.Step.cmp_z _ _ _ _ q45) q47
                                                      have q58 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ (@Tropic.Lin.rzNeg q6 q12 _ (@Tropic.Lin.radd q6 q12 _ _ (@Tropic.spot_intro q6 q12 4 _ 15 rfl rfl) q8 _
                                                        (Tropic.spot_intro q6 q12 5 q8 15 rfl rfl) q3 _ (Tropic.spot_intro q6 q12 1 q3 15 rfl rfl) (@Tropic.Op.subRow q6 q3 q8)))
                                                      have q61 := fun (q59 : ¬Tropic.Good q6 true false q8) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q59)
                                                      have q62 := Tropic.Lin.ofGood _ _ _ x _ _ _ (Tropic.spot_intro q6 q12 5 q8 15 rfl rfl) (Classical.byContradiction q61)
                                                      have q63 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true x _ q58) (Tropic.Pack.spot (Nat.pow 15 5)) q62
                                                      have q92 := @Iff.mp _ (¬Tropic.Cmp q6 q3 q11 q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                      have q93 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q41.u) q11 q8) (@Iff.refl _) (@And.left _ _ (@Params.gaps_d q2))
                                                      have q94 := Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q6 q12 8 q11 15 rfl rfl) _ _ (@Tropic.spot_intro q6 q12 9 _ 15 rfl rfl) (Tropic.Step.cost_lb q6 q11)
                                                        (Tropic.Step.cmp_z _ _ _ _ q93) q47
                                                      have q95 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q12 _ q11 _ (@Tropic.spot_intro q6 q12 9 _ 15 rfl rfl) (@Tropic.Mag.leftMark q6 _ q11 q3 (@Tropic.Mag.rootMark q6 _))) _ q94
                                                      have q96 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q12 _ _ (@Tropic.Mag.ofOne q6 q12 _ (Tropic.spot_intro q6 q12 5 q8 15 rfl rfl))) _ q95
                                                      have q97 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q12 5 q8 15 rfl rfl) _ _ (Tropic.spot_intro q6 q12 8 q11 15 rfl rfl) q92 q43 _ q96 (@Tropic.checked q6 q12 _ 15 rfl rfl)
                                                      have q140 := fun (q1 : ¬Params.Wide q2 q4) => have q108 := (fun (q53 : ¬Tropic.Good q6 false false x) => have q68 := (fun (q66 : Tropic.Good q6 true true x) =>
                                                        have q67 := (Tropic.Step.sign_zero q6 x (@And.left _ _ hx) q66 :); (q53 q67 :) :); have q70 := (fun (q57 : ¬Tropic.Promo q6 true x q4) => have q64 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                        (Tropic.spot_intro q6 q12 2 q4 15 rfl rfl) q57 :); have q65 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) q64 (Tropic.Pack.spot (Nat.pow 15 4))
                                                        (@Tropic.Lin.ofGood q6 q12 _ x _ _ _ (@Tropic.spot_intro q6 q12 4 _ 15 rfl rfl) (Classical.byContradiction q29)) :); (Tropic.Lin.finish q6 q12 true x true (Tropic.Pack.spot
                                                        (Nat.pow 15 0)) (Tropic.spot_intro q6 q12 0 x 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                        (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                        (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                        (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Lin.plus _ _ _ _ _ q63 _ q65) 0 (@Tropic.checked q6 q12 _ 15 rfl rfl) q68 :) :); have q72 := (fun
                                                        (q56 : ¬Tropic.Good q6 true false q4) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q70) (Tropic.Step.sign_cover _ _ q56) :); have q76 := (Tropic.Mag.weak _ _ _ _ _ _
                                                        (Tropic.spot_intro q6 q12 0 x 15 rfl rfl) _ _ (Tropic.spot_intro q6 q12 5 q8 15 rfl rfl) (@And.right _ _ hx) q53 (Tropic.Mag.rootMark q6 q11) :);
                                                        have q77 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q70) :); have q85 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q70) :); have q99 := (fun
                                                        (q73 : ¬Tropic.Cmp q6 q11 q4 q8) => have q80 := (fun (q75 : Tropic.Cmp q6 q40 q4 x) => have q78 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q12 2 q4 15 rfl rfl) _ _
                                                        (Tropic.spot_intro q6 q12 0 x 15 rfl rfl) q75 (Tropic.Step.cmp_link _ q40 _ _ q77 q53) (Tropic.Mag.twoMark q6 q11) :); have q79 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                        (Tropic.spot_intro q6 q12 5 q8 15 rfl rfl) _ _ (Tropic.spot_intro q6 q12 2 q4 15 rfl rfl) q73 q43 _ (Tropic.Mag.plus _ _ _ _ q76 _ q78) (@Tropic.checked q6 q12 _ 15 rfl rfl) :);
                                                        (Tropic.Mag.finish _ _ q79 :) :); have q81 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q12 0 x 15 rfl rfl) q80 :); have q87 := (fun
                                                        (q74 : ¬Tropic.Promo q6 true q4 q3) => have q82 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q12 1 q3 15 rfl rfl) q74 :); have q83 := (Tropic.Lin.plus _ _ _ _
                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q81 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) q82 :); have q84 := (Tropic.Lin.plus _ _ _ _ _
                                                        (@Tropic.Lin.ofZero q6 q12 _ q4 _ q13) _ q83 :); (Tropic.Lin.finish q6 q12 true q4 true (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.spot_intro q6 q12 2 q4 15 rfl rfl) (Tropic.Pack.plus
                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus
                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) q84 0 (@Tropic.checked q6 q12 _ 15 rfl rfl) q85 :) :);
                                                        have q88 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q87) :); have q89 := (Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q6 q12 2 q4 15 rfl rfl) _ _
                                                        (Tropic.spot_intro q6 q12 1 q3 15 rfl rfl) q88 (Tropic.Step.cmp_link _ q40 _ _ q77 q53) q47 :); have q90 := (Tropic.Mag.plus _ _ _ _ q44 _ (Tropic.Mag.plus _ _ _ _ q48 _ q89) :);
                                                        have q91 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q12 5 q8 15 rfl rfl) _ _ (Tropic.spot_intro q6 q12 2 q4 15 rfl rfl) q73 q43 _ q90
                                                        (@Tropic.checked q6 q12 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q91 q97) :) :); have q100 := (@And.intro (0 ≤ q4) (Scale.Mod q10 q4)
                                                        (Classical.byContradiction q72) (Classical.byContradiction q99) :); have q102 := (fun (q55 : ¬Tropic.Good q6 true false q7) => have q101 := (@And.intro (Params.Width q2 q4) _ q100
                                                        (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q3 q4) (@Tropic.Step.sign_cover q6 q7 q55)) :); (q1 q101 :) :); have q104 := (fun (q54 : Tropic.Promo q6 false x q7) =>
                                                        Tropic.Step.promo_sign _ _ _ _ q54 (Classical.byContradiction q102) :); have q105 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q12 3 q7 15 rfl rfl) q104 :);
                                                        have q106 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q12 _ x _ q15) (Tropic.Pack.spot (Nat.pow 15 3)) q105 :); (Tropic.Lin.finish q6 q12 true x true (Tropic.Pack.spot
                                                        (Nat.pow 15 0)) (Tropic.spot_intro q6 q12 0 x 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0))
                                                        (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3))
                                                        (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))) (Tropic.Pack.spot (Nat.pow 15 3))) q106 0 (@Tropic.checked q6 q12 _ 15 rfl rfl) q68 :) :);
                                                        have q110 := (fun (q52 : Tropic.Cmp q6 q40 q3 x) => Tropic.Step.cmp_link _ _ _ _ q52 (Tropic.Step.cmp_z _ _ _ _ q45) (Classical.byContradiction q108) :);
                                                        have q111 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q12 0 x 15 rfl rfl) q110 :); have q116 := (fun (q51 : ¬Tropic.Cmp q6 q40 q3 q4) =>
                                                        have q112 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q12 2 q4 15 rfl rfl) q51 :); have q113 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 0)) q111
                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) q112 :); have q114 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q12 _ q3 _ (Tropic.Lin.rzNeg _ _ _ q13)) _ q113 :);
                                                        (Tropic.Lin.finish _ _ _ _ true _ (Tropic.spot_intro q6 q12 1 q3 15 rfl rfl) _ q114 0 (@Tropic.checked q6 q12 _ 15 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q45) :) :);
                                                        have q117 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q116) (Tropic.Step.cmp_z _ _ _ _ q45) :); have q119 := (fun (q50 : Tropic.Cmp q6 q40 q4 x) =>
                                                        Tropic.Step.cmp_link _ _ _ _ q50 q117 (Classical.byContradiction q108) :); have q120 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q12 0 x 15 rfl rfl) q119 :);
                                                        have q127 := (fun (q124 : Tropic.Good q6 true true q4) => have q125 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q38) q124 :); (Tropic.Step.cmp_link _ _ _ _
                                                        (Classical.byContradiction q116) (Tropic.Step.cmp_z _ _ _ _ q45) q125 :) :); have q129 := (fun (q49 : ¬Tropic.Promo q6 true q4 q3) => have q121 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                        (Tropic.spot_intro q6 q12 1 q3 15 rfl rfl) q49 :); have q122 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q120 (Tropic.Pack.swap (Tropic.Pack.spot
                                                        (Nat.pow 15 1))) q121 :); have q123 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q12 _ q4 _ q13) _ q122 :); (Tropic.Lin.finish q6 q12 true q4 true (Tropic.Pack.spot
                                                        (Nat.pow 15 2)) (Tropic.spot_intro q6 q12 2 q4 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1)))
                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                        (Nat.pow 15 1))))) q123 0 (@Tropic.checked q6 q12 _ 15 rfl rfl) q127 :) :); have q130 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q129) :);
                                                        have q131 := (Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q6 q12 2 q4 15 rfl rfl) _ _ (Tropic.spot_intro q6 q12 1 q3 15 rfl rfl) q130 q117 q47 :);
                                                        have q132 := (Tropic.Mag.plus _ _ _ _ q44 _ (Tropic.Mag.plus _ _ _ _ q48 _ q131) :); have q135 := (fun (q39 : ¬Tropic.Cmp q6 q11 q4 q8) => have q133 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                        (Tropic.spot_intro q6 q12 5 q8 15 rfl rfl) _ _ (Tropic.spot_intro q6 q12 2 q4 15 rfl rfl) q39 q43 _ q132 (@Tropic.checked q6 q12 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _
                                                        (Tropic.Mag.joinOut _ _ _ _ q133 q97) :) :); have q136 := (@And.intro (0 ≤ q4) (Scale.Mod q10 q4) (Classical.byContradiction q38) (Classical.byContradiction q135) :); have q138 := (fun
                                                        (q18 : Tropic.Good q6 true true q7) => have q137 := (@And.intro (Params.Width q2 q4) _ q136 (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q3 q4) q18) :); (q1 q137 :) :);
                                                        (Tropic.Lin.finish q6 q12 true q7 true (Tropic.Pack.spot (Nat.pow 15 3)) (@Tropic.spot_intro _ _ 3 _ 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))) (Tropic.Pack.spot
                                                           (Nat.pow 15 0))) q17 0 (@Tropic.checked q6 q12 _ 15 rfl rfl) q138 :)
                                                      exact Classical.byContradiction q140)
  have y' : b.paper.Wide (y+b.paper.floorWide+|b.paper.fare p e|) := by (set_option backward.isDefEq.respectTransparency false in
                                                                         rename_i qi1
                                                                         let q2 := (paper b).toParams
                                                                         let q3 := Params.floorWide q2
                                                                         let q4 := |Params.fare q2 p (hnatCast e)|
                                                                         let q5 := y + q3 + q4
                                                                         have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                         let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                                         let q8 : (Hy ℝ) := hintCast (hnatCast e)
                                                                         let q9 := q8 * HPrime.log p
                                                                         let q10 := q2.toSettings
                                                                         let q11 : (Hy ℝ) := hnatCast q10.n
                                                                         let q12 := q9 / q11
                                                                         let q13 := Tropic.Op.sub q7 q3 q5
                                                                         let q14 := Tropic.Step.one q7
                                                                         let q15 := Tropic.Op.sub q7 q3 q14
                                                                         let q16 := q8 / q11
                                                                         let q17 := Params.d q2
                                                                         let q18 := Scale.v q17
                                                                         have q19 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                         let q20 := Tropic.Op.inv q7 2
                                                                         let q21 : (Tropic.Basis q7) := { base := 39, env := Tropic.fork q7 12 (Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => y) (Tropic.fork q7 1 (fun h =>
                                                                                                            q3) fun h => y + q3)) (Tropic.fork q7 3 (fun h => Tropic.Op.neg q7 q12) (Tropic.fork q7 4 (fun h => q12) fun h =>
                                                                                                            Tropic.Step.zero q7))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => Tropic.Op.sub q7 q4 q12) (Tropic.fork q7 7 (fun h => q4)
                                                                                                            fun h => Tropic.Op.sub q7 q4 (Tropic.Op.neg q7 q12))) (Tropic.fork q7 10 (Tropic.fork q7 9 (fun h => q5) fun h => q13)
                                                                                                            (Tropic.fork q7 11 (fun h => q15) fun h => q14)))) (Tropic.fork q7 18 (Tropic.fork q7 15 (Tropic.fork q7 13 (fun h => q8)
                                                                           (Tropic.fork q7 14 (fun h => HPrime.log p) fun h => q9)) (Tropic.fork q7 16 (fun h => Tropic.Op.inv q7 q11) (Tropic.fork q7 17 (fun h => q16) fun h =>
                                                                           Tropic.Step.cost q7 q3))) (Tropic.fork q7 21 (Tropic.fork q7 19 (fun h => q18) (Tropic.fork q7 20 (fun h => Tropic.Step.cost q7 q18) fun h => 1 / 2))
                                                                           (Tropic.fork q7 23 (Tropic.fork q7 22 (fun h => q20) fun h => Tropic.Op.sub q7 (1 / 2) (HPrime.log p)) (Tropic.fork q7 24 (fun h => x + q3) fun h => x)))) }
                                                                         have q22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q21 0 y 39 rfl rfl) _ _ (Tropic.spot_intro q7 q21 1 q3 39 rfl rfl) _ _ (Tropic.spot_intro q7 q21 2
                                                                           (y + q3) 39 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) (y + q3))
                                                                         have q23 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q22) 2
                                                                         have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q21 _ _ (@Tropic.spot_intro q7 q21 3 _ 39 rfl rfl) q12 _ (@Tropic.spot_intro q7 q21 4 q12 39 rfl rfl) _ _
                                                                           (@Tropic.spot_intro q7 q21 5 _ 39 rfl rfl) (@Tropic.Op.negRow q7 q12)) _ (@Tropic.Lin.rzNeg q7 q21 _ (@Tropic.Lin.radd q7 q21 _ _
                                                                           (@Tropic.spot_intro q7 q21 6 _ 39 rfl rfl) q12 _ (@Tropic.spot_intro q7 q21 4 q12 39 rfl rfl) q4 _ (@Tropic.spot_intro q7 q21 7 q4 39 rfl rfl)
                                                                           (@Tropic.Op.subRow q7 q4 q12)))
                                                                         have q25 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q7 q21 _ (@Tropic.Lin.radd q7 q21 _ _ (Tropic.spot_intro q7 q21 2 (y + q3) 39 rfl rfl) q4 _
                                                                           (@Tropic.spot_intro q7 q21 7 q4 39 rfl rfl) q5 _ (@Tropic.spot_intro q7 q21 9 q5 39 rfl rfl) rfl)) 2
                                                                         have q26 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q7 q21 _ (@Tropic.Lin.radd q7 q21 q13 _ (@Tropic.spot_intro q7 q21 10 q13 39 rfl rfl) q5 _
                                                                           (@Tropic.spot_intro q7 q21 9 q5 39 rfl rfl) q3 _ (Tropic.spot_intro q7 q21 1 q3 39 rfl rfl) (@Tropic.Op.subRow q7 q3 q5))) 2
                                                                         have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q21 _ (@Tropic.Lin.radd q7 q21 _ _ (@Tropic.spot_intro q7 q21 8 _ 39 rfl rfl) _ _
                                                                           (@Tropic.spot_intro q7 q21 3 _ 39 rfl rfl) q4 _ (@Tropic.spot_intro q7 q21 7 q4 39 rfl rfl) (@Tropic.Op.subRow q7 q4 _))) _ (Tropic.Lin.rzPlus _ _ _ q25 _ q26)
                                                                         have q28 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q23 _ q24) _ q27
                                                                         have q29 := Tropic.spot_intro q7 q21 5 (Tropic.Step.zero q7) 39 rfl rfl
                                                                         have q30 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q7)
                                                                         have q31 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ q29 (Tropic.Step.of_zero _ _ false q30)
                                                                         have q32 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q28) (Tropic.Pack.spot (Nat.pow 39 5)) q31
                                                                         have q33 := Tropic.Lin.ofGood _ _ true q13 false _ _ (Tropic.spot_intro q7 q21 0 y 39 rfl rfl) (@And.left _ _ hy)
                                                                         have q34 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 0)) q33 2
                                                                         have q35 := Tropic.Lin.ofGood _ _ true q13 false _ _ (@Tropic.spot_intro q7 q21 6 _ 39 rfl rfl) (@Tropic.Op.maxX q7 q12 _)
                                                                         have q36 := Tropic.Lin.ofGood _ _ true q13 false _ _ (@Tropic.spot_intro q7 q21 8 _ 39 rfl rfl) (@Tropic.Op.maxY q7 q12 _)
                                                                         have q37 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 6)) q35 (Tropic.Pack.spot (Nat.pow 39 8)) q36
                                                                         have q38 := Tropic.Lin.plus _ _ _ _ _ q32 _ (Tropic.Lin.plus _ _ _ _ _ q34 _ q37)
                                                                         have q42 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q7 q21 _ (@Tropic.Lin.radd q7 q21 q15 _ (@Tropic.spot_intro q7 q21 11 q15 39 rfl rfl) q14 _
                                                                           (Tropic.spot_intro q7 q21 12 q14 39 rfl rfl) q3 _ (Tropic.spot_intro q7 q21 1 q3 39 rfl rfl) (@Tropic.Op.subRow q7 q3 q14))) 2
                                                                         have q43 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q21 _ (@Tropic.Lin.radd q7 q21 _ _ (@Tropic.spot_intro q7 q21 8 _ 39 rfl rfl) _ _
                                                                           (@Tropic.spot_intro q7 q21 3 _ 39 rfl rfl) q4 _ (@Tropic.spot_intro q7 q21 7 q4 39 rfl rfl) (@Tropic.Op.subRow q7 q4 _))) _ (Tropic.Lin.rzPlus _ _ _ q25 _ q42)
                                                                         have q44 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q23 _ q24) _ q43
                                                                         have q45 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ q29 (Tropic.Step.of_zero _ _ false q30)
                                                                         have q46 := Tropic.Lin.ofGood _ _ true q14 false _ _ (Tropic.spot_intro q7 q21 0 y 39 rfl rfl) (@And.left _ _ hy)
                                                                         have q47 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 0)) q46 2
                                                                         have q48 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 5)) q45 _ q47
                                                                         have q49 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q44) _ q48
                                                                         have q50 := Tropic.Lin.ofGood _ _ true q14 false _ _ (@Tropic.spot_intro q7 q21 6 _ 39 rfl rfl) (@Tropic.Op.maxX q7 q12 _)
                                                                         have q51 := Tropic.Lin.ofGood _ _ true q14 false _ _ (@Tropic.spot_intro q7 q21 8 _ 39 rfl rfl) (@Tropic.Op.maxY q7 q12 _)
                                                                         have q52 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 6)) q50 (Tropic.Pack.spot (Nat.pow 39 8)) q51
                                                                         have q57 := fun (q55 : ¬Tropic.Good q7 true false q15) => @Iff.mp (1 < q3) _ (Tropic.Op.ltNot q7 q14 q3) (@And.left _ _ (@Params.gaps_floorWide q2)) (@Iff.mpr _ _
                                                                           (@Tropic.Op.leSub q7 q3 q14) (@Tropic.Step.sign_cover q7 q15 q55))
                                                                         have q58 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q7 q21 11 q15 39 rfl rfl) (Classical.byContradiction q57)
                                                                         have q59 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 11)) q58 2
                                                                         have q62 := fun (q41 : ¬Tropic.Promo q7 true q14 q5) => have q53 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q21 9 q5 39 rfl rfl) q41 :);
                                                                           have q54 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 9))) q53 2 :); have q60 := (Tropic.Lin.plus _ _ _ _ _ q52 _
                                                                           (Tropic.Lin.plus _ _ _ _ _ q54 _ q59) :); (Tropic.Lin.finish q7 q21 true q14 true (Tropic.Pack.spot (Nat.pow 39 12)) (Tropic.spot_intro q7 q21 12 q14 39 rfl rfl)
                                                                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                                                                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 0)) (Tropic.Pack.spot (Nat.pow 39 1)))
                                                                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2))))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                        (Tropic.Pack.spot (Nat.pow 39 3)) (Tropic.Pack.spot (Nat.pow 39 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                        (Nat.pow 39 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 6))
                                                                                                                        (Tropic.Pack.spot (Nat.pow 39 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7))))))) (Tropic.Pack.plus
                                                                                                                        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 8)) (Tropic.Pack.spot
                                                                                                                        (Nat.pow 39 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7))))) (Tropic.Pack.plus (Tropic.Pack.times
                                                                                                                        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 2)) (Tropic.Pack.spot
                                                                                                                        (Nat.pow 39 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 9))))) 2) (Tropic.Pack.times (Tropic.Pack.swap
                                                                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 11)) (Tropic.Pack.spot (Nat.pow 39 12)))
                                                                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 1))))) 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 5))
                                                                                                                        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 0)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                        (Nat.pow 39 6)) (Tropic.Pack.spot (Nat.pow 39 8))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                                                                                                                        (Tropic.Pack.spot (Nat.pow 39 9))) 2) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 11)) 2))))
                                                                                                                        (Tropic.Lin.plus _ _ _ _ _ q49 _ q60) 1 (@Tropic.checked q7 q21 _ 39 rfl rfl) (Tropic.Step.pos_one q7) :)
                                                                         have q64 := fun (q40 : ¬Tropic.Good q7 true false q5) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q62) (Tropic.Step.sign_cover _ _ q40)
                                                                         have q66 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q21 11 q15 39 rfl rfl) _ _ (Tropic.spot_intro q7 q21 12 q14 39 rfl rfl) _ _
                                                                           (Tropic.spot_intro q7 q21 1 q3 39 rfl rfl) (Tropic.Op.subRow q7 q3 q14)
                                                                         have q67 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q7 2)
                                                                         have q68 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q21 22 q20 39 rfl rfl) _ _ (Tropic.spot_intro q7 q21 12 q14 39 rfl rfl) _ _ q67
                                                                         have q69 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q21 _ _ (Tropic.spot_intro q7 q21 2 (y + q3) 39 rfl rfl) q4 _ (@Tropic.spot_intro q7 q21 7 q4 39 rfl rfl) q5 _
                                                                           (Tropic.spot_intro q7 q21 9 q5 39 rfl rfl) rfl) _ (Tropic.Lin.rzPlus _ _ _ q66 _ q68)
                                                                         have q70 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q7 q21 _ q22 _ (@Tropic.Lin.radd q7 q21 _ _ (@Tropic.spot_intro q7 q21 6 _ 39 rfl rfl) q12 _
                                                                           (@Tropic.spot_intro q7 q21 4 q12 39 rfl rfl) q4 _ (@Tropic.spot_intro q7 q21 7 q4 39 rfl rfl) (@Tropic.Op.subRow q7 q4 q12))) _ q69
                                                                         let q72 := Tropic.Step.two q7
                                                                         have q73 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q10.h) (Scale.v q10.G) q14) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q10))
                                                                         have q74 := Tropic.Step.cmp_link q7 (Scale.v q10.sharp) (Scale.v q10.G) q14 (@And.right _ _ (@And.right _ _ (@Settings.on_G q10))) (Tropic.Step.cmp_z _ _ _ _ q73)
                                                                         have q75 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q62)
                                                                         have q83 := Tropic.spot_intro q7 q21 14 (HPrime.log p) 39 rfl rfl
                                                                         let q88 := Scale.v q10.u
                                                                         let q89 := Tropic.Mag.join q7 (Tropic.Mag.join q7 q18 q88) q3
                                                                         have q96 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q10.sharp) q11 (hnatCast q10.T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q10))
                                                                         have q98 := fun (q95 : Tropic.Good q7 false false (Tropic.Op.inv q7 q11)) => have q97 := (Iff.mp (@Tropic.Step.inv_good q7 q11 _ rfl _ _) q95 :);
                                                                           (Tropic.Step.cmp_z _ _ _ _ q96 q97 :)
                                                                         have q102 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q7 q89 _ q3 (@Tropic.Mag.rootMark q7 q89))
                                                                         have q105 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q7 q14 2) (Tropic.Op.oneRow q7)
                                                                         have q106 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q21 21 (1 / 2) 39 rfl rfl) _ _ (Tropic.spot_intro q7 q21 22 q20 39 rfl rfl) _ _ q105
                                                                         have q107 := Tropic.Lin.rzPlus _ _ _ q106 _ (@Tropic.Lin.radd q7 q21 _ _ (@Tropic.spot_intro q7 q21 23 _ 39 rfl rfl) _ _ q83 _ _ (Tropic.spot_intro q7 q21 21
                                                                           (1 / 2) 39 rfl rfl) (@Tropic.Op.subRow q7 _ _))
                                                                         have q108 := Tropic.spot_intro q7 q21 23 (Tropic.Op.sub q7 (1 / 2) (HPrime.log p)) 39 rfl rfl
                                                                         have q109 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 (1 / 2) (HPrime.log p))) (Tropic.Op.leSub q7 (1 / 2) (HPrime.log p)) (And.left
                                                                           (HPrime.log_bounds p))
                                                                         have q113 := fun (q104 : ¬Tropic.Promo q7 true q20 (HPrime.log p)) => have q110 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 14)))
                                                                           (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q83 q104) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 23))) (Tropic.Lin.ofGood _ _ _ q20 _ _ _ q108 q109) :);
                                                                           have q111 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q20 _ q107) _ q110 :);
                                                                           (Tropic.Lin.finish q7 q21 true q20 true (Tropic.Pack.spot (Nat.pow 39 22)) (Tropic.spot_intro q7 q21 22 q20 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                              (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 21)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 22)) 1)))
                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 23)) (Tropic.Pack.spot (Nat.pow 39 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 21)))))
                                                                              (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 23))))) q111 0
                                                                              (@Tropic.checked q7 q21 _ 39 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q67) :)
                                                                         have q114 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q113)
                                                                         have q117 := fun (q115 : Tropic.Good q7 false false q20) => Tropic.Op.scalePos _ _ _ _ q67 (Tropic.Step.of_zero _ _ true q115)
                                                                         have q118 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q7 q89 _ q3 (@Tropic.Mag.rootMark q7 q89))
                                                                         have q119 := Tropic.Mag.weak _ _ _ _ _ _ q83 _ _ (Tropic.spot_intro q7 q21 12 q14 39 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p q10 p) hp)
                                                                           (Tropic.Step.cmp_link _ q72 _ _ q114 q117) q118
                                                                         have q123 := @Iff.mp _ (¬Tropic.Cmp q7 q88 q3 q14) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                                         have q124 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q21 12 q14 39 rfl rfl)
                                                                         have q125 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q21 18 _ 39 rfl rfl) (@Tropic.Mag.rightMark q7 q89 _ q3 (@Tropic.Mag.rootMark q7 q89))
                                                                         have q126 := @Iff.mp _ (¬Tropic.Cmp q7 (Params.slotCap q2) q3 q14) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                                         have q127 := Tropic.Mag.weak _ _ _ q72 _ _ (Tropic.spot_intro q7 q21 1 q3 39 rfl rfl) _ _ (@Tropic.spot_intro q7 q21 18 _ 39 rfl rfl) (Tropic.Step.cost_lb q7 q3)
                                                                           (Tropic.Step.cmp_z _ _ _ _ q126) (Tropic.Mag.twoMark q7 q89)
                                                                         have q128 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q89 _ q124) _ (Tropic.Mag.plus _ _ _ _ q125 _ q127)
                                                                         have q129 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q21 12 q14 39 rfl rfl) _ _ (Tropic.spot_intro q7 q21 1 q3 39 rfl rfl) q123 q74 _ q128
                                                                           (@Tropic.checked q7 q21 _ 39 rfl rfl)
                                                                         have q130 := @Iff.mp _ (¬Tropic.Cmp q7 q3 q18 q14) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                                         have q131 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q21 20 _ 39 rfl rfl) q102
                                                                         have q132 := @Iff.mp _ (¬Tropic.Cmp q7 q88 q18 q14) (@Iff.refl _) (@And.left _ _ (@Params.gaps_d q2))
                                                                         have q133 := Tropic.Mag.weak _ _ _ q72 _ _ (Tropic.spot_intro q7 q21 19 q18 39 rfl rfl) _ _ (@Tropic.spot_intro q7 q21 20 _ 39 rfl rfl) (Tropic.Step.cost_lb q7 q18)
                                                                           (Tropic.Step.cmp_z _ _ _ _ q132) (Tropic.Mag.twoMark q7 q89)
                                                                         have q134 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q89 _ q124) _ (Tropic.Mag.plus _ _ _ _ q131 _ q133)
                                                                         have q135 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q21 12 q14 39 rfl rfl) _ _ (Tropic.spot_intro q7 q21 19 q18 39 rfl rfl) q130 q74 _ q134
                                                                           (@Tropic.checked q7 q21 _ 39 rfl rfl)
                                                                         have q142 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q21 _ (@Tropic.Lin.radd q7 q21 _ _ (@Tropic.spot_intro q7 q21 3 _ 39 rfl rfl) q12 _
                                                                           (Tropic.spot_intro q7 q21 4 q12 39 rfl rfl) _ _ q29 (@Tropic.Op.negRow q7 q12))) _ (@Tropic.Lin.radd q7 q21 _ _ (@Tropic.spot_intro q7 q21 8 _ 39 rfl rfl) _ _
                                                                           (@Tropic.spot_intro q7 q21 3 _ 39 rfl rfl) q4 _ (@Tropic.spot_intro q7 q21 7 q4 39 rfl rfl) (@Tropic.Op.subRow q7 q4 _))
                                                                         have q143 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q22 _ q142) _ q69
                                                                         have q144 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ q29 (Tropic.Step.of_zero _ _ true q30)
                                                                         have q148 := Tropic.Mag.ofUnit _ _ q89 _ (Tropic.Mag.negUnit _ _ _ q124)
                                                                         have q167 := Tropic.spot_intro q7 q21 8 (Tropic.Op.sub q7 q4 (Tropic.Op.neg q7 q12)) 39 rfl rfl
                                                                         have q172 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q21 _ (@Tropic.Lin.radd q7 q21 x _ (@Tropic.spot_intro q7 q21 25 x 39 rfl rfl) q3 _
                                                                           (Tropic.spot_intro q7 q21 1 q3 39 rfl rfl) _ _ (@Tropic.spot_intro q7 q21 24 _ 39 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q7 q21 _ q66)
                                                                         have q175 := fun (q173 : ¬Tropic.Good q7 true false q14) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q173)
                                                                         have q176 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q7 q21 12 q14 39 rfl rfl) (Classical.byContradiction q175)
                                                                         have q177 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q15 _ q172) (Tropic.Pack.spot (Nat.pow 39 12)) q176
                                                                         have q178 := Tropic.Lin.ofGood _ _ true q15 false _ _ (Tropic.spot_intro q7 q21 25 x 39 rfl rfl) (@And.left _ _ hx)
                                                                         have q183 := fun (q181 : Tropic.Good q7 true true q15) => @Iff.mp (1 < q3) _ (Tropic.Op.ltNot q7 q14 q3) (@And.left _ _ (@Params.gaps_floorWide q2)) (@Iff.mpr _ _
                                                                           (@Tropic.Op.leSub q7 q3 q14) q181)
                                                                         have q185 := fun (q171 : ¬Tropic.Cmp q7 q72 q15 (x + q3)) => have q179 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q7 q21 24 _ 39 rfl rfl) q171 :);
                                                                           have q180 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 25)) q178 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 24))) q179 :);
                                                                           (Tropic.Lin.finish q7 q21 true q15 true (Tropic.Pack.spot (Nat.pow 39 11)) (Tropic.spot_intro q7 q21 11 q15 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                              (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 25)) (Tropic.Pack.spot (Nat.pow 39 1))) (Tropic.Pack.swap
                                                                              (Tropic.Pack.spot (Nat.pow 39 24))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 11)) (Tropic.Pack.spot (Nat.pow 39 12)))
                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 1)))))) (Tropic.Pack.spot (Nat.pow 39 12))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 25)) (Tropic.Pack.swap
                                                                              (Tropic.Pack.spot (Nat.pow 39 24))))) (Tropic.Lin.plus _ _ _ _ _ q177 _ q180) 0 (@Tropic.checked q7 q21 _ 39 rfl rfl) q183 :)
                                                                         have q189 := fun (q186 : Tropic.Good q7 false false q15) => have q187 := (@Iff.mpr _ (Tropic.Good q7 true true q15) (Tropic.Op.leSub q7 q3 q14)
                                                                           (Tropic.Step.of_zero _ _ true q186) :); (@Iff.mp (1 < q3) _ (Tropic.Op.ltNot q7 q14 q3) (And.left (Params.gaps_floorWide q2)) q187 :)
                                                                         have q190 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q185) q189
                                                                         have q191 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q7 q21 24 _ 39 rfl rfl) _ _ (Tropic.spot_intro q7 q21 12 q14 39 rfl rfl) (@And.right _ _
                                                                           (@And.left _ _ x')) q190 (Tropic.Mag.rootMark q7 q18)
                                                                         have q204 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q62)
                                                                         have q211 := fun (q65 : ¬Tropic.Cmp q7 q18 q5 q14) => have q80 := (fun (q71 : Tropic.Cmp q7 q72 q5 y) => have q76 := (Tropic.Step.cmp_link _ _ _ _ q71
                                                                           (Tropic.Step.cmp_link _ q72 _ _ q75 q74) :); have q77 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q21 0 y 39 rfl rfl) _ _
                                                                           (Tropic.spot_intro q7 q21 12 q14 39 rfl rfl) (@And.right _ _ hy) q76 (Tropic.Mag.rootMark q7 q18) :); have q78 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                           (Tropic.spot_intro q7 q21 9 q5 39 rfl rfl) _ _ (Tropic.spot_intro q7 q21 0 y 39 rfl rfl) q71 (Tropic.Step.cmp_link _ q72 _ _ q75 q74) (Tropic.Mag.twoMark q7 q18) :);
                                                                           have q79 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q21 12 q14 39 rfl rfl) _ _ (Tropic.spot_intro q7 q21 9 q5 39 rfl rfl) q65 q74 _
                                                                           (Tropic.Mag.plus _ _ _ _ q77 _ q78) (@Tropic.checked q7 q21 _ 39 rfl rfl) :); (Tropic.Mag.finish _ _ q79 :) :); have q81 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                           (Tropic.spot_intro q7 q21 0 y 39 rfl rfl) q80 :); have q137 := (fun (q82 : Tropic.Promo q7 true q5 q12) => have q86 := (fun (q84 : Tropic.Good q7 false false q9) =>
                                                                           Tropic.Step.cmp_link _ q72 _ _ (Tropic.Step.promo_cmp _ _ _ _ q82) (Tropic.Step.cmp_link _ q72 _ _ q75 q74) (@Tropic.Step.prod_left q7 q9 _ q12
                                                                           (@Tropic.Op.divRow q7 q9 q11) q84) :); have q87 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q21 13 q8 39 rfl rfl) _ _ q83 _ _
                                                                           (Tropic.spot_intro q7 q21 15 q9 39 rfl rfl) rfl q86 :); have q90 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q89 _ q87) _ (@Tropic.Mag.ofUnit q7 q21 q89 _
                                                                           (@Tropic.Mag.ofMul q7 q21 q9 _ (Tropic.spot_intro q7 q21 15 q9 39 rfl rfl) _ _ (@Tropic.spot_intro q7 q21 16 _ 39 rfl rfl) q12 _
                                                                           (Tropic.spot_intro q7 q21 4 q12 39 rfl rfl) (@Tropic.Op.divRow q7 q9 q11) (@Tropic.Step.cmp_link q7 q72 q5 q12 (Tropic.Step.promo_cmp _ _ _ _ q82)
                                                                           (Tropic.Step.cmp_link _ q72 _ _ q75 q74)))) :); have q91 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q21 _ _ (@Tropic.Mag.negUnit q7 q21 _
                                                                           (@Tropic.Mag.ofOne q7 q21 _ (Tropic.spot_intro q7 q21 12 q14 39 rfl rfl)))) _ q90 :); have q94 := (fun (q92 : Tropic.Good q7 false false q8) =>
                                                                           Tropic.Step.cmp_link _ q72 _ _ (Tropic.Step.promo_cmp _ _ _ _ q82) (Tropic.Step.cmp_link _ q72 _ _ q75 q74) (@Tropic.Step.prod_left q7 q9 _ q12
                                                                           (@Tropic.Op.divRow q7 q9 q11) (@Tropic.Step.prod_left q7 q8 _ q9 rfl q92)) :); have q99 := (Tropic.Step.prod_nz q7 q8 (Tropic.Op.inv q7 q11) q16
                                                                           (Tropic.Op.divRow q7 q8 q11) q94 q98 :); have q100 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q21 13 q8 39 rfl rfl) _ _
                                                                           (@Tropic.spot_intro q7 q21 16 _ 39 rfl rfl) _ _ (Tropic.spot_intro q7 q21 17 q16 39 rfl rfl) (Tropic.Op.divRow q7 q8 q11) q99 :);
                                                                           have q101 := (Tropic.Mag.ofUnit _ _ q89 _ (Tropic.Mag.negUnit _ _ _ q100) :); have q103 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                           (Tropic.spot_intro q7 q21 17 q16 39 rfl rfl) _ _ (Tropic.spot_intro q7 q21 12 q14 39 rfl rfl) he q99 q102 :); have q120 := (Tropic.Mag.weak _ _ _ q72 _ _
                                                                           (Tropic.spot_intro q7 q21 9 q5 39 rfl rfl) _ _ (Tropic.spot_intro q7 q21 4 q12 39 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q82)
                                                                           (Tropic.Step.cmp_link _ q72 _ _ q75 q74) (Tropic.Mag.twoMark q7 q89) :); have q121 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q101 _ q103) _
                                                                           (Tropic.Mag.plus _ _ _ _ q119 _ q120) :); have q122 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q21 12 q14 39 rfl rfl) _ _
                                                                           (Tropic.spot_intro q7 q21 9 q5 39 rfl rfl) q65 q74 _ (Tropic.Mag.plus _ _ _ _ q91 _ q121) (@Tropic.checked q7 q21 _ 39 rfl rfl) :);
                                                                           have q136 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q122 q129) q135 :); (Tropic.Mag.finish _ _ q136 :) :);
                                                                           have q138 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q21 4 q12 39 rfl rfl) q137 :); have q139 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                           (Tropic.Pack.spot (Nat.pow 39 0))) q81 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 4))) q138 :); have q140 := (Tropic.Lin.plus _ _ _ _ _
                                                                           (Tropic.Lin.ofZero _ _ true q5 _ q70) _ q139 :); have q145 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 5))) q144 (Tropic.Pack.swap
                                                                           (Tropic.Pack.spot (Nat.pow 39 0))) q81 :); have q146 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q143) _ q145 :); have q165 := (fun
                                                                           (q147 : Tropic.Promo q7 false q5 q12) => have q151 := (fun (q149 : Tropic.Good q7 false false q9) => Tropic.Step.cmp_link _ q72 _ _
                                                                           (Tropic.Step.promo_cmp _ _ _ _ q147) (Tropic.Step.cmp_link _ q72 _ _ q75 q74) (@Tropic.Step.prod_left q7 q9 _ q12 (@Tropic.Op.divRow q7 q9 q11) q149) :);
                                                                           have q152 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q21 13 q8 39 rfl rfl) _ _ q83 _ _ (Tropic.spot_intro q7 q21 15 q9 39 rfl rfl) rfl q151 :);
                                                                           have q153 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q89 _ q152) _ (@Tropic.Mag.ofUnit q7 q21 q89 _ (@Tropic.Mag.ofMul q7 q21 q9 _
                                                                           (Tropic.spot_intro q7 q21 15 q9 39 rfl rfl) _ _ (@Tropic.spot_intro q7 q21 16 _ 39 rfl rfl) q12 _ (Tropic.spot_intro q7 q21 4 q12 39 rfl rfl)
                                                                           (@Tropic.Op.divRow q7 q9 q11) (@Tropic.Step.cmp_link q7 q72 q5 q12 (Tropic.Step.promo_cmp _ _ _ _ q147) (Tropic.Step.cmp_link _ q72 _ _ q75 q74)))) :);
                                                                           have q156 := (fun (q154 : Tropic.Good q7 false false q8) => Tropic.Step.cmp_link _ q72 _ _ (Tropic.Step.promo_cmp _ _ _ _ q147)
                                                                           (Tropic.Step.cmp_link _ q72 _ _ q75 q74) (@Tropic.Step.prod_left q7 q9 _ q12 (@Tropic.Op.divRow q7 q9 q11) (@Tropic.Step.prod_left q7 q8 _ q9 rfl q154)) :);
                                                                           have q157 := (Tropic.Step.prod_nz q7 q8 (Tropic.Op.inv q7 q11) q16 (Tropic.Op.divRow q7 q8 q11) q156 q98 :); have q158 := (Tropic.Mag.ofMul _ _ _ _
                                                                           (Tropic.spot_intro q7 q21 13 q8 39 rfl rfl) _ _ (@Tropic.spot_intro q7 q21 16 _ 39 rfl rfl) _ _ (Tropic.spot_intro q7 q21 17 q16 39 rfl rfl)
                                                                           (Tropic.Op.divRow q7 q8 q11) q157 :); have q159 := (Tropic.Mag.ofUnit _ _ q89 _ (Tropic.Mag.negUnit _ _ _ q158) :); have q160 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                           (Tropic.spot_intro q7 q21 17 q16 39 rfl rfl) _ _ (Tropic.spot_intro q7 q21 12 q14 39 rfl rfl) he q157 q102 :); have q161 := (Tropic.Mag.plus _ _ _ _
                                                                           (Tropic.Mag.plus _ _ _ _ q159 _ q160) _ (@Tropic.Mag.plus q7 q21 q89 _ q119 _ (@Tropic.Mag.weak q7 q21 q89 q72 q5 _ (Tropic.spot_intro q7 q21 9 q5 39 rfl rfl) q12 _
                                                                           (Tropic.spot_intro q7 q21 4 q12 39 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q147) (Tropic.Step.cmp_link _ q72 _ _ q75 q74) (Tropic.Mag.twoMark q7 q89))) :);
                                                                           have q162 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q148 _ q153) _ q161 :); have q163 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                           (Tropic.spot_intro q7 q21 12 q14 39 rfl rfl) _ _ (Tropic.spot_intro q7 q21 9 q5 39 rfl rfl) q65 q74 _ q162 (@Tropic.checked q7 q21 _ 39 rfl rfl) :);
                                                                           have q164 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q163 q129) q135 :); (Tropic.Mag.finish _ _ q164 :) :);
                                                                           have q166 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q21 4 q12 39 rfl rfl) q165 :); have q194 := (fun (q170 : Tropic.Cmp q7 q72 q5 q15) =>
                                                                           have q192 := (Tropic.Mag.plus _ _ _ _ q191 _ (@Tropic.Mag.plus q7 q21 q18 _ (@Tropic.Mag.weak q7 q21 q18 q72 q15 _ (Tropic.spot_intro q7 q21 11 q15 39 rfl rfl) _ _
                                                                           (@Tropic.spot_intro q7 q21 24 _ 39 rfl rfl) (Classical.byContradiction q185) q189 (Tropic.Mag.twoMark q7 q18)) _ (@Tropic.Mag.weak q7 q21 q18 q72 q5 _
                                                                           (Tropic.spot_intro q7 q21 9 q5 39 rfl rfl) q15 _ (Tropic.spot_intro q7 q21 11 q15 39 rfl rfl) q170 (Tropic.Step.cmp_link _ q72 _ _ q75 q74)
                                                                           (Tropic.Mag.twoMark q7 q18))) :); have q193 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q21 12 q14 39 rfl rfl) _ _
                                                                           (Tropic.spot_intro q7 q21 9 q5 39 rfl rfl) q65 q74 _ q192 (@Tropic.checked q7 q21 _ 39 rfl rfl) :); (Tropic.Mag.finish _ _ q193 :) :);
                                                                           have q195 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q21 11 q15 39 rfl rfl) q194 :); have q199 := (fun (q196 : Tropic.Cmp q7 q72 q5 q20) =>
                                                                           have q197 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q21 12 q14 39 rfl rfl) _ _ (Tropic.spot_intro q7 q21 9 q5 39 rfl rfl) q65 q74 _
                                                                           (@Tropic.Mag.plus q7 q21 q89 _ q119 _ (@Tropic.Mag.plus q7 q21 q89 _ (@Tropic.Mag.weak q7 q21 q89 q72 q20 _
                                                                           (Tropic.spot_intro q7 q21 22 q20 39 rfl rfl) _ _ q83 q114 q117 (Tropic.Mag.twoMark q7 q89)) _ (@Tropic.Mag.weak q7 q21 q89 q72 q5 _
                                                                           (Tropic.spot_intro q7 q21 9 q5 39 rfl rfl) q20 _ (Tropic.spot_intro q7 q21 22 q20 39 rfl rfl) q196 (Tropic.Step.cmp_link _ q72 _ _ q75 q74)
                                                                           (Tropic.Mag.twoMark q7 q89)))) (@Tropic.checked q7 q21 _ 39 rfl rfl) :); have q198 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q197 q129) q135 :);
                                                                           (Tropic.Mag.finish _ _ q198 :) :); have q200 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q21 22 q20 39 rfl rfl) q199 :);
                                                                           have q201 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 22))) q200 2 :); have q202 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                           (Tropic.Pack.spot (Nat.pow 39 11))) q195 _ q201 :); have q206 := (fun (q141 : ¬Tropic.Good q7 false false (Tropic.Op.sub q7 q4 q12)) =>
                                                                           have q168 := (Tropic.Step.of_zero _ (Tropic.Op.sub q7 q4 (Tropic.Op.neg q7 q12)) true (@Tropic.Op.maxComp q7 q12 _ q141) :); have q169 := (Tropic.Lin.plus _ _ _ _
                                                                           (Tropic.Pack.spot (Nat.pow 39 4)) q166 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 8))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q167 q168) :);
                                                                           have q203 := (Tropic.Lin.plus _ _ _ _ _ q146 _ (Tropic.Lin.plus _ _ _ _ _ q169 _ q202) :); (Tropic.Lin.finish q7 q21 true q5 true (Tropic.Pack.spot (Nat.pow 39 9))
                                                                           (Tropic.spot_intro q7 q21 9 q5 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                           (Tropic.Pack.spot (Nat.pow 39 0)) (Tropic.Pack.spot (Nat.pow 39 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 3)) (Tropic.Pack.spot (Nat.pow 39 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 5)))))
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 8)) (Tropic.Pack.spot (Nat.pow 39 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7))))))
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 2)) (Tropic.Pack.spot (Nat.pow 39 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                           (Nat.pow 39 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 11)) (Tropic.Pack.spot (Nat.pow 39 12))) (Tropic.Pack.swap
                                                                           (Tropic.Pack.spot (Nat.pow 39 1)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 22)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                           (Nat.pow 39 12)) 1)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 0)))))
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 8)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                           (Tropic.Pack.spot (Nat.pow 39 11))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 22))) 2)))) q203 0
                                                                           (@Tropic.checked q7 q21 _ 39 rfl rfl) q204 :) :); have q207 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q206) :);
                                                                           have q208 := (Tropic.Lin.ofGood _ _ _ q5 _ _ _ (@Tropic.spot_intro q7 q21 6 _ 39 rfl rfl) q207 :); have q209 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                           (Tropic.Pack.spot (Nat.pow 39 6))) q208 _ q202 :);
                                                                           (Tropic.Lin.finish q7 q21 true q5 true (Tropic.Pack.spot (Nat.pow 39 9)) (Tropic.spot_intro q7 q21 9 q5 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 0)) (Tropic.Pack.spot (Nat.pow 39 1))) (Tropic.Pack.swap
                                                                              (Tropic.Pack.spot (Nat.pow 39 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 6)) (Tropic.Pack.spot (Nat.pow 39 4))) (Tropic.Pack.swap
                                                                              (Tropic.Pack.spot (Nat.pow 39 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 2)) (Tropic.Pack.spot (Nat.pow 39 7)))
                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 11)) (Tropic.Pack.spot
                                                                              (Nat.pow 39 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 1)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 22)) 2)
                                                                              (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 12)) 1)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 0)))
                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 6))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                              (Tropic.Pack.spot (Nat.pow 39 11))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 22))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q140 _ q209) 0
                                                                              (@Tropic.checked q7 q21 _ 39 rfl rfl) q204 :)
                                                                         have q212 := @And.intro (0 ≤ q5) (Scale.Mod q17 q5) (Classical.byContradiction q64) (Classical.byContradiction q211)
                                                                         have q216 := fun (q1 : ¬Params.Wide q2 q5) => have q214 := (fun (q39 : Tropic.Good q7 true true q13) => have q213 := (@And.intro (Params.Width q2 q5) _ q212
                                                                           (@Iff.mpr _ _ (@Tropic.Op.leSub q7 q3 q5) q39) :); (q1 q213 :) :);
                                                                           (Tropic.Lin.finish q7 q21 true q13 true (Tropic.Pack.spot (Nat.pow 39 10)) (@Tropic.spot_intro _ _ 10 _ 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 0)) (Tropic.Pack.spot
                                                                              (Nat.pow 39 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2))))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 3))
                                                                              (Tropic.Pack.spot (Nat.pow 39 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                              (Nat.pow 39 6)) (Tropic.Pack.spot (Nat.pow 39 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 8)) (Tropic.Pack.spot (Nat.pow 39 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7))))) (Tropic.Pack.plus
                                                                              (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 2)) (Tropic.Pack.spot (Nat.pow 39 7))) (Tropic.Pack.swap
                                                                              (Tropic.Pack.spot (Nat.pow 39 9))))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 10))
                                                                              (Tropic.Pack.spot (Nat.pow 39 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 1))))) 2)))) (Tropic.Pack.spot (Nat.pow 39 5))) (Tropic.Pack.plus
                                                                              (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 0)) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 6)) (Tropic.Pack.spot (Nat.pow 39 8))))) q38 1
                                                                              (@Tropic.checked q7 q21 _ 39 rfl rfl) q214 :)
                                                                         exact Classical.byContradiction q216)
  have i := hx.pass x'.width (by (set_option backward.isDefEq.respectTransparency false in
                                  rename_i qi1
                                  let q2 := (paper b).toSettings
                                  let q3 := Scale.v q2.sharp
                                  let q4 := Params.floorWide (paper b).toParams
                                  let q5 := x + q4
                                  have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                  let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                  let q9 := Tropic.Step.one q8
                                  let q10 := Tropic.Op.sub q8 q4 q9
                                  let q11 := x - q5
                                  let q12 := max q11 0
                                  let q13 := Tropic.Step.zero q8
                                  have q14 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                  let q15 : (Tropic.Basis q8) := { base := 21, env := Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => Tropic.Op.sub q8 q12 q13) fun h => q13) (Tropic.fork q8 2 (fun h => q12) (Tropic.fork q8 3
                                                                     (fun h => x) fun h => q4))) (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => q5) (Tropic.fork q8 6 (fun h => q11) fun h => Tropic.Op.sub q8 q12 q11)) (Tropic.fork q8 8
                                    (fun h => q10) (Tropic.fork q8 9 (fun h => q9) fun h => Tropic.Op.inv q8 2))) }
                                  have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q15 3 x 21 rfl rfl) _ _ (Tropic.spot_intro q8 q15 4 q4 21 rfl rfl) _ _ (Tropic.spot_intro q8 q15 5 q5 21 rfl rfl) (@Eq.refl (NSA.Obj.El
                                    (fixed ℝ)) q5)
                                  have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q15 6 q11 21 rfl rfl) _ _ (Tropic.spot_intro q8 q15 5 q5 21 rfl rfl) _ _ (Tropic.spot_intro q8 q15 3 x 21 rfl rfl) (Tropic.Op.subRow q8 x q5)
                                  have q18 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q16) _ (Tropic.Lin.rzNeg _ _ _ q17)
                                  have q19 := Tropic.spot_intro q8 q15 10 (Tropic.Op.inv q8 2) 21 rfl rfl
                                  have q20 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q8 2)
                                  have q21 := Tropic.Lin.rscale _ _ _ _ q19 _ _ (Tropic.spot_intro q8 q15 9 q9 21 rfl rfl) _ _ q20
                                  have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q15 _ (@Tropic.Lin.radd q8 q15 q10 _ (@Tropic.spot_intro q8 q15 8 q10 21 rfl rfl) q9 _ (@Tropic.spot_intro q8 q15 9 q9 21 rfl rfl) q4 _
                                    (Tropic.spot_intro q8 q15 4 q4 21 rfl rfl) (@Tropic.Op.subRow q8 q4 q9))) _ (Tropic.Lin.rzNeg _ _ _ q21)
                                  have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q15 _ _ (@Tropic.spot_intro q8 q15 7 _ 21 rfl rfl) q11 _ (Tropic.spot_intro q8 q15 6 q11 21 rfl rfl) q12 _
                                    (@Tropic.spot_intro q8 q15 2 q12 21 rfl rfl) (@Tropic.Op.subRow q8 q12 q11)) _ q22
                                  have q24 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q23)
                                  have q27 := Tropic.Lin.ofZero _ _ true q12 _ (@Tropic.Lin.rzNeg q8 q15 _ (@Tropic.Lin.radd q8 q15 _ _ (@Tropic.spot_intro q8 q15 0 _ 21 rfl rfl) q13 _ (@Tropic.spot_intro q8 q15 1 q13 21 rfl rfl) q12 _
                                    (Tropic.spot_intro q8 q15 2 q12 21 rfl rfl) (@Tropic.Op.subRow q8 q12 q13)))
                                  have q28 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q13)
                                  have q29 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q8 q15 1 q13 21 rfl rfl) q28
                                  have q30 := Tropic.Lin.ofGood _ _ true q12 false _ _ (@Tropic.spot_intro q8 q15 0 _ 21 rfl rfl) (Tropic.Op.maxY q8 q11 q13)
                                  have q31 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 1)) q29 (Tropic.Pack.spot (Nat.pow 21 0)) q30
                                  have q33 := fun (q26 : ¬Tropic.Good q8 true false q12) => Tropic.Lin.finish q8 q15 true q12 false (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.spot_intro q8 q15 2 q12 21 rfl rfl) (Tropic.Pack.plus
                                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus
                                    (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Lin.plus _ _ _ _ _ q27 _ q31) 0 (@Tropic.checked q8 q15 _ 21 rfl rfl) q26
                                  have q35 := fun (q25 : Tropic.Promo q8 false q10 q12) => Tropic.Step.promo_sign _ _ _ _ q25 (Classical.byContradiction q33)
                                  have q36 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q15 2 q12 21 rfl rfl) q35
                                  have q37 := Tropic.Lin.plus _ _ _ _ _ q24 (Tropic.Pack.spot (Nat.pow 21 2)) q36
                                  have q40 := fun (q38 : ¬Tropic.Good q8 true false (Tropic.Op.inv q8 2)) => Tropic.Op.scalePos _ _ _ _ q20 (Tropic.Step.sign_cover _ _ q38)
                                  have q41 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ q19 (Classical.byContradiction q40)
                                  have q42 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 10)) q41 2
                                  have q47 := fun (q45 : Tropic.Good q8 true true q10) => @Iff.mp (1 < q4) _ (Tropic.Op.ltNot q8 q9 q4) (@And.left _ _ (@Params.gaps_floorWide _)) (@Iff.mpr _ _ (@Tropic.Op.leSub q8 q4 q9) q45)
                                  have q49 := fun (q6 : ¬Tropic.Cmp q8 (Tropic.Step.two q8) q10 (Tropic.Op.sub q8 q12 q11)) => have q43 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q8 q15 7 _ 21 rfl rfl) q6 :);
                                    have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))) q43 _ q42 :);
                                    (Tropic.Lin.finish q8 q15 true q10 true (Tropic.Pack.spot (Nat.pow 21 8)) (@Tropic.spot_intro q8 _ 8 q10 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))))) (Tropic.Pack.swap
                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                       (Tropic.Pack.spot (Nat.pow 21 10)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 9)) 1))))))) (Tropic.Pack.spot (Nat.pow 21 2))) (Tropic.Pack.plus (Tropic.Pack.swap
                                       (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 10)) 2))) (Tropic.Lin.plus _ _ _ _ _ q37 _ q44) 0 (@Tropic.checked q8 q15 _ 21 rfl rfl) q47 :)
                                  have q51 := And.left (Params.gaps_floorWide ((paper b).toParams))
                                  have q54 := fun (q50 : Tropic.Good q8 false false q10) => have q52 := (@Iff.mpr _ (Tropic.Good q8 true true q10) (Tropic.Op.leSub q8 q4 q9) (Tropic.Step.of_zero _ _ true q50) :);
                                    (@Iff.mp (1 < q4) _ (Tropic.Op.ltNot q8 q9 q4) q51 q52 :)
                                  have q55 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q49) q54
                                  have q56 := Tropic.Step.of_zero _ (Tropic.Op.sub q8 q12 q13) true (Tropic.Op.maxComp q8 q11 q13 q55)
                                  have q57 := Tropic.spot_intro q8 q15 0 (Tropic.Op.sub q8 q12 q13) 21 rfl rfl
                                  have q58 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q13)
                                  have q59 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q8 q15 1 q13 21 rfl rfl) q58
                                  have q60 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1))) q59 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q57 q56)
                                  have q61 := Tropic.Lin.ofZero _ _ true q12 _ (@Tropic.Lin.radd q8 q15 _ _ q57 q13 _ (Tropic.spot_intro q8 q15 1 q13 21 rfl rfl) q12 _ (Tropic.spot_intro q8 q15 2 q12 21 rfl rfl)
                                    (@Tropic.Op.subRow q8 q12 q13))
                                  let q65 := q2.bar
                                  have q66 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q2.u) q65 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                  have q67 := Tropic.Step.cmp_link q8 (Scale.v q2.r) q65 q9 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q66)
                                  have q72 := fun (q1 : ¬AlmostLE q3 x q5) => have q64 := (fun (q63 : ¬Tropic.Cmp q8 q3 q9 q12) => q1 (@Iff.mpr _ _ (@Iff.refl _) q63) :); have q70 := (fun (q62 : Tropic.Good q8 true true q12) =>
                                    have q68 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q33) q62 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q64) q67 q68 :) :);
                                    (Tropic.Lin.finish q8 q15 true q12 true (Tropic.Pack.spot (Nat.pow 21 2)) (@Tropic.spot_intro _ _ 2 _ 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0))
                                       (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                       (Nat.pow 21 0))))) (Tropic.Lin.plus _ _ _ _ _ q61 _ q60) 0 (@Tropic.checked q8 q15 _ 21 rfl rfl) q70 :)
                                  exact Classical.byContradiction q72))
  have j : b.paper.Pass y _ (b.paper.powMat p e) :=
    ⟨hy,y'.width,b.paper.ok_powMat ..,by (set_option backward.isDefEq.respectTransparency false in
                                          rename_i qi1
                                          let q2 := (paper b).toParams
                                          let q3 := q2.toSettings
                                          let q4 := Scale.v q3.sharp
                                          let q5 := y + Params.ht q2 (Params.powMat q2 p (hnatCast e))
                                          let q6 := Params.floorWide q2
                                          let q7 := y + q6 + |Params.fare q2 p (hnatCast e)|
                                          have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                          let q10 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q9 }
                                          let q11 := Tropic.Step.one q10
                                          let q12 := Tropic.Op.sub q10 q6 q11
                                          let q13 := q5 - q7
                                          let q14 := max q13 0
                                          let q15 := Tropic.Step.zero q10
                                          have q16 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                          let q17 : (Tropic.Basis q10) := { base := 35, env := Tropic.fork q10 8 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => Tropic.Op.sub q10 q14 q15) fun h => q15) (Tropic.fork q10 2
                                                                              (fun h => q14) fun h => y)) (Tropic.fork q10 5 (Tropic.fork q10 4 (fun h => Params.ht q2 (Params.powMat q2 p (hnatCast e))) fun h => q5) (Tropic.fork q10 6
                                                                              (fun h => q6) (Tropic.fork q10 7 (fun h => y + q6) fun h => Tropic.Op.sub q10 |Params.fare q2 p (hnatCast e)| (hintCast
                                                                              (hnatCast e) * HPrime.log p / hnatCast q3.n))))) (Tropic.fork q10 12 (Tropic.fork q10 10 (Tropic.fork q10 9 (fun h => hintCast
                                            (hnatCast e) * HPrime.log p / hnatCast q3.n) fun h => |Params.fare q2 p (hnatCast e)|) (Tropic.fork q10 11 (fun h => q7) fun h => q13)) (Tropic.fork q10 14 (Tropic.fork q10 13 (fun h =>
                                            Tropic.Op.sub q10 q14 q13) fun h => Tropic.Op.sub q10 (Params.ht q2 (Params.powMat q2 p (hnatCast e))) (hintCast (hnatCast e) * HPrime.log p / hnatCast q3.n)) (Tropic.fork q10 15 (fun h => q12)
                                            (Tropic.fork q10 16 (fun h => q11) fun h => Tropic.Op.inv q10 2)))) }
                                          have q18 := Tropic.spot_intro q10 q17 4 (Params.ht q2 (Params.powMat q2 p (hnatCast e))) 35 rfl rfl
                                          have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q17 3 y 35 rfl rfl) _ _ q18 _ _ (Tropic.spot_intro q10 q17 5 q5 35 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q5)
                                          have q20 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q10 q17 y _ (Tropic.spot_intro q10 q17 3 y 35 rfl rfl) q6 _ (@Tropic.spot_intro q10 q17 6 q6 35 rfl rfl) _ _
                                            (@Tropic.spot_intro q10 q17 7 _ 35 rfl rfl) rfl)
                                          have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q17 _ (@Tropic.Lin.radd q10 q17 _ _ (@Tropic.spot_intro q10 q17 8 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q10 q17 9 _ 35 rfl rfl) _ _
                                            (@Tropic.spot_intro q10 q17 10 _ 35 rfl rfl) (@Tropic.Op.subRow q10 _ _))) _ (@Tropic.Lin.rzNeg q10 q17 _ (@Tropic.Lin.radd q10 q17 _ _ (@Tropic.spot_intro q10 q17 7 _ 35 rfl rfl) _ _
                                            (@Tropic.spot_intro q10 q17 10 _ 35 rfl rfl) q7 _ (@Tropic.spot_intro q10 q17 11 q7 35 rfl rfl) rfl))
                                          have q22 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q19 _ q20) _ q21
                                          have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q17 _ (@Tropic.Lin.radd q10 q17 q13 _ (@Tropic.spot_intro q10 q17 12 q13 35 rfl rfl) q7 _
                                            (@Tropic.spot_intro q10 q17 11 q7 35 rfl rfl) q5 _ (Tropic.spot_intro q10 q17 5 q5 35 rfl rfl) (@Tropic.Op.subRow q10 q5 q7))) _ (@Tropic.Lin.radd q10 q17 _ _
                                            (@Tropic.spot_intro q10 q17 13 _ 35 rfl rfl) q13 _ (@Tropic.spot_intro q10 q17 12 q13 35 rfl rfl) q14 _ (@Tropic.spot_intro q10 q17 2 q14 35 rfl rfl) (@Tropic.Op.subRow q10 q14 q13))
                                          have q24 := Tropic.spot_intro q10 q17 17 (Tropic.Op.inv q10 2) 35 rfl rfl
                                          have q25 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q10 2)
                                          have q26 := Tropic.Lin.rscale _ _ _ _ q24 _ _ (Tropic.spot_intro q10 q17 16 q11 35 rfl rfl) _ _ q25
                                          have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q17 _ (@Tropic.Lin.radd q10 q17 q12 _ (@Tropic.spot_intro q10 q17 15 q12 35 rfl rfl) q11 _
                                            (@Tropic.spot_intro q10 q17 16 q11 35 rfl rfl) q6 _ (@Tropic.spot_intro q10 q17 6 q6 35 rfl rfl) (@Tropic.Op.subRow q10 q6 q11))) _ (Tropic.Lin.rzNeg _ _ _ q26)
                                          have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q10 q17 _ _ (@Tropic.spot_intro q10 q17 14 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q10 q17 9 _ 35 rfl rfl) _ _ q18
                                            (@Tropic.Op.subRow q10 _ _)) _ q27
                                          have q29 := Tropic.Lin.rzPlus _ _ _ q22 _ (Tropic.Lin.rzPlus _ _ _ q23 _ q28)
                                          have q32 := Tropic.Lin.ofZero _ _ true q14 _ (@Tropic.Lin.rzNeg q10 q17 _ (@Tropic.Lin.radd q10 q17 _ _ (@Tropic.spot_intro q10 q17 0 _ 35 rfl rfl) q15 _
                                            (@Tropic.spot_intro q10 q17 1 q15 35 rfl rfl) q14 _ (Tropic.spot_intro q10 q17 2 q14 35 rfl rfl) (@Tropic.Op.subRow q10 q14 q15)))
                                          have q33 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q15)
                                          have q34 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q10 q17 1 q15 35 rfl rfl) q33
                                          have q35 := Tropic.Lin.ofGood _ _ true q14 false _ _ (@Tropic.spot_intro q10 q17 0 _ 35 rfl rfl) (Tropic.Op.maxY q10 q13 q15)
                                          have q36 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 1)) q34 (Tropic.Pack.spot (Nat.pow 35 0)) q35
                                          have q38 := fun (q31 : ¬Tropic.Good q10 true false q14) => Tropic.Lin.finish q10 q17 true q14 false (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.spot_intro q10 q17 2 q14 35 rfl rfl) (Tropic.Pack.plus
                                            (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))) (Tropic.Pack.plus
                                            (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.Pack.spot (Nat.pow 35 0)))) (Tropic.Lin.plus _ _ _ _ _ q32 _ q36) 0 (@Tropic.checked q10 q17 _ 35 rfl rfl) q31
                                          have q40 := fun (q30 : Tropic.Promo q10 false q12 q14) => Tropic.Step.promo_sign _ _ _ _ q30 (Classical.byContradiction q38)
                                          have q41 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q17 2 q14 35 rfl rfl) q40
                                          have q42 := Tropic.Lin.ofGood _ _ true q12 false _ _ (@Tropic.spot_intro q10 q17 8 _ 35 rfl rfl) (@Tropic.Op.maxX q10 _ _)
                                          have q43 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 8)) q42 (Tropic.Pack.spot (Nat.pow 35 2)) q41
                                          have q44 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q29) _ q43
                                          have q47 := fun (q45 : ¬Tropic.Good q10 true false (Tropic.Op.inv q10 2)) => Tropic.Op.scalePos _ _ _ _ q25 (Tropic.Step.sign_cover _ _ q45)
                                          have q48 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ q24 (Classical.byContradiction q47)
                                          have q49 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 17)) q48 2
                                          have q50 := Tropic.spot_intro q10 q17 14 (Tropic.Op.sub q10 (Params.ht q2 (Params.powMat q2 p (hnatCast e))) (hintCast (hnatCast e) * HPrime.log p / hnatCast q3.n)) 35 rfl rfl
                                          have q51 := @Iff.mp (Params.ht q2 (Params.powMat q2 p (hnatCast e)) ≤ Params.fare q2 p (hnatCast e)) (Tropic.Good q10 true true (Tropic.Op.sub q10 (Params.ht q2 (Params.powMat q2 p (hnatCast e)))
                                            (hintCast (hnatCast e) * HPrime.log p / hnatCast q3.n))) (@Tropic.Op.leSub q10 _ _) (Params.ht_powMat q2 p e)
                                          have q52 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 14))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q50 q51) _ q49
                                          have q57 := fun (q55 : Tropic.Good q10 true true q12) => @Iff.mp (1 < q6) _ (Tropic.Op.ltNot q10 q11 q6) (@And.left _ _ (@Params.gaps_floorWide q2)) (@Iff.mpr _ _ (@Tropic.Op.leSub q10 q6 q11) q55)
                                          have q59 := fun (q8 : ¬Tropic.Cmp q10 (Tropic.Step.two q10) q12 (Tropic.Op.sub q10 q14 q13)) => have q53 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                            (@Tropic.spot_intro q10 q17 13 _ 35 rfl rfl) q8 :); have q54 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13))) q53 _ q52 :);
                                            (Tropic.Lin.finish q10 q17 true q12 true (Tropic.Pack.spot (Nat.pow 35 15)) (@Tropic.spot_intro q10 _ 15 q12 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5))))
                                               (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7))))))
                                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 8)) (Tropic.Pack.spot (Nat.pow 35 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 35 10))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 35 11))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 12)) (Tropic.Pack.spot (Nat.pow 35 11)))
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.Pack.spot (Nat.pow 35 12))) (Tropic.Pack.swap
                                               (Tropic.Pack.spot (Nat.pow 35 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 14)) (Tropic.Pack.spot (Nat.pow 35 9))) (Tropic.Pack.swap
                                               (Tropic.Pack.spot (Nat.pow 35 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 15)) (Tropic.Pack.spot (Nat.pow 35 16)))
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 17)) 2) (Tropic.Pack.swap (Tropic.Pack.times
                                               (Tropic.Pack.spot (Nat.pow 35 16)) 1)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 8)) (Tropic.Pack.spot (Nat.pow 35 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 35 13))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 14))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 17)) 2)))) (Tropic.Lin.plus _ _ _ _ _ q44 _ q54) 0
                                               (@Tropic.checked q10 q17 _ 35 rfl rfl) q57 :)
                                          have q63 := fun (q60 : Tropic.Good q10 false false q12) => have q61 := (@Iff.mpr _ (Tropic.Good q10 true true q12) (Tropic.Op.leSub q10 q6 q11) (Tropic.Step.of_zero _ _ true q60) :);
                                            (@Iff.mp (1 < q6) _ (Tropic.Op.ltNot q10 q11 q6) (And.left (Params.gaps_floorWide q2)) q61 :)
                                          have q64 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q59) q63
                                          have q65 := Tropic.Step.of_zero _ (Tropic.Op.sub q10 q14 q15) true (Tropic.Op.maxComp q10 q13 q15 q64)
                                          have q66 := Tropic.spot_intro q10 q17 0 (Tropic.Op.sub q10 q14 q15) 35 rfl rfl
                                          have q67 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q15)
                                          have q68 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q10 q17 1 q15 35 rfl rfl) q67
                                          have q69 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1))) q68 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q66 q65)
                                          have q70 := Tropic.Lin.ofZero _ _ true q14 _ (@Tropic.Lin.radd q10 q17 _ _ q66 q15 _ (Tropic.spot_intro q10 q17 1 q15 35 rfl rfl) q14 _ (Tropic.spot_intro q10 q17 2 q14 35 rfl rfl)
                                            (@Tropic.Op.subRow q10 q14 q15))
                                          let q74 := q3.bar
                                          have q75 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v q3.u) q74 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                          have q76 := Tropic.Step.cmp_link q10 (Scale.v q3.r) q74 q11 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q75)
                                          have q81 := fun (q1 : ¬AlmostLE q4 q5 q7) => have q73 := (fun (q72 : ¬Tropic.Cmp q10 q4 q11 q14) => q1 (@Iff.mpr _ _ (@Iff.refl _) q72) :); have q79 := (fun (q71 : Tropic.Good q10 true true q14) =>
                                            have q77 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q38) q71 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q73) q76 q77 :) :);
                                            (Tropic.Lin.finish q10 q17 true q14 true (Tropic.Pack.spot (Nat.pow 35 2)) (@Tropic.spot_intro _ _ 2 _ 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                               (Nat.pow 35 0)) (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap
                                               (Tropic.Pack.spot (Nat.pow 35 0))))) (Tropic.Lin.plus _ _ _ _ _ q70 _ q69) 0 (@Tropic.checked q10 q17 _ 35 rfl rfl) q79 :)
                                          exact Classical.byContradiction q81)⟩
  have c := ((b.paper.cheapB_vert _).mpr j.cheap).mul ha
  have a : Sends (b.ry₂ s p) (b.ry₂ s p)
      (z.air.fly₂ s p (z.atPrime p (z.vert (z.powMat p e) * (show z.branch.El from A)))) f := by
    rw [z.atPrime_mul]
    exact h
  have one : b.paper.ver₂ s p 1 = Hom.id _ := (b.sends_ver₂ hs hp z.ok_one).self (z.double_one hs hp)
  have sh := b.paper.shadow_push hs i j ha hp w
  rw [one,Hom.id_apply] at sh
  have g : z.FliesB s p .canon .canon (z.vert (z.powMat p e) * (show z.branch.El from A)) := by
    rw [Plates.FliesB,z.atPrime_mul]
    exact k.flies
  exact Hom.pair_mem_graph.mp (b.clear_shadow hs x' y' c hp g a sh)

include hq hm hn g

theorem emits :
    b.paper.emit s p q x y m n (b.paper.MM s x y A) ≤
      (b.paper.brY s p m n A).graph := by
  rw [Plates.emit,Hom.image_le]
  intro _ w u
  rw [Hom.mem_preimage,Hom.prod_apply] at u ⊢
  rw [Hom.pair_mem_graph]
  obtain ⟨e,he,k⟩ := b.raise hs hp hm hn g
  obtain ⟨f,h⟩ := b.sends_air hs hp k
  have hv := hn.twist he
  have i := b.paper.flies_twist s p n e
  have l := b.paper.pour_ver hs hp hq hn hv (b.paper.ok_powMat p e) i
  have r := b.pour_air hs hp k h hq hm hv (b.paper.flies_mul i g)
  obtain ⟨a,c,d⟩ := l.lift w.snd
  obtain ⟨a',c',d'⟩ := r.lift w.fst
  have eq : a' = a :=
    Sub.inc_injective _ <| c'.trans ((b.muted hs hp hx hy ha he k h u).trans c.symm)
  subst a'
  apply (b.paper.verY_twist hs hp hn hv).1
  rw [← d,d',← Hom.comp_apply, Plates.verY, Plates.brY,
    ← b.paper.fly_mul hs hp hm hn hv i g]
  rfl

omit hs hp hq hx hy hm hn ha g in
instance masks : MaskPage b.paper where
  emit_MM := b.emits

end Span

end OAI.NumberTheory.RankCircuits.Square
