-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality / station / port. -/
module
public import OAI.NumberTheory.RankCircuits.HX.BarSaturation
public import OAI.NumberTheory.RankCircuits.Rectangle.Gap
public import OAI.NumberTheory.RankCircuits.Rectangle.Fly

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open HX
set_option synthInstance.maxSize 4096

namespace Plates
variable {plain : Bool} (z : Plates plain)

variable [HotPage z] {s : Slot} {p : HPrime} (hs : z.Live s) (hp : z.Has p)
include hs hp

theorem cost_mono {m n} (hm : z.Valid m) (hn : z.Valid n) (h : z.Sub s p m n) :
    z.cost s p m ≤ z.cost s p n := by
  have d := (z.changeY s p m n).range.dim_le
  rw [z.dim_changeY_mass hs hp hm hn h, (z.free_Y_mass hs hp hn).dim] at d
  exact sub_nonneg.mp (sub_le_self_iff _ |>.mp d)

variable [FlightPage z]

omit hs hp [HotPage z] in
theorem flies_gapBill (s p m n) :
    z.FliesV s p m n (z.powMat p (z.gapBill s p m n)) :=
  z.flies_to_sub (z.sub_gapBill ..) (z.flies_twist ..)

variable {m n : Mode} (hm : z.Valid m) (hn : z.Valid n)
include hm hn

omit [FlightPage z] in
theorem range_changeY {e : ℕˢ} (h : z.Sub s p m n)
    (j : z.FliesV s p n m (z.powMat p e)) :
    (z.powY s p n e).range ≤ (z.changeY s p m n).range := by
  rw [powY, verY, ← z.changeY_fly hs hp hn hm hn h j,
    Hom.range, Hom.image_comp]
  exact Hom.image_le_range ..

omit [FlightPage z] in
theorem ker_changeY {e : ℕˢ} (h : z.Sub s p m n)
    (j : z.FliesV s p n m (z.powMat p e)) :
    (z.changeY s p m n).ker ≤ (z.powY s p m e).ker := by
  rw [powY, verY, ← z.fly_changeY hs hp hm hn hm j h]
  intro _ x hx
  rw [Hom.mem_ker, Hom.comp_apply, Hom.mem_ker.mp hx, Hom.apply_zero]


omit hs hp hm hn

def changeDepth (s : Slot) (p : HPrime) (m n : Mode) :=
  (z.fare p (z.gapBill s p n m) + s.t * p.log) / s.a

include hs hp hm hn

omit [HotPage z] [FlightPage z] in
theorem mod_changeDepth : z.d.Mod (z.changeDepth s p m n) := by unfold changeDepth; (set_option backward.isDefEq.respectTransparency false in
                                                                                     let q2 := z.toParams
                                                                                     let q3 : (Hy ℤ) := hnatCast (Params.gapBill q2 s p n m)
                                                                                     let q4 := Params.fare q2 p q3
                                                                                     let q5 := HPrime.log p
                                                                                     let q6 := q4 + Slot.t s * q5
                                                                                     let q7 := q6 / Slot.a s
                                                                                     have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                     let q10 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q9 }
                                                                                     let q11 := Tropic.Step.two q10
                                                                                     let q12 := hintCast q3 * q5
                                                                                     let q13 := q2.toSettings
                                                                                     let q14 : (Hy ℝ) := hnatCast q13.n
                                                                                     let q15 := q12 / q14
                                                                                     let q17 := Scale.v q13.sharp
                                                                                     let q18 := Tropic.Step.one q10
                                                                                     have q19 := @Iff.mp _ (¬Tropic.Cmp q10 q17 (hnatCast q13.T) q18) (@Iff.refl _) (@And.left _ _ (@Settings.bounds q13))
                                                                                     have q21 := fun (q16 : (Tropic.Good q10 false false (hnatCast q13.T ^ 4) :)) => have q20 := (@Iff.mp (Tropic.Good q10 false false (hnatCast q13.T ^ 4) :)
                                                                                       (Tropic.Good q10 false false (hnatCast q13.T)) (@Tropic.Step.pow_zero_link q10 _ _ 3 rfl) q16 :); (Tropic.Step.cmp_z _ _ _ _ q19 q20 :)
                                                                                     let q22 := Params.slotCap q2
                                                                                     let q23 := Params.floorWide q2
                                                                                     let q24 := Scale.v (Params.d q2)
                                                                                     let q25 := Scale.v q13.h
                                                                                     let q26 := Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 q17 q22) q23) q24) (Scale.v q13.r)) q25
                                                                                     let q27 := Scale.v q13.u
                                                                                     let q28 := Tropic.Mag.join q10 q26 q27
                                                                                     have q29 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                     let q30 := Tropic.Op.inv q10 2
                                                                                     let q31 := Tropic.Op.sub q10 (1 / 2) q5
                                                                                     let q32 := Params.toll q2 s p + Params.fare q2 p (Mode.shift m) - Params.fare q2 p (Mode.shift n)
                                                                                     let q33 := max q32 0
                                                                                     let q34 := Tropic.Step.zero q10
                                                                                     let q35 := Tropic.Op.sub q10 q33 q34
                                                                                     let q36 := Tropic.Op.inv q10 q14
                                                                                     let q37 := HB.a (Slot.I s)
                                                                                     let q38 := Tropic.Op.inv q10 q37
                                                                                     let q39 : (Hy ℝ) := hintCast (hnatCast (Params.ratioBill q2 s))
                                                                                     let q40 := q39 * q5
                                                                                     let q41 := q40 / q14
                                                                                     let q42 := q39 / q14
                                                                                     let q43 := Scale.v q13.G
                                                                                     let q44 : (Hy ℝ) := hintCast (Mode.shift m)
                                                                                     let q45 : (Hy ℝ) := hintCast (Mode.shift n)
                                                                                     let q46 := 2 * (Slot.t s + 1 / q14)
                                                                                     let q47 := q2.k
                                                                                     let q48 := NF.diff q47 p
                                                                                     let q49 := q48 + q5
                                                                                     let q50 := Tropic.Op.sub q10 (HB.b (Slot.I s)) q22
                                                                                     let q51 := Tropic.Op.sub q10 (HB.b (Slot.I s)) (2 * Slot.a s)
                                                                                     let q52 := Tropic.Op.sub q10 q22 q18
                                                                                     let q53 := NF.rd q47
                                                                                     let q54 := Tropic.Op.sub q10 q48 q53
                                                                                     let q55 := q5 / q14
                                                                                     let q56 := q33 + q55
                                                                                     let q57 : (Tropic.Basis q10) := { base := 51, env := Tropic.fork q10 32 (Tropic.fork q10 15 (Tropic.fork q10 7 (Tropic.fork q10 3 (Tropic.fork q10 1
                                                                                                                         (Tropic.fork q10 0 (fun h => q15) fun h => Slot.t s * q5) (Tropic.fork q10 2 (fun h => q6) fun h => 1 / 2))
                                                                                                                         (Tropic.fork q10 5 (Tropic.fork q10 4 (fun h => q30) fun h => q31) (Tropic.fork q10 6 (fun h => q5) fun h => q35)))
                                                                                                                         (Tropic.fork q10 11 (Tropic.fork q10 9 (Tropic.fork q10 8 (fun h => hnatCast q13.T ^ 4) fun h => q14)
                                                                                                                         (Tropic.fork q10 10 (fun h => q18) fun h => q36)) (Tropic.fork q10 13 (Tropic.fork q10 12 (fun h => q38) fun h => q7)
                                                                                                                         (Tropic.fork q10 14 (fun h => q39) fun h => q40)))) (Tropic.fork q10 23 (Tropic.fork q10 19 (Tropic.fork q10 17
                                                                                                                         (Tropic.fork q10 16 (fun h => q41) fun h => hnatCast q13.T) (Tropic.fork q10 18 (fun h => Tropic.Step.cost q10 q22)
                                                                                                                         fun h => q22)) (Tropic.fork q10 21 (Tropic.fork q10 20 (fun h => q42) fun h => q23) (Tropic.fork q10 22 (fun h =>
                                                                                                                         Tropic.Step.cost q10 q23) fun h => q24))) (Tropic.fork q10 27 (Tropic.fork q10 25 (Tropic.fork q10 24 (fun h =>
                                                                                                                         Tropic.Step.cost q10 q24) fun h => q13.bar) (Tropic.fork q10 26 (fun h => q25) fun h => Tropic.Step.cost q10 q25))
                                                                                                                         (Tropic.fork q10 29 (Tropic.fork q10 28 (fun h => q43) fun h => Tropic.Op.sub q10 q38 q22) (Tropic.fork q10 30
                                                                                                                         (fun h => 1 / q14) (Tropic.fork q10 31 (fun h => Slot.t s) fun h => Slot.t s + 1 / q14)))))) (Tropic.fork q10 49
                                                                                       (Tropic.fork q10 40 (Tropic.fork q10 36 (Tropic.fork q10 34 (Tropic.fork q10 33 (fun h => Tropic.Op.sub q10 q42 (Slot.t s + 1 / q14)) fun h =>
                                                                                       Tropic.Op.sub q10 (Slot.t s) q22) (Tropic.fork q10 35 (fun h => q44) fun h => q44 / q14)) (Tropic.fork q10 38 (Tropic.fork q10 37 (fun h => q44 * q5)
                                                                                       fun h => q44 * q5 / q14) (Tropic.fork q10 39 (fun h => q45) fun h => q45 / q14))) (Tropic.fork q10 44 (Tropic.fork q10 42 (Tropic.fork q10 41 (fun h =>
                                                                                       q45 * q5) fun h => q45 * q5 / q14) (Tropic.fork q10 43 (fun h => hintCast (hnatCast (Params.sepBill q2 s p)) * q5 / q14) fun h => Params.fare q2 p
                                                                                       (hnatCast (Params.ratioBill q2 s)) + Params.fare q2 p (hnatCast (Params.sepBill q2 s p)))) (Tropic.fork q10 46 (Tropic.fork q10 45 (fun h =>
                                                                                       Params.toll q2 s p + Params.fare q2 p (Mode.shift m)) fun h => q32) (Tropic.fork q10 47 (fun h => Tropic.Op.sub q10 q33 q32) (Tropic.fork q10 48
                                                                                       (fun h => q33) fun h => q34))))) (Tropic.fork q10 57 (Tropic.fork q10 53 (Tropic.fork q10 51 (Tropic.fork q10 50 (fun h => Tropic.Op.sub q10 (hintCast
                                                                                       (hnatCast (Params.sepBill q2 s p)) * q5 / q14) (q46 * q49)) fun h => q46 * q49) (Tropic.fork q10 52 (fun h => q37) fun h => q46)) (Tropic.fork q10 55
                                                                                       (Tropic.fork q10 54 (fun h => q49) fun h => q50) (Tropic.fork q10 56 (fun h => HB.b (Slot.I s)) fun h => Tropic.Op.sub q10 (HB.b (Slot.I s)) q37)))
                                                                                       (Tropic.fork q10 61 (Tropic.fork q10 59 (Tropic.fork q10 58 (fun h => 2 * Slot.a s) fun h => q51) (Tropic.fork q10 60 (fun h => q52) fun h => q53))
                                                                                       (Tropic.fork q10 63 (Tropic.fork q10 62 (fun h => q48) fun h => q54) (Tropic.fork q10 64 (fun h => q55) (Tropic.fork q10 65 (fun h => q56) fun h =>
                                                                                       Tropic.Op.sub q10 q15 q56)))))) }
                                                                                     have q58 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q10 q57 10 q18 51 rfl rfl)
                                                                                     have q59 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q28 _ q58) 4
                                                                                     have q60 := @Iff.mp _ (¬Tropic.Cmp q10 q17 q14 (hnatCast q13.T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q13))
                                                                                     have q61 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q10 q57 9 q14 51 rfl rfl) _ _ (Tropic.spot_intro q10 q57 11 q36 51 rfl rfl) rfl
                                                                                       (Tropic.Step.cmp_z _ _ _ _ q60)
                                                                                     have q62 := Tropic.Mag.ofUnit _ _ q28 _ (Tropic.Mag.negUnit _ _ _ q61)
                                                                                     have q64 := @Iff.mp _ (¬Tropic.Cmp q10 q11 q43 q18) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q13))
                                                                                     have q65 := Tropic.Step.cmp_link q10 q17 q43 q18 (@And.right _ _ (@And.right _ _ (@Settings.on_G q13))) (Tropic.Step.cmp_z _ _ _ _ q64)
                                                                                     have q68 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q10 q18 2) (Tropic.Op.oneRow q10)
                                                                                     have q69 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q10 q57 3 (1 / 2) 51 rfl rfl) _ _ (Tropic.spot_intro q10 q57 4 q30 51 rfl rfl) _ _ q68
                                                                                     have q70 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q57 5 q31 51 rfl rfl) _ _ (Tropic.spot_intro q10 q57 6 q5 51 rfl rfl) _ _
                                                                                       (Tropic.spot_intro q10 q57 3 (1 / 2) 51 rfl rfl) (Tropic.Op.subRow q10 (1 / 2) q5)
                                                                                     have q71 := Tropic.Lin.ofZero _ _ true q30 _ (Tropic.Lin.rzPlus _ _ _ q69 _ q70)
                                                                                     have q73 := @Iff.mp _ (Tropic.Good q10 true true q31) (Tropic.Op.leSub q10 (1 / 2) q5) (And.left (HPrime.log_bounds p))
                                                                                     have q74 := Tropic.Lin.ofGood _ _ _ q30 _ _ _ (Tropic.spot_intro q10 q57 5 q31 51 rfl rfl) q73
                                                                                     have q76 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q10 2)
                                                                                     have q78 := fun (q67 : ¬Tropic.Promo q10 true q30 q5) => have q72 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q57 6 q5 51 rfl rfl) q67 :);
                                                                                       have q75 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 6))) q72 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                       (Nat.pow 51 5))) q74 :); (Tropic.Lin.finish q10 q57 true q30 true (Tropic.Pack.spot (Nat.pow 51 4)) (Tropic.spot_intro q10 q57 4 q30 51 rfl rfl)
                                                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 3)) 1)
                                                                                                                   (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 4)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                   (Tropic.Pack.spot (Nat.pow 51 5)) (Tropic.Pack.spot (Nat.pow 51 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 3)))))
                                                                                                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 5)))))
                                                                                                                   (Tropic.Lin.plus _ _ _ _ _ q71 _ q75) 0 (@Tropic.checked q10 q57 _ 51 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q76) :)
                                                                                     have q79 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q78)
                                                                                     have q82 := fun (q80 : Tropic.Good q10 false false q30) => Tropic.Op.scalePos _ _ _ _ q76 (Tropic.Step.of_zero _ _ true q80)
                                                                                     have q85 := fun (q83 : Tropic.Good q10 false false q36) => Tropic.Step.cmp_z _ _ _ _ q60 (@Iff.mp _ _ (@Tropic.Step.inv_good q10 q14 q36 rfl _ _) q83)
                                                                                     have q86 := Tropic.Step.prod_nz q10 q5 q36 q55 (Tropic.Op.divRow q10 q5 q14) (Tropic.Step.cmp_link _ q11 _ _ q79 q82) q85
                                                                                     have q87 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q10 q57 6 q5 51 rfl rfl) _ _ (Tropic.spot_intro q10 q57 11 q36 51 rfl rfl) _ _
                                                                                       (Tropic.spot_intro q10 q57 64 q55 51 rfl rfl) (Tropic.Op.divRow q10 q5 q14) q86
                                                                                     have q88 := Tropic.Mag.ofUnit _ _ q28 _ (@Tropic.Mag.negUnit q10 q57 _ (@Tropic.Mag.ofPow q10 q57 _ _ (@Tropic.spot_intro q10 q57 17 _ 51 rfl rfl) _ _
                                                                                       (@Tropic.spot_intro q10 q57 8 _ 51 rfl rfl) 4 rfl (@Tropic.Step.cmp_z q10 q17 _ q18 q19)))
                                                                                     have q89 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q28 _ q87) _ q88
                                                                                     have q91 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q10 q28 _ q25 (@Tropic.Mag.leftMark q10 q28 q26 q27 (@Tropic.Mag.rootMark q10 q28)))
                                                                                     have q92 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q91)
                                                                                     have q93 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q10 q57 18 _ 51 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q92)
                                                                                     have q94 := @Iff.mp _ (¬Tropic.Cmp q10 q27 q22 q18) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                                                     have q95 := Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q10 q57 19 q22 51 rfl rfl) _ _ (@Tropic.spot_intro q10 q57 18 _ 51 rfl rfl)
                                                                                       (Tropic.Step.cost_lb q10 q22) (Tropic.Step.cmp_z _ _ _ _ q94) (Tropic.Mag.twoMark q10 q28)
                                                                                     have q96 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q10 q28)
                                                                                     have q97 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q57 6 q5 51 rfl rfl) _ _ (Tropic.spot_intro q10 q57 10 q18 51 rfl rfl)
                                                                                       (@Tropic.Op.impApp _ _ (@Settings.on_p q13 p) hp) (Tropic.Step.cmp_link _ q11 _ _ q79 q82) q96
                                                                                     have q98 := Tropic.Mag.plus _ _ _ _ q93 _ (Tropic.Mag.plus _ _ _ _ q95 _ q97)
                                                                                     have q101 := Tropic.spot_intro q10 q57 29 (Tropic.Op.sub q10 q38 q22) 51 rfl rfl
                                                                                     have q102 := @Iff.mp _ (Tropic.Good q10 true true (Tropic.Op.sub q10 q38 q22)) (Tropic.Op.leSub q10 q38 q22) (@And.left _ _ (@And.right _ _ hs))
                                                                                     have q107 := fun (q105 : Tropic.Good q10 true true q38) => @Iff.mp (0 < q37) (¬Tropic.Good q10 true true q37) (Tropic.Op.ltNot q10 q34 q37) (HB.a_pos
                                                                                       (Slot.I s)) (@Iff.mp _ _ (@Tropic.Step.inv_good q10 q37 q38 rfl _ _) q105)
                                                                                     have q109 := fun (q99 : ¬Tropic.Cmp q10 q11 q38 q22) => have q100 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                                       (Tropic.spot_intro q10 q57 19 q22 51 rfl rfl) q99 :); have q103 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 19))) q100
                                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 29))) (Tropic.Lin.ofGood _ _ _ q38 _ _ _ q101 q102) :); have q104 := (Tropic.Lin.plus _ _ _ _ _
                                                                                       (@Tropic.Lin.ofZero q10 q57 _ q38 _ (@Tropic.Lin.radd q10 q57 _ _ (@Tropic.spot_intro q10 q57 29 _ 51 rfl rfl) q22 _
                                                                                       (Tropic.spot_intro q10 q57 19 q22 51 rfl rfl) q38 _ (Tropic.spot_intro q10 q57 12 q38 51 rfl rfl) (@Tropic.Op.subRow q10 q38 q22))) _ q103 :);
                                                                                       (Tropic.Lin.finish q10 q57 true q38 true (Tropic.Pack.spot (Nat.pow 51 12)) (Tropic.spot_intro q10 q57 12 q38 51 rfl rfl) (Tropic.Pack.plus
                                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 29)) (Tropic.Pack.spot (Nat.pow 51 19))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                          (Nat.pow 51 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 19))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                          (Nat.pow 51 29))))) q104 0 (@Tropic.checked q10 q57 _ 51 rfl rfl) q107 :)
                                                                                     have q112 := fun (q110 : Tropic.Good q10 false false q38) => @Iff.mp (0 < q37) (¬Tropic.Good q10 true true q37) (Tropic.Op.ltNot q10 q34 q37) (HB.a_pos
                                                                                       (Slot.I s)) (@Iff.mp _ _ (@Tropic.Step.inv_good q10 q37 q38 rfl _ _) (@Tropic.Step.of_zero q10 q38 _ q110))
                                                                                     have q113 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q57 12 q38 51 rfl rfl) _ _ (Tropic.spot_intro q10 q57 19 q22 51 rfl rfl)
                                                                                       (Classical.byContradiction q109) q112 (Tropic.Mag.twoMark q10 q28)
                                                                                     have q114 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q10 q57 q28 _ (@Tropic.Mag.strong q10 q57 q28 q17 q18 _
                                                                                       (Tropic.spot_intro q10 q57 10 q18 51 rfl rfl) _ _ (@Tropic.spot_intro q10 q57 17 _ 51 rfl rfl) q19 q65) 4) _ q113
                                                                                     have q120 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q57 7 q35 51 rfl rfl) _ _ (Tropic.spot_intro q10 q57 49 q34 51 rfl rfl) _ _
                                                                                       (Tropic.spot_intro q10 q57 48 q33 51 rfl rfl) (Tropic.Op.subRow q10 q33 q34)
                                                                                     have q121 := Tropic.Lin.rzPlus _ _ _ q120 _ (@Tropic.Lin.rzPlus q10 q57 _ (@Tropic.Lin.radd q10 q57 q33 _
                                                                                       (Tropic.spot_intro q10 q57 48 q33 51 rfl rfl) q55 _ (Tropic.spot_intro q10 q57 64 q55 51 rfl rfl) q56 _
                                                                                       (@Tropic.spot_intro q10 q57 65 q56 51 rfl rfl) rfl) _ (@Tropic.Lin.radd q10 q57 _ _ (@Tropic.spot_intro q10 q57 66 _ 51 rfl rfl) q56 _
                                                                                       (@Tropic.spot_intro q10 q57 65 q56 51 rfl rfl) q15 _ (Tropic.spot_intro q10 q57 0 q15 51 rfl rfl) (@Tropic.Op.subRow q10 q15 q56)))
                                                                                     have q122 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q34)
                                                                                     have q123 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q10 q57 49 q34 51 rfl rfl) q122
                                                                                     have q124 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q15 _ q121) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 49))) q123
                                                                                     let q127 := Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 q24 q22) q23) q27
                                                                                     have q128 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q10 q127)
                                                                                     have q129 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q128)
                                                                                     have q130 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q10 q57 18 _ 51 rfl rfl) q129
                                                                                     have q131 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q130 2) _ (@Tropic.Mag.times q10 q57 q127 _ (@Tropic.Mag.weak q10 q57 q127 q11 q22 _
                                                                                       (Tropic.spot_intro q10 q57 19 q22 51 rfl rfl) _ _ (@Tropic.spot_intro q10 q57 18 _ 51 rfl rfl) (Tropic.Step.cost_lb q10 q22)
                                                                                       (Tropic.Step.cmp_z _ _ _ _ q94) (@Tropic.Mag.twoMark q10 q127)) 2)
                                                                                     have q134 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q10 q57 _ _ (@Tropic.spot_intro q10 q57 44 _ 51 rfl rfl) _ _
                                                                                       (@Tropic.spot_intro q10 q57 38 _ 51 rfl rfl) _ _ (@Tropic.spot_intro q10 q57 45 _ 51 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg q10 q57 _
                                                                                       (@Tropic.Lin.radd q10 q57 q32 _ (@Tropic.spot_intro q10 q57 46 q32 51 rfl rfl) _ _ (@Tropic.spot_intro q10 q57 42 _ 51 rfl rfl) _ _
                                                                                       (@Tropic.spot_intro q10 q57 45 _ 51 rfl rfl) (@Tropic.Op.subRow q10 _ _)))
                                                                                     have q135 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q10 q57 q41 _ (@Tropic.spot_intro q10 q57 16 q41 51 rfl rfl) _ _
                                                                                       (@Tropic.spot_intro q10 q57 43 _ 51 rfl rfl) _ _ (@Tropic.spot_intro q10 q57 44 _ 51 rfl rfl) rfl) _ q134
                                                                                     have q136 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q10 q57 _ _ (@Tropic.spot_intro q10 q57 47 _ 51 rfl rfl) q32 _
                                                                                       (@Tropic.spot_intro q10 q57 46 q32 51 rfl rfl) q33 _ (Tropic.spot_intro q10 q57 48 q33 51 rfl rfl) (@Tropic.Op.subRow q10 q33 q32)) _
                                                                                       (@Tropic.Lin.rzPlus q10 q57 _ (@Tropic.Lin.rzNeg q10 q57 _ q120) _ (@Tropic.Lin.radd q10 q57 _ _ (@Tropic.spot_intro q10 q57 50 _ 51 rfl rfl) _ _
                                                                                       (@Tropic.spot_intro q10 q57 51 _ 51 rfl rfl) _ _ (@Tropic.spot_intro q10 q57 43 _ 51 rfl rfl) (@Tropic.Op.subRow q10 _ _)))
                                                                                     have q137 := Tropic.Lin.ofZero _ _ true q35 _ (Tropic.Lin.rzPlus _ _ _ q135 _ q136)
                                                                                     have q138 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q34)
                                                                                     have q139 := Tropic.Lin.ofGood _ _ _ q35 _ _ _ (Tropic.spot_intro q10 q57 49 q34 51 rfl rfl) q138
                                                                                     have q140 := Tropic.Lin.plus _ _ _ _ _ q137 (Tropic.Pack.spot (Nat.pow 51 49)) q139
                                                                                     have q149 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q57 6 q5 51 rfl rfl) _ _ (Tropic.spot_intro q10 q57 10 q18 51 rfl rfl)
                                                                                       (@Tropic.Op.impApp _ _ (@Settings.on_p q13 p) hp) (Tropic.Step.cmp_link _ q11 _ _ q79 q82) (@Tropic.Mag.rightMark q10 q127 _ q27
                                                                                       (Tropic.Mag.rootMark q10 q127))
                                                                                     have q150 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q10 q57 q127 _ (@Tropic.Mag.weak q10 q57 q127 q11 q22 _
                                                                                       (Tropic.spot_intro q10 q57 19 q22 51 rfl rfl) _ _ (@Tropic.spot_intro q10 q57 18 _ 51 rfl rfl) (Tropic.Step.cost_lb q10 q22)
                                                                                       (Tropic.Step.cmp_z _ _ _ _ q94) (@Tropic.Mag.twoMark q10 q127)) 2) _ q149
                                                                                     have q151 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q130 2) _ q150
                                                                                     have q160 := Tropic.spot_intro q10 q57 31 (Slot.t s) 51 rfl rfl
                                                                                     have q163 := Tropic.spot_intro q10 q57 34 (Tropic.Op.sub q10 (Slot.t s) q22) 51 rfl rfl
                                                                                     have q164 := @Iff.mp _ (Tropic.Good q10 true true (Tropic.Op.sub q10 (Slot.t s) q22)) (Tropic.Op.leSub q10 (Slot.t s) q22) (@And.right _ _
                                                                                       (@And.right _ _ hs))
                                                                                     have q165 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ q163 q164
                                                                                     have q169 := fun (q161 : ¬Tropic.Promo q10 true (Slot.t s) q22) => have q162 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                                       (Tropic.spot_intro q10 q57 19 q22 51 rfl rfl) q161 :); have q166 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 19))) q162
                                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 34))) q165 :); have q167 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q57 _ _ _
                                                                                       (@Tropic.Lin.radd q10 q57 _ _ (@Tropic.spot_intro q10 q57 34 _ 51 rfl rfl) q22 _ (Tropic.spot_intro q10 q57 19 q22 51 rfl rfl) _ _ q160
                                                                                       (@Tropic.Op.subRow q10 _ q22))) _ q166 :); (Tropic.Lin.finish q10 q57 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 51 31)) q160 (Tropic.Pack.plus
                                                                                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 34)) (Tropic.Pack.spot (Nat.pow 51 19)))
                                                                                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 31)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                                                     (Tropic.Pack.spot (Nat.pow 51 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 34))))) q167 0
                                                                                                                                     (@Tropic.checked q10 q57 _ 51 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q10 q34 _) (@Slot.t_pos s)) :)
                                                                                     have q170 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q169)
                                                                                     have q173 := fun (q171 : Tropic.Good q10 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q10 true true (Slot.t s)) (Tropic.Op.ltNot q10 q34
                                                                                       (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q10 (Slot.t s) true q171)
                                                                                     have q174 := Tropic.Mag.weak _ _ _ q11 _ _ q160 _ _ (Tropic.spot_intro q10 q57 19 q22 51 rfl rfl) q170 q173 (Tropic.Mag.twoMark q10 q127)
                                                                                     have q176 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q57 12 q38 51 rfl rfl) _ _ (Tropic.spot_intro q10 q57 19 q22 51 rfl rfl)
                                                                                       (Classical.byContradiction q109) q112 (Tropic.Mag.twoMark q10 q127)
                                                                                     have q179 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q10 q57 _ _ (@Tropic.spot_intro q10 q57 30 _ 51 rfl rfl) q36 _
                                                                                       (Tropic.spot_intro q10 q57 11 q36 51 rfl rfl) 1 1 (@Tropic.Op.scaleMul q10 q18 q36 _ 1 1 (@Tropic.Op.divRow q10 q18 q14) (Tropic.Op.oneRow q10)))
                                                                                     have q180 := Tropic.Lin.rzPlus _ _ _ q179 _ (@Tropic.Lin.rzPlus q10 q57 _ (@Tropic.Lin.radd q10 q57 _ _ q160 _ _
                                                                                       (@Tropic.spot_intro q10 q57 30 _ 51 rfl rfl) _ _ (@Tropic.spot_intro q10 q57 32 _ 51 rfl rfl) rfl) _ (@Tropic.Lin.radd q10 q57 _ _
                                                                                       (@Tropic.spot_intro q10 q57 33 _ 51 rfl rfl) _ _ (@Tropic.spot_intro q10 q57 32 _ 51 rfl rfl) q42 _ (Tropic.spot_intro q10 q57 20 q42 51 rfl rfl)
                                                                                       (@Tropic.Op.subRow q10 q42 _)))
                                                                                     have q191 := @Iff.mp _ (¬Tropic.Cmp q10 q22 q23 q18) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                                                     have q192 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q10 q57 22 _ 51 rfl rfl) (@Tropic.Mag.rightMark q10 q28 _ q23
                                                                                       (Tropic.Mag.leftMark _ _ _ _ q91))
                                                                                     have q193 := @Iff.mp _ (¬Tropic.Cmp q10 q27 q23 q18) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                                                     have q194 := Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q10 q57 21 q23 51 rfl rfl) _ _ (@Tropic.spot_intro q10 q57 22 _ 51 rfl rfl)
                                                                                       (Tropic.Step.cost_lb q10 q23) (Tropic.Step.cmp_z _ _ _ _ q193) (Tropic.Mag.twoMark q10 q28)
                                                                                     have q195 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q28 _ q58) _ (Tropic.Mag.plus _ _ _ _ q192 _ q194)
                                                                                     have q196 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q57 10 q18 51 rfl rfl) _ _
                                                                                       (Tropic.spot_intro q10 q57 21 q23 51 rfl rfl) q191 q65 _ q195 (@Tropic.checked q10 q57 _ 51 rfl rfl)
                                                                                     have q197 := @Iff.mp _ (¬Tropic.Cmp q10 q23 q24 q18) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                                                     have q198 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q28 _ q58) _ (@Tropic.Mag.plus q10 q57 q28 _ (@Tropic.Mag.marked q10 q57 q28 q24 _
                                                                                       (@Tropic.spot_intro q10 q57 24 _ 51 rfl rfl) (@Tropic.Mag.rightMark q10 q28 _ q24 q91)) _ (@Tropic.Mag.weak q10 q57 q28 q11 q24 _
                                                                                       (Tropic.spot_intro q10 q57 23 q24 51 rfl rfl) _ _ (@Tropic.spot_intro q10 q57 24 _ 51 rfl rfl) (@Tropic.Step.cost_lb q10 q24)
                                                                                       (@Tropic.Step.cmp_z q10 q23 q24 q18 q197) (Tropic.Mag.twoMark q10 q28)))
                                                                                     have q199 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q57 10 q18 51 rfl rfl) _ _
                                                                                       (Tropic.spot_intro q10 q57 23 q24 51 rfl rfl) q197 q65 _ q198 (@Tropic.checked q10 q57 _ 51 rfl rfl)
                                                                                     have q201 := @Iff.mp _ (¬Tropic.Cmp q10 q27 q13.bar q18) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q13)))
                                                                                     have q202 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q10 q57 25 _ 51 rfl rfl) _ _ (Tropic.spot_intro q10 q57 10 q18 51 rfl rfl) (@And.right _ _
                                                                                       (@Settings.on_r q13)) (Tropic.Step.cmp_z _ _ _ _ q201) (@Tropic.Mag.rightMark q10 q28 _ _ (@Tropic.Mag.leftMark q10 q28 _ q25
                                                                                       (@Tropic.Mag.leftMark q10 q28 q26 q27 (Tropic.Mag.rootMark q10 q28))))
                                                                                     have q203 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q57 10 q18 51 rfl rfl) _ _ (@Tropic.spot_intro q10 q57 25 _ 51 rfl rfl) (@Iff.mp _ _
                                                                                       (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))) q65 _ q202 (@Tropic.checked q10 q57 _ 51 rfl rfl)
                                                                                     have q204 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q10 q57 27 _ 51 rfl rfl) (@Tropic.Mag.rightMark q10 q28 _ q25
                                                                                       (@Tropic.Mag.leftMark q10 q28 q26 q27 (Tropic.Mag.rootMark q10 q28)))
                                                                                     have q205 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v q13.r) q25 q18) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q13))
                                                                                     have q206 := Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q10 q57 26 q25 51 rfl rfl) _ _ (@Tropic.spot_intro q10 q57 27 _ 51 rfl rfl)
                                                                                       (Tropic.Step.cost_lb q10 q25) (Tropic.Step.cmp_z _ _ _ _ q205) (Tropic.Mag.twoMark q10 q28)
                                                                                     have q207 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q28 _ q58) _ (Tropic.Mag.plus _ _ _ _ q204 _ q206)
                                                                                     have q208 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q57 10 q18 51 rfl rfl) _ _ (Tropic.spot_intro q10 q57 26 q25 51 rfl rfl) (@Iff.mp _ _
                                                                                       (@Iff.refl _) (@And.right _ _ (@Settings.on_h q13))) q65 _ q207 (@Tropic.checked q10 q57 _ 51 rfl rfl)
                                                                                     have q210 := @Iff.mp _ (¬Tropic.Cmp q10 q25 q43 q18) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.on_G q13)))
                                                                                     have q211 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q57 28 q43 51 rfl rfl) _ _ (Tropic.spot_intro q10 q57 10 q18 51 rfl rfl) (@And.right _ _
                                                                                       (@And.right _ _ (@Settings.on_G q13))) (Tropic.Step.cmp_z _ _ _ _ q64) (Tropic.Mag.leftMark _ _ _ _ q92)
                                                                                     have q212 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q57 10 q18 51 rfl rfl) _ _
                                                                                       (Tropic.spot_intro q10 q57 28 q43 51 rfl rfl) q210 q65 _ q211 (@Tropic.checked q10 q57 _ 51 rfl rfl)
                                                                                     have q213 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q57 10 q18 51 rfl rfl) _ _ (Tropic.spot_intro q10 q57 23 q24 51 rfl rfl) (@Iff.mp _ _
                                                                                       (@Iff.refl _) (@And.left _ _ (@Params.gaps_d q2))) q65 _ q198 (@Tropic.checked q10 q57 _ 51 rfl rfl)
                                                                                     have q218 := Tropic.spot_intro q10 q57 33 (Tropic.Op.sub q10 q42 (Slot.t s + 1 / q14)) 51 rfl rfl
                                                                                     have q219 := @Iff.mp _ (Tropic.Good q10 true true (Tropic.Op.sub q10 q42 (Slot.t s + 1 / q14))) (@Tropic.Op.leSub q10 q42 _) (@And.right _ _
                                                                                       (@Params.ratioBill_load q2 s))
                                                                                     have q225 := fun (q223 : ¬Tropic.Good q10 true false q5) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q78)
                                                                                       (Tropic.Step.sign_cover _ _ q223)
                                                                                     have q229 := fun (q227 : ¬Tropic.Good q10 true false q36) => @Iff.mp (q14 > 0) (¬Tropic.Good q10 true true q14) (Tropic.Op.ltNot q10 q34 q14)
                                                                                       (@And.left _ _ (@Settings.on_n q13)) (@Iff.mp _ _ (@Tropic.Step.inv_good q10 q14 q36 rfl _ _) (@Tropic.Step.sign_cover q10 q36 q227))
                                                                                     have q241 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q127 _ q58) _ (@Tropic.Mag.plus q10 q57 q127 _ (@Tropic.Mag.marked q10 q57 q127 q23 _
                                                                                       (@Tropic.spot_intro q10 q57 22 _ 51 rfl rfl) (@Tropic.Mag.rightMark q10 q127 _ q23 q128)) _ (@Tropic.Mag.weak q10 q57 q127 q11 q23 _
                                                                                       (Tropic.spot_intro q10 q57 21 q23 51 rfl rfl) _ _ (@Tropic.spot_intro q10 q57 22 _ 51 rfl rfl) (Tropic.Step.cost_lb q10 q23)
                                                                                       (Tropic.Step.cmp_z _ _ _ _ q193) (Tropic.Mag.twoMark q10 q127)))
                                                                                     have q242 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q57 10 q18 51 rfl rfl) _ _
                                                                                       (Tropic.spot_intro q10 q57 21 q23 51 rfl rfl) q191 q65 _ q241 (@Tropic.checked q10 q57 _ 51 rfl rfl)
                                                                                     have q243 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q127 _ q58) _ (@Tropic.Mag.plus q10 q57 q127 _ (@Tropic.Mag.marked q10 q57 q127 q24 _
                                                                                       (@Tropic.spot_intro q10 q57 24 _ 51 rfl rfl) (@Tropic.Mag.leftMark q10 q127 q24 q22 (Tropic.Mag.leftMark _ _ _ _ q128))) _
                                                                                       (@Tropic.Mag.weak q10 q57 q127 q11 q24 _ (Tropic.spot_intro q10 q57 23 q24 51 rfl rfl) _ _ (@Tropic.spot_intro q10 q57 24 _ 51 rfl rfl)
                                                                                       (@Tropic.Step.cost_lb q10 q24) (@Tropic.Step.cmp_z q10 q23 q24 q18 q197) (Tropic.Mag.twoMark q10 q127)))
                                                                                     have q244 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q57 10 q18 51 rfl rfl) _ _
                                                                                       (Tropic.spot_intro q10 q57 23 q24 51 rfl rfl) q197 q65 _ q243 (@Tropic.checked q10 q57 _ 51 rfl rfl)
                                                                                     have q246 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q57 10 q18 51 rfl rfl) _ _ (Tropic.spot_intro q10 q57 23 q24 51 rfl rfl) (@Iff.mp _ _
                                                                                       (@Iff.refl _) (@And.left _ _ (@Params.gaps_d q2))) q65 _ q243 (@Tropic.checked q10 q57 _ 51 rfl rfl)
                                                                                     have q251 := Tropic.Mag.ofUnit _ _ q127 _ (Tropic.Mag.negUnit _ _ _ q58)
                                                                                     have q259 := Tropic.spot_intro q10 q57 37 (q44 * q5) 51 rfl rfl
                                                                                     have q268 := Tropic.Mag.plus _ _ _ _ q130 _ (@Tropic.Mag.plus q10 q57 q127 _ (@Tropic.Mag.weak q10 q57 q127 q11 q22 _
                                                                                       (Tropic.spot_intro q10 q57 19 q22 51 rfl rfl) _ _ (@Tropic.spot_intro q10 q57 18 _ 51 rfl rfl) (Tropic.Step.cost_lb q10 q22)
                                                                                       (Tropic.Step.cmp_z _ _ _ _ q94) (Tropic.Mag.twoMark q10 q127)) _ q149)
                                                                                     have q285 := Tropic.spot_intro q10 q57 41 (q45 * q5) 51 rfl rfl
                                                                                     have q307 := Tropic.spot_intro q10 q57 50 (Tropic.Op.sub q10 (hintCast (hnatCast (Params.sepBill q2 s p)) * q5 / q14) (q46 * q49)) 51 rfl rfl
                                                                                     have q308 := @Iff.mp (Params.fare q2 p (hnatCast (Params.sepBill q2 s p)) ≤ q46 * q49) (Tropic.Good q10 true true (Tropic.Op.sub q10 (hintCast (hnatCast
                                                                                       (Params.sepBill q2 s p)) * q5 / q14) (q46 * q49))) (@Tropic.Op.leSub q10 _ _) (@And.right _ _ (@Params.sepBill_le q2 s p))
                                                                                     have q320 := Tropic.Lin.ofGood _ _ true q54 false _ _ (Tropic.spot_intro q10 q57 62 q48 51 rfl rfl) (NF.diff_nonneg q47 p)
                                                                                     have q326 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q57 _ (@Tropic.Lin.radd q10 q57 q48 _ (Tropic.spot_intro q10 q57 62 q48 51 rfl rfl) q5 _
                                                                                       (Tropic.spot_intro q10 q57 6 q5 51 rfl rfl) q49 _ (Tropic.spot_intro q10 q57 54 q49 51 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q10 q57 _
                                                                                       (@Tropic.Lin.radd q10 q57 q54 _ (Tropic.spot_intro q10 q57 63 q54 51 rfl rfl) q53 _ (Tropic.spot_intro q10 q57 61 q53 51 rfl rfl) q48 _
                                                                                       (Tropic.spot_intro q10 q57 62 q48 51 rfl rfl) (@Tropic.Op.subRow q10 q48 q53)))
                                                                                     have q331 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q10 q57 _ (@Tropic.Lin.radd q10 q57 _ _ q160 _ _ (@Tropic.spot_intro q10 q57 30 _ 51 rfl rfl) _ _
                                                                                       (@Tropic.spot_intro q10 q57 32 _ 51 rfl rfl) rfl) 2) _ (@Tropic.Lin.rzNeg q10 q57 _ (@Tropic.Lin.rscale q10 q57 q46 _
                                                                                       (Tropic.spot_intro q10 q57 53 q46 51 rfl rfl) _ _ (@Tropic.spot_intro q10 q57 32 _ 51 rfl rfl) 1 2 (@Tropic.Op.scaleMul q10 _ _ q46 1 2 rfl
                                                                                       (Tropic.Op.castRow q10 2))))
                                                                                     have q332 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q10 q57 _ q179 2) _ q331
                                                                                     have q341 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q10 q57 _ (@Tropic.Lin.radd q10 q57 q50 _ (@Tropic.spot_intro q10 q57 55 q50 51 rfl rfl) q22 _
                                                                                       (Tropic.spot_intro q10 q57 19 q22 51 rfl rfl) _ _ (@Tropic.spot_intro q10 q57 56 _ 51 rfl rfl) (@Tropic.Op.subRow q10 _ q22)) _
                                                                                       (@Tropic.Lin.rscale q10 q57 q30 _ (Tropic.spot_intro q10 q57 4 q30 51 rfl rfl) q18 _ (Tropic.spot_intro q10 q57 10 q18 51 rfl rfl) 2 1 q76)) _
                                                                                       (@Tropic.Lin.rzPlus q10 q57 _ (@Tropic.Lin.rzTimes q10 q57 _ q69 2) _ (@Tropic.Lin.rzTimes q10 q57 _ q70 2))
                                                                                     have q342 := Tropic.spot_intro q10 q57 58 (2 * Slot.a s) 51 rfl rfl
                                                                                     have q343 := Tropic.Op.scaleMul q10 2 q37 (2 * Slot.a s) 1 2 rfl (Tropic.Op.castRow q10 2)
                                                                                     have q344 := Tropic.Lin.rscale _ _ _ _ q342 _ _ (Tropic.spot_intro q10 q57 52 q37 51 rfl rfl) _ _ q343
                                                                                     have q345 := Tropic.Lin.rzPlus _ _ _ q344 _ (@Tropic.Lin.rzNeg q10 q57 _ (@Tropic.Lin.radd q10 q57 q51 _
                                                                                       (@Tropic.spot_intro q10 q57 59 q51 51 rfl rfl) _ _ q342 _ _ (@Tropic.spot_intro q10 q57 56 _ 51 rfl rfl) (@Tropic.Op.subRow q10 _ _)))
                                                                                     have q346 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q57 60 q52 51 rfl rfl) _ _ (Tropic.spot_intro q10 q57 10 q18 51 rfl rfl) _ _
                                                                                       (Tropic.spot_intro q10 q57 19 q22 51 rfl rfl) (Tropic.Op.subRow q10 q22 q18)
                                                                                     have q347 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q10 q57 _ (@Tropic.Lin.radd q10 q57 q54 _ (Tropic.spot_intro q10 q57 63 q54 51 rfl rfl) q53 _
                                                                                       (Tropic.spot_intro q10 q57 61 q53 51 rfl rfl) q48 _ (Tropic.spot_intro q10 q57 62 q48 51 rfl rfl) (@Tropic.Op.subRow q10 q48 q53))) 2
                                                                                     have q348 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q10 q57 _ (@Tropic.Lin.rzNeg q10 q57 _ (@Tropic.Lin.radd q10 q57 q48 _
                                                                                       (Tropic.spot_intro q10 q57 62 q48 51 rfl rfl) q5 _ (Tropic.spot_intro q10 q57 6 q5 51 rfl rfl) q49 _
                                                                                       (Tropic.spot_intro q10 q57 54 q49 51 rfl rfl) rfl)) 2) _ q347
                                                                                     have q349 := Tropic.Lin.rzPlus _ _ _ q345 _ (Tropic.Lin.rzPlus _ _ _ q346 _ q348)
                                                                                     have q350 := Tropic.Lin.ofZero _ _ false q49 _ (Tropic.Lin.rzPlus _ _ _ q341 _ q349)
                                                                                     have q352 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q17 _ q58) 5
                                                                                     have q357 := fun (q353 : Tropic.Good q10 false false q37) => have q354 := (Iff.mpr (Tropic.Step.inv_good q10 q37 q38 rfl false false) q353 :);
                                                                                       have q355 := (Iff.mp (Tropic.Step.inv_good q10 q37 q38 rfl true true) (Tropic.Step.of_zero _ _ true q354) :);
                                                                                       (@Iff.mp (0 < q37) (¬Tropic.Good q10 true true q37) (Tropic.Op.ltNot q10 q34 q37) (HB.a_pos (Slot.I s)) q355 :)
                                                                                     have q358 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q10 q57 52 q37 51 rfl rfl) _ _ (Tropic.spot_intro q10 q57 12 q38 51 rfl rfl) rfl q357
                                                                                     have q359 := Tropic.Mag.ofUnit _ _ q17 _ (Tropic.Mag.negUnit _ _ _ q358)
                                                                                     have q360 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q57 q17 _ (Tropic.Mag.negUnit _ _ _ q61)) _ q359
                                                                                     have q362 := Tropic.Mag.ofUnit _ _ q17 _ (@Tropic.Mag.negUnit q10 q57 _ (@Tropic.Mag.ofPow q10 q57 _ _ (@Tropic.spot_intro q10 q57 17 _ 51 rfl rfl) _ _
                                                                                       (@Tropic.spot_intro q10 q57 8 _ 51 rfl rfl) 4 rfl (@Tropic.Step.cmp_z q10 q17 _ q18 q19)))
                                                                                     have q383 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q26 _ q58) 5
                                                                                     have q386 := Tropic.Mag.ofUnit _ _ q26 _ (@Tropic.Mag.negUnit q10 q57 _ (@Tropic.Mag.ofPow q10 q57 _ _ (@Tropic.spot_intro q10 q57 17 _ 51 rfl rfl) _ _
                                                                                       (@Tropic.spot_intro q10 q57 8 _ 51 rfl rfl) 4 rfl (@Tropic.Step.cmp_z q10 q17 _ q18 q19)))
                                                                                     have q387 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q10 q26 _ _ (@Tropic.Mag.leftMark q10 q26 _ q25 (@Tropic.Mag.rootMark q10 q26)))
                                                                                     have q388 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q387)
                                                                                     have q389 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q10 q57 18 _ 51 rfl rfl) q388
                                                                                     have q390 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q389 2) _ (@Tropic.Mag.times q10 q57 q26 _ (@Tropic.Mag.weak q10 q57 q26 q11 q22 _
                                                                                       (Tropic.spot_intro q10 q57 19 q22 51 rfl rfl) _ _ (@Tropic.spot_intro q10 q57 18 _ 51 rfl rfl) (Tropic.Step.cost_lb q10 q22)
                                                                                       (Tropic.Step.cmp_z _ _ _ _ q94) (@Tropic.Mag.twoMark q10 q26)) 2)
                                                                                     have q397 := Tropic.spot_intro q10 q57 56 (HB.b (Slot.I s)) 51 rfl rfl
                                                                                     have q398 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q57 55 q50 51 rfl rfl) _ _ (Tropic.spot_intro q10 q57 19 q22 51 rfl rfl) _ _ q397
                                                                                       (Tropic.Op.subRow q10 (HB.b (Slot.I s)) q22)
                                                                                     have q399 := Tropic.Lin.rzPlus _ _ _ q398 _ (@Tropic.Lin.rzNeg q10 q57 _ (@Tropic.Lin.radd q10 q57 _ _ (@Tropic.spot_intro q10 q57 57 _ 51 rfl rfl) q37 _
                                                                                       (Tropic.spot_intro q10 q57 52 q37 51 rfl rfl) _ _ q397 (@Tropic.Op.subRow q10 _ q37)))
                                                                                     have q402 := fun (q400 : ¬Tropic.Good q10 true false q38) => @Iff.mp (0 < q37) (¬Tropic.Good q10 true true q37) (Tropic.Op.ltNot q10 q34 q37) (HB.a_pos
                                                                                       (Slot.I s)) (@Iff.mp _ _ (Tropic.Step.inv_good q10 q37 q38 rfl true true) (@Tropic.Step.sign_cover q10 q38 q400))
                                                                                     have q403 := Iff.mp (Tropic.Step.inv_good q10 q37 q38 rfl true false) (Classical.byContradiction q402)
                                                                                     have q404 := Tropic.Lin.ofGood _ _ _ q50 _ _ _ (Tropic.spot_intro q10 q57 52 q37 51 rfl rfl) q403
                                                                                     have q405 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q50 _ q399) (Tropic.Pack.spot (Nat.pow 51 52)) q404
                                                                                     have q409 := fun (q407 : ¬Tropic.Good q10 true false (Tropic.Op.sub q10 (HB.b (Slot.I s)) q37)) => Iff.mp (Tropic.Op.ltNot q10 q37 (HB.b (Slot.I s)))
                                                                                       (HB.lt (Slot.I s)) (@Iff.mpr _ _ (@Tropic.Op.leSub q10 _ q37) (@Tropic.Step.sign_cover q10 _ q407))
                                                                                     have q410 := Tropic.Lin.ofGood _ _ _ q50 _ _ _ (@Tropic.spot_intro q10 q57 57 _ 51 rfl rfl) (Classical.byContradiction q409)
                                                                                     have q421 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q26 _ q58) _ (@Tropic.Mag.plus q10 q57 q26 _ (@Tropic.Mag.marked q10 q57 q26 q23 _
                                                                                       (@Tropic.spot_intro q10 q57 22 _ 51 rfl rfl) (@Tropic.Mag.rightMark q10 q26 _ q23 q387)) _ (@Tropic.Mag.weak q10 q57 q26 q11 q23 _
                                                                                       (Tropic.spot_intro q10 q57 21 q23 51 rfl rfl) _ _ (@Tropic.spot_intro q10 q57 22 _ 51 rfl rfl) (Tropic.Step.cost_lb q10 q23)
                                                                                       (Tropic.Step.cmp_z _ _ _ _ q193) (Tropic.Mag.twoMark q10 q26)))
                                                                                     have q422 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q57 10 q18 51 rfl rfl) _ _
                                                                                       (Tropic.spot_intro q10 q57 21 q23 51 rfl rfl) q191 q65 _ q421 (@Tropic.checked q10 q57 _ 51 rfl rfl)
                                                                                     have q423 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q10 q26 _ _ (@Tropic.Mag.leftMark q10 q26 _ q25 (@Tropic.Mag.rootMark q10 q26)))
                                                                                     have q424 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q10 q57 24 _ 51 rfl rfl) q423
                                                                                     have q425 := Tropic.Mag.plus _ _ _ _ q424 _ (@Tropic.Mag.weak q10 q57 q26 q11 q24 _ (Tropic.spot_intro q10 q57 23 q24 51 rfl rfl) _ _
                                                                                       (@Tropic.spot_intro q10 q57 24 _ 51 rfl rfl) (@Tropic.Step.cost_lb q10 q24) (@Tropic.Step.cmp_z q10 q23 q24 q18 q197) (Tropic.Mag.twoMark q10 q26))
                                                                                     have q426 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q26 _ q58) _ q425
                                                                                     have q427 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q57 10 q18 51 rfl rfl) _ _
                                                                                       (Tropic.spot_intro q10 q57 23 q24 51 rfl rfl) q197 q65 _ q426 (@Tropic.checked q10 q57 _ 51 rfl rfl)
                                                                                     have q429 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q10 q57 25 _ 51 rfl rfl) _ _ (Tropic.spot_intro q10 q57 10 q18 51 rfl rfl) (@And.right _ _
                                                                                       (@Settings.on_r q13)) (Tropic.Step.cmp_z _ _ _ _ q201) (@Tropic.Mag.rightMark q10 q26 _ _ (@Tropic.Mag.leftMark q10 q26 _ q25
                                                                                       (@Tropic.Mag.rootMark q10 q26)))
                                                                                     have q430 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q57 10 q18 51 rfl rfl) _ _ (@Tropic.spot_intro q10 q57 25 _ 51 rfl rfl) (@Iff.mp _ _
                                                                                       (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))) q65 _ q429 (@Tropic.checked q10 q57 _ 51 rfl rfl)
                                                                                     have q431 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q10 q57 27 _ 51 rfl rfl) (@Tropic.Mag.rightMark q10 q26 _ q25 (@Tropic.Mag.rootMark q10 q26))
                                                                                     have q432 := Tropic.Mag.plus _ _ _ _ q431 _ (@Tropic.Mag.weak q10 q57 q26 q11 q25 _ (Tropic.spot_intro q10 q57 26 q25 51 rfl rfl) _ _
                                                                                       (@Tropic.spot_intro q10 q57 27 _ 51 rfl rfl) (Tropic.Step.cost_lb q10 q25) (Tropic.Step.cmp_z _ _ _ _ q205) (Tropic.Mag.twoMark q10 q26))
                                                                                     have q433 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q26 _ q58) _ q432
                                                                                     have q434 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q57 10 q18 51 rfl rfl) _ _
                                                                                       (Tropic.spot_intro q10 q57 26 q25 51 rfl rfl) q205 q65 _ q433 (@Tropic.checked q10 q57 _ 51 rfl rfl)
                                                                                     have q436 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q387)
                                                                                     have q437 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q57 28 q43 51 rfl rfl) _ _ (Tropic.spot_intro q10 q57 10 q18 51 rfl rfl) (@And.right _ _
                                                                                       (@And.right _ _ (@Settings.on_G q13))) (Tropic.Step.cmp_z _ _ _ _ q64) q436
                                                                                     have q438 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q57 10 q18 51 rfl rfl) _ _
                                                                                       (Tropic.spot_intro q10 q57 28 q43 51 rfl rfl) q210 q65 _ q437 (@Tropic.checked q10 q57 _ 51 rfl rfl)
                                                                                     have q450 := fun (q448 : ¬Tropic.Good q10 true false q30) => Tropic.Op.scalePos _ _ _ _ q76 (Tropic.Step.sign_cover _ _ q448)
                                                                                     have q451 := Tropic.Lin.ofGood _ _ _ q31 _ _ _ (Tropic.spot_intro q10 q57 4 q30 51 rfl rfl) (Classical.byContradiction q450)
                                                                                     have q474 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q10 q57 _ (@Tropic.Lin.radd q10 q57 _ _ (@Tropic.spot_intro q10 q57 57 _ 51 rfl rfl) q37 _
                                                                                       (Tropic.spot_intro q10 q57 52 q37 51 rfl rfl) _ _ q397 (@Tropic.Op.subRow q10 _ q37))) 2
                                                                                     have q475 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q398 _ q474) _ (@Tropic.Lin.rzPlus q10 q57 _ (@Tropic.Lin.rzNeg q10 q57 _ q344) _
                                                                                       (@Tropic.Lin.radd q10 q57 q51 _ (Tropic.spot_intro q10 q57 59 q51 51 rfl rfl) _ _ q342 _ _ q397 (@Tropic.Op.subRow q10 _ _)))
                                                                                     have q478 := @Iff.mp _ (Tropic.Good q10 true true q50) (Tropic.Op.leSub q10 (HB.b (Slot.I s)) q22) (@And.left _ _ hs)
                                                                                     have q479 := Tropic.Lin.ofGood _ _ _ q51 _ _ _ (Tropic.spot_intro q10 q57 55 q50 51 rfl rfl) q478
                                                                                     have q480 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 51 57)) (@Tropic.Lin.ofGood q10 q57 _ q51 _ _ _
                                                                                       (@Tropic.spot_intro q10 q57 57 _ 51 rfl rfl) (Classical.byContradiction q409)) 2
                                                                                     have q481 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 55))) q479 _ q480
                                                                                     have q501 := fun (q499 : ¬Tropic.Good q10 true false q18) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q499)
                                                                                     have q502 := Tropic.Lin.ofGood _ _ _ q52 _ _ _ (Tropic.spot_intro q10 q57 10 q18 51 rfl rfl) (Classical.byContradiction q501)
                                                                                     have q508 := fun (q506 : Tropic.Good q10 true true q52) => @Iff.mp (1 < q22) _ (Tropic.Op.ltNot q10 q18 q22) (@And.left _ _ (@Params.gaps_slotCap q2))
                                                                                       (@Iff.mpr _ _ (@Tropic.Op.leSub q10 q22 q18) q506)
                                                                                     have q510 := fun (q498 : ¬Tropic.Cmp q10 q11 q52 q22) => have q503 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                                       (Tropic.spot_intro q10 q57 19 q22 51 rfl rfl) q498 :); have q504 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 51 10)) q502 (Tropic.Pack.swap
                                                                                       (Tropic.Pack.spot (Nat.pow 51 19))) q503 :); have q505 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q57 _ q52 _
                                                                                       (@Tropic.Lin.rzNeg q10 q57 _ q346)) _ q504 :); (Tropic.Lin.finish q10 q57 true q52 true (Tropic.Pack.spot (Nat.pow 51 60))
                                                                                                                                         (Tropic.spot_intro q10 q57 60 q52 51 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 60)) (Tropic.Pack.spot (Nat.pow 51 10)))
                                                                                                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 19))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                                         (Nat.pow 51 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 19))))) q505 0
                                                                                                                                         (@Tropic.checked q10 q57 _ 51 rfl rfl) q508 :)
                                                                                     have q514 := fun (q511 : Tropic.Good q10 false false q52) => have q512 := (@Iff.mpr _ (Tropic.Good q10 true true q52) (Tropic.Op.leSub q10 q22 q18)
                                                                                       (Tropic.Step.of_zero _ _ true q511) :); (@Iff.mp (1 < q22) _ (Tropic.Op.ltNot q10 q18 q22) (And.left (Params.gaps_slotCap q2)) q512 :)
                                                                                     have q515 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q57 60 q52 51 rfl rfl) _ _ (Tropic.spot_intro q10 q57 19 q22 51 rfl rfl)
                                                                                       (Classical.byContradiction q510) q514 (Tropic.Mag.twoMark q10 q26)
                                                                                     have q610 := @Iff.mp (q4 ≤ q56) (Tropic.Good q10 true true (Tropic.Op.sub q10 q15 q56)) (Tropic.Op.leSub q10 q15 q56) (@And.right _ _ (@And.right _ _
                                                                                       (@Params.gapBill_fare q2 s p n m)))
                                                                                     have q611 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (@Tropic.spot_intro q10 q57 66 _ 51 rfl rfl) q610
                                                                                     have q615 := Tropic.Step.prod_sign q10 (hintCast q3) q5 q12 rfl false false (@And.left _ _ (@Params.gapBill_fare q2 s p n m))
                                                                                       (Classical.byContradiction q225)
                                                                                     have q616 := Tropic.Step.prod_sign q10 q12 q36 q15 (Tropic.Op.divRow q10 q12 q14) false false q615 (Classical.byContradiction q229)
                                                                                     have q624 := Tropic.spot_intro q10 q57 8 ((hnatCast q13.T ^ 4 : (NSA.Obj.El (fixed ℝ))) :) 51 rfl rfl
                                                                                     have q625 := Tropic.checked q10 q57 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 9)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                       (Nat.pow 51 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 10)) 4) (Tropic.Pack.plus
                                                                                       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 9)) (Tropic.Pack.spot (Nat.pow 51 11)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                       (Tropic.Pack.spot (Nat.pow 51 2)) (Tropic.Pack.spot (Nat.pow 51 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 13)))))) (Tropic.Pack.plus
                                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 10)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 6)) (Tropic.Pack.spot (Nat.pow 51 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 64))))
                                                                                       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 17)) 4) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 8))))))))
                                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 18))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                       (Nat.pow 51 18)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 19)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 10)) (Tropic.Pack.swap
                                                                                       (Tropic.Pack.spot (Nat.pow 51 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 17))
                                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 10)))) 4) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 19)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                       (Nat.pow 51 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 2))))
                                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 64)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 0))))))))) 51 rfl rfl
                                                                                     have q632 := Tropic.spot_intro q10 q57 1 (Slot.t s * q5) 51 rfl rfl
                                                                                     have q642 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q57 0 q15 51 rfl rfl) _ _ q632 _ _ (Tropic.spot_intro q10 q57 2 q6 51 rfl rfl) rfl
                                                                                     have q644 := Tropic.checked q10 q57 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 0))
                                                                                       (Tropic.Pack.spot (Nat.pow 51 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                       (Nat.pow 51 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 1))))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                       (Nat.pow 51 2))) 1))) 51 rfl rfl
                                                                                     have q646 := fun (q1 : ¬Scale.Mod (Params.d q2) q7) => have q63 := (Tropic.Mag.plus _ _ _ _ q62 _ (@Tropic.Mag.ofUnit q10 q57 q28 _
                                                                                       (@Tropic.Mag.ofMul q10 q57 q6 _ (@Tropic.spot_intro q10 q57 2 q6 51 rfl rfl) q38 _ (@Tropic.spot_intro q10 q57 12 q38 51 rfl rfl) q7 _
                                                                                       (@Tropic.spot_intro q10 q57 13 q7 51 rfl rfl) (@Tropic.Op.divRow q10 q6 q37) (@Tropic.Step.cmp_z q10 q24 q7 q18 q1))) :);
                                                                                       have q66 := (Tropic.Mag.strong _ _ q28 _ _ _ (Tropic.spot_intro q10 q57 10 q18 51 rfl rfl) _ _ (Tropic.spot_intro q10 q57 13 q7 51 rfl rfl) q1 q65 :);
                                                                                       have q90 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q59 _ q63) _ (Tropic.Mag.plus _ _ _ _ q66 _ q89) :); have q117 := (fun
                                                                                       (q115 : Tropic.Good q10 false false q6) => have q116 := (Tropic.Step.prod_left q10 q6 q38 q7 (Tropic.Op.divRow q10 q6 q37) q115 :);
                                                                                       (Tropic.Step.cmp_z q10 q24 q7 q18 q1 q116 :) :); have q132 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q57 _ _ (@Tropic.Mag.ofMul q10 q57 q6 _
                                                                                       (Tropic.spot_intro q10 q57 2 q6 51 rfl rfl) q38 _ (Tropic.spot_intro q10 q57 12 q38 51 rfl rfl) q7 _ (Tropic.spot_intro q10 q57 13 q7 51 rfl rfl)
                                                                                       (Tropic.Op.divRow q10 q6 q37) (@Tropic.Step.cmp_z q10 q24 q7 q18 q1))) _ q131 :); have q182 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q57 q28 _
                                                                                       (@Tropic.Mag.ofMul q10 q57 q6 _ (Tropic.spot_intro q10 q57 2 q6 51 rfl rfl) q38 _ (Tropic.spot_intro q10 q57 12 q38 51 rfl rfl) q7 _
                                                                                       (Tropic.spot_intro q10 q57 13 q7 51 rfl rfl) (Tropic.Op.divRow q10 q6 q37) (@Tropic.Step.cmp_z q10 q24 q7 q18 q1))) _ q66 :);
                                                                                       have q183 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q10 q57 q28 _ q59 _ q62) _ q182 :); have q328 := (Tropic.Mag.plus _ _ _ _
                                                                                       (@Tropic.Mag.ofUnit q10 q57 q127 _ (@Tropic.Mag.ofMul q10 q57 q6 _ (Tropic.spot_intro q10 q57 2 q6 51 rfl rfl) q38 _
                                                                                       (Tropic.spot_intro q10 q57 12 q38 51 rfl rfl) q7 _ (Tropic.spot_intro q10 q57 13 q7 51 rfl rfl) (Tropic.Op.divRow q10 q6 q37)
                                                                                       (@Tropic.Step.cmp_z q10 q24 q7 q18 q1))) _ (Tropic.Mag.times _ _ _ _ q130 2) :); have q361 := (Tropic.Mag.strong _ _ q17 _ _ _
                                                                                       (Tropic.spot_intro q10 q57 10 q18 51 rfl rfl) _ _ (Tropic.spot_intro q10 q57 13 q7 51 rfl rfl) q1 q65 :); have q363 := (Tropic.Mag.plus _ _ _ _
                                                                                       (@Tropic.Mag.ofUnit q10 q57 q17 _ (@Tropic.Mag.ofMul q10 q57 q6 _ (Tropic.spot_intro q10 q57 2 q6 51 rfl rfl) q38 _
                                                                                       (Tropic.spot_intro q10 q57 12 q38 51 rfl rfl) q7 _ (Tropic.spot_intro q10 q57 13 q7 51 rfl rfl) (Tropic.Op.divRow q10 q6 q37)
                                                                                       (@Tropic.Step.cmp_z q10 q24 q7 q18 q1))) _ (Tropic.Mag.plus _ _ _ _ q361 _ q362) :); have q364 := (Tropic.Mag.plus _ _ _ _
                                                                                       (Tropic.Mag.plus _ _ _ _ q352 _ q360) _ q363 :); have q384 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q57 q26 _
                                                                                       (Tropic.Mag.negUnit _ _ _ q61)) _ (@Tropic.Mag.ofUnit q10 q57 q26 _ (@Tropic.Mag.ofMul q10 q57 q6 _ (Tropic.spot_intro q10 q57 2 q6 51 rfl rfl) q38 _
                                                                                       (Tropic.spot_intro q10 q57 12 q38 51 rfl rfl) q7 _ (Tropic.spot_intro q10 q57 13 q7 51 rfl rfl) (Tropic.Op.divRow q10 q6 q37)
                                                                                       (@Tropic.Step.cmp_z q10 q24 q7 q18 q1))) :); have q385 := (Tropic.Mag.strong _ _ q26 _ _ _ (Tropic.spot_intro q10 q57 10 q18 51 rfl rfl) _ _
                                                                                       (Tropic.spot_intro q10 q57 13 q7 51 rfl rfl) q1 q65 :); have q391 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q385 _ q386) _ q390 :);
                                                                                       have q392 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q383 _ q384) _ q391 :); have q604 := (fun (q126 : Tropic.Cmp q10 q11 q6 q35) =>
                                                                                       have q159 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q57 2 q6 51 rfl rfl) _ _ (Tropic.spot_intro q10 q57 7 q35 51 rfl rfl) q126 q117
                                                                                       (Tropic.Mag.twoMark q10 q127) :); have q248 := (fun (q141 : Tropic.Promo q10 true q35 q41) => have q145 := (fun
                                                                                       (q142 : Tropic.Good q10 false false q40) => have q143 := (Tropic.Step.prod_left q10 q40 q36 q41 (Tropic.Op.divRow q10 q40 q14) q142 :);
                                                                                       (Tropic.Step.cmp_link _ q11 _ _ (Tropic.Step.promo_cmp _ _ _ _ q141) (Tropic.Step.cmp_link _ _ _ _ q126 q117) q143 :) :);
                                                                                       have q146 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q10 q57 14 q39 51 rfl rfl) _ _ (Tropic.spot_intro q10 q57 6 q5 51 rfl rfl) _ _
                                                                                       (Tropic.spot_intro q10 q57 15 q40 51 rfl rfl) rfl q145 :); have q147 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q127 _ q146) _
                                                                                       (@Tropic.Mag.ofUnit q10 q57 q127 _ (@Tropic.Mag.ofMul q10 q57 q40 _ (Tropic.spot_intro q10 q57 15 q40 51 rfl rfl) q36 _
                                                                                       (Tropic.spot_intro q10 q57 11 q36 51 rfl rfl) q41 _ (Tropic.spot_intro q10 q57 16 q41 51 rfl rfl) (Tropic.Op.divRow q10 q40 q14)
                                                                                       (@Tropic.Step.cmp_link q10 q11 q35 q41 (Tropic.Step.promo_cmp _ _ _ _ q141) (Tropic.Step.cmp_link _ _ _ _ q126 q117)))) :);
                                                                                       have q148 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q57 q127 _ (@Tropic.Mag.ofMul q10 q57 q6 _
                                                                                       (Tropic.spot_intro q10 q57 2 q6 51 rfl rfl) q38 _ (Tropic.spot_intro q10 q57 12 q38 51 rfl rfl) q7 _ (Tropic.spot_intro q10 q57 13 q7 51 rfl rfl)
                                                                                       (Tropic.Op.divRow q10 q6 q37) (@Tropic.Step.cmp_z q10 q24 q7 q18 q1))) _ q147 :); have q155 := (fun (q152 : Tropic.Good q10 false false q39) =>
                                                                                       have q153 := (Tropic.Step.prod_left q10 q40 q36 q41 (Tropic.Op.divRow q10 q40 q14) (Tropic.Step.prod_left q10 q39 q5 q40 rfl q152) :);
                                                                                       (Tropic.Step.cmp_link _ q11 _ _ (Tropic.Step.promo_cmp _ _ _ _ q141) (Tropic.Step.cmp_link _ _ _ _ q126 q117) q153 :) :);
                                                                                       have q156 := (Tropic.Step.prod_nz q10 q39 q36 q42 (Tropic.Op.divRow q10 q39 q14) q155 q85 :); have q157 := (Tropic.Mag.ofMul _ _ _ _
                                                                                       (Tropic.spot_intro q10 q57 14 q39 51 rfl rfl) _ _ (Tropic.spot_intro q10 q57 11 q36 51 rfl rfl) _ _ (Tropic.spot_intro q10 q57 20 q42 51 rfl rfl)
                                                                                       (Tropic.Op.divRow q10 q39 q14) q156 :); have q158 := (Tropic.Mag.ofUnit _ _ q127 _ (Tropic.Mag.negUnit _ _ _ q157) :);
                                                                                       have q175 := (Tropic.Mag.plus _ _ _ _ q158 _ (Tropic.Mag.plus _ _ _ _ q159 _ q174) :); have q177 := (Tropic.Mag.weak _ _ _ q11 _ _
                                                                                       (Tropic.spot_intro q10 q57 7 q35 51 rfl rfl) _ _ (Tropic.spot_intro q10 q57 16 q41 51 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q141)
                                                                                       (Tropic.Step.cmp_link _ _ _ _ q126 q117) (Tropic.Mag.twoMark q10 q127) :); have q184 := (Tropic.Mag.plus _ _ _ _
                                                                                       (@Tropic.Mag.ofUnit q10 q57 q28 _ q146) _ (@Tropic.Mag.ofUnit q10 q57 q28 _ (@Tropic.Mag.ofMul q10 q57 q40 _
                                                                                       (Tropic.spot_intro q10 q57 15 q40 51 rfl rfl) q36 _ (Tropic.spot_intro q10 q57 11 q36 51 rfl rfl) q41 _ (Tropic.spot_intro q10 q57 16 q41 51 rfl rfl)
                                                                                       (Tropic.Op.divRow q10 q40 q14) (@Tropic.Step.cmp_link q10 q11 q35 q41 (Tropic.Step.promo_cmp _ _ _ _ q141)
                                                                                       (Tropic.Step.cmp_link _ _ _ _ q126 q117)))) :); have q185 := (Tropic.Mag.plus _ _ _ _ q184 _ (@Tropic.Mag.plus q10 q57 q28 _ q88 _ q93) :);
                                                                                       have q186 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q57 q28 _ (Tropic.Mag.negUnit _ _ _ q157)) _ (@Tropic.Mag.times q10 q57 q28 _
                                                                                       (@Tropic.Mag.strong q10 q57 q28 q17 q18 _ (Tropic.spot_intro q10 q57 10 q18 51 rfl rfl) _ _ (@Tropic.spot_intro q10 q57 17 _ 51 rfl rfl) q19 q65) 4) :);
                                                                                       have q187 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q95 _ q97) _ q186 :); have q215 := (fun (q181 : Tropic.Cmp q10 q11 q42 q36) =>
                                                                                       have q188 := (Tropic.Mag.plus _ _ _ _ q187 _ (@Tropic.Mag.plus q10 q57 q28 _ (@Tropic.Mag.plus q10 q57 q28 _ (@Tropic.Mag.weak q10 q57 q28 q11 q6 _
                                                                                       (Tropic.spot_intro q10 q57 2 q6 51 rfl rfl) q35 _ (Tropic.spot_intro q10 q57 7 q35 51 rfl rfl) q126 q117 (Tropic.Mag.twoMark q10 q28)) _ q113) _
                                                                                       (@Tropic.Mag.plus q10 q57 q28 _ (@Tropic.Mag.weak q10 q57 q28 q11 q35 _ (Tropic.spot_intro q10 q57 7 q35 51 rfl rfl) q41 _
                                                                                       (Tropic.spot_intro q10 q57 16 q41 51 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q141) (Tropic.Step.cmp_link _ _ _ _ q126 q117)
                                                                                       (Tropic.Mag.twoMark q10 q28)) _ (@Tropic.Mag.weak q10 q57 q28 q11 q42 _ (Tropic.spot_intro q10 q57 20 q42 51 rfl rfl) q36 _
                                                                                       (Tropic.spot_intro q10 q57 11 q36 51 rfl rfl) q181 q156 (Tropic.Mag.twoMark q10 q28)))) :); have q189 := (Tropic.Mag.plus _ _ _ _
                                                                                       (Tropic.Mag.plus _ _ _ _ q183 _ q185) _ q188 :); have q190 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q10 q57 8 _ 51 rfl rfl) _ _
                                                                                       (Tropic.spot_intro q10 q57 9 q14 51 rfl rfl) q60 q21 _ q189 (@Tropic.checked q10 q57 _ 51 rfl rfl) :); have q200 := (Tropic.Mag.joinOut _ _ _ _
                                                                                       (Tropic.Mag.joinOut _ _ _ _ q190 q196) q199 :); have q209 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q200 q203) q208 :);
                                                                                       have q214 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q209 q212) q213 :); (Tropic.Mag.finish _ _ q214 :) :);
                                                                                       have q216 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q57 11 q36 51 rfl rfl) q215 :); have q217 := (Tropic.Lin.plus _ _ _ _ _
                                                                                       (Tropic.Lin.ofZero _ _ true q42 _ q180) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 11))) q216 :); have q231 := (fun
                                                                                       (q222 : ¬Tropic.Good q10 true false q39) => have q226 := (Tropic.Step.prod_sign q10 q39 q5 q40 rfl true false (Tropic.Step.sign_cover _ _ q222)
                                                                                       (Classical.byContradiction q225) :); have q230 := (Tropic.Step.prod_sign q10 q40 q36 q41 (Tropic.Op.divRow q10 q40 q14) true false q226
                                                                                       (Classical.byContradiction q229) :); (Tropic.Step.promo_sign _ _ _ _ q141 q230 :) :); have q232 := (Tropic.Step.prod_sign q10 q39 q36 q42
                                                                                       (Tropic.Op.divRow q10 q39 q14) false false (Classical.byContradiction q231) (Classical.byContradiction q229) :); have q234 := (fun
                                                                                       (q221 : Tropic.Good q10 true true q42) => Tropic.Step.prod_nz q10 q39 q36 q42 (Tropic.Op.divRow q10 q39 q14) q155 q85
                                                                                       (Tropic.Step.sign_zero _ _ q232 q221) :); have q236 := (fun (q178 : ¬Tropic.Cmp q10 q11 q42 (Slot.t s)) => have q220 := (Tropic.Lin.plus _ _ _ _
                                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 31))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q160 q178) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                       (Nat.pow 51 33))) (Tropic.Lin.ofGood _ _ _ q42 _ _ _ q218 q219) :); (Tropic.Lin.finish q10 q57 true q42 true (Tropic.Pack.spot (Nat.pow 51 20))
                                                                                       (Tropic.spot_intro q10 q57 20 q42 51 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 30)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 11)) 1)))) (Tropic.Pack.plus
                                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 31)) (Tropic.Pack.spot (Nat.pow 51 30))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                       (Nat.pow 51 32)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 33)) (Tropic.Pack.spot (Nat.pow 51 32))) (Tropic.Pack.swap
                                                                                       (Tropic.Pack.spot (Nat.pow 51 20)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                       (Nat.pow 51 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 33))))) (Tropic.Lin.plus _ _ _ _ _ q217 _ q220) 0
                                                                                       (@Tropic.checked q10 q57 _ 51 rfl rfl) q234 :) :); have q237 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q57 20 q42 51 rfl rfl) _ _ q160
                                                                                       (Classical.byContradiction q236) q156 (Tropic.Mag.twoMark q10 q127) :); have q238 := (Tropic.Mag.plus _ _ _ _ q176 _
                                                                                       (Tropic.Mag.plus _ _ _ _ q177 _ q237) :); have q239 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q148 _ q151) _
                                                                                       (Tropic.Mag.plus _ _ _ _ q175 _ q238) :); have q240 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q57 10 q18 51 rfl rfl) _ _
                                                                                       (Tropic.spot_intro q10 q57 13 q7 51 rfl rfl) q1 q65 _ q239 (@Tropic.checked q10 q57 _ 51 rfl rfl) :); have q245 := (Tropic.Mag.joinOut _ _ _ _
                                                                                       (Tropic.Mag.joinOut _ _ _ _ q240 q242) q244 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q245 q246) :) :);
                                                                                       have q249 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q57 16 q41 51 rfl rfl) q248 :); have q274 := (fun
                                                                                       (q250 : Tropic.Promo q10 true q35 (q44 * q5 / q14)) => have q254 := (fun (q252 : Tropic.Good q10 false false q44) => Tropic.Step.cmp_link _ q11 _ _
                                                                                       (@Tropic.Step.promo_cmp q10 q35 _ _ q250) (Tropic.Step.cmp_link _ _ _ _ q126 q117) (@Tropic.Step.prod_left q10 _ q36 _ (@Tropic.Op.divRow q10 _ q14)
                                                                                       (@Tropic.Step.prod_left q10 q44 q5 _ rfl q252)) :); have q255 := (Tropic.Step.prod_nz q10 q44 q36 (q44 / q14) (Tropic.Op.divRow q10 q44 q14) q254 q85 :);
                                                                                       have q256 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q10 q57 35 q44 51 rfl rfl) _ _ (Tropic.spot_intro q10 q57 11 q36 51 rfl rfl) _ _
                                                                                       (@Tropic.spot_intro q10 q57 36 _ 51 rfl rfl) (Tropic.Op.divRow q10 q44 q14) q255 :); have q257 := (Tropic.Mag.ofUnit _ _ q127 _
                                                                                       (Tropic.Mag.negUnit _ _ _ q256) :); have q258 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q57 q127 _ (@Tropic.Mag.ofMul q10 q57 q6 _
                                                                                       (Tropic.spot_intro q10 q57 2 q6 51 rfl rfl) q38 _ (Tropic.spot_intro q10 q57 12 q38 51 rfl rfl) q7 _ (Tropic.spot_intro q10 q57 13 q7 51 rfl rfl)
                                                                                       (Tropic.Op.divRow q10 q6 q37) (@Tropic.Step.cmp_z q10 q24 q7 q18 q1))) _ q257 :); have q262 := (fun (q260 : Tropic.Good q10 false false (q44 * q5)) =>
                                                                                       Tropic.Step.cmp_link _ q11 _ _ (@Tropic.Step.promo_cmp q10 q35 _ _ q250) (Tropic.Step.cmp_link _ _ _ _ q126 q117) (@Tropic.Step.prod_left q10 _ q36 _
                                                                                       (@Tropic.Op.divRow q10 _ q14) q260) :); have q263 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q10 q57 35 q44 51 rfl rfl) _ _
                                                                                       (Tropic.spot_intro q10 q57 6 q5 51 rfl rfl) _ _ q259 rfl q262 :); have q264 := (Tropic.Mag.ofUnit _ _ q127 _ (@Tropic.Mag.ofMul q10 q57 _ _ q259 q36 _
                                                                                       (Tropic.spot_intro q10 q57 11 q36 51 rfl rfl) _ _ (@Tropic.spot_intro q10 q57 38 _ 51 rfl rfl) (@Tropic.Op.divRow q10 _ q14)
                                                                                       (@Tropic.Step.cmp_link q10 q11 q35 _ (@Tropic.Step.promo_cmp q10 q35 _ _ q250) (Tropic.Step.cmp_link _ _ _ _ q126 q117))) :);
                                                                                       have q265 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q127 _ q263) _ q264 :); have q266 := (Tropic.Mag.plus _ _ _ _
                                                                                       (@Tropic.Mag.weak q10 q57 q127 q24 _ _ (@Tropic.spot_intro q10 q57 36 _ 51 rfl rfl) q18 _ (Tropic.spot_intro q10 q57 10 q18 51 rfl rfl) hm q255
                                                                                       (@Tropic.Mag.leftMark q10 q127 q24 q22 (Tropic.Mag.leftMark _ _ _ _ q128))) _ q265 :); have q267 := (Tropic.Mag.plus _ _ _ _
                                                                                       (Tropic.Mag.plus _ _ _ _ q251 _ q258) _ q266 :); have q269 := (Tropic.Mag.plus _ _ _ _ q159 _ (@Tropic.Mag.plus q10 q57 q127 _ q176 _
                                                                                       (@Tropic.Mag.weak q10 q57 q127 q11 q35 _ (Tropic.spot_intro q10 q57 7 q35 51 rfl rfl) _ _ (@Tropic.spot_intro q10 q57 38 _ 51 rfl rfl)
                                                                                       (@Tropic.Step.promo_cmp q10 q35 _ _ q250) (Tropic.Step.cmp_link _ _ _ _ q126 q117) (Tropic.Mag.twoMark q10 q127))) :);
                                                                                       have q270 := (Tropic.Mag.plus _ _ _ _ q267 _ (Tropic.Mag.plus _ _ _ _ q268 _ q269) :); have q271 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                       (Tropic.spot_intro q10 q57 10 q18 51 rfl rfl) _ _ (Tropic.spot_intro q10 q57 13 q7 51 rfl rfl) q1 q65 _ q270 (@Tropic.checked q10 q57 _ 51 rfl rfl) :);
                                                                                       have q272 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q271 q242) q244 :); (Tropic.Mag.finish _ _
                                                                                       (Tropic.Mag.joinOut _ _ _ _ q272 q246) :) :); have q275 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q10 q57 38 _ 51 rfl rfl) q274 :);
                                                                                       have q276 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 16))) q249 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                       (Nat.pow 51 38))) q275 :); have q299 := (fun (q277 : Tropic.Promo q10 false q35 (q45 * q5 / q14)) => have q280 := (fun
                                                                                       (q278 : Tropic.Good q10 false false q45) => Tropic.Step.cmp_link _ q11 _ _ (@Tropic.Step.promo_cmp q10 q35 _ _ q277)
                                                                                       (Tropic.Step.cmp_link _ _ _ _ q126 q117) (@Tropic.Step.prod_left q10 _ q36 _ (@Tropic.Op.divRow q10 _ q14)
                                                                                       (@Tropic.Step.prod_left q10 q45 q5 _ rfl q278)) :); have q281 := (Tropic.Step.prod_nz q10 q45 q36 (q45 / q14) (Tropic.Op.divRow q10 q45 q14) q280 q85 :);
                                                                                       have q282 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q10 q57 39 q45 51 rfl rfl) _ _ (Tropic.spot_intro q10 q57 11 q36 51 rfl rfl) _ _
                                                                                       (@Tropic.spot_intro q10 q57 40 _ 51 rfl rfl) (Tropic.Op.divRow q10 q45 q14) q281 :); have q283 := (Tropic.Mag.ofUnit _ _ q127 _
                                                                                       (Tropic.Mag.negUnit _ _ _ q282) :); have q284 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q57 q127 _ (@Tropic.Mag.ofMul q10 q57 q6 _
                                                                                       (Tropic.spot_intro q10 q57 2 q6 51 rfl rfl) q38 _ (Tropic.spot_intro q10 q57 12 q38 51 rfl rfl) q7 _ (Tropic.spot_intro q10 q57 13 q7 51 rfl rfl)
                                                                                       (Tropic.Op.divRow q10 q6 q37) (@Tropic.Step.cmp_z q10 q24 q7 q18 q1))) _ q283 :); have q288 := (fun (q286 : Tropic.Good q10 false false (q45 * q5)) =>
                                                                                       Tropic.Step.cmp_link _ q11 _ _ (@Tropic.Step.promo_cmp q10 q35 _ _ q277) (Tropic.Step.cmp_link _ _ _ _ q126 q117) (@Tropic.Step.prod_left q10 _ q36 _
                                                                                       (@Tropic.Op.divRow q10 _ q14) q286) :); have q289 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q10 q57 39 q45 51 rfl rfl) _ _
                                                                                       (Tropic.spot_intro q10 q57 6 q5 51 rfl rfl) _ _ q285 rfl q288 :); have q290 := (Tropic.Mag.ofUnit _ _ q127 _ (@Tropic.Mag.ofMul q10 q57 _ _ q285 q36 _
                                                                                       (Tropic.spot_intro q10 q57 11 q36 51 rfl rfl) _ _ (@Tropic.spot_intro q10 q57 42 _ 51 rfl rfl) (@Tropic.Op.divRow q10 _ q14)
                                                                                       (@Tropic.Step.cmp_link q10 q11 q35 _ (@Tropic.Step.promo_cmp q10 q35 _ _ q277) (Tropic.Step.cmp_link _ _ _ _ q126 q117))) :);
                                                                                       have q291 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q127 _ q289) _ q290 :); have q292 := (Tropic.Mag.plus _ _ _ _
                                                                                       (@Tropic.Mag.weak q10 q57 q127 q24 _ _ (@Tropic.spot_intro q10 q57 40 _ 51 rfl rfl) q18 _ (Tropic.spot_intro q10 q57 10 q18 51 rfl rfl) hn q281
                                                                                       (@Tropic.Mag.leftMark q10 q127 q24 q22 (Tropic.Mag.leftMark _ _ _ _ q128))) _ q291 :); have q293 := (Tropic.Mag.plus _ _ _ _
                                                                                       (Tropic.Mag.plus _ _ _ _ q251 _ q284) _ q292 :); have q294 := (Tropic.Mag.plus _ _ _ _ q159 _ (@Tropic.Mag.plus q10 q57 q127 _ q176 _
                                                                                       (@Tropic.Mag.weak q10 q57 q127 q11 q35 _ (Tropic.spot_intro q10 q57 7 q35 51 rfl rfl) _ _ (@Tropic.spot_intro q10 q57 42 _ 51 rfl rfl)
                                                                                       (@Tropic.Step.promo_cmp q10 q35 _ _ q277) (Tropic.Step.cmp_link _ _ _ _ q126 q117) (Tropic.Mag.twoMark q10 q127))) :);
                                                                                       have q295 := (Tropic.Mag.plus _ _ _ _ q293 _ (Tropic.Mag.plus _ _ _ _ q268 _ q294) :); have q296 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                       (Tropic.spot_intro q10 q57 10 q18 51 rfl rfl) _ _ (Tropic.spot_intro q10 q57 13 q7 51 rfl rfl) q1 q65 _ q295 (@Tropic.checked q10 q57 _ 51 rfl rfl) :);
                                                                                       have q297 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q296 q242) q244 :); (Tropic.Mag.finish _ _
                                                                                       (Tropic.Mag.joinOut _ _ _ _ q297 q246) :) :); have q300 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q10 q57 42 _ 51 rfl rfl) q299 :);
                                                                                       have q303 := (fun (q301 : ¬Tropic.Good q10 false false (Tropic.Op.sub q10 q33 q32)) => Tropic.Step.cmp_link _ _ _ _ q126 q117
                                                                                       (Tropic.Op.maxComp q10 q32 q34 q301) :); have q304 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q303) :);
                                                                                       have q305 := (Tropic.Lin.ofGood _ _ _ q35 _ _ _ (@Tropic.spot_intro q10 q57 47 _ 51 rfl rfl) q304 :); have q306 := (Tropic.Lin.plus _ _ _ _
                                                                                       (Tropic.Pack.spot (Nat.pow 51 42)) q300 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 47))) q305 :); have q313 := (fun
                                                                                       (q311 : Tropic.Good q10 true true q35) => have q312 := (Tropic.Step.sign_zero _ q35 (Tropic.Op.maxY q10 q32 q34) q311 :);
                                                                                       (Tropic.Step.cmp_link _ _ _ _ q126 q117 q312 :) :); have q315 := (fun (q133 : ¬Tropic.Promo q10 true q35 (q46 * q49)) =>
                                                                                       have q309 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 51))) (@Tropic.Lin.ofNotPromo q10 q57 q35 _ _ _
                                                                                       (@Tropic.spot_intro q10 q57 51 _ 51 rfl rfl) q133) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 50)))
                                                                                       (Tropic.Lin.ofGood _ _ _ q35 _ _ _ q307 q308) :); have q310 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q140 _ q276) _
                                                                                       (Tropic.Lin.plus _ _ _ _ _ q306 _ q309) :); (Tropic.Lin.finish q10 q57 true q35 true (Tropic.Pack.spot (Nat.pow 51 7))
                                                                                       (Tropic.spot_intro q10 q57 7 q35 51 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 16)) (Tropic.Pack.spot (Nat.pow 51 43))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 44))))
                                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 44)) (Tropic.Pack.spot (Nat.pow 51 38))) (Tropic.Pack.swap
                                                                                       (Tropic.Pack.spot (Nat.pow 51 45)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 46)) (Tropic.Pack.spot
                                                                                       (Nat.pow 51 42))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 45))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                       (Nat.pow 51 47)) (Tropic.Pack.spot (Nat.pow 51 46))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 48)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 7)) (Tropic.Pack.spot (Nat.pow 51 49))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                       (Nat.pow 51 48))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 50)) (Tropic.Pack.spot (Nat.pow 51 51))) (Tropic.Pack.swap
                                                                                       (Tropic.Pack.spot (Nat.pow 51 43))))))) (Tropic.Pack.spot (Nat.pow 51 49))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 16)))
                                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 38))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 42)) (Tropic.Pack.swap
                                                                                       (Tropic.Pack.spot (Nat.pow 51 47)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 51))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                       (Nat.pow 51 50)))))) q310 0 (@Tropic.checked q10 q57 _ 51 rfl rfl) q313 :) :); have q316 := (Tropic.Step.promo_cmp _ _ _ _
                                                                                       (Classical.byContradiction q315) :); have q317 := (Tropic.Step.cmp_link _ q11 _ _ q316 (Tropic.Step.cmp_link _ _ _ _ q126 q117) :);
                                                                                       have q318 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q10 q57 53 q46 51 rfl rfl) _ _ (Tropic.spot_intro q10 q57 54 q49 51 rfl rfl) _ _
                                                                                       (@Tropic.spot_intro q10 q57 51 _ 51 rfl rfl) rfl q317 :); have q329 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q10 q57 q127 _
                                                                                       (@Tropic.Mag.weak q10 q57 q127 q11 q22 _ (Tropic.spot_intro q10 q57 19 q22 51 rfl rfl) _ _ (@Tropic.spot_intro q10 q57 18 _ 51 rfl rfl)
                                                                                       (Tropic.Step.cost_lb q10 q22) (Tropic.Step.cmp_z _ _ _ _ q94) (Tropic.Mag.twoMark q10 q127)) 2) _ (@Tropic.Mag.plus q10 q57 q127 _ q149 _
                                                                                       (Tropic.Mag.ofUnit _ _ q127 _ q318)) :); have q334 := (Tropic.Mag.plus _ _ _ _ q183 _ (@Tropic.Mag.plus q10 q57 q28 _
                                                                                       (@Tropic.Mag.plus q10 q57 q28 _ q88 _ q93) _ (@Tropic.Mag.plus q10 q57 q28 _ q95 _ (@Tropic.Mag.ofUnit q10 q57 q28 _ q318))) :);
                                                                                       have q365 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q57 2 q6 51 rfl rfl) _ _ (Tropic.spot_intro q10 q57 7 q35 51 rfl rfl) q126 q117
                                                                                       (Tropic.Mag.twoMark q10 q17) :); have q366 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q10 q57 q17 _ (@Tropic.Mag.strong q10 q57 q17 q17 q18 _
                                                                                       (Tropic.spot_intro q10 q57 10 q18 51 rfl rfl) _ _ (@Tropic.spot_intro q10 q57 17 _ 51 rfl rfl) q19 q65) 4) _ q365 :);
                                                                                       have q367 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q57 q17 _ q318) _ q366 :); have q370 := (fun (q368 : Tropic.Good q10 false false q46) =>
                                                                                       Tropic.Step.cmp_link _ q11 _ _ q316 (Tropic.Step.cmp_link _ _ _ _ q126 q117) (@Tropic.Step.prod_left q10 q46 q49 _ rfl q368) :); have q374 := (fun
                                                                                       (q372 : Tropic.Good q10 false false q49) => Tropic.Step.cmp_link _ q11 _ _ q316 (Tropic.Step.cmp_link _ _ _ _ q126 q117)
                                                                                       (@Tropic.Step.prod_right q10 q46 q49 _ rfl q372) :); have q393 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q57 q26 _ q318) _
                                                                                       (@Tropic.Mag.times q10 q57 q26 _ (@Tropic.Mag.strong q10 q57 q26 q17 q18 _ (Tropic.spot_intro q10 q57 10 q18 51 rfl rfl) _ _
                                                                                       (@Tropic.spot_intro q10 q57 17 _ 51 rfl rfl) q19 q65) 4) :); have q394 := (Tropic.Mag.plus _ _ _ _ q393 _ (@Tropic.Mag.plus q10 q57 q26 _
                                                                                       (@Tropic.Mag.weak q10 q57 q26 q11 q6 _ (Tropic.spot_intro q10 q57 2 q6 51 rfl rfl) q35 _ (Tropic.spot_intro q10 q57 7 q35 51 rfl rfl) q126 q117
                                                                                       (@Tropic.Mag.twoMark q10 q26)) _ (@Tropic.Mag.weak q10 q57 q26 q11 q38 _ (Tropic.spot_intro q10 q57 12 q38 51 rfl rfl) q22 _
                                                                                       (Tropic.spot_intro q10 q57 19 q22 51 rfl rfl) (Classical.byContradiction q109) q112 (@Tropic.Mag.twoMark q10 q26))) :);
                                                                                       have q443 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q57 q28 _ q318) _ (@Tropic.Mag.times q10 q57 q28 _
                                                                                       (@Tropic.Mag.strong q10 q57 q28 q17 q18 _ (Tropic.spot_intro q10 q57 10 q18 51 rfl rfl) _ _ (@Tropic.spot_intro q10 q57 17 _ 51 rfl rfl) q19 q65) 4) :);
                                                                                       have q444 := (Tropic.Mag.plus _ _ _ _ q443 _ (@Tropic.Mag.plus q10 q57 q28 _ (@Tropic.Mag.weak q10 q57 q28 q11 q6 _
                                                                                       (Tropic.spot_intro q10 q57 2 q6 51 rfl rfl) q35 _ (Tropic.spot_intro q10 q57 7 q35 51 rfl rfl) q126 q117 (Tropic.Mag.twoMark q10 q28)) _ q113) :);
                                                                                       have q557 := (fun (q333 : Tropic.Cmp q10 q11 q46 q36) => have q371 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q57 53 q46 51 rfl rfl) _ _
                                                                                       (Tropic.spot_intro q10 q57 11 q36 51 rfl rfl) q333 q370 (Tropic.Mag.twoMark q10 q17) :); have q379 := (fun (q351 : Tropic.Cmp q10 q11 q49 q37) =>
                                                                                       have q375 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q57 54 q49 51 rfl rfl) _ _ (Tropic.spot_intro q10 q57 52 q37 51 rfl rfl) q351 q374
                                                                                       (Tropic.Mag.twoMark q10 q17) :); have q376 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q10 q57 q17 q11 q35 _
                                                                                       (Tropic.spot_intro q10 q57 7 q35 51 rfl rfl) _ _ (@Tropic.spot_intro q10 q57 51 _ 51 rfl rfl) q316 (Tropic.Step.cmp_link _ _ _ _ q126 q117)
                                                                                       (Tropic.Mag.twoMark q10 q17)) _ (Tropic.Mag.plus _ _ _ _ q371 _ q375) :); have q377 := (Tropic.Mag.plus _ _ _ _ q364 _
                                                                                       (Tropic.Mag.plus _ _ _ _ q367 _ q376) :); have q378 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q10 q57 8 _ 51 rfl rfl) _ _
                                                                                       (Tropic.spot_intro q10 q57 9 q14 51 rfl rfl) q60 q21 _ q377 (@Tropic.checked q10 q57 _ 51 rfl rfl) :); (Tropic.Mag.finish _ _ q378 :) :);
                                                                                       have q380 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q10 q57 52 q37 51 rfl rfl) q379 :); have q381 := (Tropic.Lin.times _ _ _ _
                                                                                       (Tropic.Pack.spot (Nat.pow 51 52)) q380 2 :); have q440 := (fun (q382 : Tropic.Cmp q10 q11 q49 q50) => have q395 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                       (Tropic.spot_intro q10 q57 54 q49 51 rfl rfl) _ _ (Tropic.spot_intro q10 q57 55 q50 51 rfl rfl) q382 q374 (Tropic.Mag.twoMark q10 q26) :);
                                                                                       have q414 := (fun (q412 : Tropic.Good q10 true false q50) => have q413 := (Tropic.Step.sign_zero _ _ q412 (@Iff.mp _ _ (@Tropic.Op.leSub q10 _ q22)
                                                                                       (@And.left _ _ hs)) :); (Tropic.Step.cmp_link _ _ _ _ q382 q374 q413 :) :); have q416 := (fun (q396 : ¬Tropic.Cmp q10 q11 q50 q22) =>
                                                                                       have q406 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q57 19 q22 51 rfl rfl) q396 :); have q411 := (Tropic.Lin.plus _ _ _ _
                                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 19))) q406 (Tropic.Pack.spot (Nat.pow 51 57)) q410 :); (Tropic.Lin.finish q10 q57 true q50 false
                                                                                       (Tropic.Pack.spot (Nat.pow 51 55)) (Tropic.spot_intro q10 q57 55 q50 51 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 55)) (Tropic.Pack.spot (Nat.pow 51 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 56))))
                                                                                       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 57)) (Tropic.Pack.spot (Nat.pow 51 52))) (Tropic.Pack.swap
                                                                                       (Tropic.Pack.spot (Nat.pow 51 56)))))) (Tropic.Pack.spot (Nat.pow 51 52))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 19)))
                                                                                       (Tropic.Pack.spot (Nat.pow 51 57)))) (Tropic.Lin.plus _ _ _ _ _ q405 _ q411) 0 (@Tropic.checked q10 q57 _ 51 rfl rfl) q414 :) :);
                                                                                       have q417 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q57 55 q50 51 rfl rfl) _ _ (Tropic.spot_intro q10 q57 19 q22 51 rfl rfl)
                                                                                       (Classical.byContradiction q416) (Tropic.Step.cmp_link _ _ _ _ q382 q374) (Tropic.Mag.twoMark q10 q26) :); have q418 := (Tropic.Mag.plus _ _ _ _
                                                                                       (@Tropic.Mag.plus q10 q57 q26 _ (@Tropic.Mag.weak q10 q57 q26 q11 q35 _ (Tropic.spot_intro q10 q57 7 q35 51 rfl rfl) _ _
                                                                                       (@Tropic.spot_intro q10 q57 51 _ 51 rfl rfl) q316 (Tropic.Step.cmp_link _ _ _ _ q126 q117) (@Tropic.Mag.twoMark q10 q26)) _
                                                                                       (@Tropic.Mag.weak q10 q57 q26 q11 q46 _ (Tropic.spot_intro q10 q57 53 q46 51 rfl rfl) q36 _ (Tropic.spot_intro q10 q57 11 q36 51 rfl rfl) q333 q370
                                                                                       (@Tropic.Mag.twoMark q10 q26))) _ (Tropic.Mag.plus _ _ _ _ q395 _ q417) :); have q419 := (Tropic.Mag.plus _ _ _ _ q392 _
                                                                                       (Tropic.Mag.plus _ _ _ _ q394 _ q418) :); have q420 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q10 q57 8 _ 51 rfl rfl) _ _
                                                                                       (Tropic.spot_intro q10 q57 9 q14 51 rfl rfl) q60 q21 _ q419 (@Tropic.checked q10 q57 _ 51 rfl rfl) :); have q428 := (Tropic.Mag.joinOut _ _ _ _
                                                                                       (Tropic.Mag.joinOut _ _ _ _ q420 q422) q427 :); have q435 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q428 q430) q434 :);
                                                                                       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q435 q438) :) :); have q441 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                                                       (Tropic.spot_intro q10 q57 55 q50 51 rfl rfl) q440 :); have q466 := (fun (q442 : Tropic.Cmp q10 q11 q49 q31) => have q445 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                       (Tropic.spot_intro q10 q57 54 q49 51 rfl rfl) _ _ (Tropic.spot_intro q10 q57 5 q31 51 rfl rfl) q442 q374 (Tropic.Mag.twoMark q10 q28) :);
                                                                                       have q456 := (fun (q454 : Tropic.Good q10 true false q31) => Tropic.Step.cmp_link _ _ _ _ q442 q374 (Tropic.Step.sign_zero _ _ q454 q73) :);
                                                                                       have q458 := (fun (q446 : ¬Tropic.Cmp q10 q11 q31 q5) => have q447 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                                       (Tropic.spot_intro q10 q57 6 q5 51 rfl rfl) q446 :); have q452 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 6))) q447
                                                                                       (Tropic.Pack.spot (Nat.pow 51 4)) q451 :); have q453 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q57 _ q31 _
                                                                                       (Tropic.Lin.rzPlus _ _ _ q69 _ q70)) _ q452 :); (Tropic.Lin.finish q10 q57 true q31 false (Tropic.Pack.spot (Nat.pow 51 5))
                                                                                       (Tropic.spot_intro q10 q57 5 q31 51 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                                       (Nat.pow 51 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 4)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                       (Nat.pow 51 5)) (Tropic.Pack.spot (Nat.pow 51 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 3))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                       (Tropic.Pack.spot (Nat.pow 51 6))) (Tropic.Pack.spot (Nat.pow 51 4)))) q453 0 (@Tropic.checked q10 q57 _ 51 rfl rfl) q456 :) :);
                                                                                       have q459 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q57 5 q31 51 rfl rfl) _ _ (Tropic.spot_intro q10 q57 6 q5 51 rfl rfl)
                                                                                       (Classical.byContradiction q458) (Tropic.Step.cmp_link _ _ _ _ q442 q374) (Tropic.Mag.twoMark q10 q28) :); have q460 := (Tropic.Mag.plus _ _ _ _
                                                                                       (@Tropic.Mag.plus q10 q57 q28 _ (@Tropic.Mag.weak q10 q57 q28 q11 q35 _ (Tropic.spot_intro q10 q57 7 q35 51 rfl rfl) _ _
                                                                                       (@Tropic.spot_intro q10 q57 51 _ 51 rfl rfl) q316 (Tropic.Step.cmp_link _ _ _ _ q126 q117) (Tropic.Mag.twoMark q10 q28)) _
                                                                                       (@Tropic.Mag.weak q10 q57 q28 q11 q46 _ (Tropic.spot_intro q10 q57 53 q46 51 rfl rfl) q36 _ (Tropic.spot_intro q10 q57 11 q36 51 rfl rfl) q333 q370
                                                                                       (Tropic.Mag.twoMark q10 q28))) _ (Tropic.Mag.plus _ _ _ _ q445 _ q459) :); have q461 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q10 q57 q28 _ q183 _
                                                                                       (@Tropic.Mag.plus q10 q57 q28 _ (@Tropic.Mag.plus q10 q57 q28 _ q88 _ q93) _ (Tropic.Mag.plus _ _ _ _ q95 _ q97))) _
                                                                                       (Tropic.Mag.plus _ _ _ _ q444 _ q460) :); have q462 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q10 q57 8 _ 51 rfl rfl) _ _
                                                                                       (Tropic.spot_intro q10 q57 9 q14 51 rfl rfl) q60 q21 _ q461 (@Tropic.checked q10 q57 _ 51 rfl rfl) :); have q463 := (Tropic.Mag.joinOut _ _ _ _
                                                                                       (Tropic.Mag.joinOut _ _ _ _ q462 q196) q199 :); have q464 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q463 q203) q208 :);
                                                                                       have q465 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q464 q212) q213 :); (Tropic.Mag.finish _ _ q465 :) :);
                                                                                       have q467 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q10 q57 5 q31 51 rfl rfl) q466 :); have q468 := (Tropic.Lin.times _ _ _ _
                                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 5))) q467 2 :); have q469 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                       (Nat.pow 51 55))) q441 _ q468 :); have q470 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q350 _ q381) _ q469 :); have q494 := (fun
                                                                                       (q471 : Tropic.Cmp q10 q11 q49 q51) => have q472 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q57 54 q49 51 rfl rfl) _ _
                                                                                       (Tropic.spot_intro q10 q57 59 q51 51 rfl rfl) q471 q374 (Tropic.Mag.twoMark q10 q26) :); have q484 := (fun (q482 : Tropic.Good q10 true false q51) =>
                                                                                       have q483 := (Tropic.Step.sign_zero _ _ q482 (@Iff.mp _ _ (@Tropic.Op.leSub q10 _ _) (@Params.b_le s)) :);
                                                                                       (Tropic.Step.cmp_link _ _ _ _ q471 q374 q483 :) :); have q486 := (fun (q473 : ¬Tropic.Cmp q10 q11 q51 q22) =>
                                                                                       have q476 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q57 19 q22 51 rfl rfl) q473 :); have q477 := (Tropic.Lin.plus _ _ _ _ _
                                                                                       (Tropic.Lin.ofZero _ _ true q51 _ q475) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 19))) q476 :); (Tropic.Lin.finish q10 q57 true q51 false
                                                                                       (Tropic.Pack.spot (Nat.pow 51 59)) (Tropic.spot_intro q10 q57 59 q51 51 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 55)) (Tropic.Pack.spot (Nat.pow 51 19))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                       (Nat.pow 51 56)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 57)) (Tropic.Pack.spot
                                                                                       (Nat.pow 51 52))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 56))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                                                                       (Tropic.Pack.spot (Nat.pow 51 58)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 52)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                       (Tropic.Pack.spot (Nat.pow 51 59)) (Tropic.Pack.spot (Nat.pow 51 58))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 56)))))) (Tropic.Pack.swap
                                                                                       (Tropic.Pack.spot (Nat.pow 51 19)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 55))) (Tropic.Pack.times (Tropic.Pack.spot
                                                                                       (Nat.pow 51 57)) 2))) (Tropic.Lin.plus _ _ _ _ _ q477 _ q481) 0 (@Tropic.checked q10 q57 _ 51 rfl rfl) q484 :) :);
                                                                                       have q487 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q57 59 q51 51 rfl rfl) _ _ (Tropic.spot_intro q10 q57 19 q22 51 rfl rfl)
                                                                                       (Classical.byContradiction q486) (Tropic.Step.cmp_link _ _ _ _ q471 q374) (Tropic.Mag.twoMark q10 q26) :); have q488 := (Tropic.Mag.plus _ _ _ _
                                                                                       (@Tropic.Mag.plus q10 q57 q26 _ (@Tropic.Mag.weak q10 q57 q26 q11 q35 _ (Tropic.spot_intro q10 q57 7 q35 51 rfl rfl) _ _
                                                                                       (@Tropic.spot_intro q10 q57 51 _ 51 rfl rfl) q316 (Tropic.Step.cmp_link _ _ _ _ q126 q117) (Tropic.Mag.twoMark q10 q26)) _
                                                                                       (@Tropic.Mag.weak q10 q57 q26 q11 q46 _ (Tropic.spot_intro q10 q57 53 q46 51 rfl rfl) q36 _ (Tropic.spot_intro q10 q57 11 q36 51 rfl rfl) q333 q370
                                                                                       (Tropic.Mag.twoMark q10 q26))) _ (Tropic.Mag.plus _ _ _ _ q472 _ q487) :); have q489 := (Tropic.Mag.plus _ _ _ _ q392 _
                                                                                       (Tropic.Mag.plus _ _ _ _ q394 _ q488) :); have q490 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q10 q57 8 _ 51 rfl rfl) _ _
                                                                                       (Tropic.spot_intro q10 q57 9 q14 51 rfl rfl) q60 q21 _ q489 (@Tropic.checked q10 q57 _ 51 rfl rfl) :); have q491 := (Tropic.Mag.joinOut _ _ _ _
                                                                                       (Tropic.Mag.joinOut _ _ _ _ q490 q422) q427 :); have q492 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q491 q430) q434 :);
                                                                                       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q492 q438) :) :); have q495 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                                       (Tropic.spot_intro q10 q57 59 q51 51 rfl rfl) q494 :); have q522 := (fun (q496 : Tropic.Cmp q10 q11 q49 q52) => have q497 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                       (Tropic.spot_intro q10 q57 54 q49 51 rfl rfl) _ _ (Tropic.spot_intro q10 q57 60 q52 51 rfl rfl) q496 q374 (Tropic.Mag.twoMark q10 q26) :);
                                                                                       have q516 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q10 q57 q26 _ (@Tropic.Mag.weak q10 q57 q26 q11 q35 _
                                                                                       (Tropic.spot_intro q10 q57 7 q35 51 rfl rfl) _ _ (@Tropic.spot_intro q10 q57 51 _ 51 rfl rfl) q316 (Tropic.Step.cmp_link _ _ _ _ q126 q117)
                                                                                       (Tropic.Mag.twoMark q10 q26)) _ (@Tropic.Mag.weak q10 q57 q26 q11 q46 _ (Tropic.spot_intro q10 q57 53 q46 51 rfl rfl) q36 _
                                                                                       (Tropic.spot_intro q10 q57 11 q36 51 rfl rfl) q333 q370 (Tropic.Mag.twoMark q10 q26))) _ (Tropic.Mag.plus _ _ _ _ q497 _ q515) :);
                                                                                       have q517 := (Tropic.Mag.plus _ _ _ _ q392 _ (Tropic.Mag.plus _ _ _ _ q394 _ q516) :); have q518 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                       (@Tropic.spot_intro q10 q57 8 _ 51 rfl rfl) _ _ (Tropic.spot_intro q10 q57 9 q14 51 rfl rfl) q60 q21 _ q517 (@Tropic.checked q10 q57 _ 51 rfl rfl) :);
                                                                                       have q519 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q518 q422) q427 :); have q520 := (Tropic.Mag.joinOut _ _ _ _
                                                                                       (Tropic.Mag.joinOut _ _ _ _ q519 q430) q434 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q520 q438) :) :);
                                                                                       have q523 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q10 q57 60 q52 51 rfl rfl) q522 :); have q524 := (Tropic.Lin.plus _ _ _ _
                                                                                       (Tropic.Pack.spot (Nat.pow 51 59)) q495 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 60))) q523 :); have q533 := (fun
                                                                                       (q525 : Tropic.Cmp q10 q11 q49 q53) => have q526 := (Tropic.Mag.plus _ _ _ _ q443 _ (@Tropic.Mag.plus q10 q57 q28 _
                                                                                       (@Tropic.Mag.weak q10 q57 q28 q27 q53 _ (Tropic.spot_intro q10 q57 61 q53 51 rfl rfl) q18 _ (Tropic.spot_intro q10 q57 10 q18 51 rfl rfl)
                                                                                       (Params.mod_rd q2) (@Tropic.Step.cmp_link q10 q11 q49 q53 q525 q374) q96) _ (@Tropic.Mag.weak q10 q57 q28 q11 q6 _
                                                                                       (Tropic.spot_intro q10 q57 2 q6 51 rfl rfl) q35 _ (Tropic.spot_intro q10 q57 7 q35 51 rfl rfl) q126 q117 (Tropic.Mag.twoMark q10 q28))) :);
                                                                                       have q527 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q10 q57 q28 _ q113 _ (@Tropic.Mag.weak q10 q57 q28 q11 q35 _
                                                                                       (Tropic.spot_intro q10 q57 7 q35 51 rfl rfl) _ _ (@Tropic.spot_intro q10 q57 51 _ 51 rfl rfl) q316 (Tropic.Step.cmp_link _ _ _ _ q126 q117)
                                                                                       (Tropic.Mag.twoMark q10 q28))) _ (@Tropic.Mag.plus q10 q57 q28 _ (@Tropic.Mag.weak q10 q57 q28 q11 q46 _
                                                                                       (Tropic.spot_intro q10 q57 53 q46 51 rfl rfl) q36 _ (Tropic.spot_intro q10 q57 11 q36 51 rfl rfl) q333 q370 (Tropic.Mag.twoMark q10 q28)) _
                                                                                       (@Tropic.Mag.weak q10 q57 q28 q11 q49 _ (Tropic.spot_intro q10 q57 54 q49 51 rfl rfl) q53 _ (Tropic.spot_intro q10 q57 61 q53 51 rfl rfl) q525 q374
                                                                                       (Tropic.Mag.twoMark q10 q28))) :); have q528 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q10 q57 q28 _ (Tropic.Mag.plus _ _ _ _ q59 _ q63) _
                                                                                       (@Tropic.Mag.plus q10 q57 q28 _ (@Tropic.Mag.plus q10 q57 q28 _ q66 _ q88) _ (@Tropic.Mag.plus q10 q57 q28 _ q93 _ q95))) _
                                                                                       (Tropic.Mag.plus _ _ _ _ q526 _ q527) :); have q529 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q10 q57 8 _ 51 rfl rfl) _ _
                                                                                       (Tropic.spot_intro q10 q57 9 q14 51 rfl rfl) q60 q21 _ q528 (@Tropic.checked q10 q57 _ 51 rfl rfl) :); have q530 := (Tropic.Mag.joinOut _ _ _ _
                                                                                       (Tropic.Mag.joinOut _ _ _ _ q529 q196) q199 :); have q531 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q530 q203) q208 :);
                                                                                       have q532 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q531 q212) q213 :); (Tropic.Mag.finish _ _ q532 :) :);
                                                                                       have q534 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q10 q57 61 q53 51 rfl rfl) q533 :); have q535 := (Tropic.Lin.times _ _ _ _
                                                                                       (Tropic.Pack.spot (Nat.pow 51 61)) q534 2 :); have q540 := (fun (q340 : ¬Tropic.Cmp q10 q11 q49 q54) =>
                                                                                       have q536 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q10 q57 63 q54 51 rfl rfl) q340 :); have q537 := (Tropic.Lin.times _ _ _ _
                                                                                       (Tropic.Pack.spot (Nat.pow 51 63)) q536 2 :); have q538 := (Tropic.Lin.plus _ _ _ _ _ q524 _ (Tropic.Lin.plus _ _ _ _ _ q535 _ q537) :);
                                                                                       (Tropic.Lin.finish q10 q57 false q49 false (Tropic.Pack.spot (Nat.pow 51 54)) (Tropic.spot_intro q10 q57 54 q49 51 rfl rfl) (Tropic.Pack.plus
                                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                       (Nat.pow 51 55)) (Tropic.Pack.spot (Nat.pow 51 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 56)))) (Tropic.Pack.plus (Tropic.Pack.times
                                                                                       (Tropic.Pack.spot (Nat.pow 51 4)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 10)) 1)))) (Tropic.Pack.plus (Tropic.Pack.times
                                                                                       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 4)) 1))) 2)
                                                                                       (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 5)) (Tropic.Pack.spot (Nat.pow 51 6))) (Tropic.Pack.swap
                                                                                       (Tropic.Pack.spot (Nat.pow 51 3)))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 58)) 1)
                                                                                       (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 52)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                       (Nat.pow 51 59)) (Tropic.Pack.spot (Nat.pow 51 58))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 56)))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 60)) (Tropic.Pack.spot (Nat.pow 51 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 19))))
                                                                                       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 62)) (Tropic.Pack.spot
                                                                                       (Nat.pow 51 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 54))))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                       (Tropic.Pack.spot (Nat.pow 51 63)) (Tropic.Pack.spot (Nat.pow 51 61))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 62))))) 2))))) (Tropic.Pack.times
                                                                                       (Tropic.Pack.spot (Nat.pow 51 52)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 55))) (Tropic.Pack.times (Tropic.Pack.swap
                                                                                       (Tropic.Pack.spot (Nat.pow 51 5))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 59)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                       (Nat.pow 51 60)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 61)) 2) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 63)) 2))))
                                                                                       (Tropic.Lin.plus _ _ _ _ _ q470 _ q538) 1 (@Tropic.checked q10 q57 _ 51 rfl rfl) q374 :) :); have q543 := (fun (q339 : Tropic.Good q10 true false q54) =>
                                                                                       have q541 := (Tropic.Step.sign_zero _ _ q339 (@Iff.mp _ _ (@Tropic.Op.leSub q10 q48 q53) (@Params.diff_le q2 p)) :); (Tropic.Step.cmp_link _ _ _ _
                                                                                       (Classical.byContradiction q540) q374 q541 :) :); have q545 := (fun (q335 : ¬Tropic.Cmp q10 q11 q54 q53) =>
                                                                                       have q336 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q57 61 q53 51 rfl rfl) q335 :); have q337 := (Tropic.Lin.plus _ _ _ _
                                                                                       (Tropic.Pack.spot (Nat.pow 51 62)) q320 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 61))) q336 :); have q338 := (Tropic.Lin.plus _ _ _ _ _
                                                                                       (@Tropic.Lin.ofZero q10 q57 _ q54 _ (@Tropic.Lin.radd q10 q57 q54 _ (Tropic.spot_intro q10 q57 63 q54 51 rfl rfl) q53 _
                                                                                       (Tropic.spot_intro q10 q57 61 q53 51 rfl rfl) q48 _ (Tropic.spot_intro q10 q57 62 q48 51 rfl rfl) (@Tropic.Op.subRow q10 q48 q53))) _ q337 :);
                                                                                       (Tropic.Lin.finish q10 q57 true q54 false (Tropic.Pack.spot (Nat.pow 51 63)) (Tropic.spot_intro q10 q57 63 q54 51 rfl rfl) (Tropic.Pack.plus
                                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 63)) (Tropic.Pack.spot (Nat.pow 51 61))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                       (Nat.pow 51 62)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 62)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 61))))) q338 0
                                                                                       (@Tropic.checked q10 q57 _ 51 rfl rfl) q543 :) :); have q546 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q540) q374 :);
                                                                                       have q547 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q545) q546 :); have q548 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                       (Tropic.spot_intro q10 q57 61 q53 51 rfl rfl) _ _ (Tropic.spot_intro q10 q57 10 q18 51 rfl rfl) (Params.mod_rd q2) q547 q96 :);
                                                                                       have q549 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q10 q57 q28 _ (@Tropic.Mag.strong q10 q57 q28 q17 q18 _
                                                                                       (Tropic.spot_intro q10 q57 10 q18 51 rfl rfl) _ _ (@Tropic.spot_intro q10 q57 17 _ 51 rfl rfl) q19 q65) 4) _ q548 :);
                                                                                       have q550 := (Tropic.Mag.plus _ _ _ _ q549 _ (@Tropic.Mag.plus q10 q57 q28 _ (@Tropic.Mag.weak q10 q57 q28 q11 q6 _
                                                                                       (Tropic.spot_intro q10 q57 2 q6 51 rfl rfl) q35 _ (Tropic.spot_intro q10 q57 7 q35 51 rfl rfl) q126 q117 (Tropic.Mag.twoMark q10 q28)) _ q113) :);
                                                                                       have q551 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q10 q57 q28 _ (@Tropic.Mag.weak q10 q57 q28 q11 q35 _
                                                                                       (Tropic.spot_intro q10 q57 7 q35 51 rfl rfl) _ _ (@Tropic.spot_intro q10 q57 51 _ 51 rfl rfl) q316 (Tropic.Step.cmp_link _ _ _ _ q126 q117)
                                                                                       (Tropic.Mag.twoMark q10 q28)) _ (@Tropic.Mag.weak q10 q57 q28 q11 q46 _ (Tropic.spot_intro q10 q57 53 q46 51 rfl rfl) q36 _
                                                                                       (Tropic.spot_intro q10 q57 11 q36 51 rfl rfl) q333 q370 (Tropic.Mag.twoMark q10 q28))) _ (@Tropic.Mag.plus q10 q57 q28 _
                                                                                       (@Tropic.Mag.weak q10 q57 q28 q11 q49 _ (Tropic.spot_intro q10 q57 54 q49 51 rfl rfl) q54 _ (Tropic.spot_intro q10 q57 63 q54 51 rfl rfl)
                                                                                       (Classical.byContradiction q540) q374 (Tropic.Mag.twoMark q10 q28)) _ (@Tropic.Mag.weak q10 q57 q28 q11 q54 _
                                                                                       (Tropic.spot_intro q10 q57 63 q54 51 rfl rfl) q53 _ (Tropic.spot_intro q10 q57 61 q53 51 rfl rfl) (Classical.byContradiction q545) q546
                                                                                       (Tropic.Mag.twoMark q10 q28))) :); have q552 := (Tropic.Mag.plus _ _ _ _ q334 _ (Tropic.Mag.plus _ _ _ _ q550 _ q551) :);
                                                                                       have q553 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q10 q57 8 _ 51 rfl rfl) _ _ (Tropic.spot_intro q10 q57 9 q14 51 rfl rfl) q60 q21 _ q552
                                                                                       (@Tropic.checked q10 q57 _ 51 rfl rfl) :); have q554 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q553 q196) q199 :);
                                                                                       have q555 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q554 q203) q208 :); have q556 := (Tropic.Mag.joinOut _ _ _ _
                                                                                       (Tropic.Mag.joinOut _ _ _ _ q555 q212) q213 :); (Tropic.Mag.finish _ _ q556 :) :); have q558 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                                                       (Tropic.spot_intro q10 q57 11 q36 51 rfl rfl) q557 :); have q559 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                       (Nat.pow 51 11))) q558 2 :); have q564 := (fun (q330 : ¬Tropic.Cmp q10 q11 q46 (Slot.t s)) =>
                                                                                       have q560 := (Tropic.Lin.ofSmall _ _ false _ true _ _ q160 q330 :); have q561 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                       (Nat.pow 51 31))) q560 2 :); have q562 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q46 _ q332) _
                                                                                       (Tropic.Lin.plus _ _ _ _ _ q559 _ q561) :); (Tropic.Lin.finish q10 q57 false q46 true (Tropic.Pack.spot (Nat.pow 51 53))
                                                                                       (Tropic.spot_intro q10 q57 53 q46 51 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 30)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 11)) 1)))) 2)
                                                                                       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 31)) (Tropic.Pack.spot (Nat.pow 51 30)))
                                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 32)))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 53)) 1)
                                                                                       (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 32)) 2)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                       (Nat.pow 51 11))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 31))) 2))) q562 0
                                                                                       (@Tropic.checked q10 q57 _ 51 rfl rfl) q370 :) :); have q565 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q57 53 q46 51 rfl rfl) _ _ q160
                                                                                       (Classical.byContradiction q564) q370 (Tropic.Mag.twoMark q10 q127) :); have q573 := (fun (q327 : Tropic.Cmp q10 q11 q49 q5) =>
                                                                                       have q566 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q57 54 q49 51 rfl rfl) _ _ (Tropic.spot_intro q10 q57 6 q5 51 rfl rfl) q327 q374
                                                                                       (Tropic.Mag.twoMark q10 q127) :); have q567 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q10 q57 q127 q11 q35 _
                                                                                       (Tropic.spot_intro q10 q57 7 q35 51 rfl rfl) _ _ (@Tropic.spot_intro q10 q57 51 _ 51 rfl rfl) q316 (Tropic.Step.cmp_link _ _ _ _ q126 q117)
                                                                                       (Tropic.Mag.twoMark q10 q127)) _ (Tropic.Mag.plus _ _ _ _ q565 _ q566) :); have q568 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q10 q57 q127 _ q159 _
                                                                                       (@Tropic.Mag.plus q10 q57 q127 _ q174 _ q176)) _ q567 :); have q569 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q328 _ q329) _ q568 :);
                                                                                       have q570 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q57 10 q18 51 rfl rfl) _ _
                                                                                       (Tropic.spot_intro q10 q57 13 q7 51 rfl rfl) q1 q65 _ q569 (@Tropic.checked q10 q57 _ 51 rfl rfl) :); have q571 := (Tropic.Mag.joinOut _ _ _ _
                                                                                       (Tropic.Mag.joinOut _ _ _ _ q570 q242) q244 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q571 q246) :) :);
                                                                                       have q574 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q10 q57 6 q5 51 rfl rfl) q573 :); have q575 := (Tropic.Lin.plus _ _ _ _ _
                                                                                       (Tropic.Lin.ofZero _ _ false q49 _ q326) (Tropic.Pack.spot (Nat.pow 51 6)) q574 :); have q583 := (fun (q576 : Tropic.Cmp q10 q11 q49 q53) =>
                                                                                       have q577 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q10 q57 q127 _ (@Tropic.Mag.weak q10 q57 q127 q11 q22 _
                                                                                       (Tropic.spot_intro q10 q57 19 q22 51 rfl rfl) _ _ (@Tropic.spot_intro q10 q57 18 _ 51 rfl rfl) (Tropic.Step.cost_lb q10 q22)
                                                                                       (Tropic.Step.cmp_z _ _ _ _ q94) (Tropic.Mag.twoMark q10 q127)) 2) _ (@Tropic.Mag.plus q10 q57 q127 _ (Tropic.Mag.ofUnit _ _ q127 _ q318) _
                                                                                       (@Tropic.Mag.weak q10 q57 q127 q27 q53 _ (Tropic.spot_intro q10 q57 61 q53 51 rfl rfl) q18 _ (Tropic.spot_intro q10 q57 10 q18 51 rfl rfl)
                                                                                       (Params.mod_rd q2) (@Tropic.Step.cmp_link q10 q11 q49 q53 q576 q374) (@Tropic.Mag.rightMark q10 q127 _ q27 (Tropic.Mag.rootMark q10 q127)))) :);
                                                                                       have q578 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q10 q57 q127 _ q159 _ (@Tropic.Mag.plus q10 q57 q127 _ q174 _ q176)) _
                                                                                       (@Tropic.Mag.plus q10 q57 q127 _ (@Tropic.Mag.weak q10 q57 q127 q11 q35 _ (Tropic.spot_intro q10 q57 7 q35 51 rfl rfl) _ _
                                                                                       (@Tropic.spot_intro q10 q57 51 _ 51 rfl rfl) q316 (Tropic.Step.cmp_link _ _ _ _ q126 q117) (Tropic.Mag.twoMark q10 q127)) _
                                                                                       (@Tropic.Mag.plus q10 q57 q127 _ q565 _ (@Tropic.Mag.weak q10 q57 q127 q11 q49 _ (Tropic.spot_intro q10 q57 54 q49 51 rfl rfl) q53 _
                                                                                       (Tropic.spot_intro q10 q57 61 q53 51 rfl rfl) q576 q374 (Tropic.Mag.twoMark q10 q127)))) :); have q579 := (Tropic.Mag.plus _ _ _ _
                                                                                       (Tropic.Mag.plus _ _ _ _ q328 _ q577) _ q578 :); have q580 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q57 10 q18 51 rfl rfl) _ _
                                                                                       (Tropic.spot_intro q10 q57 13 q7 51 rfl rfl) q1 q65 _ q579 (@Tropic.checked q10 q57 _ 51 rfl rfl) :); have q581 := (Tropic.Mag.joinOut _ _ _ _
                                                                                       (Tropic.Mag.joinOut _ _ _ _ q580 q242) q244 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q581 q246) :) :);
                                                                                       have q584 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q10 q57 61 q53 51 rfl rfl) q583 :); have q588 := (fun
                                                                                       (q325 : ¬Tropic.Cmp q10 q11 q49 q54) => have q585 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q10 q57 63 q54 51 rfl rfl) q325 :);
                                                                                       have q586 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 51 61)) q584 (Tropic.Pack.spot (Nat.pow 51 63)) q585 :);
                                                                                       (Tropic.Lin.finish q10 q57 false q49 false (Tropic.Pack.spot (Nat.pow 51 54)) (Tropic.spot_intro q10 q57 54 q49 51 rfl rfl) (Tropic.Pack.plus
                                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 62)) (Tropic.Pack.spot
                                                                                       (Nat.pow 51 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 54))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                       (Nat.pow 51 63)) (Tropic.Pack.spot (Nat.pow 51 61))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 62)))))) (Tropic.Pack.spot (Nat.pow 51 6)))
                                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 61)) (Tropic.Pack.spot (Nat.pow 51 63)))) (Tropic.Lin.plus _ _ _ _ _ q575 _ q586) 0
                                                                                       (@Tropic.checked q10 q57 _ 51 rfl rfl) q374 :) :); have q591 := (fun (q324 : Tropic.Good q10 true false q54) =>
                                                                                       have q589 := (Tropic.Step.sign_zero _ _ q324 (@Iff.mp _ _ (@Tropic.Op.leSub q10 q48 q53) (@Params.diff_le q2 p)) :); (Tropic.Step.cmp_link _ _ _ _
                                                                                       (Classical.byContradiction q588) q374 q589 :) :); have q593 := (fun (q319 : ¬Tropic.Cmp q10 q11 q54 q53) =>
                                                                                       have q321 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q57 61 q53 51 rfl rfl) q319 :); have q322 := (Tropic.Lin.plus _ _ _ _
                                                                                       (Tropic.Pack.spot (Nat.pow 51 62)) q320 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 61))) q321 :); have q323 := (Tropic.Lin.plus _ _ _ _ _
                                                                                       (@Tropic.Lin.ofZero q10 q57 _ q54 _ (@Tropic.Lin.radd q10 q57 q54 _ (Tropic.spot_intro q10 q57 63 q54 51 rfl rfl) q53 _
                                                                                       (Tropic.spot_intro q10 q57 61 q53 51 rfl rfl) q48 _ (@Tropic.spot_intro q10 q57 62 q48 51 rfl rfl) (@Tropic.Op.subRow q10 q48 q53))) _ q322 :);
                                                                                       (Tropic.Lin.finish q10 q57 true q54 false (Tropic.Pack.spot (Nat.pow 51 63)) (Tropic.spot_intro q10 q57 63 q54 51 rfl rfl) (Tropic.Pack.plus
                                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 63)) (Tropic.Pack.spot (Nat.pow 51 61))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                       (Nat.pow 51 62)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 62)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 61))))) q323 0
                                                                                       (@Tropic.checked q10 q57 _ 51 rfl rfl) q591 :) :); have q594 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q588) q374 :);
                                                                                       have q595 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q593) q594 :); have q596 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                       (Tropic.spot_intro q10 q57 61 q53 51 rfl rfl) _ _ (Tropic.spot_intro q10 q57 10 q18 51 rfl rfl) (Params.mod_rd q2) q595
                                                                                       (@Tropic.Mag.rightMark q10 q127 _ q27 (Tropic.Mag.rootMark q10 q127)) :); have q597 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q127 _ q318) _
                                                                                       (Tropic.Mag.plus _ _ _ _ q596 _ q159) :); have q598 := (Tropic.Mag.plus _ _ _ _ q174 _ (@Tropic.Mag.plus q10 q57 q127 _ q176 _
                                                                                       (@Tropic.Mag.weak q10 q57 q127 q11 q35 _ (Tropic.spot_intro q10 q57 7 q35 51 rfl rfl) _ _ (@Tropic.spot_intro q10 q57 51 _ 51 rfl rfl) q316
                                                                                       (Tropic.Step.cmp_link _ _ _ _ q126 q117) (Tropic.Mag.twoMark q10 q127))) :); have q599 := (Tropic.Mag.plus _ _ _ _ q598 _
                                                                                       (@Tropic.Mag.plus q10 q57 q127 _ q565 _ (@Tropic.Mag.plus q10 q57 q127 _ (@Tropic.Mag.weak q10 q57 q127 q11 q49 _
                                                                                       (Tropic.spot_intro q10 q57 54 q49 51 rfl rfl) q54 _ (Tropic.spot_intro q10 q57 63 q54 51 rfl rfl) (Classical.byContradiction q588) q374
                                                                                       (Tropic.Mag.twoMark q10 q127)) _ (@Tropic.Mag.weak q10 q57 q127 q11 q54 _ (Tropic.spot_intro q10 q57 63 q54 51 rfl rfl) q53 _
                                                                                       (Tropic.spot_intro q10 q57 61 q53 51 rfl rfl) (Classical.byContradiction q593) q594 (Tropic.Mag.twoMark q10 q127)))) :);
                                                                                       have q600 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q132 _ q597) _ q599 :); have q601 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                       (Tropic.spot_intro q10 q57 10 q18 51 rfl rfl) _ _ (Tropic.spot_intro q10 q57 13 q7 51 rfl rfl) q1 q65 _ q600 (@Tropic.checked q10 q57 _ 51 rfl rfl) :);
                                                                                       have q602 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q601 q242) q244 :); (Tropic.Mag.finish _ _
                                                                                       (Tropic.Mag.joinOut _ _ _ _ q602 q246) :) :); have q630 := (fun (q8 : Tropic.Cmp q10 q11 q6 q15) => have q118 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                       (Tropic.spot_intro q10 q57 2 q6 51 rfl rfl) _ _ (Tropic.spot_intro q10 q57 0 q15 51 rfl rfl) q8 q117 (Tropic.Mag.twoMark q10 q28) :); have q607 := (fun
                                                                                       (q125 : Tropic.Cmp q10 q11 q15 q35) => have q605 := (Tropic.Step.cmp_link _ _ _ _ q125 (Tropic.Step.cmp_link _ _ _ _ q8 q117) :);
                                                                                       have q606 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q57 7 q35 51 rfl rfl) _ _ (Tropic.spot_intro q10 q57 2 q6 51 rfl rfl) q604 q605 _
                                                                                       (@Tropic.Mag.plus q10 q57 q11 _ (@Tropic.Mag.weak q10 q57 q11 q11 q6 _ (Tropic.spot_intro q10 q57 2 q6 51 rfl rfl) q15 _
                                                                                       (Tropic.spot_intro q10 q57 0 q15 51 rfl rfl) q8 q117 (@Tropic.Mag.rootMark q10 q11)) _ (@Tropic.Mag.weak q10 q57 q11 q11 q15 _
                                                                                       (Tropic.spot_intro q10 q57 0 q15 51 rfl rfl) q35 _ (Tropic.spot_intro q10 q57 7 q35 51 rfl rfl) q125 (Tropic.Step.cmp_link _ _ _ _ q8 q117)
                                                                                       (@Tropic.Mag.rootMark q10 q11))) (@Tropic.checked q10 q57 _ 51 rfl rfl) :); (Tropic.Mag.finish _ _ q606 :) :);
                                                                                       have q608 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q57 7 q35 51 rfl rfl) q607 :); have q618 := (fun
                                                                                       (q614 : Tropic.Good q10 true true q15) => Tropic.Step.cmp_link _ _ _ _ q8 q117 (Tropic.Step.sign_zero _ _ q616 q614) :); have q620 := (fun
                                                                                       (q119 : ¬Tropic.Cmp q10 q11 q15 q55) => have q609 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q57 64 q55 51 rfl rfl) q119 :);
                                                                                       have q612 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 64))) q609 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                       (Nat.pow 51 66))) q611 :); have q613 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 7))) q608 _ q612 :);
                                                                                       (Tropic.Lin.finish q10 q57 true q15 true (Tropic.Pack.spot (Nat.pow 51 0)) (Tropic.spot_intro q10 q57 0 q15 51 rfl rfl) (Tropic.Pack.plus
                                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 7)) (Tropic.Pack.spot (Nat.pow 51 49)))
                                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 48)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 48))
                                                                                       (Tropic.Pack.spot (Nat.pow 51 64))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 65)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                       (Nat.pow 51 66)) (Tropic.Pack.spot (Nat.pow 51 65))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 0)))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                       (Nat.pow 51 49)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 7))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                       (Nat.pow 51 64))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 66)))))) (Tropic.Lin.plus _ _ _ _ _ q124 _ q613) 0
                                                                                       (@Tropic.checked q10 q57 _ 51 rfl rfl) q618 :) :); have q621 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q57 0 q15 51 rfl rfl) _ _
                                                                                       (Tropic.spot_intro q10 q57 64 q55 51 rfl rfl) (Classical.byContradiction q620) (Tropic.Step.cmp_link _ _ _ _ q8 q117) (Tropic.Mag.twoMark q10 q28) :);
                                                                                       have q622 := (Tropic.Mag.plus _ _ _ _ q114 _ (Tropic.Mag.plus _ _ _ _ q118 _ q621) :); have q623 := (Tropic.Mag.plus _ _ _ _ q90 _
                                                                                       (Tropic.Mag.plus _ _ _ _ q98 _ q622) :); have q626 := (Tropic.Mag.forceOut _ _ _ _ _ _ q624 _ _
                                                                                       (Tropic.spot_intro q10 q57 9 q14 51 rfl rfl) q60 q21 _ q623 q625 :); have q627 := (Tropic.Mag.joinOut _ _ _ _
                                                                                       (Tropic.Mag.joinOut _ _ _ _ q626 q196) q199 :); have q628 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q627 q203) q208 :);
                                                                                       have q629 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q628 q212) q213 :); (Tropic.Mag.finish _ _ q629 :) :);
                                                                                       have q631 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q10 q57 0 q15 51 rfl rfl) q630 :); have q634 := (Tropic.Mag.plus _ _ _ _
                                                                                       (@Tropic.Mag.ofUnit q10 q57 q127 _ (@Tropic.Mag.ofMul q10 q57 _ _ q160 q5 _ (Tropic.spot_intro q10 q57 6 q5 51 rfl rfl) _ _ q632 rfl
                                                                                       (@Tropic.Step.prod_nz q10 _ q5 _ rfl q173 (Tropic.Step.cmp_link _ q11 _ _ q79 q82)))) _ (@Tropic.Mag.ofUnit q10 q57 q127 _
                                                                                       (@Tropic.Mag.ofMul q10 q57 q6 _ (Tropic.spot_intro q10 q57 2 q6 51 rfl rfl) q38 _ (Tropic.spot_intro q10 q57 12 q38 51 rfl rfl) q7 _
                                                                                       (Tropic.spot_intro q10 q57 13 q7 51 rfl rfl) (Tropic.Op.divRow q10 q6 q37) (@Tropic.Step.cmp_z q10 q24 q7 q18 q1))) :); have q639 := (fun
                                                                                       (q633 : Tropic.Cmp q10 q11 q6 (Slot.t s * q5)) => have q635 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q634 _ q131) _
                                                                                       (@Tropic.Mag.plus q10 q57 q127 _ (@Tropic.Mag.plus q10 q57 q127 _ q149 _ (@Tropic.Mag.weak q10 q57 q127 q11 q6 _
                                                                                       (Tropic.spot_intro q10 q57 2 q6 51 rfl rfl) _ _ q632 q633 q117 (Tropic.Mag.twoMark q10 q127))) _ (@Tropic.Mag.plus q10 q57 q127 _ q174 _ q176)) :);
                                                                                       have q636 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q57 10 q18 51 rfl rfl) _ _
                                                                                       (Tropic.spot_intro q10 q57 13 q7 51 rfl rfl) q1 q65 _ q635 (@Tropic.checked q10 q57 _ 51 rfl rfl) :); have q637 := (Tropic.Mag.joinOut _ _ _ _
                                                                                       (Tropic.Mag.joinOut _ _ _ _ q636 q242) q244 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q637 q246) :) :);
                                                                                       have q640 := (Tropic.Lin.ofSmall _ _ false _ true _ _ q632 q639 :); have q641 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                       (Nat.pow 51 0))) q631 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 1))) q640 :); have q643 := (Tropic.Lin.plus _ _ _ _ _
                                                                                       (Tropic.Lin.ofZero _ _ false q6 _ q642) _ q641 :);
                                                                                       (Tropic.Lin.finish q10 q57 false q6 true (Tropic.Pack.spot (Nat.pow 51 2)) (Tropic.spot_intro q10 q57 2 q6 51 rfl rfl) (Tropic.Pack.plus
                                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 0)) (Tropic.Pack.spot (Nat.pow 51 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                          (Nat.pow 51 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                          (Nat.pow 51 1))))) q643 0 q644 q117 :)
                                                                                     exact Classical.byContradiction q646)

theorem change_suffix (h : z.Sub s p m n) :
    (z.Y s p n).rollIm (z.G.res (z.changeDepth s p m n)) ≤
      (z.changeY s p m n).range := by
  refine le_trans ?_ (z.range_changeY hs hp hm hn h (z.flies_gapBill ..))
  apply z.le_powY_range hs hp hn (by unfold changeDepth; (set_option backward.isDefEq.respectTransparency false in
                                                          let q2 := z.toParams
                                                          let q3 := q2.toSettings
                                                          let q4 := q3.G
                                                          let q5 : (Hy ℤ) := hnatCast (Params.gapBill q2 s p n m)
                                                          let q6 := Params.fare q2 p q5
                                                          let q7 := HPrime.log p
                                                          let q8 := q6 + Slot.t s * q7
                                                          let q9 := q8 / Slot.a s
                                                          have q11 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                          let q12 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q11 }
                                                          let q13 := Tropic.Step.two q12
                                                          let q14 := hintCast q5 * q7
                                                          let q15 : (Hy ℝ) := hnatCast q3.n
                                                          let q16 := q14 / q15
                                                          let q17 := Scale.v q3.u
                                                          let q18 := q3.bar
                                                          let q19 := Tropic.Step.one q12
                                                          have q20 := @Iff.mp _ (¬Tropic.Cmp q12 q17 q18 q19) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                          let q21 := Scale.v q3.r
                                                          have q22 := Tropic.Step.cmp_link q12 q21 q18 q19 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q20)
                                                          let q23 := Scale.v q4
                                                          let q24 := Params.slotCap q2
                                                          let q25 := Params.floorWide q2
                                                          let q26 := Scale.v (Params.d q2)
                                                          let q27 := Scale.v q3.h
                                                          let q28 := Tropic.Mag.join q12 (Tropic.Mag.join q12 (Tropic.Mag.join q12 (Tropic.Mag.join q12 (Tropic.Mag.join q12 q23 q24) q25) q26) q21) q27
                                                          let q29 := Tropic.Mag.join q12 q28 q17
                                                          have q30 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                          let q31 := Tropic.Op.inv q12 2
                                                          let q32 := Tropic.Op.sub q12 (1 / 2) q7
                                                          let q33 := Params.toll q2 s p + Params.fare q2 p (Mode.shift m) - Params.fare q2 p (Mode.shift n)
                                                          let q34 := max q33 0
                                                          let q35 := Tropic.Step.zero q12
                                                          let q36 := Tropic.Op.sub q12 q34 q35
                                                          let q37 := Tropic.Op.inv q12 q15
                                                          let q38 := HB.a (Slot.I s)
                                                          let q39 := Tropic.Op.inv q12 q38
                                                          let q40 : (Hy ℝ) := hintCast (hnatCast (Params.ratioBill q2 s))
                                                          let q41 := q40 * q7
                                                          let q42 := q41 / q15
                                                          let q43 := q40 / q15
                                                          let q44 : (Hy ℝ) := hintCast (Mode.shift m)
                                                          let q45 : (Hy ℝ) := hintCast (Mode.shift n)
                                                          let q46 := 2 * (Slot.t s + 1 / q15)
                                                          let q47 := q2.k
                                                          let q48 := NF.diff q47 p
                                                          let q49 := q48 + q7
                                                          let q50 := Tropic.Op.sub q12 (HB.b (Slot.I s)) q24
                                                          let q51 := Tropic.Op.sub q12 (HB.b (Slot.I s)) (2 * Slot.a s)
                                                          let q52 := Tropic.Op.sub q12 q24 q19
                                                          let q53 := NF.rd q47
                                                          let q54 := Tropic.Op.sub q12 q48 q53
                                                          let q55 := q7 / q15
                                                          let q56 := q34 + q55
                                                          let q57 : (Tropic.Basis q12) := { base := 51, env := Tropic.fork q12 33 (Tropic.fork q12 16 (Tropic.fork q12 7 (Tropic.fork q12 3 (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => q16)
                                                                                              fun h => Slot.t s * q7) (Tropic.fork q12 2 (fun h => q8) fun h => 1 / 2)) (Tropic.fork q12 5 (Tropic.fork q12 4 (fun h => q31) fun h => q32)
                                                                                              (Tropic.fork q12 6 (fun h => q7) fun h => q36))) (Tropic.fork q12 11 (Tropic.fork q12 9 (Tropic.fork q12 8 (fun h => q19) fun h => q9)
                                                                                              (Tropic.fork q12 10 (fun h => q15) fun h => q37)) (Tropic.fork q12 13 (Tropic.fork q12 12 (fun h => q39) fun h => q40) (Tropic.fork q12 14
                                                                                              (fun h => q41) (Tropic.fork q12 15 (fun h => q42) fun h => hnatCast q3.T))))) (Tropic.fork q12 24 (Tropic.fork q12 20 (Tropic.fork q12 18
                                                                                              (Tropic.fork q12 17 (fun h => hnatCast q3.T ^ 4) fun h => Tropic.Step.cost q12 q24) (Tropic.fork q12 19 (fun h => q24) fun h => q43))
                                                                                              (Tropic.fork q12 22 (Tropic.fork q12 21 (fun h => q25) fun h => Tropic.Step.cost q12 q25) (Tropic.fork q12 23 (fun h => q26) fun h =>
                                                                                              Tropic.Step.cost q12 q26))) (Tropic.fork q12 28 (Tropic.fork q12 26 (Tropic.fork q12 25 (fun h => q18) fun h => q27) (Tropic.fork q12 27 (fun h =>
                                                                                              Tropic.Step.cost q12 q27) fun h => q23)) (Tropic.fork q12 30 (Tropic.fork q12 29 (fun h => Tropic.Step.cost q12 q23) fun h =>
                                                                                              Tropic.Op.sub q12 q39 q24) (Tropic.fork q12 31 (fun h => 1 / q15) (Tropic.fork q12 32 (fun h => Slot.t s) fun h => Slot.t s + 1 / q15))))))
                                                                                              (Tropic.fork q12 50 (Tropic.fork q12 41 (Tropic.fork q12 37 (Tropic.fork q12 35 (Tropic.fork q12 34 (fun h => Tropic.Op.sub q12 q43
                                                            (Slot.t s + 1 / q15)) fun h => Tropic.Op.sub q12 (Slot.t s) q24) (Tropic.fork q12 36 (fun h => q44) fun h => q44 / q15)) (Tropic.fork q12 39 (Tropic.fork q12 38 (fun h => q44 * q7)
                                                            fun h => q44 * q7 / q15) (Tropic.fork q12 40 (fun h => q45) fun h => q45 / q15))) (Tropic.fork q12 45 (Tropic.fork q12 43 (Tropic.fork q12 42 (fun h => q45 * q7) fun h =>
                                                            q45 * q7 / q15) (Tropic.fork q12 44 (fun h => hintCast (hnatCast (Params.sepBill q2 s p)) * q7 / q15) fun h => Params.fare q2 p (hnatCast
                                                            (Params.ratioBill q2 s)) + Params.fare q2 p (hnatCast (Params.sepBill q2 s p)))) (Tropic.fork q12 47 (Tropic.fork q12 46 (fun h => Params.toll q2 s p + Params.fare q2 p
                                                            (Mode.shift m)) fun h => q33) (Tropic.fork q12 48 (fun h => Tropic.Op.sub q12 q34 q33) (Tropic.fork q12 49 (fun h => q34) fun h => q35))))) (Tropic.fork q12 58 (Tropic.fork q12 54
                                                            (Tropic.fork q12 52 (Tropic.fork q12 51 (fun h => Tropic.Op.sub q12 (hintCast (hnatCast (Params.sepBill q2 s p)) * q7 / q15) (q46 * q49)) fun h => q46 * q49) (Tropic.fork q12 53
                                                            (fun h => q38) fun h => q46)) (Tropic.fork q12 56 (Tropic.fork q12 55 (fun h => q49) fun h => q50) (Tropic.fork q12 57 (fun h => HB.b (Slot.I s)) fun h => Tropic.Op.sub q12 (HB.b
                                                            (Slot.I s)) q38))) (Tropic.fork q12 62 (Tropic.fork q12 60 (Tropic.fork q12 59 (fun h => 2 * Slot.a s) fun h => q51) (Tropic.fork q12 61 (fun h => q52) fun h => q53))
                                                            (Tropic.fork q12 64 (Tropic.fork q12 63 (fun h => q48) fun h => q54) (Tropic.fork q12 65 (fun h => q55) (Tropic.fork q12 66 (fun h => q56) fun h =>
                                                            Tropic.Op.sub q12 q16 q56)))))) }
                                                          have q58 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q12 q57 8 q19 51 rfl rfl)
                                                          have q59 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q29 _ q58) 4
                                                          have q60 := @Iff.mp _ (¬Tropic.Cmp q12 (Scale.v q3.sharp) q15 (hnatCast q3.T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q3))
                                                          have q61 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q12 q57 10 q15 51 rfl rfl) _ _ (Tropic.spot_intro q12 q57 11 q37 51 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q60)
                                                          have q62 := Tropic.Mag.ofUnit _ _ q29 _ (Tropic.Mag.negUnit _ _ _ q61)
                                                          have q65 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q12 q19 2) (Tropic.Op.oneRow q12)
                                                          have q66 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q12 q57 3 (1 / 2) 51 rfl rfl) _ _ (Tropic.spot_intro q12 q57 4 q31 51 rfl rfl) _ _ q65
                                                          have q67 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q57 5 q32 51 rfl rfl) _ _ (Tropic.spot_intro q12 q57 6 q7 51 rfl rfl) _ _ (Tropic.spot_intro q12 q57 3 (1 / 2) 51 rfl rfl)
                                                            (Tropic.Op.subRow q12 (1 / 2) q7)
                                                          have q68 := Tropic.Lin.ofZero _ _ true q31 _ (Tropic.Lin.rzPlus _ _ _ q66 _ q67)
                                                          have q70 := @Iff.mp _ (Tropic.Good q12 true true q32) (Tropic.Op.leSub q12 (1 / 2) q7) (And.left (HPrime.log_bounds p))
                                                          have q71 := Tropic.Lin.ofGood _ _ _ q31 _ _ _ (Tropic.spot_intro q12 q57 5 q32 51 rfl rfl) q70
                                                          have q73 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q12 2)
                                                          have q75 := fun (q64 : ¬Tropic.Promo q12 true q31 q7) => have q69 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q57 6 q7 51 rfl rfl) q64 :);
                                                            have q72 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 6))) q69 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 5))) q71 :);
                                                            (Tropic.Lin.finish q12 q57 true q31 true (Tropic.Pack.spot (Nat.pow 51 4)) (Tropic.spot_intro q12 q57 4 q31 51 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 4)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.spot (Nat.pow 51 5)) (Tropic.Pack.spot (Nat.pow 51 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 51 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 5))))) (Tropic.Lin.plus _ _ _ _ _ q68 _ q72) 0 (@Tropic.checked q12 q57 _ 51 rfl rfl)
                                                               (Tropic.Op.scalePos _ _ _ _ q73) :)
                                                          have q76 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q75)
                                                          have q79 := fun (q77 : Tropic.Good q12 false false q31) => Tropic.Op.scalePos _ _ _ _ q73 (Tropic.Step.of_zero _ _ true q77)
                                                          have q82 := fun (q80 : Tropic.Good q12 false false q37) => Tropic.Step.cmp_z _ _ _ _ q60 (@Iff.mp _ _ (@Tropic.Step.inv_good q12 q15 q37 rfl _ _) q80)
                                                          have q83 := Tropic.Step.prod_nz q12 q7 q37 q55 (Tropic.Op.divRow q12 q7 q15) (Tropic.Step.cmp_link _ q13 _ _ q76 q79) q82
                                                          have q84 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q12 q57 6 q7 51 rfl rfl) _ _ (Tropic.spot_intro q12 q57 11 q37 51 rfl rfl) _ _ (Tropic.spot_intro q12 q57 65 q55 51 rfl rfl)
                                                            (Tropic.Op.divRow q12 q7 q15) q83
                                                          have q85 := @Iff.mp _ (¬Tropic.Cmp q12 (Scale.v q3.sharp) (hnatCast q3.T) q19) (@Iff.refl _) (@And.left _ _ (@Settings.bounds q3))
                                                          have q86 := Tropic.Mag.ofPow _ _ _ _ (@Tropic.spot_intro q12 q57 16 _ 51 rfl rfl) _ _ (@Tropic.spot_intro q12 q57 17 _ 51 rfl rfl) _ rfl (Tropic.Step.cmp_z _ _ _ _ q85)
                                                          have q87 := Tropic.Mag.ofUnit _ _ q29 _ (Tropic.Mag.negUnit _ _ _ q86)
                                                          have q90 := fun (q88 : (Tropic.Good q12 false false (hnatCast q3.T ^ 4) :)) => Tropic.Step.cmp_z _ _ _ _ q85 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q12 _ _ 3 rfl) q88)
                                                          have q91 := Tropic.Mag.strong _ _ q29 _ _ _ (@Tropic.spot_intro q12 q57 17 _ 51 rfl rfl) _ _ (Tropic.spot_intro q12 q57 10 q15 51 rfl rfl) q60 q90
                                                          have q92 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q29 _ q84) _ (Tropic.Mag.plus _ _ _ _ q87 _ q91)
                                                          have q94 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q12 q29 _ q27 (@Tropic.Mag.leftMark q12 q29 q28 q17 (@Tropic.Mag.rootMark q12 q29)))
                                                          have q95 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q94)
                                                          have q96 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q12 q57 18 _ 51 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q95)
                                                          have q97 := @Iff.mp _ (¬Tropic.Cmp q12 q17 q24 q19) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                          have q98 := Tropic.Mag.weak _ _ _ q13 _ _ (Tropic.spot_intro q12 q57 19 q24 51 rfl rfl) _ _ (@Tropic.spot_intro q12 q57 18 _ 51 rfl rfl) (Tropic.Step.cost_lb q12 q24)
                                                            (Tropic.Step.cmp_z _ _ _ _ q97) (Tropic.Mag.twoMark q12 q29)
                                                          have q99 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q12 q29)
                                                          have q100 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q57 6 q7 51 rfl rfl) _ _ (Tropic.spot_intro q12 q57 8 q19 51 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p q3 p) hp)
                                                            (Tropic.Step.cmp_link _ q13 _ _ q76 q79) q99
                                                          have q101 := Tropic.Mag.plus _ _ _ _ q96 _ (Tropic.Mag.plus _ _ _ _ q98 _ q100)
                                                          have q104 := Tropic.spot_intro q12 q57 30 (Tropic.Op.sub q12 q39 q24) 51 rfl rfl
                                                          have q105 := @Iff.mp _ (Tropic.Good q12 true true (Tropic.Op.sub q12 q39 q24)) (Tropic.Op.leSub q12 q39 q24) (@And.left _ _ (@And.right _ _ hs))
                                                          have q110 := fun (q108 : Tropic.Good q12 true true q39) => @Iff.mp (0 < q38) (¬Tropic.Good q12 true true q38) (Tropic.Op.ltNot q12 q35 q38) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                                            (@Tropic.Step.inv_good q12 q38 q39 rfl _ _) q108)
                                                          have q112 := fun (q102 : ¬Tropic.Cmp q12 q13 q39 q24) => have q103 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q57 19 q24 51 rfl rfl) q102 :);
                                                            have q106 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 19))) q103 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 30)))
                                                            (Tropic.Lin.ofGood _ _ _ q39 _ _ _ q104 q105) :); have q107 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q57 _ q39 _ (@Tropic.Lin.radd q12 q57 _ _
                                                            (@Tropic.spot_intro q12 q57 30 _ 51 rfl rfl) q24 _ (Tropic.spot_intro q12 q57 19 q24 51 rfl rfl) q39 _ (Tropic.spot_intro q12 q57 12 q39 51 rfl rfl)
                                                            (@Tropic.Op.subRow q12 q39 q24))) _ q106 :); (Tropic.Lin.finish q12 q57 true q39 true (Tropic.Pack.spot (Nat.pow 51 12)) (Tropic.spot_intro q12 q57 12 q39 51 rfl rfl)
                                                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 30)) (Tropic.Pack.spot (Nat.pow 51 19)))
                                                                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 19)))
                                                                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 30))))) q107 0 (@Tropic.checked q12 q57 _ 51 rfl rfl) q110 :)
                                                          have q115 := fun (q113 : Tropic.Good q12 false false q39) => @Iff.mp (0 < q38) (¬Tropic.Good q12 true true q38) (Tropic.Op.ltNot q12 q35 q38) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                                            (@Tropic.Step.inv_good q12 q38 q39 rfl _ _) (@Tropic.Step.of_zero q12 q39 _ q113))
                                                          have q116 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q57 12 q39 51 rfl rfl) _ _ (Tropic.spot_intro q12 q57 19 q24 51 rfl rfl) (Classical.byContradiction q112) q115
                                                            (Tropic.Mag.twoMark q12 q29)
                                                          have q117 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q12 q57 q29 _ (@Tropic.Mag.strong q12 q57 q29 _ q19 _ (Tropic.spot_intro q12 q57 8 q19 51 rfl rfl) _ _
                                                            (@Tropic.spot_intro q12 q57 16 _ 51 rfl rfl) q85 q22) 4) _ q116
                                                          have q123 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q57 7 q36 51 rfl rfl) _ _ (Tropic.spot_intro q12 q57 50 q35 51 rfl rfl) _ _ (Tropic.spot_intro q12 q57 49 q34 51 rfl rfl)
                                                            (Tropic.Op.subRow q12 q34 q35)
                                                          have q124 := Tropic.Lin.rzPlus _ _ _ q123 _ (@Tropic.Lin.rzPlus q12 q57 _ (@Tropic.Lin.radd q12 q57 q34 _ (Tropic.spot_intro q12 q57 49 q34 51 rfl rfl) q55 _
                                                            (Tropic.spot_intro q12 q57 65 q55 51 rfl rfl) q56 _ (@Tropic.spot_intro q12 q57 66 q56 51 rfl rfl) rfl) _ (@Tropic.Lin.radd q12 q57 _ _
                                                            (@Tropic.spot_intro q12 q57 67 _ 51 rfl rfl) q56 _ (@Tropic.spot_intro q12 q57 66 q56 51 rfl rfl) q16 _ (Tropic.spot_intro q12 q57 0 q16 51 rfl rfl)
                                                            (@Tropic.Op.subRow q12 q16 q56)))
                                                          have q125 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q35)
                                                          have q126 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q12 q57 50 q35 51 rfl rfl) q125
                                                          have q127 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q124) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 50))) q126
                                                          have q132 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q12 q57 _ _ (@Tropic.spot_intro q12 q57 45 _ 51 rfl rfl) _ _ (@Tropic.spot_intro q12 q57 39 _ 51 rfl rfl) _ _
                                                            (@Tropic.spot_intro q12 q57 46 _ 51 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg q12 q57 _ (@Tropic.Lin.radd q12 q57 q33 _ (@Tropic.spot_intro q12 q57 47 q33 51 rfl rfl) _ _
                                                            (@Tropic.spot_intro q12 q57 43 _ 51 rfl rfl) _ _ (@Tropic.spot_intro q12 q57 46 _ 51 rfl rfl) (@Tropic.Op.subRow q12 _ _)))
                                                          have q133 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q12 q57 q42 _ (@Tropic.spot_intro q12 q57 15 q42 51 rfl rfl) _ _ (@Tropic.spot_intro q12 q57 44 _ 51 rfl rfl) _ _
                                                            (@Tropic.spot_intro q12 q57 45 _ 51 rfl rfl) rfl) _ q132
                                                          have q134 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q12 q57 _ _ (@Tropic.spot_intro q12 q57 48 _ 51 rfl rfl) q33 _ (@Tropic.spot_intro q12 q57 47 q33 51 rfl rfl) q34 _
                                                            (Tropic.spot_intro q12 q57 49 q34 51 rfl rfl) (@Tropic.Op.subRow q12 q34 q33)) _ (@Tropic.Lin.rzPlus q12 q57 _ (@Tropic.Lin.rzNeg q12 q57 _ q123) _ (@Tropic.Lin.radd q12 q57 _ _
                                                            (@Tropic.spot_intro q12 q57 51 _ 51 rfl rfl) _ _ (@Tropic.spot_intro q12 q57 52 _ 51 rfl rfl) _ _ (@Tropic.spot_intro q12 q57 44 _ 51 rfl rfl) (@Tropic.Op.subRow q12 _ _)))
                                                          have q135 := Tropic.Lin.ofZero _ _ true q36 _ (Tropic.Lin.rzPlus _ _ _ q133 _ q134)
                                                          have q136 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q35)
                                                          have q137 := Tropic.Lin.ofGood _ _ _ q36 _ _ _ (Tropic.spot_intro q12 q57 50 q35 51 rfl rfl) q136
                                                          have q138 := Tropic.Lin.plus _ _ _ _ _ q135 (Tropic.Pack.spot (Nat.pow 51 50)) q137
                                                          have q156 := Tropic.spot_intro q12 q57 32 (Slot.t s) 51 rfl rfl
                                                          have q159 := Tropic.spot_intro q12 q57 35 (Tropic.Op.sub q12 (Slot.t s) q24) 51 rfl rfl
                                                          have q160 := @Iff.mp _ (Tropic.Good q12 true true (Tropic.Op.sub q12 (Slot.t s) q24)) (Tropic.Op.leSub q12 (Slot.t s) q24) (@And.right _ _ (@And.right _ _ hs))
                                                          have q161 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ q159 q160
                                                          have q165 := fun (q157 : ¬Tropic.Promo q12 true (Slot.t s) q24) => have q158 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q57 19 q24 51 rfl rfl) q157 :);
                                                            have q162 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 19))) q158 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 35))) q161 :);
                                                            have q163 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q57 _ _ _ (@Tropic.Lin.radd q12 q57 _ _ (@Tropic.spot_intro q12 q57 35 _ 51 rfl rfl) q24 _
                                                            (Tropic.spot_intro q12 q57 19 q24 51 rfl rfl) _ _ q156 (@Tropic.Op.subRow q12 _ q24))) _ q162 :);
                                                            (Tropic.Lin.finish q12 q57 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 51 32)) q156 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 35))
                                                               (Tropic.Pack.spot (Nat.pow 51 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 32)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 19)))
                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 35))))) q163 0 (@Tropic.checked q12 q57 _ 51 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q12 q35 _) (@Slot.t_pos s)) :)
                                                          have q166 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q165)
                                                          have q169 := fun (q167 : Tropic.Good q12 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q12 true true (Slot.t s)) (Tropic.Op.ltNot q12 q35 (Slot.t s)) (Slot.t_pos s)
                                                            (Tropic.Step.of_zero q12 (Slot.t s) true q167)
                                                          have q170 := Tropic.Mag.weak _ _ _ q13 _ _ q156 _ _ (Tropic.spot_intro q12 q57 19 q24 51 rfl rfl) q166 q169 (Tropic.Mag.twoMark q12 q29)
                                                          have q174 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q12 q57 _ _ (@Tropic.spot_intro q12 q57 31 _ 51 rfl rfl) q37 _ (Tropic.spot_intro q12 q57 11 q37 51 rfl rfl) 1 1
                                                            (@Tropic.Op.scaleMul q12 q19 q37 _ 1 1 (@Tropic.Op.divRow q12 q19 q15) (Tropic.Op.oneRow q12)))
                                                          have q175 := Tropic.Lin.rzPlus _ _ _ q174 _ (@Tropic.Lin.rzPlus q12 q57 _ (@Tropic.Lin.radd q12 q57 _ _ q156 _ _ (@Tropic.spot_intro q12 q57 31 _ 51 rfl rfl) _ _
                                                            (@Tropic.spot_intro q12 q57 33 _ 51 rfl rfl) rfl) _ (@Tropic.Lin.radd q12 q57 _ _ (@Tropic.spot_intro q12 q57 34 _ 51 rfl rfl) _ _
                                                            (@Tropic.spot_intro q12 q57 33 _ 51 rfl rfl) q43 _ (Tropic.spot_intro q12 q57 20 q43 51 rfl rfl) (@Tropic.Op.subRow q12 q43 _)))
                                                          have q186 := @Iff.mp _ (¬Tropic.Cmp q12 q24 q25 q19) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                          have q187 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q12 q57 22 _ 51 rfl rfl) (@Tropic.Mag.rightMark q12 q29 _ q25 (Tropic.Mag.leftMark _ _ _ _ q94))
                                                          have q188 := @Iff.mp _ (¬Tropic.Cmp q12 q17 q25 q19) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                          have q189 := Tropic.Mag.weak _ _ _ q13 _ _ (Tropic.spot_intro q12 q57 21 q25 51 rfl rfl) _ _ (@Tropic.spot_intro q12 q57 22 _ 51 rfl rfl) (Tropic.Step.cost_lb q12 q25)
                                                            (Tropic.Step.cmp_z _ _ _ _ q188) (Tropic.Mag.twoMark q12 q29)
                                                          have q190 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q29 _ q58) _ (Tropic.Mag.plus _ _ _ _ q187 _ q189)
                                                          have q191 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q57 8 q19 51 rfl rfl) _ _ (Tropic.spot_intro q12 q57 21 q25 51 rfl rfl) q186 q22 _ q190
                                                            (@Tropic.checked q12 q57 _ 51 rfl rfl)
                                                          have q192 := @Iff.mp _ (¬Tropic.Cmp q12 q25 q26 q19) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                          have q193 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q29 _ q58) _ (@Tropic.Mag.plus q12 q57 q29 _ (@Tropic.Mag.marked q12 q57 q29 q26 _
                                                            (@Tropic.spot_intro q12 q57 24 _ 51 rfl rfl) (@Tropic.Mag.rightMark q12 q29 _ q26 q94)) _ (@Tropic.Mag.weak q12 q57 q29 q13 q26 _ (Tropic.spot_intro q12 q57 23 q26 51 rfl rfl) _ _
                                                            (@Tropic.spot_intro q12 q57 24 _ 51 rfl rfl) (@Tropic.Step.cost_lb q12 q26) (@Tropic.Step.cmp_z q12 q25 q26 q19 q192) (Tropic.Mag.twoMark q12 q29)))
                                                          have q194 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q57 8 q19 51 rfl rfl) _ _ (Tropic.spot_intro q12 q57 23 q26 51 rfl rfl) q192 q22 _ q193
                                                            (@Tropic.checked q12 q57 _ 51 rfl rfl)
                                                          have q196 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q57 25 q18 51 rfl rfl) _ _ (Tropic.spot_intro q12 q57 8 q19 51 rfl rfl) (@And.right _ _ (@Settings.on_r q3))
                                                            (Tropic.Step.cmp_z _ _ _ _ q20) (@Tropic.Mag.rightMark q12 q29 _ q21 (@Tropic.Mag.leftMark q12 q29 _ q27 (@Tropic.Mag.leftMark q12 q29 q28 q17 (Tropic.Mag.rootMark q12 q29))))
                                                          have q197 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q57 8 q19 51 rfl rfl) _ _ (Tropic.spot_intro q12 q57 25 q18 51 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                            (@Params.gaps_d q2))) q22 _ q196 (@Tropic.checked q12 q57 _ 51 rfl rfl)
                                                          have q198 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                          have q199 := @Iff.mp _ (¬Tropic.Cmp q12 q21 q27 q19) (@Iff.refl _) (And.left (And.right q198))
                                                          have q200 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q12 q57 27 _ 51 rfl rfl) (@Tropic.Mag.rightMark q12 q29 _ q27 (@Tropic.Mag.leftMark q12 q29 q28 q17
                                                            (Tropic.Mag.rootMark q12 q29)))
                                                          have q201 := Tropic.Mag.plus _ _ _ _ q200 _ (@Tropic.Mag.weak q12 q57 q29 q13 q27 _ (Tropic.spot_intro q12 q57 26 q27 51 rfl rfl) _ _ (@Tropic.spot_intro q12 q57 27 _ 51 rfl rfl)
                                                            (@Tropic.Step.cost_lb q12 q27) (@Tropic.Step.cmp_z q12 q21 q27 q19 q199) (Tropic.Mag.twoMark q12 q29))
                                                          have q202 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q29 _ q58) _ q201
                                                          have q203 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q57 8 q19 51 rfl rfl) _ _ (Tropic.spot_intro q12 q57 26 q27 51 rfl rfl) q199 q22 _ q202
                                                            (@Tropic.checked q12 q57 _ 51 rfl rfl)
                                                          have q205 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q12 q57 29 _ 51 rfl rfl) (Tropic.Mag.leftMark _ _ _ _ q95)
                                                          have q206 := @Iff.mp _ (¬Tropic.Cmp q12 q27 q23 q19) (@Iff.refl _) (@And.right _ _ (And.right q198))
                                                          have q207 := Tropic.Mag.weak _ _ _ q13 _ _ (Tropic.spot_intro q12 q57 28 q23 51 rfl rfl) _ _ (@Tropic.spot_intro q12 q57 29 _ 51 rfl rfl) (Tropic.Step.cost_lb q12 q23)
                                                            (Tropic.Step.cmp_z _ _ _ _ q206) (Tropic.Mag.twoMark q12 q29)
                                                          have q208 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q29 _ q58) _ (Tropic.Mag.plus _ _ _ _ q205 _ q207)
                                                          have q209 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q57 8 q19 51 rfl rfl) _ _ (Tropic.spot_intro q12 q57 28 q23 51 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                            (And.right q198))) q22 _ q208 (@Tropic.checked q12 q57 _ 51 rfl rfl)
                                                          have q210 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q57 8 q19 51 rfl rfl) _ _ (Tropic.spot_intro q12 q57 23 q26 51 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                                            (@Params.gaps_d q2))) q22 _ q193 (@Tropic.checked q12 q57 _ 51 rfl rfl)
                                                          have q215 := Tropic.spot_intro q12 q57 34 (Tropic.Op.sub q12 q43 (Slot.t s + 1 / q15)) 51 rfl rfl
                                                          have q216 := @Iff.mp _ (Tropic.Good q12 true true (Tropic.Op.sub q12 q43 (Slot.t s + 1 / q15))) (@Tropic.Op.leSub q12 q43 _) (@And.right _ _ (@Params.ratioBill_load q2 s))
                                                          have q222 := fun (q220 : ¬Tropic.Good q12 true false q7) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q75) (Tropic.Step.sign_cover _ _ q220)
                                                          have q226 := fun (q224 : ¬Tropic.Good q12 true false q37) => @Iff.mp (q15 > 0) (¬Tropic.Good q12 true true q15) (Tropic.Op.ltNot q12 q35 q15) (@And.left _ _ (@Settings.on_n q3))
                                                            (@Iff.mp _ _ (@Tropic.Step.inv_good q12 q15 q37 rfl _ _) (@Tropic.Step.sign_cover q12 q37 q224))
                                                          let q249 := Tropic.Mag.join q12 (Tropic.Mag.join q12 (Tropic.Mag.join q12 (Tropic.Mag.join q12 (Tropic.Mag.join q12 (Tropic.Mag.join q12 q23 q26) q21) q27) q24) q25) q17
                                                          have q253 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q12 q249 _ q25 (@Tropic.Mag.leftMark q12 q249 _ q17 (@Tropic.Mag.rootMark q12 q249)))
                                                          have q254 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q253)
                                                          have q256 := Tropic.spot_intro q12 q57 38 (q44 * q7) 51 rfl rfl
                                                          have q264 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q12 q249 _ q25 (@Tropic.Mag.leftMark q12 q249 _ q17 (@Tropic.Mag.rootMark q12 q249)))
                                                          have q265 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q12 q57 18 _ 51 rfl rfl) q264
                                                          have q266 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q57 6 q7 51 rfl rfl) _ _ (Tropic.spot_intro q12 q57 8 q19 51 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p q3 p) hp)
                                                            (Tropic.Step.cmp_link _ q13 _ _ q76 q79) (@Tropic.Mag.rightMark q12 q249 _ q17 (@Tropic.Mag.rootMark q12 q249))
                                                          have q267 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q12 q57 q249 q13 q24 _ (Tropic.spot_intro q12 q57 19 q24 51 rfl rfl) _ _ (@Tropic.spot_intro q12 q57 18 _ 51 rfl rfl)
                                                            (Tropic.Step.cost_lb q12 q24) (Tropic.Step.cmp_z _ _ _ _ q97) (@Tropic.Mag.twoMark q12 q249)) _ q266
                                                          have q272 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q57 25 q18 51 rfl rfl) _ _ (Tropic.spot_intro q12 q57 8 q19 51 rfl rfl) (@And.right _ _ (@Settings.on_r q3))
                                                            (Tropic.Step.cmp_z _ _ _ _ q20) (@Tropic.Mag.rightMark q12 q249 _ q21 (Tropic.Mag.leftMark _ _ _ _ q253))
                                                          have q273 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q57 8 q19 51 rfl rfl) _ _ (Tropic.spot_intro q12 q57 25 q18 51 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                            (@Params.gaps_d q2))) q22 _ q272 (@Tropic.checked q12 q57 _ 51 rfl rfl)
                                                          have q274 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q249 _ q58) _ (@Tropic.Mag.plus q12 q57 q249 _ (@Tropic.Mag.marked q12 q57 q249 q27 _
                                                            (@Tropic.spot_intro q12 q57 27 _ 51 rfl rfl) (@Tropic.Mag.rightMark q12 q249 _ q27 q253)) _ (@Tropic.Mag.weak q12 q57 q249 q13 q27 _
                                                            (Tropic.spot_intro q12 q57 26 q27 51 rfl rfl) _ _ (@Tropic.spot_intro q12 q57 27 _ 51 rfl rfl) (@Tropic.Step.cost_lb q12 q27) (@Tropic.Step.cmp_z q12 q21 q27 q19 q199)
                                                            (Tropic.Mag.twoMark q12 q249)))
                                                          have q275 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q57 8 q19 51 rfl rfl) _ _ (Tropic.spot_intro q12 q57 26 q27 51 rfl rfl) q199 q22 _ q274
                                                            (@Tropic.checked q12 q57 _ 51 rfl rfl)
                                                          have q277 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q249 _ q58) _ (@Tropic.Mag.plus q12 q57 q249 _ (@Tropic.Mag.marked q12 q57 q249 q23 _
                                                            (@Tropic.spot_intro q12 q57 29 _ 51 rfl rfl) (@Tropic.Mag.leftMark q12 q249 q23 q26 q254)) _ (@Tropic.Mag.weak q12 q57 q249 q13 q23 _
                                                            (Tropic.spot_intro q12 q57 28 q23 51 rfl rfl) _ _ (@Tropic.spot_intro q12 q57 29 _ 51 rfl rfl) (Tropic.Step.cost_lb q12 q23) (Tropic.Step.cmp_z _ _ _ _ q206)
                                                            (Tropic.Mag.twoMark q12 q249)))
                                                          have q278 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q57 8 q19 51 rfl rfl) _ _ (Tropic.spot_intro q12 q57 28 q23 51 rfl rfl) q206 q22 _ q277
                                                            (@Tropic.checked q12 q57 _ 51 rfl rfl)
                                                          have q279 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q12 q57 22 _ 51 rfl rfl) (@Tropic.Mag.rightMark q12 q249 _ q25 (@Tropic.Mag.leftMark q12 q249 _ q17
                                                            (@Tropic.Mag.rootMark q12 q249)))
                                                          have q280 := Tropic.Mag.plus _ _ _ _ q279 _ (@Tropic.Mag.weak q12 q57 q249 q13 q25 _ (Tropic.spot_intro q12 q57 21 q25 51 rfl rfl) _ _ (@Tropic.spot_intro q12 q57 22 _ 51 rfl rfl)
                                                            (Tropic.Step.cost_lb q12 q25) (Tropic.Step.cmp_z _ _ _ _ q188) (Tropic.Mag.twoMark q12 q249))
                                                          have q281 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q249 _ q58) _ q280
                                                          have q282 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q57 8 q19 51 rfl rfl) _ _ (Tropic.spot_intro q12 q57 21 q25 51 rfl rfl) q186 q22 _ q281
                                                            (@Tropic.checked q12 q57 _ 51 rfl rfl)
                                                          have q284 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q249 _ q58) _ (@Tropic.Mag.plus q12 q57 q249 _ (@Tropic.Mag.marked q12 q57 q249 q26 _
                                                            (@Tropic.spot_intro q12 q57 24 _ 51 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q254)) _ (@Tropic.Mag.weak q12 q57 q249 q13 q26 _ (Tropic.spot_intro q12 q57 23 q26 51 rfl rfl) _ _
                                                            (@Tropic.spot_intro q12 q57 24 _ 51 rfl rfl) (@Tropic.Step.cost_lb q12 q26) (@Tropic.Step.cmp_z q12 q25 q26 q19 q192) (Tropic.Mag.twoMark q12 q249)))
                                                          have q285 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q57 8 q19 51 rfl rfl) _ _ (Tropic.spot_intro q12 q57 23 q26 51 rfl rfl) q192 q22 _ q284
                                                            (@Tropic.checked q12 q57 _ 51 rfl rfl)
                                                          have q286 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q57 8 q19 51 rfl rfl) _ _ (Tropic.spot_intro q12 q57 23 q26 51 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                                            (@Params.gaps_d q2))) q22 _ q284 (@Tropic.checked q12 q57 _ 51 rfl rfl)
                                                          have q292 := Tropic.Mag.ofUnit _ _ q249 _ (Tropic.Mag.negUnit _ _ _ q58)
                                                          have q300 := Tropic.spot_intro q12 q57 42 (q45 * q7) 51 rfl rfl
                                                          have q323 := Tropic.spot_intro q12 q57 51 (Tropic.Op.sub q12 (hintCast (hnatCast (Params.sepBill q2 s p)) * q7 / q15) (q46 * q49)) 51 rfl rfl
                                                          have q324 := @Iff.mp (Params.fare q2 p (hnatCast (Params.sepBill q2 s p)) ≤ q46 * q49) (Tropic.Good q12 true true (Tropic.Op.sub q12 (hintCast (hnatCast
                                                            (Params.sepBill q2 s p)) * q7 / q15) (q46 * q49))) (@Tropic.Op.leSub q12 _ _) (@And.right _ _ (@Params.sepBill_le q2 s p))
                                                          have q336 := Tropic.Lin.ofGood _ _ true q54 false _ _ (Tropic.spot_intro q12 q57 63 q48 51 rfl rfl) (NF.diff_nonneg q47 p)
                                                          have q342 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q57 _ (@Tropic.Lin.radd q12 q57 q48 _ (Tropic.spot_intro q12 q57 63 q48 51 rfl rfl) q7 _
                                                            (Tropic.spot_intro q12 q57 6 q7 51 rfl rfl) q49 _ (Tropic.spot_intro q12 q57 55 q49 51 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q12 q57 _ (@Tropic.Lin.radd q12 q57 q54 _
                                                            (Tropic.spot_intro q12 q57 64 q54 51 rfl rfl) q53 _ (Tropic.spot_intro q12 q57 62 q53 51 rfl rfl) q48 _ (Tropic.spot_intro q12 q57 63 q48 51 rfl rfl)
                                                            (@Tropic.Op.subRow q12 q48 q53)))
                                                          have q347 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q12 q57 _ (@Tropic.Lin.radd q12 q57 _ _ q156 _ _ (@Tropic.spot_intro q12 q57 31 _ 51 rfl rfl) _ _
                                                            (@Tropic.spot_intro q12 q57 33 _ 51 rfl rfl) rfl) 2) _ (@Tropic.Lin.rzNeg q12 q57 _ (@Tropic.Lin.rscale q12 q57 q46 _ (Tropic.spot_intro q12 q57 54 q46 51 rfl rfl) _ _
                                                            (@Tropic.spot_intro q12 q57 33 _ 51 rfl rfl) 1 2 (@Tropic.Op.scaleMul q12 _ _ q46 1 2 rfl (Tropic.Op.castRow q12 2))))
                                                          have q348 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q12 q57 _ q174 2) _ q347
                                                          have q359 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q12 q57 _ (@Tropic.Lin.radd q12 q57 q50 _ (@Tropic.spot_intro q12 q57 56 q50 51 rfl rfl) q24 _
                                                            (Tropic.spot_intro q12 q57 19 q24 51 rfl rfl) _ _ (@Tropic.spot_intro q12 q57 57 _ 51 rfl rfl) (@Tropic.Op.subRow q12 _ q24)) _ (@Tropic.Lin.rscale q12 q57 q31 _
                                                            (Tropic.spot_intro q12 q57 4 q31 51 rfl rfl) q19 _ (Tropic.spot_intro q12 q57 8 q19 51 rfl rfl) 2 1 q73)) _ (@Tropic.Lin.rzPlus q12 q57 _ (@Tropic.Lin.rzTimes q12 q57 _ q66 2) _
                                                            (@Tropic.Lin.rzTimes q12 q57 _ q67 2))
                                                          have q360 := Tropic.spot_intro q12 q57 59 (2 * Slot.a s) 51 rfl rfl
                                                          have q361 := Tropic.Op.scaleMul q12 2 q38 (2 * Slot.a s) 1 2 rfl (Tropic.Op.castRow q12 2)
                                                          have q362 := Tropic.Lin.rscale _ _ _ _ q360 _ _ (Tropic.spot_intro q12 q57 53 q38 51 rfl rfl) _ _ q361
                                                          have q363 := Tropic.Lin.rzPlus _ _ _ q362 _ (@Tropic.Lin.rzNeg q12 q57 _ (@Tropic.Lin.radd q12 q57 q51 _ (@Tropic.spot_intro q12 q57 60 q51 51 rfl rfl) _ _ q360 _ _
                                                            (@Tropic.spot_intro q12 q57 57 _ 51 rfl rfl) (@Tropic.Op.subRow q12 _ _)))
                                                          have q364 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q57 61 q52 51 rfl rfl) _ _ (Tropic.spot_intro q12 q57 8 q19 51 rfl rfl) _ _ (Tropic.spot_intro q12 q57 19 q24 51 rfl rfl)
                                                            (Tropic.Op.subRow q12 q24 q19)
                                                          have q365 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q12 q57 _ (@Tropic.Lin.radd q12 q57 q54 _ (Tropic.spot_intro q12 q57 64 q54 51 rfl rfl) q53 _
                                                            (Tropic.spot_intro q12 q57 62 q53 51 rfl rfl) q48 _ (Tropic.spot_intro q12 q57 63 q48 51 rfl rfl) (@Tropic.Op.subRow q12 q48 q53))) 2
                                                          have q366 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q12 q57 _ (@Tropic.Lin.rzNeg q12 q57 _ (@Tropic.Lin.radd q12 q57 q48 _ (Tropic.spot_intro q12 q57 63 q48 51 rfl rfl) q7 _
                                                            (Tropic.spot_intro q12 q57 6 q7 51 rfl rfl) q49 _ (Tropic.spot_intro q12 q57 55 q49 51 rfl rfl) rfl)) 2) _ q365
                                                          have q367 := Tropic.Lin.rzPlus _ _ _ q363 _ (Tropic.Lin.rzPlus _ _ _ q364 _ q366)
                                                          have q368 := Tropic.Lin.ofZero _ _ false q49 _ (Tropic.Lin.rzPlus _ _ _ q359 _ q367)
                                                          have q370 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q23 _ q58) 5
                                                          have q375 := fun (q371 : Tropic.Good q12 false false q38) => have q372 := (Iff.mpr (Tropic.Step.inv_good q12 q38 q39 rfl false false) q371 :); have q373 := (Iff.mp
                                                            (Tropic.Step.inv_good q12 q38 q39 rfl true true) (Tropic.Step.of_zero _ _ true q372) :);
                                                            (@Iff.mp (0 < q38) (¬Tropic.Good q12 true true q38) (Tropic.Op.ltNot q12 q35 q38) (HB.a_pos (Slot.I s)) q373 :)
                                                          have q376 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q12 q57 53 q38 51 rfl rfl) _ _ (Tropic.spot_intro q12 q57 12 q39 51 rfl rfl) rfl q375
                                                          have q377 := Tropic.Mag.ofUnit _ _ q23 _ (Tropic.Mag.negUnit _ _ _ q376)
                                                          have q378 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 q57 q23 _ (Tropic.Mag.negUnit _ _ _ q61)) _ q377
                                                          have q399 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q28 _ q58) 5
                                                          have q401 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q12 q28 _ q21 (@Tropic.Mag.leftMark q12 q28 _ q27 (@Tropic.Mag.rootMark q12 q28)))
                                                          have q402 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q401)
                                                          have q403 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q12 q57 18 _ 51 rfl rfl) q402
                                                          have q404 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q403 2) _ (@Tropic.Mag.times q12 q57 q28 _ (@Tropic.Mag.weak q12 q57 q28 q13 q24 _
                                                            (Tropic.spot_intro q12 q57 19 q24 51 rfl rfl) _ _ (@Tropic.spot_intro q12 q57 18 _ 51 rfl rfl) (Tropic.Step.cost_lb q12 q24) (Tropic.Step.cmp_z _ _ _ _ q97)
                                                            (@Tropic.Mag.twoMark q12 q28)) 2)
                                                          have q405 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q57 q28 _ (@Tropic.Mag.ofUnit q12 q57 q28 _ (Tropic.Mag.negUnit _ _ _ q86)) _ (@Tropic.Mag.strong q12 q57 q28 _ _ _
                                                            (@Tropic.spot_intro q12 q57 17 _ 51 rfl rfl) q15 _ (Tropic.spot_intro q12 q57 10 q15 51 rfl rfl) q60 q90)) _ q404
                                                          have q411 := Tropic.spot_intro q12 q57 57 (HB.b (Slot.I s)) 51 rfl rfl
                                                          have q412 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q57 56 q50 51 rfl rfl) _ _ (Tropic.spot_intro q12 q57 19 q24 51 rfl rfl) _ _ q411 (Tropic.Op.subRow q12 (HB.b
                                                            (Slot.I s)) q24)
                                                          have q413 := Tropic.Lin.rzPlus _ _ _ q412 _ (@Tropic.Lin.rzNeg q12 q57 _ (@Tropic.Lin.radd q12 q57 _ _ (@Tropic.spot_intro q12 q57 58 _ 51 rfl rfl) q38 _
                                                            (Tropic.spot_intro q12 q57 53 q38 51 rfl rfl) _ _ q411 (@Tropic.Op.subRow q12 _ q38)))
                                                          have q416 := fun (q414 : ¬Tropic.Good q12 true false q39) => @Iff.mp (0 < q38) (¬Tropic.Good q12 true true q38) (Tropic.Op.ltNot q12 q35 q38) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                                            (Tropic.Step.inv_good q12 q38 q39 rfl true true) (@Tropic.Step.sign_cover q12 q39 q414))
                                                          have q417 := Iff.mp (Tropic.Step.inv_good q12 q38 q39 rfl true false) (Classical.byContradiction q416)
                                                          have q418 := Tropic.Lin.ofGood _ _ _ q50 _ _ _ (Tropic.spot_intro q12 q57 53 q38 51 rfl rfl) q417
                                                          have q419 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q50 _ q413) (Tropic.Pack.spot (Nat.pow 51 53)) q418
                                                          have q423 := fun (q421 : ¬Tropic.Good q12 true false (Tropic.Op.sub q12 (HB.b (Slot.I s)) q38)) => Iff.mp (Tropic.Op.ltNot q12 q38 (HB.b (Slot.I s))) (HB.lt (Slot.I s)) (@Iff.mpr _ _
                                                            (@Tropic.Op.leSub q12 _ q38) (@Tropic.Step.sign_cover q12 _ q421))
                                                          have q424 := Tropic.Lin.ofGood _ _ _ q50 _ _ _ (@Tropic.spot_intro q12 q57 58 _ 51 rfl rfl) (Classical.byContradiction q423)
                                                          have q435 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q28 _ q58) _ (@Tropic.Mag.plus q12 q57 q28 _ (@Tropic.Mag.marked q12 q57 q28 q25 _
                                                            (@Tropic.spot_intro q12 q57 22 _ 51 rfl rfl) (@Tropic.Mag.rightMark q12 q28 _ q25 q401)) _ (@Tropic.Mag.weak q12 q57 q28 q13 q25 _ (Tropic.spot_intro q12 q57 21 q25 51 rfl rfl) _ _
                                                            (@Tropic.spot_intro q12 q57 22 _ 51 rfl rfl) (Tropic.Step.cost_lb q12 q25) (Tropic.Step.cmp_z _ _ _ _ q188) (Tropic.Mag.twoMark q12 q28)))
                                                          have q436 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q57 8 q19 51 rfl rfl) _ _ (Tropic.spot_intro q12 q57 21 q25 51 rfl rfl) q186 q22 _ q435
                                                            (@Tropic.checked q12 q57 _ 51 rfl rfl)
                                                          have q437 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q12 q28 _ q21 (@Tropic.Mag.leftMark q12 q28 _ q27 (@Tropic.Mag.rootMark q12 q28)))
                                                          have q438 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q12 q57 24 _ 51 rfl rfl) q437
                                                          have q439 := Tropic.Mag.plus _ _ _ _ q438 _ (@Tropic.Mag.weak q12 q57 q28 q13 q26 _ (Tropic.spot_intro q12 q57 23 q26 51 rfl rfl) _ _ (@Tropic.spot_intro q12 q57 24 _ 51 rfl rfl)
                                                            (@Tropic.Step.cost_lb q12 q26) (@Tropic.Step.cmp_z q12 q25 q26 q19 q192) (Tropic.Mag.twoMark q12 q28))
                                                          have q440 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q28 _ q58) _ q439
                                                          have q441 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q57 8 q19 51 rfl rfl) _ _ (Tropic.spot_intro q12 q57 23 q26 51 rfl rfl) q192 q22 _ q440
                                                            (@Tropic.checked q12 q57 _ 51 rfl rfl)
                                                          have q443 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q57 25 q18 51 rfl rfl) _ _ (Tropic.spot_intro q12 q57 8 q19 51 rfl rfl) (@And.right _ _ (@Settings.on_r q3))
                                                            (Tropic.Step.cmp_z _ _ _ _ q20) (@Tropic.Mag.rightMark q12 q28 _ q21 (@Tropic.Mag.leftMark q12 q28 _ q27 (@Tropic.Mag.rootMark q12 q28)))
                                                          have q444 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q57 8 q19 51 rfl rfl) _ _ (Tropic.spot_intro q12 q57 25 q18 51 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                            (@Params.gaps_d q2))) q22 _ q443 (@Tropic.checked q12 q57 _ 51 rfl rfl)
                                                          have q445 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q12 q57 27 _ 51 rfl rfl) (@Tropic.Mag.rightMark q12 q28 _ q27 (@Tropic.Mag.rootMark q12 q28))
                                                          have q446 := Tropic.Mag.plus _ _ _ _ q445 _ (@Tropic.Mag.weak q12 q57 q28 q13 q27 _ (Tropic.spot_intro q12 q57 26 q27 51 rfl rfl) _ _ (@Tropic.spot_intro q12 q57 27 _ 51 rfl rfl)
                                                            (@Tropic.Step.cost_lb q12 q27) (@Tropic.Step.cmp_z q12 q21 q27 q19 q199) (Tropic.Mag.twoMark q12 q28))
                                                          have q447 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q28 _ q58) _ q446
                                                          have q448 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q57 8 q19 51 rfl rfl) _ _ (Tropic.spot_intro q12 q57 26 q27 51 rfl rfl) q199 q22 _ q447
                                                            (@Tropic.checked q12 q57 _ 51 rfl rfl)
                                                          have q450 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q28 _ q58) _ (@Tropic.Mag.plus q12 q57 q28 _ (@Tropic.Mag.marked q12 q57 q28 q23 _
                                                            (@Tropic.spot_intro q12 q57 29 _ 51 rfl rfl) (@Tropic.Mag.leftMark q12 q28 q23 q24 (Tropic.Mag.leftMark _ _ _ _ q401))) _ (@Tropic.Mag.weak q12 q57 q28 q13 q23 _
                                                            (Tropic.spot_intro q12 q57 28 q23 51 rfl rfl) _ _ (@Tropic.spot_intro q12 q57 29 _ 51 rfl rfl) (Tropic.Step.cost_lb q12 q23) (Tropic.Step.cmp_z _ _ _ _ q206)
                                                            (Tropic.Mag.twoMark q12 q28)))
                                                          have q451 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q57 8 q19 51 rfl rfl) _ _ (Tropic.spot_intro q12 q57 28 q23 51 rfl rfl) q206 q22 _ q450
                                                            (@Tropic.checked q12 q57 _ 51 rfl rfl)
                                                          have q463 := fun (q461 : ¬Tropic.Good q12 true false q31) => Tropic.Op.scalePos _ _ _ _ q73 (Tropic.Step.sign_cover _ _ q461)
                                                          have q464 := Tropic.Lin.ofGood _ _ _ q32 _ _ _ (Tropic.spot_intro q12 q57 4 q31 51 rfl rfl) (Classical.byContradiction q463)
                                                          have q487 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q12 q57 _ (@Tropic.Lin.radd q12 q57 _ _ (@Tropic.spot_intro q12 q57 58 _ 51 rfl rfl) q38 _
                                                            (Tropic.spot_intro q12 q57 53 q38 51 rfl rfl) _ _ q411 (@Tropic.Op.subRow q12 _ q38))) 2
                                                          have q488 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q412 _ q487) _ (@Tropic.Lin.rzPlus q12 q57 _ (@Tropic.Lin.rzNeg q12 q57 _ q362) _ (@Tropic.Lin.radd q12 q57 q51 _
                                                            (Tropic.spot_intro q12 q57 60 q51 51 rfl rfl) _ _ q360 _ _ q411 (@Tropic.Op.subRow q12 _ _)))
                                                          have q491 := @Iff.mp _ (Tropic.Good q12 true true q50) (Tropic.Op.leSub q12 (HB.b (Slot.I s)) q24) (@And.left _ _ hs)
                                                          have q492 := Tropic.Lin.ofGood _ _ _ q51 _ _ _ (Tropic.spot_intro q12 q57 56 q50 51 rfl rfl) q491
                                                          have q493 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 51 58)) (@Tropic.Lin.ofGood q12 q57 _ q51 _ _ _ (@Tropic.spot_intro q12 q57 58 _ 51 rfl rfl)
                                                            (Classical.byContradiction q423)) 2
                                                          have q494 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 56))) q492 _ q493
                                                          have q514 := fun (q512 : ¬Tropic.Good q12 true false q19) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q512)
                                                          have q515 := Tropic.Lin.ofGood _ _ _ q52 _ _ _ (Tropic.spot_intro q12 q57 8 q19 51 rfl rfl) (Classical.byContradiction q514)
                                                          have q521 := fun (q519 : Tropic.Good q12 true true q52) => @Iff.mp (1 < q24) _ (Tropic.Op.ltNot q12 q19 q24) (@And.left _ _ (@Params.gaps_slotCap q2)) (@Iff.mpr _ _
                                                            (@Tropic.Op.leSub q12 q24 q19) q519)
                                                          have q523 := fun (q511 : ¬Tropic.Cmp q12 q13 q52 q24) => have q516 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q57 19 q24 51 rfl rfl) q511 :);
                                                            have q517 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 51 8)) q515 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 19))) q516 :); have q518 := (Tropic.Lin.plus _ _ _ _ _
                                                            (@Tropic.Lin.ofZero q12 q57 _ q52 _ (@Tropic.Lin.rzNeg q12 q57 _ q364)) _ q517 :);
                                                            (Tropic.Lin.finish q12 q57 true q52 true (Tropic.Pack.spot (Nat.pow 51 61)) (Tropic.spot_intro q12 q57 61 q52 51 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 61)) (Tropic.Pack.spot (Nat.pow 51 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 19))))) (Tropic.Pack.plus
                                                               (Tropic.Pack.spot (Nat.pow 51 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 19))))) q518 0 (@Tropic.checked q12 q57 _ 51 rfl rfl) q521 :)
                                                          have q527 := fun (q524 : Tropic.Good q12 false false q52) => have q525 := (@Iff.mpr _ (Tropic.Good q12 true true q52) (Tropic.Op.leSub q12 q24 q19)
                                                            (Tropic.Step.of_zero _ _ true q524) :); (@Iff.mp (1 < q24) _ (Tropic.Op.ltNot q12 q19 q24) (And.left (Params.gaps_slotCap q2)) q525 :)
                                                          have q528 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q57 61 q52 51 rfl rfl) _ _ (Tropic.spot_intro q12 q57 19 q24 51 rfl rfl) (Classical.byContradiction q523) q527
                                                            (Tropic.Mag.twoMark q12 q28)
                                                          have q625 := @Iff.mp (q6 ≤ q56) (Tropic.Good q12 true true (Tropic.Op.sub q12 q16 q56)) (Tropic.Op.leSub q12 q16 q56) (@And.right _ _ (@And.right _ _
                                                            (@Params.gapBill_fare q2 s p n m)))
                                                          have q626 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (@Tropic.spot_intro q12 q57 67 _ 51 rfl rfl) q625
                                                          have q630 := Tropic.Step.prod_sign q12 (hintCast q5) q7 q14 rfl false false (@And.left _ _ (@Params.gapBill_fare q2 s p n m)) (Classical.byContradiction q222)
                                                          have q631 := Tropic.Step.prod_sign q12 q14 q37 q16 (Tropic.Op.divRow q12 q14 q15) false false q630 (Classical.byContradiction q226)
                                                          have q639 := Tropic.checked q12 q57 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 8)))) (Tropic.Pack.plus
                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 8)) 4) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 10))
                                                            (Tropic.Pack.spot (Nat.pow 51 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 2)) (Tropic.Pack.spot (Nat.pow 51 12))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 51 9)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 6)) (Tropic.Pack.spot (Nat.pow 51 11))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 51 65)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 16)) 4) (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 51 17))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 17))))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 18))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 18)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 19))))
                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
                                                            (Tropic.Pack.spot (Nat.pow 51 16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 8)))) 4) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 19)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 51 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 2)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                            (Nat.pow 51 65)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 0))))))))) 51 rfl rfl
                                                          have q646 := Tropic.spot_intro q12 q57 1 (Slot.t s * q7) 51 rfl rfl
                                                          have q658 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q57 0 q16 51 rfl rfl) _ _ q646 _ _ (Tropic.spot_intro q12 q57 2 q8 51 rfl rfl) rfl
                                                          have q660 := Tropic.checked q12 q57 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 0)) (Tropic.Pack.spot (Nat.pow 51 1)))
                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 1)))))
                                                            (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 2))) 1))) 51 rfl rfl
                                                          have q662 := fun (q1 : ¬Scale.Mod q4 q9) => have q63 := (Tropic.Mag.plus _ _ _ _ q62 _ (@Tropic.Mag.ofUnit q12 q57 q29 _ (@Tropic.Mag.ofMul q12 q57 q8 _
                                                            (@Tropic.spot_intro q12 q57 2 q8 51 rfl rfl) q39 _ (@Tropic.spot_intro q12 q57 12 q39 51 rfl rfl) q9 _ (@Tropic.spot_intro q12 q57 9 q9 51 rfl rfl) (@Tropic.Op.divRow q12 q8 q38)
                                                            (@Tropic.Step.cmp_z q12 q23 q9 q19 q1))) :); have q93 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q59 _ q63) _ q92 :); have q120 := (fun
                                                            (q118 : Tropic.Good q12 false false q8) => have q119 := (Tropic.Step.prod_left q12 q8 q39 q9 (Tropic.Op.divRow q12 q8 q38) q118 :); (Tropic.Step.cmp_z q12 q23 q9 q19 q1 q119 :) :);
                                                            have q130 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 q57 q29 _ (@Tropic.Mag.ofMul q12 q57 q8 _ (Tropic.spot_intro q12 q57 2 q8 51 rfl rfl) q39 _
                                                            (Tropic.spot_intro q12 q57 12 q39 51 rfl rfl) q9 _ (Tropic.spot_intro q12 q57 9 q9 51 rfl rfl) (Tropic.Op.divRow q12 q8 q38) (@Tropic.Step.cmp_z q12 q23 q9 q19 q1))) _
                                                            (@Tropic.Mag.plus q12 q57 q29 _ (@Tropic.Mag.times q12 q57 q29 _ q96 2) _ (@Tropic.Mag.times q12 q57 q29 _ q98 2)) :); have q344 := (Tropic.Mag.plus _ _ _ _
                                                            (@Tropic.Mag.ofUnit q12 q57 q29 _ (@Tropic.Mag.ofMul q12 q57 q8 _ (Tropic.spot_intro q12 q57 2 q8 51 rfl rfl) q39 _ (Tropic.spot_intro q12 q57 12 q39 51 rfl rfl) q9 _
                                                            (Tropic.spot_intro q12 q57 9 q9 51 rfl rfl) (Tropic.Op.divRow q12 q8 q38) (@Tropic.Step.cmp_z q12 q23 q9 q19 q1))) _ (Tropic.Mag.times _ _ _ _ q96 2) :);
                                                            have q350 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 q57 q29 _ (@Tropic.Mag.ofMul q12 q57 q8 _ (Tropic.spot_intro q12 q57 2 q8 51 rfl rfl) q39 _
                                                            (Tropic.spot_intro q12 q57 12 q39 51 rfl rfl) q9 _ (Tropic.spot_intro q12 q57 9 q9 51 rfl rfl) (Tropic.Op.divRow q12 q8 q38) (@Tropic.Step.cmp_z q12 q23 q9 q19 q1))) _ q87 :);
                                                            have q351 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q57 q29 _ q59 _ q62) _ q350 :); have q379 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 q57 q23 _
                                                            (@Tropic.Mag.ofMul q12 q57 q8 _ (Tropic.spot_intro q12 q57 2 q8 51 rfl rfl) q39 _ (Tropic.spot_intro q12 q57 12 q39 51 rfl rfl) q9 _ (Tropic.spot_intro q12 q57 9 q9 51 rfl rfl)
                                                            (Tropic.Op.divRow q12 q8 q38) (@Tropic.Step.cmp_z q12 q23 q9 q19 q1))) _ (@Tropic.Mag.plus q12 q57 q23 _ (@Tropic.Mag.ofUnit q12 q57 q23 _ (Tropic.Mag.negUnit _ _ _ q86)) _
                                                            (@Tropic.Mag.strong q12 q57 q23 _ _ _ (@Tropic.spot_intro q12 q57 17 _ 51 rfl rfl) q15 _ (Tropic.spot_intro q12 q57 10 q15 51 rfl rfl) q60 q90)) :);
                                                            have q380 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q370 _ q378) _ q379 :); have q400 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 q57 q28 _
                                                            (Tropic.Mag.negUnit _ _ _ q61)) _ (@Tropic.Mag.ofUnit q12 q57 q28 _ (@Tropic.Mag.ofMul q12 q57 q8 _ (Tropic.spot_intro q12 q57 2 q8 51 rfl rfl) q39 _
                                                            (Tropic.spot_intro q12 q57 12 q39 51 rfl rfl) q9 _ (Tropic.spot_intro q12 q57 9 q9 51 rfl rfl) (Tropic.Op.divRow q12 q8 q38) (@Tropic.Step.cmp_z q12 q23 q9 q19 q1))) :);
                                                            have q406 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q399 _ q400) _ q405 :); have q619 := (fun (q129 : Tropic.Cmp q12 q13 q8 q36) =>
                                                            have q155 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q57 2 q8 51 rfl rfl) _ _ (Tropic.spot_intro q12 q57 7 q36 51 rfl rfl) q129 q120 (Tropic.Mag.twoMark q12 q29) :);
                                                            have q241 := (fun (q139 : Tropic.Promo q12 true q36 q42) => have q143 := (fun (q140 : Tropic.Good q12 false false q41) => have q141 := (Tropic.Step.prod_left q12 q41 q37 q42
                                                            (Tropic.Op.divRow q12 q41 q15) q140 :); (Tropic.Step.cmp_link _ q13 _ _ (Tropic.Step.promo_cmp _ _ _ _ q139) (Tropic.Step.cmp_link _ _ _ _ q129 q120) q141 :) :);
                                                            have q144 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q12 q57 13 q40 51 rfl rfl) _ _ (Tropic.spot_intro q12 q57 6 q7 51 rfl rfl) _ _
                                                            (Tropic.spot_intro q12 q57 14 q41 51 rfl rfl) rfl q143 :); have q145 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q29 _ q144) _ (@Tropic.Mag.ofUnit q12 q57 q29 _
                                                            (@Tropic.Mag.ofMul q12 q57 q41 _ (Tropic.spot_intro q12 q57 14 q41 51 rfl rfl) q37 _ (Tropic.spot_intro q12 q57 11 q37 51 rfl rfl) q42 _
                                                            (Tropic.spot_intro q12 q57 15 q42 51 rfl rfl) (Tropic.Op.divRow q12 q41 q15) (@Tropic.Step.cmp_link q12 q13 q36 q42 (Tropic.Step.promo_cmp _ _ _ _ q139)
                                                            (Tropic.Step.cmp_link _ _ _ _ q129 q120)))) :); have q146 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 q57 q29 _ (@Tropic.Mag.ofMul q12 q57 q8 _
                                                            (Tropic.spot_intro q12 q57 2 q8 51 rfl rfl) q39 _ (Tropic.spot_intro q12 q57 12 q39 51 rfl rfl) q9 _ (Tropic.spot_intro q12 q57 9 q9 51 rfl rfl) (Tropic.Op.divRow q12 q8 q38)
                                                            (@Tropic.Step.cmp_z q12 q23 q9 q19 q1))) _ q145 :); have q147 := (Tropic.Mag.plus _ _ _ _ q146 _ (@Tropic.Mag.plus q12 q57 q29 _ (@Tropic.Mag.times q12 q57 q29 _ q96 2) _
                                                            (@Tropic.Mag.plus q12 q57 q29 _ (@Tropic.Mag.times q12 q57 q29 _ q98 2) _ q100)) :); have q151 := (fun (q148 : Tropic.Good q12 false false q40) =>
                                                            have q149 := (Tropic.Step.prod_left q12 q41 q37 q42 (Tropic.Op.divRow q12 q41 q15) (Tropic.Step.prod_left q12 q40 q7 q41 rfl q148) :); (Tropic.Step.cmp_link _ q13 _ _
                                                            (Tropic.Step.promo_cmp _ _ _ _ q139) (Tropic.Step.cmp_link _ _ _ _ q129 q120) q149 :) :); have q152 := (Tropic.Step.prod_nz q12 q40 q37 q43
                                                            (Tropic.Op.divRow q12 q40 q15) q151 q82 :); have q153 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q12 q57 13 q40 51 rfl rfl) _ _
                                                            (Tropic.spot_intro q12 q57 11 q37 51 rfl rfl) _ _ (Tropic.spot_intro q12 q57 20 q43 51 rfl rfl) (Tropic.Op.divRow q12 q40 q15) q152 :); have q154 := (Tropic.Mag.ofUnit _ _ q29 _
                                                            (Tropic.Mag.negUnit _ _ _ q153) :); have q171 := (Tropic.Mag.plus _ _ _ _ q154 _ (Tropic.Mag.plus _ _ _ _ q155 _ q170) :); have q172 := (Tropic.Mag.weak _ _ _ q13 _ _
                                                            (Tropic.spot_intro q12 q57 7 q36 51 rfl rfl) _ _ (Tropic.spot_intro q12 q57 15 q42 51 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q139) (Tropic.Step.cmp_link _ _ _ _ q129 q120)
                                                            (Tropic.Mag.twoMark q12 q29) :); have q177 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 q57 q29 _ (@Tropic.Mag.ofMul q12 q57 q8 _
                                                            (Tropic.spot_intro q12 q57 2 q8 51 rfl rfl) q39 _ (Tropic.spot_intro q12 q57 12 q39 51 rfl rfl) q9 _ (Tropic.spot_intro q12 q57 9 q9 51 rfl rfl) (Tropic.Op.divRow q12 q8 q38)
                                                            (@Tropic.Step.cmp_z q12 q23 q9 q19 q1))) _ (Tropic.Mag.ofUnit _ _ q29 _ q144) :); have q178 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q57 q29 _ q59 _ q62) _ q177 :);
                                                            have q179 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 q57 q29 _ (@Tropic.Mag.ofMul q12 q57 q41 _ (Tropic.spot_intro q12 q57 14 q41 51 rfl rfl) q37 _
                                                            (Tropic.spot_intro q12 q57 11 q37 51 rfl rfl) q42 _ (Tropic.spot_intro q12 q57 15 q42 51 rfl rfl) (Tropic.Op.divRow q12 q41 q15) (@Tropic.Step.cmp_link q12 q13 q36 q42
                                                            (Tropic.Step.promo_cmp _ _ _ _ q139) (Tropic.Step.cmp_link _ _ _ _ q129 q120)))) _ q87 :); have q180 := (Tropic.Mag.plus _ _ _ _ q179 _
                                                            (@Tropic.Mag.plus q12 q57 q29 _ q91 _ q96) :); have q181 := (Tropic.Mag.plus _ _ _ _ q154 _ (@Tropic.Mag.times q12 q57 q29 _ (@Tropic.Mag.strong q12 q57 q29 _ q19 _
                                                            (Tropic.spot_intro q12 q57 8 q19 51 rfl rfl) _ _ (@Tropic.spot_intro q12 q57 16 _ 51 rfl rfl) q85 q22) 4) :); have q182 := (Tropic.Mag.plus _ _ _ _
                                                            (Tropic.Mag.plus _ _ _ _ q98 _ q100) _ q181 :); have q212 := (fun (q176 : Tropic.Cmp q12 q13 q43 q37) => have q183 := (Tropic.Mag.plus _ _ _ _ q182 _
                                                            (@Tropic.Mag.plus q12 q57 q29 _ (@Tropic.Mag.plus q12 q57 q29 _ q155 _ q116) _ (@Tropic.Mag.plus q12 q57 q29 _ q172 _ (@Tropic.Mag.weak q12 q57 q29 q13 q43 _
                                                            (Tropic.spot_intro q12 q57 20 q43 51 rfl rfl) q37 _ (Tropic.spot_intro q12 q57 11 q37 51 rfl rfl) q176 q152 (Tropic.Mag.twoMark q12 q29)))) :);
                                                            have q184 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q178 _ q180) _ q183 :); have q185 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                            (Tropic.spot_intro q12 q57 8 q19 51 rfl rfl) _ _ (Tropic.spot_intro q12 q57 9 q9 51 rfl rfl) q1 q22 _ q184 (@Tropic.checked q12 q57 _ 51 rfl rfl) :);
                                                            have q195 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q185 q191) q194 :); have q204 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q195 q197) q203 :);
                                                            have q211 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q204 q209) q210 :); (Tropic.Mag.finish _ _ q211 :) :); have q213 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                            (Tropic.spot_intro q12 q57 11 q37 51 rfl rfl) q212 :); have q214 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q43 _ q175) (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 51 11))) q213 :); have q228 := (fun (q219 : ¬Tropic.Good q12 true false q40) => have q223 := (Tropic.Step.prod_sign q12 q40 q7 q41 rfl true false
                                                            (Tropic.Step.sign_cover _ _ q219) (Classical.byContradiction q222) :); have q227 := (Tropic.Step.prod_sign q12 q41 q37 q42 (Tropic.Op.divRow q12 q41 q15) true false q223
                                                            (Classical.byContradiction q226) :); (Tropic.Step.promo_sign _ _ _ _ q139 q227 :) :); have q229 := (Tropic.Step.prod_sign q12 q40 q37 q43 (Tropic.Op.divRow q12 q40 q15) false false
                                                            (Classical.byContradiction q228) (Classical.byContradiction q226) :); have q231 := (fun (q218 : Tropic.Good q12 true true q43) => Tropic.Step.prod_nz q12 q40 q37 q43
                                                            (Tropic.Op.divRow q12 q40 q15) q151 q82 (Tropic.Step.sign_zero _ _ q229 q218) :); have q233 := (fun (q173 : ¬Tropic.Cmp q12 q13 q43 (Slot.t s)) =>
                                                            have q217 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 32))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q156 q173) (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 51 34))) (Tropic.Lin.ofGood _ _ _ q43 _ _ _ q215 q216) :); (Tropic.Lin.finish q12 q57 true q43 true (Tropic.Pack.spot (Nat.pow 51 20))
                                                            (Tropic.spot_intro q12 q57 20 q43 51 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                            (Nat.pow 51 31)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 11)) 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                            (Nat.pow 51 32)) (Tropic.Pack.spot (Nat.pow 51 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 33)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 34))
                                                            (Tropic.Pack.spot (Nat.pow 51 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 20)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 11)))) (Tropic.Pack.plus
                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 34))))) (Tropic.Lin.plus _ _ _ _ _ q214 _ q217) 0
                                                            (@Tropic.checked q12 q57 _ 51 rfl rfl) q231 :) :); have q234 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q57 20 q43 51 rfl rfl) _ _ q156
                                                            (Classical.byContradiction q233) q152 (Tropic.Mag.twoMark q12 q29) :); have q235 := (Tropic.Mag.plus _ _ _ _ q116 _ (Tropic.Mag.plus _ _ _ _ q172 _ q234) :);
                                                            have q236 := (Tropic.Mag.plus _ _ _ _ q147 _ (Tropic.Mag.plus _ _ _ _ q171 _ q235) :); have q237 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                            (Tropic.spot_intro q12 q57 8 q19 51 rfl rfl) _ _ (Tropic.spot_intro q12 q57 9 q9 51 rfl rfl) q1 q22 _ q236 (@Tropic.checked q12 q57 _ 51 rfl rfl) :);
                                                            have q238 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q237 q191) q194 :); have q239 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q238 q197) q203 :);
                                                            have q240 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q239 q209) (@Tropic.Mag.forceOut q12 q57 q29 q17 q19 _ (Tropic.spot_intro q12 q57 8 q19 51 rfl rfl) q24 _
                                                            (Tropic.spot_intro q12 q57 19 q24 51 rfl rfl) q97 q22 _ (@Tropic.Mag.plus q12 q57 q29 _ (Tropic.Mag.ofUnit _ _ q29 _ q58) _ (@Tropic.Mag.plus q12 q57 q29 _ q96 _ q98))
                                                            (@Tropic.checked q12 q57 _ 51 rfl rfl)) :); (Tropic.Mag.finish _ _ q240 :) :); have q242 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                            (Tropic.spot_intro q12 q57 15 q42 51 rfl rfl) q241 :); have q268 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q57 2 q8 51 rfl rfl) _ _
                                                            (Tropic.spot_intro q12 q57 7 q36 51 rfl rfl) q129 q120 (Tropic.Mag.twoMark q12 q249) :); have q288 := (fun (q243 : Tropic.Promo q12 true q36 (q44 * q7 / q15)) => have q246 := (fun
                                                            (q244 : Tropic.Good q12 false false q44) => Tropic.Step.cmp_link _ q13 _ _ (@Tropic.Step.promo_cmp q12 q36 _ _ q243) (Tropic.Step.cmp_link _ _ _ _ q129 q120)
                                                            (@Tropic.Step.prod_left q12 _ q37 _ (@Tropic.Op.divRow q12 _ q15) (@Tropic.Step.prod_left q12 q44 q7 _ rfl q244)) :); have q247 := (Tropic.Step.prod_nz q12 q44 q37 (q44 / q15)
                                                            (Tropic.Op.divRow q12 q44 q15) q246 q82 :); have q248 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q12 q57 36 q44 51 rfl rfl) _ _
                                                            (Tropic.spot_intro q12 q57 11 q37 51 rfl rfl) _ _ (@Tropic.spot_intro q12 q57 37 _ 51 rfl rfl) (Tropic.Op.divRow q12 q44 q15) q247 :); have q250 := (Tropic.Mag.ofUnit _ _ q249 _
                                                            (Tropic.Mag.negUnit _ _ _ q248) :); have q251 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 q57 _ _ (@Tropic.Mag.ofMul q12 q57 q8 _
                                                            (Tropic.spot_intro q12 q57 2 q8 51 rfl rfl) q39 _ (Tropic.spot_intro q12 q57 12 q39 51 rfl rfl) q9 _ (Tropic.spot_intro q12 q57 9 q9 51 rfl rfl) (Tropic.Op.divRow q12 q8 q38)
                                                            (@Tropic.Step.cmp_z q12 q23 q9 q19 q1))) _ q250 :); have q252 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 q57 _ _ (@Tropic.Mag.negUnit q12 q57 _ q58)) _ q251 :);
                                                            have q255 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q12 q57 37 _ 51 rfl rfl) _ _ (Tropic.spot_intro q12 q57 8 q19 51 rfl rfl) hm q247
                                                            (Tropic.Mag.rightMark _ _ _ _ q254) :); have q259 := (fun (q257 : Tropic.Good q12 false false (q44 * q7)) => Tropic.Step.cmp_link _ q13 _ _
                                                            (@Tropic.Step.promo_cmp q12 q36 _ _ q243) (Tropic.Step.cmp_link _ _ _ _ q129 q120) (@Tropic.Step.prod_left q12 _ q37 _ (@Tropic.Op.divRow q12 _ q15) q257) :);
                                                            have q260 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q12 q57 36 q44 51 rfl rfl) _ _ (Tropic.spot_intro q12 q57 6 q7 51 rfl rfl) _ _ q256 rfl q259 :);
                                                            have q261 := (Tropic.Mag.ofUnit _ _ q249 _ (@Tropic.Mag.ofMul q12 q57 _ _ q256 q37 _ (Tropic.spot_intro q12 q57 11 q37 51 rfl rfl) _ _ (@Tropic.spot_intro q12 q57 39 _ 51 rfl rfl)
                                                            (@Tropic.Op.divRow q12 _ q15) (@Tropic.Step.cmp_link q12 q13 q36 _ (@Tropic.Step.promo_cmp q12 q36 _ _ q243) (Tropic.Step.cmp_link _ _ _ _ q129 q120))) :);
                                                            have q262 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q249 _ q260) _ q261 :); have q263 := (Tropic.Mag.plus _ _ _ _ q252 _ (Tropic.Mag.plus _ _ _ _ q255 _ q262) :);
                                                            have q269 := (Tropic.Mag.plus _ _ _ _ q268 _ (@Tropic.Mag.plus q12 q57 q249 _ (@Tropic.Mag.weak q12 q57 q249 q13 q39 _ (Tropic.spot_intro q12 q57 12 q39 51 rfl rfl) q24 _
                                                            (Tropic.spot_intro q12 q57 19 q24 51 rfl rfl) (Classical.byContradiction q112) q115 (Tropic.Mag.twoMark q12 q249)) _ (@Tropic.Mag.weak q12 q57 q249 q13 q36 _
                                                            (Tropic.spot_intro q12 q57 7 q36 51 rfl rfl) _ _ (@Tropic.spot_intro q12 q57 39 _ 51 rfl rfl) (@Tropic.Step.promo_cmp q12 q36 _ _ q243) (Tropic.Step.cmp_link _ _ _ _ q129 q120)
                                                            (Tropic.Mag.twoMark q12 q249))) :); have q270 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q265 _ q267) _ q269 :); have q271 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                            (Tropic.spot_intro q12 q57 8 q19 51 rfl rfl) _ _ (Tropic.spot_intro q12 q57 9 q9 51 rfl rfl) q1 q22 _ (Tropic.Mag.plus _ _ _ _ q263 _ q270)
                                                            (@Tropic.checked q12 q57 _ 51 rfl rfl) :); have q276 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q271 q273) q275 :); have q283 := (Tropic.Mag.joinOut _ _ _ _
                                                            (Tropic.Mag.joinOut _ _ _ _ q276 q278) q282 :); have q287 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q283 q285) q286 :); (Tropic.Mag.finish _ _ q287 :) :);
                                                            have q289 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q12 q57 39 _ 51 rfl rfl) q288 :); have q290 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 51 15))) q242 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 39))) q289 :); have q315 := (fun (q291 : Tropic.Promo q12 false q36 (q45 * q7 / q15)) => have q295 := (fun
                                                            (q293 : Tropic.Good q12 false false q45) => Tropic.Step.cmp_link _ q13 _ _ (@Tropic.Step.promo_cmp q12 q36 _ _ q291) (Tropic.Step.cmp_link _ _ _ _ q129 q120)
                                                            (@Tropic.Step.prod_left q12 _ q37 _ (@Tropic.Op.divRow q12 _ q15) (@Tropic.Step.prod_left q12 q45 q7 _ rfl q293)) :); have q296 := (Tropic.Step.prod_nz q12 q45 q37 (q45 / q15)
                                                            (Tropic.Op.divRow q12 q45 q15) q295 q82 :); have q297 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q12 q57 40 q45 51 rfl rfl) _ _
                                                            (Tropic.spot_intro q12 q57 11 q37 51 rfl rfl) _ _ (@Tropic.spot_intro q12 q57 41 _ 51 rfl rfl) (Tropic.Op.divRow q12 q45 q15) q296 :); have q298 := (Tropic.Mag.ofUnit _ _ q249 _
                                                            (Tropic.Mag.negUnit _ _ _ q297) :); have q299 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 q57 q249 _ (@Tropic.Mag.ofMul q12 q57 q8 _
                                                            (Tropic.spot_intro q12 q57 2 q8 51 rfl rfl) q39 _ (Tropic.spot_intro q12 q57 12 q39 51 rfl rfl) q9 _ (Tropic.spot_intro q12 q57 9 q9 51 rfl rfl) (Tropic.Op.divRow q12 q8 q38)
                                                            (@Tropic.Step.cmp_z q12 q23 q9 q19 q1))) _ q298 :); have q303 := (fun (q301 : Tropic.Good q12 false false (q45 * q7)) => Tropic.Step.cmp_link _ q13 _ _
                                                            (@Tropic.Step.promo_cmp q12 q36 _ _ q291) (Tropic.Step.cmp_link _ _ _ _ q129 q120) (@Tropic.Step.prod_left q12 _ q37 _ (@Tropic.Op.divRow q12 _ q15) q301) :);
                                                            have q304 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q12 q57 40 q45 51 rfl rfl) _ _ (Tropic.spot_intro q12 q57 6 q7 51 rfl rfl) _ _ q300 rfl q303 :);
                                                            have q305 := (Tropic.Mag.ofUnit _ _ q249 _ (@Tropic.Mag.ofMul q12 q57 _ _ q300 q37 _ (Tropic.spot_intro q12 q57 11 q37 51 rfl rfl) _ _ (@Tropic.spot_intro q12 q57 43 _ 51 rfl rfl)
                                                            (@Tropic.Op.divRow q12 _ q15) (@Tropic.Step.cmp_link q12 q13 q36 _ (@Tropic.Step.promo_cmp q12 q36 _ _ q291) (Tropic.Step.cmp_link _ _ _ _ q129 q120))) :);
                                                            have q306 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q249 _ q304) _ q305 :); have q307 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q12 q57 q249 q26 _ _
                                                            (@Tropic.spot_intro q12 q57 41 _ 51 rfl rfl) q19 _ (Tropic.spot_intro q12 q57 8 q19 51 rfl rfl) hn q296 (Tropic.Mag.rightMark _ _ _ _ q254)) _ q306 :);
                                                            have q308 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q292 _ q299) _ q307 :); have q309 := (Tropic.Mag.plus _ _ _ _ q268 _ (@Tropic.Mag.plus q12 q57 q249 _
                                                            (@Tropic.Mag.weak q12 q57 q249 q13 q39 _ (Tropic.spot_intro q12 q57 12 q39 51 rfl rfl) q24 _ (Tropic.spot_intro q12 q57 19 q24 51 rfl rfl) (Classical.byContradiction q112) q115
                                                            (Tropic.Mag.twoMark q12 q249)) _ (@Tropic.Mag.weak q12 q57 q249 q13 q36 _ (Tropic.spot_intro q12 q57 7 q36 51 rfl rfl) _ _ (@Tropic.spot_intro q12 q57 43 _ 51 rfl rfl)
                                                            (@Tropic.Step.promo_cmp q12 q36 _ _ q291) (Tropic.Step.cmp_link _ _ _ _ q129 q120) (Tropic.Mag.twoMark q12 q249))) :); have q310 := (Tropic.Mag.plus _ _ _ _
                                                            (Tropic.Mag.plus _ _ _ _ q265 _ q267) _ q309 :); have q311 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q57 8 q19 51 rfl rfl) _ _
                                                            (Tropic.spot_intro q12 q57 9 q9 51 rfl rfl) q1 q22 _ (Tropic.Mag.plus _ _ _ _ q308 _ q310) (@Tropic.checked q12 q57 _ 51 rfl rfl) :); have q312 := (Tropic.Mag.joinOut _ _ _ _
                                                            (Tropic.Mag.joinOut _ _ _ _ q311 q273) q275 :); have q313 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q312 q278) q282 :); have q314 := (Tropic.Mag.joinOut _ _ _ _
                                                            (Tropic.Mag.joinOut _ _ _ _ q313 q285) q286 :); (Tropic.Mag.finish _ _ q314 :) :); have q316 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                            (@Tropic.spot_intro q12 q57 43 _ 51 rfl rfl) q315 :); have q319 := (fun (q317 : ¬Tropic.Good q12 false false (Tropic.Op.sub q12 q34 q33)) => Tropic.Step.cmp_link _ _ _ _ q129 q120
                                                            (Tropic.Op.maxComp q12 q33 q35 q317) :); have q320 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q319) :); have q321 := (Tropic.Lin.ofGood _ _ _ q36 _ _ _
                                                            (@Tropic.spot_intro q12 q57 48 _ 51 rfl rfl) q320 :); have q322 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 51 43)) q316 (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 51 48))) q321 :); have q329 := (fun (q327 : Tropic.Good q12 true true q36) => have q328 := (Tropic.Step.sign_zero _ q36 (Tropic.Op.maxY q12 q33 q35) q327 :);
                                                            (Tropic.Step.cmp_link _ _ _ _ q129 q120 q328 :) :); have q331 := (fun (q131 : ¬Tropic.Promo q12 true q36 (q46 * q49)) => have q325 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                            (Tropic.Pack.spot (Nat.pow 51 52))) (@Tropic.Lin.ofNotPromo q12 q57 q36 _ _ _ (@Tropic.spot_intro q12 q57 52 _ 51 rfl rfl) q131) (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 51 51))) (Tropic.Lin.ofGood _ _ _ q36 _ _ _ q323 q324) :); have q326 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q138 _ q290) _
                                                            (Tropic.Lin.plus _ _ _ _ _ q322 _ q325) :); (Tropic.Lin.finish q12 q57 true q36 true (Tropic.Pack.spot (Nat.pow 51 7)) (Tropic.spot_intro q12 q57 7 q36 51 rfl rfl)
                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 15)) (Tropic.Pack.spot
                                                            (Nat.pow 51 44))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 45)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 45)) (Tropic.Pack.spot
                                                            (Nat.pow 51 39))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 46)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 47)) (Tropic.Pack.spot
                                                            (Nat.pow 51 43))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 46))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 48))
                                                            (Tropic.Pack.spot (Nat.pow 51 47))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 49)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                            (Nat.pow 51 7)) (Tropic.Pack.spot (Nat.pow 51 50))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 49))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 51))
                                                            (Tropic.Pack.spot (Nat.pow 51 52))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 44))))))) (Tropic.Pack.spot (Nat.pow 51 50))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                            (Tropic.Pack.spot (Nat.pow 51 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 39))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 43)) (Tropic.Pack.swap
                                                            (Tropic.Pack.spot (Nat.pow 51 48)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 52))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 51)))))) q326 0
                                                            (@Tropic.checked q12 q57 _ 51 rfl rfl) q329 :) :); have q332 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q331) :);
                                                            have q333 := (Tropic.Step.cmp_link _ q13 _ _ q332 (Tropic.Step.cmp_link _ _ _ _ q129 q120) :); have q334 := (Tropic.Mag.ofMul _ _ _ _
                                                            (Tropic.spot_intro q12 q57 54 q46 51 rfl rfl) _ _ (Tropic.spot_intro q12 q57 55 q49 51 rfl rfl) _ _ (@Tropic.spot_intro q12 q57 52 _ 51 rfl rfl) rfl q333 :);
                                                            have q345 := (Tropic.Mag.plus _ _ _ _ q344 _ (@Tropic.Mag.plus q12 q57 q29 _ (@Tropic.Mag.times q12 q57 q29 _ q98 2) _ (@Tropic.Mag.plus q12 q57 q29 _ q100 _
                                                            (Tropic.Mag.ofUnit _ _ q29 _ q334))) :); have q352 := (Tropic.Mag.plus _ _ _ _ q351 _ (@Tropic.Mag.plus q12 q57 q29 _ (@Tropic.Mag.plus q12 q57 q29 _ q91 _ q96) _
                                                            (@Tropic.Mag.plus q12 q57 q29 _ q98 _ (Tropic.Mag.ofUnit _ _ q29 _ q334))) :); have q381 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q57 2 q8 51 rfl rfl) _ _
                                                            (Tropic.spot_intro q12 q57 7 q36 51 rfl rfl) q129 q120 (Tropic.Mag.twoMark q12 q23) :); have q382 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q12 q57 q23 _
                                                            (@Tropic.Mag.strong q12 q57 q23 _ q19 _ (Tropic.spot_intro q12 q57 8 q19 51 rfl rfl) _ _ (@Tropic.spot_intro q12 q57 16 _ 51 rfl rfl) q85 q22) 4) _ q381 :);
                                                            have q383 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 q57 q23 _ q334) _ q382 :); have q386 := (fun (q384 : Tropic.Good q12 false false q46) =>
                                                            Tropic.Step.cmp_link _ q13 _ _ q332 (Tropic.Step.cmp_link _ _ _ _ q129 q120) (@Tropic.Step.prod_left q12 q46 q49 _ rfl q384) :); have q390 := (fun
                                                            (q388 : Tropic.Good q12 false false q49) => Tropic.Step.cmp_link _ q13 _ _ q332 (Tropic.Step.cmp_link _ _ _ _ q129 q120) (@Tropic.Step.prod_right q12 q46 q49 _ rfl q388) :);
                                                            have q407 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 q57 q28 _ q334) _ (@Tropic.Mag.times q12 q57 q28 _ (@Tropic.Mag.strong q12 q57 q28 _ q19 _
                                                            (Tropic.spot_intro q12 q57 8 q19 51 rfl rfl) _ _ (@Tropic.spot_intro q12 q57 16 _ 51 rfl rfl) q85 q22) 4) :); have q408 := (Tropic.Mag.plus _ _ _ _ q407 _
                                                            (@Tropic.Mag.plus q12 q57 q28 _ (@Tropic.Mag.weak q12 q57 q28 q13 q8 _ (Tropic.spot_intro q12 q57 2 q8 51 rfl rfl) q36 _ (Tropic.spot_intro q12 q57 7 q36 51 rfl rfl) q129 q120
                                                            (@Tropic.Mag.twoMark q12 q28)) _ (@Tropic.Mag.weak q12 q57 q28 q13 q39 _ (Tropic.spot_intro q12 q57 12 q39 51 rfl rfl) q24 _ (Tropic.spot_intro q12 q57 19 q24 51 rfl rfl)
                                                            (Classical.byContradiction q112) q115 (@Tropic.Mag.twoMark q12 q28))) :); have q456 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q29 _ q334) _
                                                            (@Tropic.Mag.times q12 q57 q29 _ (@Tropic.Mag.strong q12 q57 q29 _ q19 _ (Tropic.spot_intro q12 q57 8 q19 51 rfl rfl) _ _
                                                            (@Tropic.spot_intro q12 q57 16 _ 51 rfl rfl) q85 q22) 4) :); have q457 := (Tropic.Mag.plus _ _ _ _ q456 _ (@Tropic.Mag.plus q12 q57 q29 _ q155 _ q116) :); have q570 := (fun
                                                            (q349 : Tropic.Cmp q12 q13 q46 q37) => have q387 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q57 54 q46 51 rfl rfl) _ _
                                                            (Tropic.spot_intro q12 q57 11 q37 51 rfl rfl) q349 q386 (Tropic.Mag.twoMark q12 q23) :); have q395 := (fun (q369 : Tropic.Cmp q12 q13 q49 q38) =>
                                                            have q391 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q57 55 q49 51 rfl rfl) _ _ (Tropic.spot_intro q12 q57 53 q38 51 rfl rfl) q369 q390 (Tropic.Mag.twoMark q12 q23) :);
                                                            have q392 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q12 q57 q23 q13 q36 _ (Tropic.spot_intro q12 q57 7 q36 51 rfl rfl) _ _ (@Tropic.spot_intro q12 q57 52 _ 51 rfl rfl) q332
                                                            (Tropic.Step.cmp_link _ _ _ _ q129 q120) (Tropic.Mag.twoMark q12 q23)) _ (Tropic.Mag.plus _ _ _ _ q387 _ q391) :); have q393 := (Tropic.Mag.plus _ _ _ _ q380 _
                                                            (Tropic.Mag.plus _ _ _ _ q383 _ q392) :); have q394 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q57 8 q19 51 rfl rfl) _ _
                                                            (Tropic.spot_intro q12 q57 9 q9 51 rfl rfl) q1 q22 _ q393 (@Tropic.checked q12 q57 _ 51 rfl rfl) :); (Tropic.Mag.finish _ _ q394 :) :);
                                                            have q396 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q12 q57 53 q38 51 rfl rfl) q395 :); have q397 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot
                                                            (Nat.pow 51 53)) q396 2 :); have q453 := (fun (q398 : Tropic.Cmp q12 q13 q49 q50) => have q409 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q57 55 q49 51 rfl rfl) _ _
                                                            (Tropic.spot_intro q12 q57 56 q50 51 rfl rfl) q398 q390 (Tropic.Mag.twoMark q12 q28) :); have q428 := (fun (q426 : Tropic.Good q12 true false q50) =>
                                                            have q427 := (Tropic.Step.sign_zero _ _ q426 (@Iff.mp _ _ (@Tropic.Op.leSub q12 _ q24) (@And.left _ _ hs)) :); (Tropic.Step.cmp_link _ _ _ _ q398 q390 q427 :) :); have q430 := (fun
                                                            (q410 : ¬Tropic.Cmp q12 q13 q50 q24) => have q420 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q57 19 q24 51 rfl rfl) q410 :);
                                                            have q425 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 19))) q420 (Tropic.Pack.spot (Nat.pow 51 58)) q424 :);
                                                            (Tropic.Lin.finish q12 q57 true q50 false (Tropic.Pack.spot (Nat.pow 51 56)) (Tropic.spot_intro q12 q57 56 q50 51 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 56)) (Tropic.Pack.spot (Nat.pow 51 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 57)))) (Tropic.Pack.swap
                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 58)) (Tropic.Pack.spot (Nat.pow 51 53))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 57))))))
                                                            (Tropic.Pack.spot (Nat.pow 51 53))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 19))) (Tropic.Pack.spot (Nat.pow 51 58))))
                                                            (Tropic.Lin.plus _ _ _ _ _ q419 _ q425) 0 (@Tropic.checked q12 q57 _ 51 rfl rfl) q428 :) :); have q431 := (Tropic.Mag.weak _ _ _ _ _ _
                                                            (Tropic.spot_intro q12 q57 56 q50 51 rfl rfl) _ _ (Tropic.spot_intro q12 q57 19 q24 51 rfl rfl) (Classical.byContradiction q430) (Tropic.Step.cmp_link _ _ _ _ q398 q390)
                                                            (Tropic.Mag.twoMark q12 q28) :); have q432 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q57 q28 _ (@Tropic.Mag.weak q12 q57 q28 q13 q36 _
                                                            (Tropic.spot_intro q12 q57 7 q36 51 rfl rfl) _ _ (@Tropic.spot_intro q12 q57 52 _ 51 rfl rfl) q332 (Tropic.Step.cmp_link _ _ _ _ q129 q120) (@Tropic.Mag.twoMark q12 q28)) _
                                                            (@Tropic.Mag.weak q12 q57 q28 q13 q46 _ (Tropic.spot_intro q12 q57 54 q46 51 rfl rfl) q37 _ (Tropic.spot_intro q12 q57 11 q37 51 rfl rfl) q349 q386
                                                            (@Tropic.Mag.twoMark q12 q28))) _ (Tropic.Mag.plus _ _ _ _ q409 _ q431) :); have q433 := (Tropic.Mag.plus _ _ _ _ q406 _ (Tropic.Mag.plus _ _ _ _ q408 _ q432) :);
                                                            have q434 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q57 8 q19 51 rfl rfl) _ _ (Tropic.spot_intro q12 q57 9 q9 51 rfl rfl) q1 q22 _ q433
                                                            (@Tropic.checked q12 q57 _ 51 rfl rfl) :); have q442 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q434 q436) q441 :); have q449 := (Tropic.Mag.joinOut _ _ _ _
                                                            (Tropic.Mag.joinOut _ _ _ _ q442 q444) q448 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q449 q451) :) :); have q454 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                            (Tropic.spot_intro q12 q57 56 q50 51 rfl rfl) q453 :); have q479 := (fun (q455 : Tropic.Cmp q12 q13 q49 q32) => have q458 := (Tropic.Mag.weak _ _ _ _ _ _
                                                            (Tropic.spot_intro q12 q57 55 q49 51 rfl rfl) _ _ (Tropic.spot_intro q12 q57 5 q32 51 rfl rfl) q455 q390 (Tropic.Mag.twoMark q12 q29) :); have q469 := (fun
                                                            (q467 : Tropic.Good q12 true false q32) => Tropic.Step.cmp_link _ _ _ _ q455 q390 (Tropic.Step.sign_zero _ _ q467 q70) :); have q471 := (fun (q459 : ¬Tropic.Cmp q12 q13 q32 q7) =>
                                                            have q460 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q57 6 q7 51 rfl rfl) q459 :); have q465 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 51 6))) q460 (Tropic.Pack.spot (Nat.pow 51 4)) q464 :); have q466 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q57 _ q32 _
                                                            (Tropic.Lin.rzPlus _ _ _ q66 _ q67)) _ q465 :); (Tropic.Lin.finish q12 q57 true q32 false (Tropic.Pack.spot (Nat.pow 51 5)) (Tropic.spot_intro q12 q57 5 q32 51 rfl rfl)
                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                            (Nat.pow 51 4)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 5)) (Tropic.Pack.spot (Nat.pow 51 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 3)))))
                                                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 6))) (Tropic.Pack.spot (Nat.pow 51 4)))) q466 0 (@Tropic.checked q12 q57 _ 51 rfl rfl) q469 :) :);
                                                            have q472 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q57 5 q32 51 rfl rfl) _ _ (Tropic.spot_intro q12 q57 6 q7 51 rfl rfl) (Classical.byContradiction q471)
                                                            (Tropic.Step.cmp_link _ _ _ _ q455 q390) (Tropic.Mag.twoMark q12 q29) :); have q473 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q57 q29 _
                                                            (@Tropic.Mag.weak q12 q57 q29 q13 q36 _ (Tropic.spot_intro q12 q57 7 q36 51 rfl rfl) _ _ (@Tropic.spot_intro q12 q57 52 _ 51 rfl rfl) q332 (Tropic.Step.cmp_link _ _ _ _ q129 q120)
                                                            (Tropic.Mag.twoMark q12 q29)) _ (@Tropic.Mag.weak q12 q57 q29 q13 q46 _ (Tropic.spot_intro q12 q57 54 q46 51 rfl rfl) q37 _ (Tropic.spot_intro q12 q57 11 q37 51 rfl rfl) q349 q386
                                                            (Tropic.Mag.twoMark q12 q29))) _ (Tropic.Mag.plus _ _ _ _ q458 _ q472) :); have q474 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q57 q29 _ q351 _
                                                            (@Tropic.Mag.plus q12 q57 q29 _ (@Tropic.Mag.plus q12 q57 q29 _ q91 _ q96) _ (Tropic.Mag.plus _ _ _ _ q98 _ q100))) _ (Tropic.Mag.plus _ _ _ _ q457 _ q473) :);
                                                            have q475 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q57 8 q19 51 rfl rfl) _ _ (Tropic.spot_intro q12 q57 9 q9 51 rfl rfl) q1 q22 _ q474
                                                            (@Tropic.checked q12 q57 _ 51 rfl rfl) :); have q476 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q475 q191) q194 :); have q477 := (Tropic.Mag.joinOut _ _ _ _
                                                            (Tropic.Mag.joinOut _ _ _ _ q476 q197) q203 :); have q478 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q477 q209) q210 :); (Tropic.Mag.finish _ _ q478 :) :);
                                                            have q480 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q12 q57 5 q32 51 rfl rfl) q479 :); have q481 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                                                            (Tropic.Pack.spot (Nat.pow 51 5))) q480 2 :); have q482 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 56))) q454 _ q481 :);
                                                            have q483 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q368 _ q397) _ q482 :); have q507 := (fun (q484 : Tropic.Cmp q12 q13 q49 q51) =>
                                                            have q485 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q57 55 q49 51 rfl rfl) _ _ (Tropic.spot_intro q12 q57 60 q51 51 rfl rfl) q484 q390 (Tropic.Mag.twoMark q12 q28) :);
                                                            have q497 := (fun (q495 : Tropic.Good q12 true false q51) => have q496 := (Tropic.Step.sign_zero _ _ q495 (@Iff.mp _ _ (@Tropic.Op.leSub q12 _ _) (@Params.b_le s)) :);
                                                            (Tropic.Step.cmp_link _ _ _ _ q484 q390 q496 :) :); have q499 := (fun (q486 : ¬Tropic.Cmp q12 q13 q51 q24) => have q489 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                            (Tropic.spot_intro q12 q57 19 q24 51 rfl rfl) q486 :); have q490 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q51 _ q488) (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 51 19))) q489 :); (Tropic.Lin.finish q12 q57 true q51 false (Tropic.Pack.spot (Nat.pow 51 60)) (Tropic.spot_intro q12 q57 60 q51 51 rfl rfl) (Tropic.Pack.plus
                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 56)) (Tropic.Pack.spot (Nat.pow 51 19))) (Tropic.Pack.swap
                                                            (Tropic.Pack.spot (Nat.pow 51 57)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 58)) (Tropic.Pack.spot (Nat.pow 51 53)))
                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 57))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 59)) 1)
                                                            (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 53)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 60)) (Tropic.Pack.spot
                                                            (Nat.pow 51 59))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 57)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 19)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                            (Tropic.Pack.spot (Nat.pow 51 56))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 58)) 2))) (Tropic.Lin.plus _ _ _ _ _ q490 _ q494) 0
                                                            (@Tropic.checked q12 q57 _ 51 rfl rfl) q497 :) :); have q500 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q57 60 q51 51 rfl rfl) _ _
                                                            (Tropic.spot_intro q12 q57 19 q24 51 rfl rfl) (Classical.byContradiction q499) (Tropic.Step.cmp_link _ _ _ _ q484 q390) (Tropic.Mag.twoMark q12 q28) :);
                                                            have q501 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q57 q28 _ (@Tropic.Mag.weak q12 q57 q28 q13 q36 _ (Tropic.spot_intro q12 q57 7 q36 51 rfl rfl) _ _
                                                            (@Tropic.spot_intro q12 q57 52 _ 51 rfl rfl) q332 (Tropic.Step.cmp_link _ _ _ _ q129 q120) (Tropic.Mag.twoMark q12 q28)) _ (@Tropic.Mag.weak q12 q57 q28 q13 q46 _
                                                            (Tropic.spot_intro q12 q57 54 q46 51 rfl rfl) q37 _ (Tropic.spot_intro q12 q57 11 q37 51 rfl rfl) q349 q386 (Tropic.Mag.twoMark q12 q28))) _
                                                            (Tropic.Mag.plus _ _ _ _ q485 _ q500) :); have q502 := (Tropic.Mag.plus _ _ _ _ q406 _ (Tropic.Mag.plus _ _ _ _ q408 _ q501) :); have q503 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                            (Tropic.spot_intro q12 q57 8 q19 51 rfl rfl) _ _ (Tropic.spot_intro q12 q57 9 q9 51 rfl rfl) q1 q22 _ q502 (@Tropic.checked q12 q57 _ 51 rfl rfl) :);
                                                            have q504 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q503 q436) q441 :); have q505 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q504 q444) q448 :);
                                                            (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q505 q451) :) :); have q508 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q12 q57 60 q51 51 rfl rfl) q507 :);
                                                            have q535 := (fun (q509 : Tropic.Cmp q12 q13 q49 q52) => have q510 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q57 55 q49 51 rfl rfl) _ _
                                                            (Tropic.spot_intro q12 q57 61 q52 51 rfl rfl) q509 q390 (Tropic.Mag.twoMark q12 q28) :); have q529 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q57 q28 _
                                                            (@Tropic.Mag.weak q12 q57 q28 q13 q36 _ (Tropic.spot_intro q12 q57 7 q36 51 rfl rfl) _ _ (@Tropic.spot_intro q12 q57 52 _ 51 rfl rfl) q332 (Tropic.Step.cmp_link _ _ _ _ q129 q120)
                                                            (Tropic.Mag.twoMark q12 q28)) _ (@Tropic.Mag.weak q12 q57 q28 q13 q46 _ (Tropic.spot_intro q12 q57 54 q46 51 rfl rfl) q37 _ (Tropic.spot_intro q12 q57 11 q37 51 rfl rfl) q349 q386
                                                            (Tropic.Mag.twoMark q12 q28))) _ (Tropic.Mag.plus _ _ _ _ q510 _ q528) :); have q530 := (Tropic.Mag.plus _ _ _ _ q406 _ (Tropic.Mag.plus _ _ _ _ q408 _ q529) :);
                                                            have q531 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q57 8 q19 51 rfl rfl) _ _ (Tropic.spot_intro q12 q57 9 q9 51 rfl rfl) q1 q22 _ q530
                                                            (@Tropic.checked q12 q57 _ 51 rfl rfl) :); have q532 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q531 q436) q441 :); have q533 := (Tropic.Mag.joinOut _ _ _ _
                                                            (Tropic.Mag.joinOut _ _ _ _ q532 q444) q448 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q533 q451) :) :); have q536 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                            (Tropic.spot_intro q12 q57 61 q52 51 rfl rfl) q535 :); have q537 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 51 60)) q508 (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 51 61))) q536 :); have q546 := (fun (q538 : Tropic.Cmp q12 q13 q49 q53) => have q539 := (Tropic.Mag.plus _ _ _ _ q456 _ (@Tropic.Mag.plus q12 q57 q29 _
                                                            (@Tropic.Mag.weak q12 q57 q29 q17 q53 _ (Tropic.spot_intro q12 q57 62 q53 51 rfl rfl) q19 _ (Tropic.spot_intro q12 q57 8 q19 51 rfl rfl) (Params.mod_rd q2)
                                                            (@Tropic.Step.cmp_link q12 q13 q49 q53 q538 q390) q99) _ q155) :); have q540 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q57 q29 _ q116 _
                                                            (@Tropic.Mag.weak q12 q57 q29 q13 q36 _ (Tropic.spot_intro q12 q57 7 q36 51 rfl rfl) _ _ (@Tropic.spot_intro q12 q57 52 _ 51 rfl rfl) q332 (Tropic.Step.cmp_link _ _ _ _ q129 q120)
                                                            (Tropic.Mag.twoMark q12 q29))) _ (@Tropic.Mag.plus q12 q57 q29 _ (@Tropic.Mag.weak q12 q57 q29 q13 q46 _ (Tropic.spot_intro q12 q57 54 q46 51 rfl rfl) q37 _
                                                            (Tropic.spot_intro q12 q57 11 q37 51 rfl rfl) q349 q386 (Tropic.Mag.twoMark q12 q29)) _ (@Tropic.Mag.weak q12 q57 q29 q13 q49 _ (Tropic.spot_intro q12 q57 55 q49 51 rfl rfl) q53 _
                                                            (Tropic.spot_intro q12 q57 62 q53 51 rfl rfl) q538 q390 (Tropic.Mag.twoMark q12 q29))) :); have q541 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q57 q29 _
                                                            (Tropic.Mag.plus _ _ _ _ q59 _ q63) _ (@Tropic.Mag.plus q12 q57 q29 _ (Tropic.Mag.plus _ _ _ _ q87 _ q91) _ (@Tropic.Mag.plus q12 q57 q29 _ q96 _ q98))) _
                                                            (Tropic.Mag.plus _ _ _ _ q539 _ q540) :); have q542 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q57 8 q19 51 rfl rfl) _ _
                                                            (Tropic.spot_intro q12 q57 9 q9 51 rfl rfl) q1 q22 _ q541 (@Tropic.checked q12 q57 _ 51 rfl rfl) :); have q543 := (Tropic.Mag.joinOut _ _ _ _
                                                            (Tropic.Mag.joinOut _ _ _ _ q542 q191) q194 :); have q544 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q543 q197) q203 :); have q545 := (Tropic.Mag.joinOut _ _ _ _
                                                            (Tropic.Mag.joinOut _ _ _ _ q544 q209) q210 :); (Tropic.Mag.finish _ _ q545 :) :); have q547 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                            (Tropic.spot_intro q12 q57 62 q53 51 rfl rfl) q546 :); have q548 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 51 62)) q547 2 :); have q553 := (fun
                                                            (q358 : ¬Tropic.Cmp q12 q13 q49 q54) => have q549 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q12 q57 64 q54 51 rfl rfl) q358 :);
                                                            have q550 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 51 64)) q549 2 :); have q551 := (Tropic.Lin.plus _ _ _ _ _ q537 _ (Tropic.Lin.plus _ _ _ _ _ q548 _ q550) :);
                                                            (Tropic.Lin.finish q12 q57 false q49 false (Tropic.Pack.spot (Nat.pow 51 55)) (Tropic.spot_intro q12 q57 55 q49 51 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 56)) (Tropic.Pack.spot (Nat.pow 51 19))) (Tropic.Pack.swap
                                                            (Tropic.Pack.spot (Nat.pow 51 57)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 4)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                            (Nat.pow 51 8)) 1)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                            (Tropic.Pack.spot (Nat.pow 51 4)) 1))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 5)) (Tropic.Pack.spot (Nat.pow 51 6)))
                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 3)))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 59)) 1)
                                                            (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 53)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 60))
                                                            (Tropic.Pack.spot (Nat.pow 51 59))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 57)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                            (Nat.pow 51 61)) (Tropic.Pack.spot (Nat.pow 51 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 19)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 63)) (Tropic.Pack.spot (Nat.pow 51 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 55))))) 2) (Tropic.Pack.times
                                                            (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 64)) (Tropic.Pack.spot (Nat.pow 51 62))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 51 63))))) 2))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 53)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 56))) (Tropic.Pack.times
                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 5))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 60)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 51 61)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 62)) 2) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 64)) 2))))
                                                            (Tropic.Lin.plus _ _ _ _ _ q483 _ q551) 1 (@Tropic.checked q12 q57 _ 51 rfl rfl) q390 :) :); have q556 := (fun (q357 : Tropic.Good q12 true false q54) =>
                                                            have q554 := (Tropic.Step.sign_zero _ _ q357 (@Iff.mp _ _ (@Tropic.Op.leSub q12 q48 q53) (@Params.diff_le q2 p)) :); (Tropic.Step.cmp_link _ _ _ _
                                                            (Classical.byContradiction q553) q390 q554 :) :); have q558 := (fun (q353 : ¬Tropic.Cmp q12 q13 q54 q53) => have q354 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                            (Tropic.spot_intro q12 q57 62 q53 51 rfl rfl) q353 :); have q355 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 51 63)) q336 (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 51 62))) q354 :); have q356 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q57 _ q54 _ (@Tropic.Lin.radd q12 q57 q54 _
                                                            (Tropic.spot_intro q12 q57 64 q54 51 rfl rfl) q53 _ (Tropic.spot_intro q12 q57 62 q53 51 rfl rfl) q48 _ (Tropic.spot_intro q12 q57 63 q48 51 rfl rfl)
                                                            (@Tropic.Op.subRow q12 q48 q53))) _ q355 :); (Tropic.Lin.finish q12 q57 true q54 false (Tropic.Pack.spot (Nat.pow 51 64)) (Tropic.spot_intro q12 q57 64 q54 51 rfl rfl)
                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 64)) (Tropic.Pack.spot (Nat.pow 51 62))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 63))))
                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 63)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 62))))) q356 0 (@Tropic.checked q12 q57 _ 51 rfl rfl) q556 :) :);
                                                            have q559 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q553) q390 :); have q560 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q558) q559 :);
                                                            have q561 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q57 62 q53 51 rfl rfl) _ _ (Tropic.spot_intro q12 q57 8 q19 51 rfl rfl) (Params.mod_rd q2) q560 q99 :);
                                                            have q562 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q12 q57 q29 _ (@Tropic.Mag.strong q12 q57 q29 _ q19 _ (Tropic.spot_intro q12 q57 8 q19 51 rfl rfl) _ _
                                                            (@Tropic.spot_intro q12 q57 16 _ 51 rfl rfl) q85 q22) 4) _ q561 :); have q563 := (Tropic.Mag.plus _ _ _ _ q562 _ (@Tropic.Mag.plus q12 q57 q29 _ q155 _ q116) :);
                                                            have q564 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q57 q29 _ (@Tropic.Mag.weak q12 q57 q29 q13 q36 _ (Tropic.spot_intro q12 q57 7 q36 51 rfl rfl) _ _
                                                            (@Tropic.spot_intro q12 q57 52 _ 51 rfl rfl) q332 (Tropic.Step.cmp_link _ _ _ _ q129 q120) (Tropic.Mag.twoMark q12 q29)) _ (@Tropic.Mag.weak q12 q57 q29 q13 q46 _
                                                            (Tropic.spot_intro q12 q57 54 q46 51 rfl rfl) q37 _ (Tropic.spot_intro q12 q57 11 q37 51 rfl rfl) q349 q386 (Tropic.Mag.twoMark q12 q29))) _ (@Tropic.Mag.plus q12 q57 q29 _
                                                            (@Tropic.Mag.weak q12 q57 q29 q13 q49 _ (Tropic.spot_intro q12 q57 55 q49 51 rfl rfl) q54 _ (Tropic.spot_intro q12 q57 64 q54 51 rfl rfl) (Classical.byContradiction q553) q390
                                                            (Tropic.Mag.twoMark q12 q29)) _ (@Tropic.Mag.weak q12 q57 q29 q13 q54 _ (Tropic.spot_intro q12 q57 64 q54 51 rfl rfl) q53 _ (Tropic.spot_intro q12 q57 62 q53 51 rfl rfl)
                                                            (Classical.byContradiction q558) q559 (Tropic.Mag.twoMark q12 q29))) :); have q565 := (Tropic.Mag.plus _ _ _ _ q352 _ (Tropic.Mag.plus _ _ _ _ q563 _ q564) :);
                                                            have q566 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q57 8 q19 51 rfl rfl) _ _ (Tropic.spot_intro q12 q57 9 q9 51 rfl rfl) q1 q22 _ q565
                                                            (@Tropic.checked q12 q57 _ 51 rfl rfl) :); have q567 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q566 q191) q194 :); have q568 := (Tropic.Mag.joinOut _ _ _ _
                                                            (Tropic.Mag.joinOut _ _ _ _ q567 q197) q203 :); have q569 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q568 q209) q210 :); (Tropic.Mag.finish _ _ q569 :) :);
                                                            have q571 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q12 q57 11 q37 51 rfl rfl) q570 :); have q572 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                                                            (Tropic.Pack.spot (Nat.pow 51 11))) q571 2 :); have q577 := (fun (q346 : ¬Tropic.Cmp q12 q13 q46 (Slot.t s)) => have q573 := (Tropic.Lin.ofSmall _ _ false _ true _ _ q156 q346 :);
                                                            have q574 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 32))) q573 2 :); have q575 := (Tropic.Lin.plus _ _ _ _ _
                                                            (Tropic.Lin.ofZero _ _ false q46 _ q348) _ (Tropic.Lin.plus _ _ _ _ _ q572 _ q574) :); (Tropic.Lin.finish q12 q57 false q46 true (Tropic.Pack.spot (Nat.pow 51 54))
                                                            (Tropic.spot_intro q12 q57 54 q46 51 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                            (Nat.pow 51 31)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 11)) 1)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
                                                            (Tropic.Pack.spot (Nat.pow 51 32)) (Tropic.Pack.spot (Nat.pow 51 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 33)))) 2) (Tropic.Pack.swap (Tropic.Pack.plus
                                                            (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 54)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 33)) 2)))))) (Tropic.Pack.plus (Tropic.Pack.times
                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 11))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 32))) 2))) q575 0
                                                            (@Tropic.checked q12 q57 _ 51 rfl rfl) q386 :) :); have q578 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q57 54 q46 51 rfl rfl) _ _ q156
                                                            (Classical.byContradiction q577) q386 (Tropic.Mag.twoMark q12 q29) :); have q586 := (fun (q343 : Tropic.Cmp q12 q13 q49 q7) => have q579 := (Tropic.Mag.weak _ _ _ _ _ _
                                                            (Tropic.spot_intro q12 q57 55 q49 51 rfl rfl) _ _ (Tropic.spot_intro q12 q57 6 q7 51 rfl rfl) q343 q390 (Tropic.Mag.twoMark q12 q29) :); have q580 := (Tropic.Mag.plus _ _ _ _
                                                            (@Tropic.Mag.weak q12 q57 q29 q13 q36 _ (Tropic.spot_intro q12 q57 7 q36 51 rfl rfl) _ _ (@Tropic.spot_intro q12 q57 52 _ 51 rfl rfl) q332 (Tropic.Step.cmp_link _ _ _ _ q129 q120)
                                                            (Tropic.Mag.twoMark q12 q29)) _ (Tropic.Mag.plus _ _ _ _ q578 _ q579) :); have q581 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q57 q29 _ q155 _
                                                            (@Tropic.Mag.plus q12 q57 q29 _ q170 _ q116)) _ q580 :); have q582 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q57 8 q19 51 rfl rfl) _ _
                                                            (Tropic.spot_intro q12 q57 9 q9 51 rfl rfl) q1 q22 _ (Tropic.Mag.plus _ _ _ _ q345 _ q581) (@Tropic.checked q12 q57 _ 51 rfl rfl) :); have q583 := (Tropic.Mag.joinOut _ _ _ _
                                                            (Tropic.Mag.joinOut _ _ _ _ q582 q191) q194 :); have q584 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q583 q197) q203 :); have q585 := (Tropic.Mag.joinOut _ _ _ _
                                                            (Tropic.Mag.joinOut _ _ _ _ q584 q209) q210 :); (Tropic.Mag.finish _ _ q585 :) :); have q587 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                            (Tropic.spot_intro q12 q57 6 q7 51 rfl rfl) q586 :); have q588 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q49 _ q342) (Tropic.Pack.spot (Nat.pow 51 6)) q587 :);
                                                            have q597 := (fun (q589 : Tropic.Cmp q12 q13 q49 q53) => have q590 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q12 q57 q29 _ q98 2) _ (@Tropic.Mag.plus q12 q57 q29 _
                                                            (Tropic.Mag.ofUnit _ _ q29 _ q334) _ (@Tropic.Mag.weak q12 q57 q29 q17 q53 _ (Tropic.spot_intro q12 q57 62 q53 51 rfl rfl) q19 _ (Tropic.spot_intro q12 q57 8 q19 51 rfl rfl)
                                                            (Params.mod_rd q2) (@Tropic.Step.cmp_link q12 q13 q49 q53 q589 q390) q99)) :); have q591 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q57 q29 _ q155 _
                                                            (@Tropic.Mag.plus q12 q57 q29 _ q170 _ q116)) _ (@Tropic.Mag.plus q12 q57 q29 _ (@Tropic.Mag.weak q12 q57 q29 q13 q36 _ (Tropic.spot_intro q12 q57 7 q36 51 rfl rfl) _ _
                                                            (@Tropic.spot_intro q12 q57 52 _ 51 rfl rfl) q332 (Tropic.Step.cmp_link _ _ _ _ q129 q120) (Tropic.Mag.twoMark q12 q29)) _ (@Tropic.Mag.plus q12 q57 q29 _ q578 _
                                                            (@Tropic.Mag.weak q12 q57 q29 q13 q49 _ (Tropic.spot_intro q12 q57 55 q49 51 rfl rfl) q53 _ (Tropic.spot_intro q12 q57 62 q53 51 rfl rfl) q589 q390
                                                            (Tropic.Mag.twoMark q12 q29)))) :); have q592 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q344 _ q590) _ q591 :); have q593 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                            (Tropic.spot_intro q12 q57 8 q19 51 rfl rfl) _ _ (Tropic.spot_intro q12 q57 9 q9 51 rfl rfl) q1 q22 _ q592 (@Tropic.checked q12 q57 _ 51 rfl rfl) :);
                                                            have q594 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q593 q191) q194 :); have q595 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q594 q197) q203 :);
                                                            have q596 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q595 q209) q210 :); (Tropic.Mag.finish _ _ q596 :) :); have q598 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                            (Tropic.spot_intro q12 q57 62 q53 51 rfl rfl) q597 :); have q602 := (fun (q341 : ¬Tropic.Cmp q12 q13 q49 q54) => have q599 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                            (Tropic.spot_intro q12 q57 64 q54 51 rfl rfl) q341 :); have q600 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 51 62)) q598 (Tropic.Pack.spot (Nat.pow 51 64)) q599 :);
                                                            (Tropic.Lin.finish q12 q57 false q49 false (Tropic.Pack.spot (Nat.pow 51 55)) (Tropic.spot_intro q12 q57 55 q49 51 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                            (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 63)) (Tropic.Pack.spot (Nat.pow 51 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 55)))))
                                                            (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 64)) (Tropic.Pack.spot (Nat.pow 51 62))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 51 63)))))) (Tropic.Pack.spot (Nat.pow 51 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 62)) (Tropic.Pack.spot (Nat.pow 51 64))))
                                                            (Tropic.Lin.plus _ _ _ _ _ q588 _ q600) 0 (@Tropic.checked q12 q57 _ 51 rfl rfl) q390 :) :); have q605 := (fun (q340 : Tropic.Good q12 true false q54) =>
                                                            have q603 := (Tropic.Step.sign_zero _ _ q340 (@Iff.mp _ _ (@Tropic.Op.leSub q12 q48 q53) (@Params.diff_le q2 p)) :); (Tropic.Step.cmp_link _ _ _ _
                                                            (Classical.byContradiction q602) q390 q603 :) :); have q607 := (fun (q335 : ¬Tropic.Cmp q12 q13 q54 q53) => have q337 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                            (Tropic.spot_intro q12 q57 62 q53 51 rfl rfl) q335 :); have q338 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 51 63)) q336 (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 51 62))) q337 :); have q339 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q57 _ q54 _ (@Tropic.Lin.radd q12 q57 q54 _
                                                            (Tropic.spot_intro q12 q57 64 q54 51 rfl rfl) q53 _ (Tropic.spot_intro q12 q57 62 q53 51 rfl rfl) q48 _ (@Tropic.spot_intro q12 q57 63 q48 51 rfl rfl)
                                                            (@Tropic.Op.subRow q12 q48 q53))) _ q338 :); (Tropic.Lin.finish q12 q57 true q54 false (Tropic.Pack.spot (Nat.pow 51 64)) (Tropic.spot_intro q12 q57 64 q54 51 rfl rfl)
                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 64)) (Tropic.Pack.spot (Nat.pow 51 62))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 63))))
                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 63)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 62))))) q339 0 (@Tropic.checked q12 q57 _ 51 rfl rfl) q605 :) :);
                                                            have q608 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q602) q390 :); have q609 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q607) q608 :);
                                                            have q610 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q57 62 q53 51 rfl rfl) _ _ (Tropic.spot_intro q12 q57 8 q19 51 rfl rfl) (Params.mod_rd q2) q609 q99 :);
                                                            have q611 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q29 _ q334) _ (Tropic.Mag.plus _ _ _ _ q610 _ q155) :); have q612 := (Tropic.Mag.plus _ _ _ _ q170 _
                                                            (@Tropic.Mag.plus q12 q57 q29 _ q116 _ (@Tropic.Mag.weak q12 q57 q29 q13 q36 _ (Tropic.spot_intro q12 q57 7 q36 51 rfl rfl) _ _ (@Tropic.spot_intro q12 q57 52 _ 51 rfl rfl) q332
                                                            (Tropic.Step.cmp_link _ _ _ _ q129 q120) (Tropic.Mag.twoMark q12 q29))) :); have q613 := (Tropic.Mag.plus _ _ _ _ q612 _ (@Tropic.Mag.plus q12 q57 q29 _ q578 _
                                                            (@Tropic.Mag.plus q12 q57 q29 _ (@Tropic.Mag.weak q12 q57 q29 q13 q49 _ (Tropic.spot_intro q12 q57 55 q49 51 rfl rfl) q54 _ (Tropic.spot_intro q12 q57 64 q54 51 rfl rfl)
                                                            (Classical.byContradiction q602) q390 (Tropic.Mag.twoMark q12 q29)) _ (@Tropic.Mag.weak q12 q57 q29 q13 q54 _ (Tropic.spot_intro q12 q57 64 q54 51 rfl rfl) q53 _
                                                            (Tropic.spot_intro q12 q57 62 q53 51 rfl rfl) (Classical.byContradiction q607) q608 (Tropic.Mag.twoMark q12 q29)))) :); have q614 := (Tropic.Mag.plus _ _ _ _
                                                            (Tropic.Mag.plus _ _ _ _ q130 _ q611) _ q613 :); have q615 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q57 8 q19 51 rfl rfl) _ _
                                                            (Tropic.spot_intro q12 q57 9 q9 51 rfl rfl) q1 q22 _ q614 (@Tropic.checked q12 q57 _ 51 rfl rfl) :); have q616 := (Tropic.Mag.joinOut _ _ _ _
                                                            (Tropic.Mag.joinOut _ _ _ _ q615 q191) q194 :); have q617 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q616 q197) q203 :); have q618 := (Tropic.Mag.joinOut _ _ _ _
                                                            (Tropic.Mag.joinOut _ _ _ _ q617 q209) (@Tropic.Mag.forceOut q12 q57 q29 q17 q19 _ (Tropic.spot_intro q12 q57 8 q19 51 rfl rfl) q24 _
                                                            (Tropic.spot_intro q12 q57 19 q24 51 rfl rfl) q97 q22 _ (@Tropic.Mag.plus q12 q57 q29 _ (Tropic.Mag.ofUnit _ _ q29 _ q58) _ (@Tropic.Mag.plus q12 q57 q29 _ q96 _ q98))
                                                            (@Tropic.checked q12 q57 _ 51 rfl rfl)) :); (Tropic.Mag.finish _ _ q618 :) :); have q644 := (fun (q10 : Tropic.Cmp q12 q13 q8 q16) => have q121 := (Tropic.Mag.weak _ _ _ _ _ _
                                                            (Tropic.spot_intro q12 q57 2 q8 51 rfl rfl) _ _ (Tropic.spot_intro q12 q57 0 q16 51 rfl rfl) q10 q120 (Tropic.Mag.twoMark q12 q29) :); have q622 := (fun
                                                            (q128 : Tropic.Cmp q12 q13 q16 q36) => have q620 := (Tropic.Step.cmp_link _ _ _ _ q128 (Tropic.Step.cmp_link _ _ _ _ q10 q120) :); have q621 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                            (Tropic.spot_intro q12 q57 7 q36 51 rfl rfl) _ _ (Tropic.spot_intro q12 q57 2 q8 51 rfl rfl) q619 q620 _ (@Tropic.Mag.plus q12 q57 q13 _ (@Tropic.Mag.weak q12 q57 q13 q13 q8 _
                                                            (Tropic.spot_intro q12 q57 2 q8 51 rfl rfl) q16 _ (Tropic.spot_intro q12 q57 0 q16 51 rfl rfl) q10 q120 (@Tropic.Mag.rootMark q12 q13)) _ (@Tropic.Mag.weak q12 q57 q13 q13 q16 _
                                                            (Tropic.spot_intro q12 q57 0 q16 51 rfl rfl) q36 _ (Tropic.spot_intro q12 q57 7 q36 51 rfl rfl) q128 (Tropic.Step.cmp_link _ _ _ _ q10 q120) (@Tropic.Mag.rootMark q12 q13)))
                                                            (@Tropic.checked q12 q57 _ 51 rfl rfl) :); (Tropic.Mag.finish _ _ q621 :) :); have q623 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                            (Tropic.spot_intro q12 q57 7 q36 51 rfl rfl) q622 :); have q633 := (fun (q629 : Tropic.Good q12 true true q16) => Tropic.Step.cmp_link _ _ _ _ q10 q120
                                                            (Tropic.Step.sign_zero _ _ q631 q629) :); have q635 := (fun (q122 : ¬Tropic.Cmp q12 q13 q16 q55) => have q624 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                            (Tropic.spot_intro q12 q57 65 q55 51 rfl rfl) q122 :); have q627 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 65))) q624 (Tropic.Pack.swap
                                                            (Tropic.Pack.spot (Nat.pow 51 67))) q626 :); have q628 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 7))) q623 _ q627 :);
                                                            (Tropic.Lin.finish q12 q57 true q16 true (Tropic.Pack.spot (Nat.pow 51 0)) (Tropic.spot_intro q12 q57 0 q16 51 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 7)) (Tropic.Pack.spot (Nat.pow 51 50))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 49)))) (Tropic.Pack.plus
                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 49)) (Tropic.Pack.spot (Nat.pow 51 65))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 66)))) (Tropic.Pack.plus
                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 67)) (Tropic.Pack.spot (Nat.pow 51 66))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 0)))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 51 50)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 7))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 65))) (Tropic.Pack.swap
                                                            (Tropic.Pack.spot (Nat.pow 51 67)))))) (Tropic.Lin.plus _ _ _ _ _ q127 _ q628) 0 (@Tropic.checked q12 q57 _ 51 rfl rfl) q633 :) :); have q636 := (Tropic.Mag.weak _ _ _ _ _ _
                                                            (Tropic.spot_intro q12 q57 0 q16 51 rfl rfl) _ _ (Tropic.spot_intro q12 q57 65 q55 51 rfl rfl) (Classical.byContradiction q635) (Tropic.Step.cmp_link _ _ _ _ q10 q120)
                                                            (Tropic.Mag.twoMark q12 q29) :); have q637 := (Tropic.Mag.plus _ _ _ _ q117 _ (Tropic.Mag.plus _ _ _ _ q121 _ q636) :); have q638 := (Tropic.Mag.plus _ _ _ _ q93 _
                                                            (Tropic.Mag.plus _ _ _ _ q101 _ q637) :); have q640 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q57 8 q19 51 rfl rfl) _ _
                                                            (Tropic.spot_intro q12 q57 9 q9 51 rfl rfl) q1 q22 _ q638 q639 :); have q641 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q640 q191) q194 :);
                                                            have q642 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q641 q197) q203 :); have q643 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q642 q209) q210 :);
                                                            (Tropic.Mag.finish _ _ q643 :) :); have q645 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q12 q57 0 q16 51 rfl rfl) q644 :); have q648 := (Tropic.Mag.plus _ _ _ _
                                                            (@Tropic.Mag.ofUnit q12 q57 q29 _ (@Tropic.Mag.ofMul q12 q57 _ _ q156 q7 _ (Tropic.spot_intro q12 q57 6 q7 51 rfl rfl) _ _ q646 rfl (@Tropic.Step.prod_nz q12 _ q7 _ rfl q169
                                                            (Tropic.Step.cmp_link _ q13 _ _ q76 q79)))) _ (@Tropic.Mag.ofUnit q12 q57 q29 _ (@Tropic.Mag.ofMul q12 q57 q8 _ (Tropic.spot_intro q12 q57 2 q8 51 rfl rfl) q39 _
                                                            (Tropic.spot_intro q12 q57 12 q39 51 rfl rfl) q9 _ (Tropic.spot_intro q12 q57 9 q9 51 rfl rfl) (Tropic.Op.divRow q12 q8 q38) (@Tropic.Step.cmp_z q12 q23 q9 q19 q1))) :);
                                                            have q649 := (Tropic.Mag.plus _ _ _ _ q648 _ (@Tropic.Mag.plus q12 q57 q29 _ (Tropic.Mag.times _ _ _ _ q96 2) _ (@Tropic.Mag.times q12 q57 q29 _ q98 2)) :); have q655 := (fun
                                                            (q647 : Tropic.Cmp q12 q13 q8 (Slot.t s * q7)) => have q650 := (Tropic.Mag.plus _ _ _ _ q649 _ (@Tropic.Mag.plus q12 q57 q29 _ (@Tropic.Mag.plus q12 q57 q29 _ q100 _
                                                            (@Tropic.Mag.weak q12 q57 q29 q13 q8 _ (Tropic.spot_intro q12 q57 2 q8 51 rfl rfl) _ _ q646 q647 q120 (Tropic.Mag.twoMark q12 q29))) _
                                                            (@Tropic.Mag.plus q12 q57 q29 _ q170 _ q116)) :); have q651 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q57 8 q19 51 rfl rfl) _ _
                                                            (Tropic.spot_intro q12 q57 9 q9 51 rfl rfl) q1 q22 _ q650 (@Tropic.checked q12 q57 _ 51 rfl rfl) :); have q652 := (Tropic.Mag.joinOut _ _ _ _
                                                            (Tropic.Mag.joinOut _ _ _ _ q651 q191) q194 :); have q653 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q652 q197) q203 :); have q654 := (Tropic.Mag.joinOut _ _ _ _
                                                            (Tropic.Mag.joinOut _ _ _ _ q653 q209) q210 :); (Tropic.Mag.finish _ _ q654 :) :); have q656 := (Tropic.Lin.ofSmall _ _ false _ true _ _ q646 q655 :);
                                                            have q657 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 0))) q645 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 1))) q656 :);
                                                            have q659 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q8 _ q658) _ q657 :);
                                                            (Tropic.Lin.finish q12 q57 false q8 true (Tropic.Pack.spot (Nat.pow 51 2)) (Tropic.spot_intro q12 q57 2 q8 51 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.spot (Nat.pow 51 0)) (Tropic.Pack.spot (Nat.pow 51 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 51 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 1))))) q659 0 q660 q120 :)
                                                          exact Classical.byContradiction q662))
  rw [changeDepth, div_mul_cancel₀ _ s.a_pos.ne']
  have g : s.t * p.log * n.flag ≤ s.t * p.log :=
    mul_le_of_le_one_right (by (set_option backward.isDefEq.respectTransparency false in
                                have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                let q6 : (NSA.Obj.El (fixed ℝ)) := 1 / 2
                                have q7 := Tropic.Op.scaleMul _ _ _ q6 _ _ (Tropic.Op.divRow q4 (Tropic.Step.one q4) 2) (Tropic.Op.oneRow q4)
                                have q8 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q4 2)
                                have q10 := fun (q2 : ¬Tropic.Good q4 true false q6) => Tropic.Op.scalePos q4 q6 1 0 (Tropic.Op.chain _ q6 _ 1 1 _ _ q7 q8) (Tropic.Step.sign_cover _ _ q2)
                                have q11 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q6 (HPrime.log p)) (Tropic.fork q4 1 (fun h => HPrime.log p) fun h => q6) }) 2 q6 7 rfl rfl
                                have q12 := Tropic.Lin.ofGood _ _ _ (HPrime.log p) _ _ _ q11 (Classical.byContradiction q10)
                                have q13 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q6 (HPrime.log p)) (Tropic.fork q4 1 (fun h => HPrime.log p) fun h => q6) }) 0 (Tropic.Op.sub q4 q6
                                  (HPrime.log p)) 7 rfl rfl
                                have q14 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 q6 (HPrime.log p))) (Tropic.Op.leSub q4 q6 (HPrime.log p)) (And.left (HPrime.log_bounds p))
                                have q15 := Tropic.Lin.ofGood _ _ _ (HPrime.log p) _ _ _ q13 q14
                                have q16 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 2)) q12 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) q15
                                have q17 := Tropic.Lin.ofZero _ _ true (HPrime.log p) _ (@Tropic.Lin.radd q4 _ _ _ q13 _ _ (@Tropic.spot_intro q4 _ 1 _ 7 rfl rfl) q6 _ q11 (@Tropic.Op.subRow q4 q6 _))
                                have q20 := Tropic.Op.ltNot q4 (Tropic.Step.zero q4) (Slot.t s)
                                have q22 := fun (q19 : ¬Tropic.Good q4 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q4 true true (Slot.t s)) q20 (Slot.t_pos s) (Tropic.Step.sign_cover _ _ q19)
                                have q26 := fun (q1 : ¬0 ≤ Slot.t s * HPrime.log p) => have q24 := (fun (q18 : Tropic.Good q4 true false (HPrime.log p)) => have q23 := (Tropic.Step.prod_sign q4 (Slot.t s) (HPrime.log p)
                                  (Slot.t s * HPrime.log p) rfl false false (Classical.byContradiction q22) q18 :); (q1 q23 :) :);
                                  (Tropic.Lin.finish q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q6 (HPrime.log p)) (Tropic.fork q4 1 (fun h => HPrime.log p) fun h => q6) }) true (HPrime.log p) false
                                     (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1)))
                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))) (Tropic.Lin.plus _ _ _ _ _ q17 _ q16) 0
                                     (@Tropic.checked q4 _ _ 7 rfl rfl) q24 :)
                                exact Classical.byContradiction q26)) (by unfold Mode.flag; split <;> simp)
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := z.toParams
   let q3 := q2.toSettings
   let q4 := Scale.v q3.sharp
   let q5 := Params.fare q2 p (hnatCast (Params.gapBill q2 s p n m))
   let q6 := q5 + Slot.t s * HPrime.log p * Mode.flag n
   let q7 := q5 + Slot.t s * HPrime.log p
   have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q9 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
   let q10 := q6 - q7
   let q11 := max q10 0
   let q12 := Tropic.Op.sub q9 q11 (Tropic.Step.zero q9)
   let q13 : (Tropic.Basis q9) := { base := 23, env := Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => hintCast (hnatCast (Params.gapBill q2 s p n m)) * HPrime.log p / hnatCast q3.n) fun h =>
                                      Slot.t s * HPrime.log p * Mode.flag n) (Tropic.fork q9 2 (fun h => q6) (Tropic.fork q9 3 (fun h => Slot.t s * HPrime.log p) fun h => q7))) (Tropic.fork q9 7 (Tropic.fork q9 5 (fun h => q10)
     (Tropic.fork q9 6 (fun h => Tropic.Op.sub q9 q11 q10) fun h => q11)) (Tropic.fork q9 8 (fun h => q12) (Tropic.fork q9 9 (fun h => Tropic.Step.zero q9) fun h => Tropic.Op.sub q9 (Slot.t s * HPrime.log p * Mode.flag n)
     (Slot.t s * HPrime.log p)))) }
   have q14 := Tropic.spot_intro q9 q13 0 (hintCast (hnatCast (Params.gapBill q2 s p n m)) * HPrime.log p / hnatCast q3.n) 23 rfl rfl
   have q15 := Tropic.spot_intro q9 q13 3 (Slot.t s * HPrime.log p) 23 rfl rfl
   have q16 := Tropic.Lin.radd _ _ _ _ q14 _ _ q15 _ _ (Tropic.spot_intro q9 q13 4 q7 23 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q7)
   have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q13 5 q10 23 rfl rfl) _ _ (Tropic.spot_intro q9 q13 4 q7 23 rfl rfl) _ _ (Tropic.spot_intro q9 q13 2 q6 23 rfl rfl) (Tropic.Op.subRow q9 q6 q7)
   have q18 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q16) _ (Tropic.Lin.rzNeg _ _ _ q17)
   have q19 := Tropic.spot_intro q9 q13 1 (Slot.t s * HPrime.log p * Mode.flag n) 23 rfl rfl
   have q20 := Tropic.Lin.radd _ _ _ _ q14 _ _ q19 _ _ (Tropic.spot_intro q9 q13 2 q6 23 rfl rfl) rfl
   have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q13 _ (@Tropic.Lin.radd q9 q13 q12 _ (@Tropic.spot_intro q9 q13 8 q12 23 rfl rfl) _ _ (@Tropic.spot_intro q9 q13 9 _ 23 rfl rfl) q11 _ (@Tropic.spot_intro q9 q13 7 q11 23 rfl rfl)
     (@Tropic.Op.subRow q9 q11 _))) _ (@Tropic.Lin.radd q9 q13 _ _ (@Tropic.spot_intro q9 q13 10 _ 23 rfl rfl) _ _ q15 _ _ q19 (@Tropic.Op.subRow q9 _ _))
   have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q9 q13 _ _ (@Tropic.spot_intro q9 q13 6 _ 23 rfl rfl) q10 _ (Tropic.spot_intro q9 q13 5 q10 23 rfl rfl) q11 _ (@Tropic.spot_intro q9 q13 7 q11 23 rfl rfl)
     (@Tropic.Op.subRow q9 q11 q10)) _ q21
   have q23 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q20 _ q18) _ q22
   have q24 := Tropic.spot_intro q9 q13 9 (Tropic.Step.zero q9) 23 rfl rfl
   have q25 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q9)
   have q26 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ q24 (Tropic.Step.of_zero _ _ false q25)
   have q27 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q23) (Tropic.Pack.spot (Nat.pow 23 9)) q26
   have q29 := Tropic.Lin.ofZero _ _ false q11 _ (@Tropic.Lin.rzNeg q9 q13 _ (@Tropic.Lin.radd q9 q13 q12 _ (@Tropic.spot_intro q9 q13 8 q12 23 rfl rfl) _ _ q24 q11 _ (Tropic.spot_intro q9 q13 7 q11 23 rfl rfl)
     (@Tropic.Op.subRow q9 q11 _)))
   have q30 := Tropic.Lin.ofGood _ _ false q11 false _ _ q24 rfl
   let q35 := Tropic.Step.one q9
   let q37 := q3.bar
   have q38 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v q3.u) q37 q35) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
   have q39 := Tropic.Step.cmp_link q9 (Scale.v q3.r) q37 q35 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q38)
   have q45 := Tropic.spot_intro q9 q13 10 (Tropic.Op.sub q9 (Slot.t s * HPrime.log p * Mode.flag n) (Slot.t s * HPrime.log p)) 23 rfl rfl
   have q46 := Tropic.Op.leSub q9 (Slot.t s * HPrime.log p * Mode.flag n) (Slot.t s * HPrime.log p)
   have q47 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 (Slot.t s * HPrime.log p * Mode.flag n) (Slot.t s * HPrime.log p))) q46 g
   have q56 := fun (q1 : ¬AlmostLE q4 q6 q7) => have q36 := (fun (q34 : ¬Tropic.Cmp q9 q4 q35 q11) => q1 (@Iff.mpr _ _ (@Iff.refl _) q34) :); have q40 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) q39 :); have q42 := (fun
     (q28 : ¬Tropic.Good q9 false false (Tropic.Op.sub q9 q11 q10)) => have q31 := (Tropic.Op.maxComp q9 q10 (Tropic.Step.zero q9) q28 :); have q32 := (Tropic.Lin.ofGood _ _ false q11 false _ _
     (Tropic.spot_intro q9 q13 8 q12 23 rfl rfl) q31 :); have q33 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 9)) q30 (Tropic.Pack.spot (Nat.pow 23 8)) q32 :); (Tropic.Lin.finish q9 q13 false q11 false (Tropic.Pack.spot
     (Nat.pow 23 7)) (Tropic.spot_intro q9 q13 7 q11 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 7))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Lin.plus _ _ _ _ _ q29 _ q33) 0 (@Tropic.checked q9 q13 _ 23 rfl rfl) q40 :) :);
     have q43 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q42) :); have q44 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _ (@Tropic.spot_intro q9 q13 6 _ 23 rfl rfl) q43 :); have q48 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 6))) q44 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q45 q47) :); have q54 := (fun (q49 : Tropic.Good q9 true true q12) =>
     have q50 := (Tropic.Step.sign_zero _ q12 (Tropic.Op.maxY q9 q10 (Tropic.Step.zero q9)) q49 :); have q51 := (Tropic.Lin.ofGood _ _ false q11 false _ _ (Tropic.spot_intro q9 q13 8 q12 23 rfl rfl) q50 :);
     have q52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 9)) q30 (Tropic.Pack.spot (Nat.pow 23 8)) q51 :); (Tropic.Lin.finish q9 q13 false q11 false (Tropic.Pack.spot (Nat.pow 23 7))
     (Tropic.spot_intro q9 q13 7 q11 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 7))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Lin.plus _ _ _ _ _ q29 _ q52) 0 (@Tropic.checked q9 q13 _ 23 rfl rfl) q40 :) :);
     (Tropic.Lin.finish q9 q13 true q12 true (Tropic.Pack.spot (Nat.pow 23 8)) (@Tropic.spot_intro _ _ 8 _ 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0))
        (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 23 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))
        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))) (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))))) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))) (Tropic.Lin.plus _ _ _ _ _ q27 _ q48) 0 (@Tropic.checked q9 q13 _ 23 rfl rfl) q54 :)
   exact Classical.byContradiction q56)


theorem change_bar (h : z.Sub s p m n) :
    (z.Y s p n).rollIm (z.B/10) ≤ (z.changeY s p m n).range := by
  apply le_trans _ (z.change_suffix hs hp hm hn h)
  have aux {x} (hx : z.d.Mod x) : z.G.res x ≤ z.B / 10 := by unfold Params.B; (set_option backward.isDefEq.respectTransparency false in
                                                                               let q2 := z.toSettings
                                                                               let q3 := q2.G
                                                                               let q4 := Scale.res q3 x
                                                                               let q5 := q2.bar
                                                                               let q6 := Scale.res q3 q5
                                                                               have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                                               have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                               let q10 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q9 }
                                                                               let q11 := Scale.v q3
                                                                               let q12 := Tropic.Step.one q10
                                                                               have q13 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v q2.u) q5 q12) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
                                                                               have q14 := Tropic.Step.cmp_link q10 (Scale.v q2.r) q5 q12 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q13)
                                                                               let q15 := Scale.R.val q6
                                                                               let q16 := q5 - q15
                                                                               let q17 := Scale.R.val q4
                                                                               let q18 := x - q17
                                                                               let q19 := @Tropic.Basis.mk q10 (nat_lit 67) (@Tropic.fork q10 (nat_lit 5) (Tropic.fork q10 2 (Tropic.fork q10 0 (fun h => q16) (Tropic.fork q10 1 (fun h => q12)
                                                                                 fun h => q5)) (Tropic.fork q10 3 (fun h => Scale.v q2.h) (Tropic.fork q10 4 (fun h => Tropic.Step.cost q10 (Scale.v q2.h)) fun h => q11))) (@Tropic.fork q10
                                                                                 (nat_lit 8) (@Tropic.fork q10 (nat_lit 6) (fun h => Tropic.Step.cost q10 q11) (@Tropic.fork q10 (nat_lit 7) (fun (x32 : ℕ) => @HDiv.hDiv (NSA.Obj.El (fixed ℝ))
                                                                                 (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q15 (@Scale.R.val q3 10)) (fun h => q15))) (@Tropic.fork q10 (nat_lit 10) (@Tropic.fork q10 (nat_lit 9) (fun
                                                                                 (x32 : ℕ) => @Tropic.Op.sub q10 q17 (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q15 (@Scale.R.val q3 10))) (fun h =>
                                                                                 q17)) (Tropic.fork q10 11 (fun h => x) fun h => q18))))
                                                                               have q20 := Tropic.spot_intro q10 q19 4 (Tropic.Step.cost q10 (Scale.v q2.h)) 67 rfl rfl
                                                                               have q21 := Tropic.Mag.rootMark q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Scale.v q2.r) (Scale.v q2.h)) q11)
                                                                               have q22 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q21)
                                                                               have q23 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v q2.r) (Scale.v q2.h) q12) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))
                                                                               let q24 := Tropic.Step.two q10
                                                                               have q25 := Tropic.spot_intro q10 q19 3 (Scale.v q2.h) 67 rfl rfl
                                                                               have q26 := Tropic.Mag.twoMark q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Scale.v q2.r) (Scale.v q2.h)) q11)
                                                                               have q27 := Tropic.Mag.weak _ _ _ q24 _ _ q25 _ _ q20 (Tropic.Step.cost_lb q10 (Scale.v q2.h)) (Tropic.Step.cmp_z _ _ _ _ q23) q26
                                                                               have q28 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q20 q22) _ q27
                                                                               have q29 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 _ _ _ (@Tropic.Mag.ofOne q10 _ _ (@Tropic.spot_intro q10 _ 1 q12 67 rfl rfl))) _ q28
                                                                               have q30 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q10 _ 1 q12 67 rfl rfl) _ _ (@Tropic.spot_intro q10 _ 3 _ 67 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                                 (@And.right _ _ (@Settings.on_h q2))) q14 _ q29 (@Tropic.checked q10 q19 _ 67 rfl rfl)
                                                                               have q31 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v q2.h) q11 q12) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))
                                                                               have q32 := Tropic.Mag.weak _ _ _ q24 _ _ (Tropic.spot_intro q10 q19 5 q11 67 rfl rfl) _ _ (@Tropic.spot_intro q10 q19 6 _ 67 rfl rfl)
                                                                                 (Tropic.Step.cost_lb q10 q11) (Tropic.Step.cmp_z _ _ _ _ q31) q26
                                                                               have q33 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q10 q19 _ q11 _ (@Tropic.spot_intro q10 q19 6 _ 67 rfl rfl)
                                                                                 (@Tropic.Mag.rightMark q10 _ _ q11 q21)) _ q32
                                                                               have q34 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q19 _ _ (@Tropic.Mag.ofOne q10 q19 _ (Tropic.spot_intro q10 q19 1 q12 67 rfl rfl))) _ q33
                                                                               have q35 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q19 1 q12 67 rfl rfl) _ _ (Tropic.spot_intro q10 q19 5 q11 67 rfl rfl) (@Iff.mp _ _
                                                                                 (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))) q14 _ q34 (@Tropic.checked q10 q19 _ 67 rfl rfl)
                                                                               have q38 := fun (q8 : ¬Tropic.Cmp q10 q11 q5 q12) => have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q19 1 q12 67 rfl rfl) _ _
                                                                                 (Tropic.spot_intro q10 q19 2 q5 67 rfl rfl) q8 q14 _ (@Tropic.Mag.weak q10 q19 _ _ q5 _ (Tropic.spot_intro q10 q19 2 q5 67 rfl rfl) q12 _
                                                                                 (Tropic.spot_intro q10 q19 1 q12 67 rfl rfl) (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q13) (@Tropic.Mag.leftMark q10 _ _ _
                                                                                 (Tropic.Mag.leftMark _ _ _ _ q21))) (@Tropic.checked q10 q19 _ 67 rfl rfl) :); have q37 := (Tropic.Mag.joinOut _ _ _ _
                                                                                 (Tropic.Mag.joinOut _ _ _ _ q30 q35) q36 :); (Tropic.Mag.finish _ _ q37 :)
                                                                               have q39 := Tropic.Op.impApp _ _ (@Scale.res_approx q3 q5) (Classical.byContradiction q38)
                                                                               have q40 := @Iff.mp _ (¬Tropic.Cmp q10 q11 q12 q16) (@Iff.refl _) q39
                                                                               have q42 := Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro q10 q19 7 _ 67 rfl rfl) _ _ (Tropic.spot_intro q10 q19 8 q15 67 rfl rfl) _ _
                                                                                 (@Tropic.Op.scaleMul q10 _ q15 _ 10 1 (@Tropic.Op.flipMul q10 q15 _ _ (@Tropic.Op.divRow q10 q15 _)) (@Tropic.Op.scaleInv q10 _ 0 9
                                                                                 (@Tropic.Op.castRow q10 10)))
                                                                               have q43 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q10 q19 _ (@Tropic.Lin.radd q10 q19 _ _ (@Tropic.spot_intro q10 q19 9 _ 67 rfl rfl) _ _
                                                                                 (@Tropic.spot_intro q10 q19 7 _ 67 rfl rfl) q17 _ (@Tropic.spot_intro q10 q19 10 q17 67 rfl rfl) (@Tropic.Op.subRow q10 q17 _))) 10
                                                                               have q44 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q19 0 q16 67 rfl rfl) _ _ (Tropic.spot_intro q10 q19 8 q15 67 rfl rfl) _ _
                                                                                 (Tropic.spot_intro q10 q19 2 q5 67 rfl rfl) (Tropic.Op.subRow q10 q5 q15)
                                                                               have q45 := Tropic.Lin.rzPlus _ _ _ q42 _ (Tropic.Lin.rzPlus _ _ _ q43 _ q44)
                                                                               have q49 := Tropic.Mag.rootMark q10 (Tropic.Mag.join q10 (Scale.v (Params.d z.toParams)) q11)
                                                                               have q51 := Tropic.Mag.twoMark q10 (Tropic.Mag.join q10 (Scale.v (Params.d z.toParams)) q11)
                                                                               have q59 := Tropic.Lin.ofZero _ _ true q17 _ (@Tropic.Lin.rzNeg q10 q19 _ (@Tropic.Lin.radd q10 q19 q18 _ (Tropic.spot_intro q10 q19 12 q18 67 rfl rfl) q17 _
                                                                                 (Tropic.spot_intro q10 q19 10 q17 67 rfl rfl) x _ (@Tropic.spot_intro q10 q19 11 x 67 rfl rfl) (@Tropic.Op.subRow q10 x q17)))
                                                                               have q70 := Tropic.Mag.strong _ _ q11 _ _ _ (Tropic.spot_intro q10 q19 1 q12 67 rfl rfl) _ _ (Tropic.spot_intro q10 q19 2 q5 67 rfl rfl) (@Iff.mp _ _
                                                                                 (@Iff.refl _) (@And.right _ _ (@Params.gaps_d _))) q14
                                                                               have q73 := fun (q46 : Tropic.Promo q10 true q5 q17) => have q48 := (Tropic.Step.cmp_link _ q24 _ _ (Tropic.Step.promo_cmp _ _ _ _ q46)
                                                                                 (Tropic.Step.cmp_z _ _ _ _ q13) :); have q50 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q19 10 q17 67 rfl rfl) _ _
                                                                                 (Tropic.spot_intro q10 q19 1 q12 67 rfl rfl) (@Scale.R.mod q3 q4) q48 (Tropic.Mag.rightMark _ _ _ _ q49) :); have q52 := (Tropic.Mag.weak _ _ _ q24 _ _
                                                                                 (Tropic.spot_intro q10 q19 2 q5 67 rfl rfl) _ _ (Tropic.spot_intro q10 q19 10 q17 67 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q46)
                                                                                 (Tropic.Step.cmp_z _ _ _ _ q13) q51 :); have q53 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q19 1 q12 67 rfl rfl) _ _
                                                                                 (Tropic.spot_intro q10 q19 2 q5 67 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d _))) q14 _ (Tropic.Mag.plus _ _ _ _ q50 _ q52)
                                                                                 (@Tropic.checked q10 q19 _ 67 rfl rfl) :); have q55 := (fun (q47 : ¬Tropic.Cmp q10 q11 x q12) => have q54 := (Tropic.Mag.joinOut _ _ _ _ q53
                                                                                 (@Tropic.Mag.forceOut q10 q19 _ q11 q12 _ (Tropic.spot_intro q10 q19 1 q12 67 rfl rfl) x _ (@Tropic.spot_intro q10 q19 11 x 67 rfl rfl) q47 q14 _
                                                                                 (@Tropic.Mag.weak q10 q19 _ _ x _ (@Tropic.spot_intro q10 q19 11 x 67 rfl rfl) q12 _ (Tropic.spot_intro q10 q19 1 q12 67 rfl rfl) hx
                                                                                 (@Tropic.Step.cmp_z q10 q11 x q12 q47) (@Tropic.Mag.leftMark q10 _ _ q11 q49)) (@Tropic.checked q10 q19 _ 67 rfl rfl)) :); (Tropic.Mag.finish _ _ q54 :) :);
                                                                                 have q56 := (Tropic.Op.impApp _ _ (@Scale.res_approx q3 x) (Classical.byContradiction q55) :); have q57 := (@Iff.mp _ (¬Tropic.Cmp q10 q11 q12 q18)
                                                                                 (@Iff.refl _) q56 :); have q63 := (fun (q60 : Tropic.Promo q10 true q17 x) => have q61 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q10 q19 _ _ x _
                                                                                 (Tropic.spot_intro q10 q19 11 x 67 rfl rfl) q12 _ (Tropic.spot_intro q10 q19 1 q12 67 rfl rfl) hx (@Tropic.Step.cmp_link q10 q24 q17 x
                                                                                 (@Tropic.Step.promo_cmp q10 q17 x _ q60) q48) (@Tropic.Mag.rootMark q10 _)) _ (@Tropic.Mag.plus q10 q19 _ _ (@Tropic.Mag.weak q10 q19 _ q24 q5 _
                                                                                 (Tropic.spot_intro q10 q19 2 q5 67 rfl rfl) q17 _ (Tropic.spot_intro q10 q19 10 q17 67 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q46)
                                                                                 (Tropic.Step.cmp_z _ _ _ _ q13) (@Tropic.Mag.twoMark q10 _)) _ (@Tropic.Mag.weak q10 q19 _ q24 q17 _ (Tropic.spot_intro q10 q19 10 q17 67 rfl rfl) x _
                                                                                 (Tropic.spot_intro q10 q19 11 x 67 rfl rfl) (@Tropic.Step.promo_cmp q10 q17 x _ q60) q48 (@Tropic.Mag.twoMark q10 _))) :);
                                                                                 have q62 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q19 1 q12 67 rfl rfl) _ _ (Tropic.spot_intro q10 q19 2 q5 67 rfl rfl) (@Iff.mp _ _
                                                                                 (@Iff.refl _) (@And.right _ _ (@Params.gaps_d _))) q14 _ q61 (@Tropic.checked q10 q19 _ 67 rfl rfl) :); (Tropic.Mag.finish _ _ q62 :) :);
                                                                                 have q64 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q19 11 x 67 rfl rfl) q63 :); have q68 := (fun (q58 : ¬Tropic.Promo q10 false q17 q18) =>
                                                                                 have q65 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q19 12 q18 67 rfl rfl) q58 :); have q66 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                                 (Tropic.Pack.spot (Nat.pow 67 11))) q64 (Tropic.Pack.spot (Nat.pow 67 12)) q65 :); (Tropic.Lin.finish q10 q19 true q17 true (Tropic.Pack.spot (Nat.pow 67 10))
                                                                                 (Tropic.spot_intro q10 q19 10 q17 67 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 12))
                                                                                 (Tropic.Pack.spot (Nat.pow 67 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                 (Nat.pow 67 11))) (Tropic.Pack.spot (Nat.pow 67 12)))) (Tropic.Lin.plus _ _ _ _ _ q59 _ q66) 0 (@Tropic.checked q10 q19 _ 67 rfl rfl)
                                                                                 (Tropic.Step.promo_sign _ _ _ _ q46) :) :); have q69 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q68) :);
                                                                                 have q71 := (Tropic.Mag.plus _ _ _ _ q70 _ (@Tropic.Mag.plus q10 q19 q11 _ (@Tropic.Mag.weak q10 q19 q11 q24 q5 _
                                                                                 (Tropic.spot_intro q10 q19 2 q5 67 rfl rfl) q17 _ (Tropic.spot_intro q10 q19 10 q17 67 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q46)
                                                                                 (Tropic.Step.cmp_z _ _ _ _ q13) (@Tropic.Mag.twoMark q10 q11)) _ (@Tropic.Mag.weak q10 q19 q11 q24 q17 _ (Tropic.spot_intro q10 q19 10 q17 67 rfl rfl) q18 _
                                                                                 (Tropic.spot_intro q10 q19 12 q18 67 rfl rfl) q69 q48 (@Tropic.Mag.twoMark q10 q11))) :); have q72 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                 (Tropic.spot_intro q10 q19 12 q18 67 rfl rfl) _ _ (Tropic.spot_intro q10 q19 1 q12 67 rfl rfl) q57 (Tropic.Step.cmp_link _ q24 _ _ q69 q48) _ q71
                                                                                 (@Tropic.checked q10 q19 _ 67 rfl rfl) :); (Tropic.Mag.finish _ _ q72 :)
                                                                               have q74 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q19 10 q17 67 rfl rfl) q73
                                                                               have q75 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 10))) q74 10
                                                                               have q76 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q45) _ q75
                                                                               have q84 := And.left (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                                               have q85 := @Iff.mp (0 < q5) (¬Tropic.Good q10 true true q5) (Tropic.Op.ltNot q10 (Tropic.Step.zero q10) q5) q84
                                                                               have q91 := fun (q1 : ¬q4 ≤ q6 / 10) => have q79 := (fun (q77 : @Not (@Tropic.Good q10 true false (@Tropic.Op.sub q10 q17 (@HDiv.hDiv (NSA.Obj.El (fixed ℝ))
                                                                                 (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q15 (@Scale.R.val q3 10))))) => q1 (@Iff.mpr _ _ (@RTrop.le q3 q4 _) (@Iff.mpr _ _ (@Tropic.Op.leSub q10 q17 _)
                                                                                 (@Tropic.Step.sign_cover q10 _ q77))) :); have q80 := (Tropic.Lin.ofGood _ _ _ q5 _ _ _ (@Tropic.spot_intro q10 q19 9 _ 67 rfl rfl)
                                                                                 (Classical.byContradiction q79) :); have q81 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 67 9)) q80 10 :); have q87 := (fun
                                                                                 (q41 : ¬Tropic.Promo q10 true q5 q16) => have q82 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q19 0 q16 67 rfl rfl) q41 :);
                                                                                 have q83 := (Tropic.Lin.plus _ _ _ _ _ q81 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 0))) q82 :); (Tropic.Lin.finish q10 q19 true q5 true
                                                                                 (Tropic.Pack.spot (Nat.pow 67 2)) (Tropic.spot_intro q10 q19 2 q5 67 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 67 7)) 10) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 67 8)) 1))) (Tropic.Pack.plus
                                                                                 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 9)) (Tropic.Pack.spot (Nat.pow 67 7))) (Tropic.Pack.swap
                                                                                 (Tropic.Pack.spot (Nat.pow 67 10))))) 10) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 0)) (Tropic.Pack.spot (Nat.pow 67 8)))
                                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 2)))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 10))) 10)) (Tropic.Pack.plus
                                                                                 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 67 9)) 10) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 0))))) (Tropic.Lin.plus _ _ _ _ _ q76 _ q83) 0
                                                                                 (@Tropic.checked q10 q19 _ 67 rfl rfl) q85 :) :); have q88 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q87) :);
                                                                                 have q89 := (Tropic.Step.cmp_link _ q24 _ _ q88 (Tropic.Step.cmp_z _ _ _ _ q13) :); have q90 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                 (@Tropic.spot_intro _ _ 0 _ 67 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 67 rfl rfl) q40 q89 _ (@Tropic.Mag.plus q10 q19 q11 _ q70 _
                                                                                 (@Tropic.Mag.weak q10 q19 q11 q24 q5 _ (Tropic.spot_intro q10 q19 2 q5 67 rfl rfl) q16 _ (Tropic.spot_intro q10 q19 0 q16 67 rfl rfl) q88
                                                                                 (Tropic.Step.cmp_z _ _ _ _ q13) (@Tropic.Mag.twoMark q10 q11))) (@Tropic.checked q10 q19 _ 67 rfl rfl) :); (Tropic.Mag.finish _ _ q90 :)
                                                                               exact Classical.byContradiction q91)
  exact HX.Obj.rollIm_anti _ (aux (z.mod_changeDepth hs hp hm hn))

theorem change_ker_suffix (h : z.Sub s p m n) :
    (z.changeY s p m n).ker ≤
      (z.Y s p m).rollIm (z.B - z.G.res (z.changeDepth s p m n)) :=
  Hom.ker_suffix (z.free_Y_mass hs hp hm) (z.free_Y_mass hs hp hn) (z.change_suffix hs hp hm hn h)

end Plates
end OAI.NumberTheory.RankCircuits.Square
