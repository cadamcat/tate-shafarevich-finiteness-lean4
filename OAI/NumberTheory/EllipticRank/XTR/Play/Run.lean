-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.XTR.Play.Screen
public import OAI.NumberTheory.EllipticRank.XTR.Play.Output
public import OAI.NumberTheory.EllipticRank.XTR.Play.Connect
public import OAI.NumberTheory.EllipticRank.XTR.Play.Tower
public import OAI.NumberTheory.EllipticRank.XTR.Play.Build

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C}
variable {H : Scale} [Deep H] {μ : HX.Sig H} {B : HX H μ} {D : Lab B}
variable {Ω : NSA.Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V : C.Obj} {pos : 0 < V.dim}
variable [Cloudy Ω]
variable {I : NSA.Obj.{0}} [HFinite I] {k : Seats I} {m : Menu I}
variable {act : HPerm (Packet I) → HPerm Ω} {O : C.Obj} {P : Recipient B}
open Dither

namespace Deck
variable {d : Deck (room Ω pos)}

/-- From written deck: find variance band, slice, dither, carry vertically;
enforce Late statistics, live exchangeability and Accent; produce output. -/
private theorem playing (c : Carries O P) (store : Solid O V) (size : Seating k)
    (r : Sampling (fun p => every (tilt G).Col (act p)))
    (h : d.First) (ev : d.Even) (ac : d.Accent k m act) (p : d.Plays) (box : d.Box pathRad) :
    Show P m := by
  obtain ⟨b⟩ := h.band p
  have big : (tilt G).B⁻¹ ≺ₐ[peak G] b.slice.tray.share := by
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _ qi2 qi3 qi4 _ _
     let q2 := Tilt.B (tilt G)
     have q3 := @Band.slice _ qi1 κ C (room Ω pos) d b
     let q4 := Tray.share (Slice.tray q3)
     let q5 := Q 509800000
     have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
     let q9 := Tropic.Step.one q8
     let q11 := Q 509000000
     let q12 := Tropic.Step.zero q8
     have q14 := fun (q10 : Tropic.Good q8 false false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q8 true true q11) (Tropic.Op.ltNot q8 q12 q11) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q8 q11 true q10)
     let q15 := Scale.v polish
     have q16 := Tropic.Step.cmp_link q8 q15 q11 q9 (@And.right _ _ (@QS_cmp _)) q14
     have q17 := @Nat.le_of_ble_eq_true (Nat.succ 509800000) 510000000 rfl
     have q18 := @Iff.mp _ (¬Tropic.Cmp q8 q5 (Q 510000000) q9) (@Iff.refl _) (Q_gap q17)
     let q19 := Scale.R.val (Scale.res G q5)
     let q20 := q5 - q19
     let q21 := Tropic.Step.cost q8 q15
     let q22 := Scale.R.val (Scale.res G q15)
     let q23 := Tropic.Step.cost q8 q22
     let q24 := Scale.R.val q4
     let q25 := q24⁻¹
     let q26 := q15 - q22
     have q27 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q28 : (Tropic.Basis q8) := { base := 15, env := Tropic.fork q8 8 (Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q20) fun h => q9) (Tropic.fork q8 2 (fun h => q5) fun h => Q 510000000)) (Tropic.fork q8 5
                                        (Tropic.fork q8 4 (fun h => Tropic.Step.cost q8 q5) fun h => q19) (Tropic.fork q8 6 (fun h => q21) (Tropic.fork q8 7 (fun h => q11) fun h => q23)))) (Tropic.fork q8 13 (Tropic.fork q8 10
       (Tropic.fork q8 9 (fun h => q22) fun h => q15) (Tropic.fork q8 11 (fun h => Tropic.Op.sub q8 (Scale.R.val q2) q19) (Tropic.fork q8 12 (fun h => Scale.R.val q2) fun h => (Scale.R.val q2)⁻¹))) (Tropic.fork q8 15 (Tropic.fork q8 14
       (fun h => q24) fun h => q25) (Tropic.fork q8 16 (fun h => q26) (Tropic.fork q8 17 (fun h => 2) fun h => Tropic.Op.sub q8 2 q15)))) }
     have q29 := Tropic.spot_intro q8 q28 3 (Q 510000000) 15 rfl rfl
     have q30 := Tropic.Mag.rootMark q8 (Tropic.Mag.join q8 q5 (Scale.v G))
     have q31 := Tropic.Mag.weak _ _ _ _ _ _ q29 _ _ (Tropic.spot_intro q8 q28 1 q9 15 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q18) (Tropic.Mag.rightMark _ _ _ _ q30)
     have q32 := Tropic.checked q8 q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 15 3))))) 15 rfl rfl
     have q33 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q28 1 q9 15 rfl rfl) _ _ q29 q18 q16 _ q31 q32
     have q34 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 509800000 rfl
     have q35 := @Iff.mp _ (¬Tropic.Cmp q8 q11 q5 q9) (@Iff.refl _) (Q_gap q34)
     let q36 := Tropic.Step.two q8
     have q37 := Tropic.spot_intro q8 q28 4 (Tropic.Step.cost q8 q5) 15 rfl rfl
     have q38 := Tropic.Mag.twoMark q8 (Tropic.Mag.join q8 q5 (Scale.v G))
     have q39 := Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q8 q28 2 q5 15 rfl rfl) _ _ q37 (Tropic.Step.cost_lb q8 q5) (Tropic.Step.cmp_z _ _ _ _ q35) q38
     have q40 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 q28 _ q5 _ (@Tropic.spot_intro q8 q28 4 _ 15 rfl rfl) (@Tropic.Mag.leftMark q8 _ q5 _ q30)) _ q39
     have q41 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q28 _ _ (@Tropic.Mag.ofOne q8 q28 _ (Tropic.spot_intro q8 q28 1 q9 15 rfl rfl))) _ q40
     have q44 := fun (q6 : ¬Tropic.Cmp q8 (Scale.v G) q5 q9) => have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q28 1 q9 15 rfl rfl) _ _ (Tropic.spot_intro q8 q28 2 q5 15 rfl rfl) q6 q16 _ q41
       (@Tropic.checked q8 q28 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q33 q42) :)
     have q45 := Tropic.Op.impApp _ _ (@Scale.res_approx G q5) (Classical.byContradiction q44)
     have q46 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v G) q9 q20) (@Iff.refl _) q45
     have q54 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q28 1 q9 15 rfl rfl)
     have q55 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q54)
     have q58 := Tropic.Mag.ofUnit _ _ q36 _ (Tropic.Mag.negUnit _ _ _ q54)
     have q61 := fun (q59 : Tropic.Good q8 false false q21) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q59)
     have q65 := @Iff.mp _ (¬Tropic.Cmp q8 q36 q11 q9) (@Iff.refl _) (@And.right _ _ (@Q_large _))
     have q66 := Tropic.checked q8 q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 15 7))))) 15 rfl rfl
     have q68 := fun (q57 : Tropic.Cmp q8 q36 q21 q9) => have q62 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q28 6 q21 15 rfl rfl) _ _ (Tropic.spot_intro q8 q28 1 q9 15 rfl rfl) q57 q61 (Tropic.Mag.rootMark q8 q36) :);
       have q63 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q28 6 q21 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q58 _ q62) (@Tropic.checked q8 q28 _ 15 rfl rfl) :); have q64 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q8 q28 7 q11 15 rfl rfl) _ _ (Tropic.spot_intro q8 q28 1 q9 15 rfl rfl) (@And.right _ _ (@QS_cmp _)) q14 q63 :); have q67 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q28 1 q9 15 rfl rfl) _ _
       (Tropic.spot_intro q8 q28 7 q11 15 rfl rfl) q65 q16 _ q64 q66 :); (Tropic.Mag.finish _ _ q67 :)
     have q71 := fun (q69 : Tropic.Good q8 false false q23) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q69)
     have q75 := Tropic.Step.cmp_link _ q36 _ _ (Tropic.Step.cost_ub _ _ q68) q61
     have q89 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ q54
     have q92 := Tropic.spot_intro q8 q28 12 (Scale.R.val q2) 15 rfl rfl
     have q93 := Tropic.spot_intro q8 q28 13 ((Scale.R.val q2)⁻¹) 15 rfl rfl
     have q102 := fun (q98 : Tropic.Good q8 false false q24) => have q99 := (Iff.mpr (Tropic.Step.inv_good q8 q24 q25 rfl false false) q98 :); have q100 := (Iff.mp (Tropic.Step.inv_good q8 q24 q25 rfl true true)
       (Tropic.Step.of_zero q8 q25 true q99) :); (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q24) (¬Tropic.Good q8 true true q24) (Tropic.Op.ltNot q8 q12 q24) (@Iff.mp _ _ (@RTrop.lt G _ q4)
                                                    (@Tray.share_pos G κ C _ _)) q100 :)
     have q103 := Tropic.Step.inv_good q8 (Scale.R.val q2) ((Scale.R.val q2)⁻¹) rfl false false
     have q107 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q28 10 q15 15 rfl rfl) _ _ (Tropic.spot_intro q8 q28 1 q9 15 rfl rfl) (@And.left _ _ (@QS_cmp _)) q75 (Tropic.Mag.rootMark q8 q11)
     have q112 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q8 q28 14 q24 15 rfl rfl) _ _ (Tropic.spot_intro q8 q28 15 q25 15 rfl rfl) rfl q102
     have q113 := Tropic.Mag.ofUnit _ _ q11 _ q112
     have q118 := fun (q116 : Tropic.Good q8 false false q25) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q24) (¬Tropic.Good q8 true true q24) (Tropic.Op.ltNot q8 q12 q24) (@Iff.mp _ _ (@RTrop.lt G _ q4)
       (@Tray.share_pos G κ C _ _)) (@Iff.mp _ _ (Tropic.Step.inv_good q8 q24 q25 rfl true true) (@Tropic.Step.of_zero q8 q25 _ q116))
     have q122 := Tropic.Lin.ofZero _ _ true q19 _ (@Tropic.Lin.rzNeg q8 q28 _ (@Tropic.Lin.radd q8 q28 _ _ (@Tropic.spot_intro q8 q28 11 _ 15 rfl rfl) q19 _ (Tropic.spot_intro q8 q28 5 q19 15 rfl rfl) _ _ q92 (@Tropic.Op.subRow q8 _ q19)))
     have q123 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q8 _ q19) (@Iff.mp _ _ (@RTrop.eq G q2 _) (@tilt_B G qi1)))
     have q124 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (@Tropic.spot_intro q8 q28 11 _ 15 rfl rfl) q123
     have q142 := Tropic.Lin.ofZero _ _ false q22 _ (@Tropic.Lin.rzNeg q8 q28 _ (@Tropic.Lin.radd q8 q28 q26 _ (Tropic.spot_intro q8 q28 16 q26 15 rfl rfl) q22 _ (Tropic.spot_intro q8 q28 9 q22 15 rfl rfl) q15 _
       (Tropic.spot_intro q8 q28 10 q15 15 rfl rfl) (@Tropic.Op.subRow q8 q15 q22)))
     have q156 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzPlus q8 q28 _ (@Tropic.Lin.rscale q8 q28 _ _ (@Tropic.spot_intro q8 q28 17 _ 15 rfl rfl) q9 _ (Tropic.spot_intro q8 q28 1 q9 15 rfl rfl) 1 2 (@Tropic.Op.castRow q8 2)) _
       (@Tropic.Lin.radd q8 q28 _ _ (@Tropic.spot_intro q8 q28 18 _ 15 rfl rfl) q15 _ (Tropic.spot_intro q8 q28 10 q15 15 rfl rfl) _ _ (@Tropic.spot_intro q8 q28 17 _ 15 rfl rfl) (@Tropic.Op.subRow q8 _ q15)))
     have q158 := Tropic.spot_intro q8 q28 18 (Tropic.Op.sub q8 2 q15) 15 rfl rfl
     have q159 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 2 q15)) (Tropic.Op.leSub q8 2 q15) (Scale.two_le (QS 509000000))
     have q162 := fun (q155 : ¬Tropic.Promo q8 true q9 q15) => have q157 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q28 10 q15 15 rfl rfl) q155 :); have q160 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 15 10))) q157 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 18))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q158 q159) :);
       (Tropic.Lin.finish q8 q28 true q9 true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q8 q28 1 q9 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 17)) 1)
          (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 18)) (Tropic.Pack.spot (Nat.pow 15 10))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 15 17))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 18))))) (Tropic.Lin.plus _ _ _ _ _ q156 _ q160) 1 (@Tropic.checked q8 q28 _ 15 rfl rfl)
          (Tropic.Step.pos_one q8) :)
     have q163 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q162)
     have q167 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q8 q28 8 q23 15 rfl rfl)
     have q174 := @Iff.mp _ (¬Tropic.Cmp q8 q36 q5 q9) (@Iff.refl _) (@And.right _ _ (@Q_large _))
     have q175 := Tropic.checked q8 q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 15 12)) (Tropic.Pack.spot (Nat.pow 15 13)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 14)))) (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 15 14)) (Tropic.Pack.spot (Nat.pow 15 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))))))) 15 rfl rfl
     have q215 := fun (q1 : ¬Much (peak G) q2⁻¹ q4) => have q96 := (fun (q95 : ¬Grow (peak G) q4 q2⁻¹) => q1 (@Iff.mpr _ _ (@Iff.refl _) q95) :); have q97 := (@Iff.mp _ (Tropic.Cmp q8 q22 q24 (Scale.R.val q2)⁻¹) (@RTrop.grow G (peak G) q4
       (q2⁻¹)) (Classical.byContradiction q96) :); have q105 := (fun (q94 : Tropic.Good q8 false false (Scale.R.val q2)) => Tropic.Step.cmp_link _ _ _ _ q97 q102 (Iff.mpr q103 q94) :); have q106 := (Tropic.Mag.negUnit _ _ _
       (Tropic.Mag.ofInv _ _ _ _ q92 _ _ q93 rfl q105) :); have q114 := (Tropic.Mag.ofUnit _ _ q11 _ q106 :); have q205 := (fun (q48 : Tropic.Promo q8 true q5 q19) => have q120 := (Tropic.Mag.weak _ _ _ q36 _ _
       (Tropic.spot_intro q8 q28 2 q5 15 rfl rfl) _ _ (Tropic.spot_intro q8 q28 5 q19 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q48) (Tropic.Step.cmp_z _ _ _ _ q35) (Tropic.Mag.twoMark q8 q11) :); have q127 := (fun
       (q121 : ¬Tropic.Promo q8 true q19 (Scale.R.val q2)) => have q125 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q92 q121) (Tropic.Pack.spot
       (Nat.pow 15 11)) q124 :); (Tropic.Lin.finish q8 q28 true q19 true (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.spot_intro q8 q28 5 q19 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 15 11)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Pack.spot (Nat.pow 15 11))))
       (Tropic.Lin.plus _ _ _ _ _ q122 _ q125) 0 (@Tropic.checked q8 q28 _ 15 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q48) :) :); have q128 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q127) :);
       have q129 := (Tropic.Step.cmp_link _ q36 _ _ (Tropic.Step.promo_cmp _ _ _ _ q48) (Tropic.Step.cmp_z _ _ _ _ q35) :); have q130 := (Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q8 q28 5 q19 15 rfl rfl) _ _ q92 q128 q129
       (Tropic.Mag.twoMark q8 q11) :); have q150 := (fun (q52 : Tropic.Promo q8 true q15 q22) => have q76 := (Tropic.Step.cmp_link _ q36 _ _ (Tropic.Step.promo_cmp _ _ _ _ q52) q75 :); have q77 := (Tropic.Mag.weak _ _ _ q36 _ _
       (Tropic.spot_intro q8 q28 9 q22 15 rfl rfl) _ _ (Tropic.spot_intro q8 q28 8 q23 15 rfl rfl) (Tropic.Step.cost_lb q8 q22) q76 (Tropic.Mag.rootMark q8 q36) :); have q83 := (fun (q56 : Tropic.Cmp q8 q36 q23 q9) =>
       have q72 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q28 8 q23 15 rfl rfl) _ _ (Tropic.spot_intro q8 q28 1 q9 15 rfl rfl) q56 q71 (Tropic.Mag.rootMark q8 q36) :); have q73 := (Tropic.Mag.forceMark _ _ _ _ _
       (Tropic.spot_intro q8 q28 8 q23 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q58 _ q72) (@Tropic.checked q8 q28 _ 15 rfl rfl) :); have q74 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q8 q28 8 q23 15 rfl rfl) q73 :);
       have q78 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q74 _ q77) _ (@Tropic.Mag.plus q8 q28 q36 _ (@Tropic.Mag.weak q8 q28 q36 q36 q21 _ (Tropic.spot_intro q8 q28 6 q21 15 rfl rfl) q15 _
       (Tropic.spot_intro q8 q28 10 q15 15 rfl rfl) (Tropic.Step.cost_ub _ _ q68) q61 (Tropic.Mag.rootMark q8 q36)) _ (@Tropic.Mag.weak q8 q28 q36 q36 q15 _ (Tropic.spot_intro q8 q28 10 q15 15 rfl rfl) q22 _
       (Tropic.spot_intro q8 q28 9 q22 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q52) q75 (Tropic.Mag.rootMark q8 q36))) :); have q79 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q28 6 q21 15 rfl rfl) _ q78
       (@Tropic.checked q8 q28 _ 15 rfl rfl) :); have q80 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q8 q28 6 q21 15 rfl rfl) q79 :); have q81 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q36 _ q54) _ q80 :);
       have q82 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q28 1 q9 15 rfl rfl) _ _ (Tropic.spot_intro q8 q28 6 q21 15 rfl rfl) q68 q16 _ q81 (@Tropic.checked q8 q28 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q82 :) :);
       have q84 := (Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q8 q28 8 q23 15 rfl rfl) _ _ (Tropic.spot_intro q8 q28 9 q22 15 rfl rfl) (Tropic.Step.cost_ub _ _ q83) q71 (Tropic.Mag.twoMark q8 (Scale.v G)) :);
       have q85 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q28 9 q22 15 rfl rfl) _ _ (Tropic.spot_intro q8 q28 1 q9 15 rfl rfl) (@Scale.R.mod G (Scale.res G q15)) q76 (Tropic.Mag.rootMark q8 (Scale.v G)) :);
       have q86 := (Tropic.Mag.plus _ _ _ _ q55 _ (Tropic.Mag.plus _ _ _ _ q84 _ q85) :); have q87 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q28 8 q23 15 rfl rfl) _ q86 (@Tropic.checked q8 q28 _ 15 rfl rfl) :);
       have q88 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q8 q28 8 q23 15 rfl rfl) q87 :); have q90 := (Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q8 q28 9 q22 15 rfl rfl) _ _ (Tropic.spot_intro q8 q28 8 q23 15 rfl rfl)
       (Tropic.Step.cost_lb q8 q22) q76 (Tropic.Mag.twoMark q8 (Scale.v G)) :); have q134 := (fun (q91 : Tropic.Cmp q8 q36 q22 q15) => have q108 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q28 9 q22 15 rfl rfl) _ _
       (Tropic.spot_intro q8 q28 10 q15 15 rfl rfl) q91 q76 (Tropic.Mag.twoMark q8 q11) :); have q109 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q28 q11 _ (@Tropic.Mag.ofUnit q8 q28 q11 _ (Tropic.Mag.negUnit _ _ _ q54)) _
       (@Tropic.Mag.weak q8 q28 q11 q36 q23 _ (Tropic.spot_intro q8 q28 8 q23 15 rfl rfl) q22 _ (Tropic.spot_intro q8 q28 9 q22 15 rfl rfl) (Tropic.Step.cost_ub _ _ q83) q71 (@Tropic.Mag.twoMark q8 q11))) _
       (Tropic.Mag.plus _ _ _ _ q107 _ q108) :); have q110 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q28 8 q23 15 rfl rfl) _ q109 (@Tropic.checked q8 q28 _ 15 rfl rfl) :); have q111 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q8 q28 14 q24 15 rfl rfl) _ _ q93 q97 q102 q110 :); have q115 := (Tropic.Mag.plus _ _ _ _ q111 _ q113 :); have q119 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q28 15 q25 15 rfl rfl) _ _
       (Tropic.spot_intro q8 q28 1 q9 15 rfl rfl) (@Iff.mp _ _ (@RTrop.grow G _ _ _) (@Slice.thick G κ C _ _ _ _ _ _ _ q3)) q118 q110 :); have q131 := (Tropic.Mag.plus _ _ _ _ q119 _ (Tropic.Mag.plus _ _ _ _ q120 _ q130) :);
       have q132 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q114 _ q115) _ q131 :); have q133 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q28 1 q9 15 rfl rfl) _ _
       (Tropic.spot_intro q8 q28 2 q5 15 rfl rfl) q35 q16 _ q132 (@Tropic.checked q8 q28 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q133 :) :); have q135 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _
       (Tropic.spot_intro q8 q28 10 q15 15 rfl rfl) _ _ (Tropic.spot_intro q8 q28 9 q22 15 rfl rfl) q134 q75 :); have q136 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q89 _ q88) _ (Tropic.Mag.plus _ _ _ _ q90 _ q135) :);
       have q138 := (fun (q53 : ¬Tropic.Cmp q8 (Scale.v G) q15 q9) => have q137 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q28 1 q9 15 rfl rfl) _ _ (Tropic.spot_intro q8 q28 10 q15 15 rfl rfl) q53 q16 _ q136
       (@Tropic.checked q8 q28 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q137 :) :); have q139 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q15) (Classical.byContradiction q138) :); have q140 := (@Iff.mp _ (¬Tropic.Cmp q8
       (Scale.v G) q9 q26) (@Iff.refl _) q139 :); have q143 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q8 q28 10 q15 15 rfl rfl) q134 :); have q147 := (fun (q141 : ¬Tropic.Cmp q8 q36 q22 q26) =>
       have q144 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q28 16 q26 15 rfl rfl) q141 :); have q145 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))) q143 (Tropic.Pack.spot
       (Nat.pow 15 16)) q144 :); (Tropic.Lin.finish q8 q28 false q22 true (Tropic.Pack.spot (Nat.pow 15 9)) (Tropic.spot_intro q8 q28 9 q22 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 15 16)) (Tropic.Pack.spot (Nat.pow 15 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))) (Tropic.Pack.spot
       (Nat.pow 15 16)))) (Tropic.Lin.plus _ _ _ _ _ q142 _ q145) 0 (@Tropic.checked q8 q28 _ 15 rfl rfl) q76 :) :); have q148 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q147) q76 :);
       have q149 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q28 16 q26 15 rfl rfl) _ _ (Tropic.spot_intro q8 q28 1 q9 15 rfl rfl) q140 q148 _ (@Tropic.Mag.plus q8 q28 _ _ (@Tropic.Mag.plus q8 q28 _ _ q55 _
       (@Tropic.Mag.scaleLB q8 q28 _ q22 _ (Tropic.spot_intro q8 q28 8 q23 15 rfl rfl))) _ (@Tropic.Mag.plus q8 q28 _ _ q84 _ (@Tropic.Mag.weak q8 q28 _ q36 q22 _ (Tropic.spot_intro q8 q28 9 q22 15 rfl rfl) q26 _
       (Tropic.spot_intro q8 q28 16 q26 15 rfl rfl) (Classical.byContradiction q147) q76 (Tropic.Mag.twoMark q8 (Scale.v G))))) (@Tropic.checked q8 q28 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q149 :) :);
       have q151 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q28 9 q22 15 rfl rfl) q150 :); have q165 := (fun (q51 : ¬Tropic.Promo q8 true q15 q26) => have q152 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
       (Tropic.spot_intro q8 q28 16 q26 15 rfl rfl) q51 :); have q153 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))) q151 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 16))) q152 :);
       have q154 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q28 _ q15 _ (@Tropic.Lin.radd q8 q28 q26 _ (Tropic.spot_intro q8 q28 16 q26 15 rfl rfl) q22 _ (@Tropic.spot_intro q8 q28 9 q22 15 rfl rfl) q15 _
       (Tropic.spot_intro q8 q28 10 q15 15 rfl rfl) (@Tropic.Op.subRow q8 q15 q22))) _ q153 :); (Tropic.Lin.finish q8 q28 true q15 true (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.spot_intro q8 q28 10 q15 15 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 16)) (Tropic.Pack.spot (Nat.pow 15 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 16))))) q154 0 (@Tropic.checked q8 q28 _ 15 rfl rfl) q163 :) :); have q166 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q165) :); have q177 := (fun
       (q168 : Tropic.Cmp q8 q36 q23 q9) => have q169 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q28 14 q24 15 rfl rfl) _ _ q93 q97 q102 (@Tropic.Mag.forceMark q8 q28 q36 q22 _ (Tropic.spot_intro q8 q28 8 q23 15 rfl rfl) _
       (@Tropic.Mag.plus q8 q28 q36 _ q58 _ (@Tropic.Mag.weak q8 q28 q36 q36 q23 _ (Tropic.spot_intro q8 q28 8 q23 15 rfl rfl) q9 _ (Tropic.spot_intro q8 q28 1 q9 15 rfl rfl) q168 q71 (Tropic.Mag.rootMark q8 q36)))
       (@Tropic.checked q8 q28 _ 15 rfl rfl)) :); have q170 := (Tropic.Mag.plus _ _ _ _ q169 _ (Tropic.Mag.ofUnit _ _ q36 _ q112) :); have q171 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q28 q36 _ q106) _ q170 :);
       have q172 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q28 15 q25 15 rfl rfl) _ _ (Tropic.spot_intro q8 q28 1 q9 15 rfl rfl) (@Iff.mp _ _ (@RTrop.grow G _ _ _) (@Slice.thick G κ C _ _ _ _ _ _ _ q3)) q118
       (@Tropic.Mag.forceMark q8 q28 q36 q22 _ (Tropic.spot_intro q8 q28 8 q23 15 rfl rfl) _ (@Tropic.Mag.plus q8 q28 q36 _ q58 _ (@Tropic.Mag.weak q8 q28 q36 q36 q23 _ (Tropic.spot_intro q8 q28 8 q23 15 rfl rfl) q9 _
       (Tropic.spot_intro q8 q28 1 q9 15 rfl rfl) q168 q71 (Tropic.Mag.rootMark q8 q36))) (@Tropic.checked q8 q28 _ 15 rfl rfl)) :); have q173 := (Tropic.Mag.plus _ _ _ _ q172 _ (@Tropic.Mag.plus q8 q28 q36 _
       (@Tropic.Mag.weak q8 q28 q36 q36 q5 _ (Tropic.spot_intro q8 q28 2 q5 15 rfl rfl) q19 _ (Tropic.spot_intro q8 q28 5 q19 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q48) (Tropic.Step.cmp_z _ _ _ _ q35) (Tropic.Mag.rootMark q8 q36)) _
       (@Tropic.Mag.weak q8 q28 q36 q36 q19 _ (Tropic.spot_intro q8 q28 5 q19 15 rfl rfl) _ _ q92 q128 q129 (Tropic.Mag.rootMark q8 q36))) :); have q176 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q28 1 q9 15 rfl rfl) _ _
       (Tropic.spot_intro q8 q28 2 q5 15 rfl rfl) q174 q16 _ (Tropic.Mag.plus _ _ _ _ q171 _ q173) q175 :); (Tropic.Mag.finish _ _ q176 :) :); have q178 := (Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q8 q28 8 q23 15 rfl rfl) _ _
       (Tropic.spot_intro q8 q28 9 q22 15 rfl rfl) (Tropic.Step.cost_ub _ _ q177) q71 (Tropic.Mag.twoMark q8 (Scale.v G)) :); have q188 := (fun (q180 : Tropic.Cmp q8 q36 q22 q15) => have q181 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.plus q8 q28 q11 _ (@Tropic.Mag.ofUnit q8 q28 q11 _ (Tropic.Mag.negUnit _ _ _ q54)) _ (@Tropic.Mag.weak q8 q28 q11 q36 q23 _ (Tropic.spot_intro q8 q28 8 q23 15 rfl rfl) q22 _ (Tropic.spot_intro q8 q28 9 q22 15 rfl rfl)
       (Tropic.Step.cost_ub _ _ q177) q71 (Tropic.Mag.twoMark q8 q11))) _ (@Tropic.Mag.plus q8 q28 q11 _ q107 _ (@Tropic.Mag.weak q8 q28 q11 q36 q22 _ (Tropic.spot_intro q8 q28 9 q22 15 rfl rfl) q15 _
       (Tropic.spot_intro q8 q28 10 q15 15 rfl rfl) q180 (@Tropic.Step.cmp_link q8 q36 q23 q22 (Tropic.Step.cost_ub _ _ q177) q71) (Tropic.Mag.twoMark q8 q11))) :); have q182 := (Tropic.Mag.forceMark _ _ _ _ _
       (Tropic.spot_intro q8 q28 8 q23 15 rfl rfl) _ q181 (@Tropic.checked q8 q28 _ 15 rfl rfl) :); have q183 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q28 14 q24 15 rfl rfl) _ _ q93 q97 q102 q182 :);
       have q184 := (Tropic.Mag.plus _ _ _ _ q114 _ (Tropic.Mag.plus _ _ _ _ q183 _ q113) :); have q185 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q28 15 q25 15 rfl rfl) _ _ (Tropic.spot_intro q8 q28 1 q9 15 rfl rfl) (@Iff.mp _ _
       (@RTrop.grow G _ _ _) (@Slice.thick G κ C _ _ _ _ _ _ _ q3)) q118 q182 :); have q186 := (Tropic.Mag.plus _ _ _ _ q185 _ (Tropic.Mag.plus _ _ _ _ q120 _ q130) :); have q187 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q8 q28 1 q9 15 rfl rfl) _ _ (Tropic.spot_intro q8 q28 2 q5 15 rfl rfl) q35 q16 _ (Tropic.Mag.plus _ _ _ _ q184 _ q186) q175 :); (Tropic.Mag.finish _ _ q187 :) :);
       have q189 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q8 q28 10 q15 15 rfl rfl) q188 :); have q192 := (Tropic.Step.cmp_link _ q36 _ _ (Tropic.Step.cost_ub _ _ q177) q71 :); have q194 := (fun
       (q179 : ¬Tropic.Cmp q8 q36 q22 q26) => have q190 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q28 16 q26 15 rfl rfl) q179 :); have q191 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 15 10))) q189 (Tropic.Pack.spot (Nat.pow 15 16)) q190 :); (Tropic.Lin.finish q8 q28 false q22 true (Tropic.Pack.spot (Nat.pow 15 9)) (Tropic.spot_intro q8 q28 9 q22 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 16)) (Tropic.Pack.spot (Nat.pow 15 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10)))
       (Tropic.Pack.spot (Nat.pow 15 16)))) (Tropic.Lin.plus _ _ _ _ _ q142 _ q191) 0 (@Tropic.checked q8 q28 _ 15 rfl rfl) q192 :) :); have q195 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q28 9 q22 15 rfl rfl) _ _
       (Tropic.spot_intro q8 q28 16 q26 15 rfl rfl) (Classical.byContradiction q194) q192 (Tropic.Mag.twoMark q8 (Scale.v G)) :); have q196 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q55 _ q167) _
       (Tropic.Mag.plus _ _ _ _ q178 _ q195) :); have q198 := (fun (q50 : ¬Tropic.Cmp q8 (Scale.v G) q9 q26) => have q197 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q28 16 q26 15 rfl rfl) _ _
       (Tropic.spot_intro q8 q28 1 q9 15 rfl rfl) q50 (Tropic.Step.cmp_link _ q36 _ _ q166 q75) _ q196 (@Tropic.checked q8 q28 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q197 :) :); have q200 := (fun (q49 : Tropic.Cmp q8
       (Scale.v G) q15 q9) => @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v G) q9 q26) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q15) q49) (Classical.byContradiction q198) :); have q201 := (Tropic.Mag.forceMark _ _ _ _ _
       (Tropic.spot_intro q8 q28 8 q23 15 rfl rfl) _ (@Tropic.Mag.plus q8 q28 _ _ q55 _ (@Tropic.Mag.plus q8 q28 _ _ q178 _ (@Tropic.Mag.weak q8 q28 _ _ q22 _ (Tropic.spot_intro q8 q28 9 q22 15 rfl rfl) q9 _
       (Tropic.spot_intro q8 q28 1 q9 15 rfl rfl) (@Scale.R.mod G (Scale.res G q15)) q192 (Tropic.Mag.rootMark q8 (Scale.v G))))) (@Tropic.checked q8 q28 _ 15 rfl rfl) :); have q202 := (Tropic.Mag.marked _ _ _ _ _
       (Tropic.spot_intro q8 q28 8 q23 15 rfl rfl) q201 :); have q203 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q89 _ q202) _ (@Tropic.Mag.plus q8 q28 _ _ (@Tropic.Mag.weak q8 q28 _ q36 q22 _
       (Tropic.spot_intro q8 q28 9 q22 15 rfl rfl) q23 _ (Tropic.spot_intro q8 q28 8 q23 15 rfl rfl) (Tropic.Step.cost_lb q8 q22) q192 (Tropic.Mag.twoMark q8 (Scale.v G))) _ (@Tropic.Mag.strong q8 q28 _ q36 q15 _
       (Tropic.spot_intro q8 q28 10 q15 15 rfl rfl) q22 _ (Tropic.spot_intro q8 q28 9 q22 15 rfl rfl) q188 q75)) :); have q204 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q28 1 q9 15 rfl rfl) _ _
       (Tropic.spot_intro q8 q28 10 q15 15 rfl rfl) q200 q16 _ q203 (@Tropic.checked q8 q28 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q204 :) :); have q206 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
       (Tropic.spot_intro q8 q28 5 q19 15 rfl rfl) q205 :); have q211 := (fun (q47 : ¬Tropic.Promo q8 true q5 q20) => have q207 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q28 0 q20 15 rfl rfl) q47 :);
       have q208 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) q206 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q207 :); have q209 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q28 _ q5 _
       (@Tropic.Lin.radd q8 q28 q20 _ (@Tropic.spot_intro q8 q28 0 q20 15 rfl rfl) q19 _ (@Tropic.spot_intro q8 q28 5 q19 15 rfl rfl) q5 _ (Tropic.spot_intro q8 q28 2 q5 15 rfl rfl) (@Tropic.Op.subRow q8 q5 q19))) _ q208 :);
       (Tropic.Lin.finish q8 q28 true q5 true (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.spot_intro q8 q28 2 q5 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot
       (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))) q209 0
       (@Tropic.checked q8 q28 _ 15 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q8 q12 q5) (@And.left _ _ (@Q_large _))) :) :); have q212 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q211) :);
       have q213 := (Tropic.Step.cmp_link _ q36 _ _ q212 (Tropic.Step.cmp_z _ _ _ _ q35) :); have q214 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 15 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 15 rfl rfl) q46 q213 _
       (@Tropic.Mag.plus q8 q28 _ _ (@Tropic.Mag.strong q8 q28 _ q11 q9 _ (Tropic.spot_intro q8 q28 1 q9 15 rfl rfl) q5 _ (Tropic.spot_intro q8 q28 2 q5 15 rfl rfl) q35 q16) _ (@Tropic.Mag.weak q8 q28 _ q36 q5 _
       (Tropic.spot_intro q8 q28 2 q5 15 rfl rfl) q20 _ (Tropic.spot_intro q8 q28 0 q20 15 rfl rfl) q212 (Tropic.Step.cmp_z _ _ _ _ q35) (Tropic.Mag.twoMark q8 (Scale.v G)))) (@Tropic.checked q8 q28 _ 15 rfl rfl) :);
       (Tropic.Mag.finish _ _ q214 :)
     exact Classical.byContradiction q215)
  obtain ⟨A⟩ := screen b.slice.packed big
  have store' := store.project A big
  obtain ⟨e,ex,eb,ep,em⟩ := dance p box b.slice A
  obtain ⟨W,ok,wt,z,recip,zb,zp,safe,zx,zm⟩ :=
    carry c store'.stack store'.mass Cloudy.fits eb ep
  have late := h.late p ev b (ex.trans zx) (by (set_option backward.isDefEq.respectTransparency false in
                                                let q2 := Q 0
                                                let q3 := q2 * 1
                                                have q4 := @Nat.le_of_ble_eq_true (Nat.succ 0) 503000000 rfl
                                                have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                let q7 := Tropic.Step.one q6
                                                have q8 := @Iff.mp _ (¬Tropic.Cmp q6 q2 (Q 503000000) q7) (@Iff.refl _) (Q_gap q4)
                                                have q9 := Tropic.Step.cmp_link q6 (Scale.v accuracy) (Q 503000000) q7 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8)
                                                have q10 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q2) (Tropic.fork q6 3
                                                  (fun h => q2) fun h => Q 503000000)) }) 0 q7 9 rfl rfl
                                                have q11 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q6 (Scale.v accuracy) q2) _ (Tropic.Mag.ofOne _ _ _ q10)
                                                have q12 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q2) (Tropic.fork q6 3
                                                  (fun h => q2) fun h => Q 503000000)) }) 2 (Tropic.Step.cost q6 q2) 9 rfl rfl
                                                have q13 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Scale.v accuracy) q2)
                                                have q14 := Tropic.Mag.marked _ _ _ _ _ q12 (Tropic.Mag.rightMark _ _ _ _ q13)
                                                have q17 := fun (q15 : Tropic.Good q6 false false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q6 true true q2) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q2) (@And.left _ _ (@Q_large _))
                                                  (Tropic.Step.of_zero q6 q2 true q15)
                                                let q18 := Tropic.Step.two q6
                                                have q19 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q2) (Tropic.fork q6 3
                                                  (fun h => q2) fun h => Q 503000000)) }) 3 q2 9 rfl rfl
                                                have q20 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Scale.v accuracy) q2)
                                                have q21 := Tropic.Mag.weak _ _ _ q18 _ _ q19 _ _ q12 (Tropic.Step.cost_lb q6 q2) q17 q20
                                                have q23 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q6 _ q3 _ (@Tropic.spot_intro q6 _ 1 q3 9 rfl rfl) q2 _ q19 1 1 (@Tropic.Op.scaleMul q6 q7 q2 q3 1 1 (@Tropic.Op.flipMul q6 q2 q7 q3 rfl)
                                                  (@Tropic.Op.oneRow q6)))
                                                have q29 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q2) (Tropic.fork q6 3
                                                  (fun h => q2) fun h => Q 503000000)) }) 1 q3 9 rfl rfl
                                                have q30 := Tropic.checked q6 ({ base := 9, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q2) (Tropic.fork q6 3 (fun h =>
                                                  q2) fun h => Q 503000000)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                  (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
                                                have q32 := Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ (@Tropic.spot_intro q6 _ 4 _ 9 rfl rfl) q8 q9 _ (@Tropic.Mag.weak q6 _ _ _ _ _ (@Tropic.spot_intro q6 _ 4 _ 9 rfl rfl) q7 _ q10
                                                  (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8) (@Tropic.Mag.leftMark q6 _ _ q2 q13)) (@Tropic.checked q6 _ _ 9 rfl rfl)
                                                have q34 := fun (q1 : ¬Scale.Mod accuracy q3) => have q26 := (fun (q22 : ¬Tropic.Cmp q6 q18 q3 q2) => have q24 := (Tropic.Lin.plus q6
                                                  ({ base := 9, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q2) (Tropic.fork q6 3 (fun h => q2) fun h =>
                                                  Q 503000000)) }) false q3 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9 1)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                  (Nat.pow 9 3)) 1)))) (Tropic.Lin.ofZero _ _ false q3 _ q23) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q19 q22) :); (Tropic.Lin.finish q6
                                                  ({ base := 9, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q2) (Tropic.fork q6 3 (fun h => q2) fun h =>
                                                  Q 503000000)) }) false q3 true (Tropic.Pack.spot (Nat.pow 9 1)) (@Tropic.spot_intro q6 _ 1 q3 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                                  (Tropic.Pack.spot (Nat.pow 9 1)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9 3)) 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) q24 0
                                                  (@Tropic.checked q6 _ _ 9 rfl rfl) (Tropic.Step.cmp_z q6 (Scale.v accuracy) q3 q7 q1) :) :); have q27 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 1 q3 9 rfl rfl) _ _ q19
                                                  (Classical.byContradiction q26) (Tropic.Step.cmp_z q6 (Scale.v accuracy) q3 q7 q1) q20 :); have q28 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q11 _ q14) _
                                                  (Tropic.Mag.plus _ _ _ _ q21 _ q27) :); have q31 := (Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ q29 q1 q9 _ q28 q30 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q31 q32) :)
                                                exact Classical.byContradiction q34)) zp
  have sh (g) (q : d.Rest g) : d.Shadow z g (every (tilt G).Col g) :=
    fun _ _ _ y => zm _ _ _ (em g (q.raw p) _ _ y)
  exact output late (ev.release (fun g q => ⟨_,sh g q⟩)) zb recip safe size
    (ac.send (fun _ q => sh _ q)) r

/-- Write programs via `Writes` then play. -/
theorem play (fields : Fields O P) (store : Solid O V) (size : Seating k)
    (r : Sampling (fun p => every (tilt G).Col (act p)))
    (h : d.First) (ev : d.Even) (ac : d.Accent k m act) (box : d.Box rawRad) :
    Show P m := by
  obtain ⟨e,eq,b,p⟩ := write store.stack fields.writes box
  have sh (g) : d.Shadow e g g := by unfold Shadow; rw [eq]; intros; assumption
  exact playing fields.carries store size r (h.copy eq) (ev.send (fun _ => ⟨_,sh _⟩))
    (ac.send (fun _ _ => sh _)) p b

end Deck
end OAI.NumberTheory.RankCircuits.XTR.Player
