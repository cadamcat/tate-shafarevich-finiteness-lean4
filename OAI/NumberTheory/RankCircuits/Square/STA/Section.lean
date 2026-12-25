-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.STA.Fit
public import OAI.NumberTheory.RankCircuits.Square.STA.Straight
public import OAI.NumberTheory.RankCircuits.Rectangle.Slice

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj Yard Curve Curve.Bundle

set_option synthInstance.maxSize 4096

namespace Station
open Params Chassis Sheets Plates Trial Factory

variable (z : Station)

theorem V_small (x : ℝˢ) : z.r.Mod (z.V x).dim := by
  change z.r.Mod (z.v x).obj.dim
  rw [Zone.dim_obj]
  have : z.r.Mod (z.B : z.G.R) := by unfold B; (set_option backward.isDefEq.respectTransparency false in
                                                let q2 := z.toSettings
                                                let q3 := q2.G
                                                let q4 := q2.bar
                                                let q5 := Scale.R.val (Scale.res q3 q4)
                                                have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                                let q9 := Scale.v q3
                                                let q10 := Tropic.Step.one q8
                                                have q11 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q2.h) q9 q10) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))
                                                have q12 := Tropic.Step.cmp_link q8 (Scale.v q2.sharp) q9 q10 (@And.right _ _ (@Settings.on_sharp q2)) (Tropic.Step.cmp_z _ _ _ _ q11)
                                                have q13 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                have q14 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q2.u) q4 q10) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
                                                let q15 := q4 - q5
                                                have q16 := Tropic.spot_intro q8 ({ base := 7, env := Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q15) fun h => q10) (Tropic.fork q8 2 (fun h => q5) fun h => q4) }) 3 q4 7 rfl rfl
                                                have q17 := Tropic.spot_intro q8 ({ base := 7, env := Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q15) fun h => q10) (Tropic.fork q8 2 (fun h => q5) fun h => q4) }) 1 q10 7 rfl rfl
                                                have q18 := Tropic.Mag.rootMark q8 (Tropic.Mag.join q8 q9 (Scale.v q2.r))
                                                have q19 := Tropic.Mag.weak _ _ _ _ _ _ q16 _ _ q17 (And.left q13) (Tropic.Step.cmp_z _ _ _ _ q14) (Tropic.Mag.rightMark _ _ _ _ q18)
                                                let q26 := Tropic.Step.two q8
                                                have q27 := Tropic.Lin.ofZero _ _ false q5 _ (@Tropic.Lin.rzNeg q8 _ _ (@Tropic.Lin.radd q8 _ q15 _ (@Tropic.spot_intro q8 _ 0 q15 7 rfl rfl) q5 _
                                                  (@Tropic.spot_intro q8 _ 2 q5 7 rfl rfl) q4 _ q16 (@Tropic.Op.subRow q8 q4 q5)))
                                                have q31 := Tropic.spot_intro q8 ({ base := 7, env := Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q15) fun h => q10) (Tropic.fork q8 2 (fun h => q5) fun h => q4) }) 0 q15 7 rfl rfl
                                                have q37 := fun (q1 : ¬Scale.Mod q2.r q5) => have q22 := (fun (q6 : ¬Tropic.Cmp q8 q9 q4 q10) => have q20 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 1 q10 7 rfl rfl) _ _
                                                  (@Tropic.spot_intro q8 _ 3 q4 7 rfl rfl) q6 q12 _ q19 (@Tropic.checked q8 _ _ 7 rfl rfl) :); have q21 := (Tropic.Mag.joinOut _ _ _ _ q20 (@Tropic.Mag.forceOut q8 _ _ _ q10 _ q17 q5 _
                                                  (@Tropic.spot_intro q8 _ 2 q5 7 rfl rfl) q1 q12 _ (@Tropic.Mag.weak q8 _ _ q9 q5 _ (@Tropic.spot_intro q8 _ 2 q5 7 rfl rfl) q10 _ q17 (@Scale.R.mod q3 _) (@Tropic.Step.cmp_z q8 _ q5 q10 q1)
                                                  (@Tropic.Mag.leftMark q8 _ q9 _ q18)) (@Tropic.checked q8 _ _ 7 rfl rfl)) :); (Tropic.Mag.finish _ _ q21 :) :); have q23 := (Tropic.Op.impApp _ _ (@Scale.res_approx q3 q4)
                                                  (Classical.byContradiction q22) :); have q24 := (@Iff.mp _ (¬Tropic.Cmp q8 q9 q10 q15) (@Iff.refl _) q23 :); have q30 := (fun (q28 : Tropic.Cmp q8 q26 q5 q4) =>
                                                  have q29 := (Tropic.Mag.forceOut _ _ _ _ _ _ q17 _ _ (@Tropic.spot_intro q8 _ 2 q5 7 rfl rfl) q1 q12 _ (@Tropic.Mag.plus q8 _ _ _ (@Tropic.Mag.weak q8 _ _ _ q4 _ q16 q10 _ q17 (And.left q13)
                                                  (Tropic.Step.cmp_z _ _ _ _ q14) (@Tropic.Mag.rootMark q8 _)) _ (@Tropic.Mag.weak q8 _ _ q26 q5 _ (@Tropic.spot_intro q8 _ 2 q5 7 rfl rfl) q4 _ q16 q28 (@Tropic.Step.cmp_z q8 _ q5 q10 q1)
                                                  (@Tropic.Mag.twoMark q8 _))) (@Tropic.checked q8 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q29 :) :); have q34 := (fun (q25 : ¬Tropic.Cmp q8 q26 q5 q15) =>
                                                  have q32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q16 q30) (Tropic.Pack.spot (Nat.pow 7 0))
                                                  (Tropic.Lin.ofSmall _ _ false _ false _ _ q31 q25) :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q8 _ 2 q5 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q27 _ q32) 0
                                                  (@Tropic.checked q8 _ _ 7 rfl rfl) (@Tropic.Step.cmp_z q8 _ q5 q10 q1) :) :); have q35 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34)
                                                  (@Tropic.Step.cmp_z q8 _ q5 q10 q1) :); have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) q24 q35 _
                                                  (@Tropic.Mag.plus q8 _ q9 _ (@Tropic.Mag.strong q8 _ q9 _ q10 _ q17 q5 _ (@Tropic.spot_intro q8 _ 2 q5 7 rfl rfl) q1 q12) _ (@Tropic.Mag.weak q8 _ q9 q26 q5 _
                                                  (@Tropic.spot_intro q8 _ 2 q5 7 rfl rfl) q15 _ q31 (Classical.byContradiction q34) (@Tropic.Step.cmp_z q8 _ q5 q10 q1) (@Tropic.Mag.twoMark q8 q9))) (@Tropic.checked q8 _ _ 7 rfl rfl) :);
                                                  (Tropic.Mag.finish _ _ q36 :)
                                                exact Classical.byContradiction q37)
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := z.toParams
   let q3 := q2.toSettings
   let q4 := q3.r
   let q5 := q3.G
   let q6 := Scale.R.val (Zone.dim (v z.toSheets x))
   have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
   let q9 := Tropic.Step.one q8
   have q10 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q3.h) (Scale.v q5) q9) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q3))
   have q11 := Tropic.Step.cmp_link q8 (Scale.v q3.sharp) (Scale.v q5) q9 (@And.right _ _ (@Settings.on_sharp q3)) (Tropic.Step.cmp_z _ _ _ _ q10)
   let q13 := q3.bar
   let q14 := q13 - Scale.R.val (Scale.res q5 q13)
   have q16 := And.left (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
   have q18 := fun (q15 : ¬Tropic.Good q8 true false q13) => @Iff.mp (0 < q13) (¬Tropic.Good q8 true true q13) (Tropic.Op.ltNot q8 (Tropic.Step.zero q8) q13) q16 (Tropic.Step.sign_cover _ _ q15)
   let q19 : (Tropic.Basis q8) := { base := 11, env := Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q9) (Tropic.fork q8 1 (fun h => q6) fun h => Scale.R.val (B q2))) (Tropic.fork q8 3 (fun h => q14) (Tropic.fork q8 4 (fun h => q13) fun h =>
     Tropic.Op.sub q8 q6 (Scale.R.val (B q2)))) }
   have q20 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q8 q19 4 q13 11 rfl rfl) (Classical.byContradiction q18)
   have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q19 _ _ (@Tropic.spot_intro q8 q19 5 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q8 q19 2 _ 11 rfl rfl) q6 _ (Tropic.spot_intro q8 q19 1 q6 11 rfl rfl) (@Tropic.Op.subRow q8 q6 _)) _
     (@Tropic.Lin.rzNeg q8 q19 _ (@Tropic.Lin.radd q8 q19 q14 _ (@Tropic.spot_intro q8 q19 3 q14 11 rfl rfl) _ _ (@Tropic.spot_intro q8 q19 2 _ 11 rfl rfl) q13 _ (Tropic.spot_intro q8 q19 4 q13 11 rfl rfl) (@Tropic.Op.subRow q8 q13 _)))
   have q26 := Tropic.spot_intro q8 q19 5 (Tropic.Op.sub q8 q6 (Scale.R.val (B q2))) 11 rfl rfl
   have q27 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 q6 (Scale.R.val (B q2)))) (@Tropic.Op.leSub q8 q6 _) (@Iff.mp _ _ (@RTrop.le q5 _ _) (@dim_v_bound _ x))
   have q28 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q25) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q26 q27)
   let q30 := Tropic.Step.two q8
   have q31 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
   have q32 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q3.u) q13 q9) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q3))
   have q33 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q19 4 q13 11 rfl rfl) _ _ (Tropic.spot_intro q8 q19 0 q9 11 rfl rfl) (And.left q31) (Tropic.Step.cmp_z _ _ _ _ q32) (@Tropic.Mag.rootMark q8 _)
   have q41 := @Iff.mp _ (Tropic.Good q8 true false q6) (@RTrop.le q5 _ _) (@Zone.dim_nonneg q5 _ _ _ _)
   have q52 := Tropic.spot_intro q8 q19 2 (Scale.R.val (B q2)) 11 rfl rfl
   have q55 := Tropic.checked q8 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))))) 11 rfl rfl
   have q57 := fun (q1 : ¬Scale.Mod q4 q6) => have q36 := (fun (q29 : Tropic.Cmp q8 q30 q6 q13) => have q34 := (Tropic.Mag.plus _ _ _ _ q33 _ (@Tropic.Mag.weak q8 q19 _ q30 q6 _ (Tropic.spot_intro q8 q19 1 q6 11 rfl rfl) q13 _
     (Tropic.spot_intro q8 q19 4 q13 11 rfl rfl) q29 (@Tropic.Step.cmp_z q8 _ q6 q9 q1) (@Tropic.Mag.twoMark q8 _)) :); have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q19 0 q9 11 rfl rfl) _ _
     (Tropic.spot_intro q8 q19 1 q6 11 rfl rfl) q1 q11 _ q34 (@Tropic.checked q8 q19 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q35 :) :); have q37 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q19 4 q13 11 rfl rfl) q36 :);
     have q43 := (fun (q40 : Tropic.Good q8 true true q6) => Tropic.Step.cmp_z q8 (Scale.v q4) q6 q9 q1 (Tropic.Step.sign_zero _ _ q41 q40) :); have q45 := (fun (q24 : ¬Tropic.Promo q8 false q6 q14) =>
     have q38 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q19 3 q14 11 rfl rfl) q24 :); have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) q37 (Tropic.Pack.spot (Nat.pow 11 3)) q38 :);
     (Tropic.Lin.finish q8 q19 true q6 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q8 q19 1 q6 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 2)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.spot (Nat.pow 11 3))))
     (Tropic.Lin.plus _ _ _ _ _ q28 _ q39) 0 (@Tropic.checked q8 q19 _ 11 rfl rfl) q43 :) :); have q46 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q45) :); have q48 := (fun (q12 : ¬Tropic.Promo q8 true q14 (Scale.R.val
     (B q2))) => have q21 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q8 q19 2 _ 11 rfl rfl) q12 :); have q22 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q21 (Tropic.Pack.spot
     (Nat.pow 11 4)) q20 :); have q23 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 _ _ q14 _ (@Tropic.Lin.radd q8 _ q14 _ (@Tropic.spot_intro q8 _ 3 q14 11 rfl rfl) _ _ (@Tropic.spot_intro q8 _ 2 _ 11 rfl rfl) q13 _
     (@Tropic.spot_intro q8 _ 4 q13 11 rfl rfl) (@Tropic.Op.subRow q8 q13 _))) _ q22 :); (Tropic.Lin.finish q8 q19 true q14 false (Tropic.Pack.spot (Nat.pow 11 3)) (@Tropic.spot_intro q8 _ 3 q14 11 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))
     (Tropic.Pack.spot (Nat.pow 11 4)))) q23 0 (@Tropic.checked q8 q19 _ 11 rfl rfl) q46 :) :); have q49 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q48) :); have q50 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q45) :); have q51 := (Tropic.Step.cmp_link _ q30 _ _ q50 (@Tropic.Step.cmp_z q8 _ q6 q9 q1) :); have q53 := (Tropic.Mag.weak _ _ _ _ _ _ q52 _ _ (Tropic.spot_intro q8 q19 0 q9 11 rfl rfl) this
     (Tropic.Step.cmp_link _ q30 _ _ q49 q51) (Tropic.Mag.rootMark q8 (Scale.v q4)) :); have q54 := (Tropic.Mag.plus _ _ _ _ q53 _ (@Tropic.Mag.plus q8 q19 _ _ (@Tropic.Mag.weak q8 q19 _ q30 q6 _
     (Tropic.spot_intro q8 q19 1 q6 11 rfl rfl) q14 _ (Tropic.spot_intro q8 q19 3 q14 11 rfl rfl) q50 (@Tropic.Step.cmp_z q8 _ q6 q9 q1) (@Tropic.Mag.twoMark q8 _)) _ (@Tropic.Mag.weak q8 q19 _ q30 q14 _
     (Tropic.spot_intro q8 q19 3 q14 11 rfl rfl) _ _ q52 q49 q51 (@Tropic.Mag.twoMark q8 _))) :); have q56 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q19 0 q9 11 rfl rfl) _ _
     (Tropic.spot_intro q8 q19 1 q6 11 rfl rfl) q1 q11 _ q54 q55 :); (Tropic.Mag.finish _ _ q56 :)
   exact Classical.byContradiction q57)

theorem height_bot {A} : z.height (⊥ : z.C.Zone A) = 0 := z.Q.ht_bot

abbrev secBack (x : ℝˢ) : Back z (z.V x) (z.V₂ x) where
  wire := z.w
  cold := .ofProj (z.V x) (Hom.id _)
  hot p := .ofProj (z.V₂ x p) (Hom.id _)
  legal_out := by exact fun I => Plot.app (legal_V₂ z.toSheets I) (legal_auto x I)
  legal_hot' := by exact fun I => plot_fun fun J r x_1 a => Plot.app (Plot.app (Plot.app (Stage.legal_ofProj J) (Plot.app (Plot.app (legal_V₂ z.toSheets J) (legal_auto x J)) a)) (Plot.app (Plot.app (legal_V₂ z.toSheets J)
                     (legal_auto x J)) a)) (Plot.app (Hom.legal_id J) (Plot.app (Plot.app (legal_V₂ z.toSheets J) (legal_auto x J)) a))
  good := Stage.good_id (z.V x)
  good_hot := fun {p} _ => Stage.good_id (z.V₂ x p)
  size := z.V_small x
  cost := by
    rw [Stage.pull_id]
    change z.r.Mod (z.height (⊥ : z.C.Zone z.w))
    rw [height_bot]
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := z.r
     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
     have q6 := fun (q1 : @Not (@Scale.Mod q2 (@Scale.R.val z.G 0))) => Tropic.Step.cmp_z q4 (Scale.v q2) (Tropic.Step.zero q4) (Tropic.Step.one q4) q1 (@Eq.refl (Hy ℝ) (Tropic.Step.zero q4))
     exact Classical.byContradiction q6)
  flat := by rw [Stage.pull_id]; exact z.ht_v _
  bot _ := by rw [Stage.pull_id,Stage.pull_id]; exact z.Q.red_bot _ (A := z.w)
  top _ := by rw [Stage.pull_id,Stage.pull_id]; rfl

theorem legal_secBack : Legal z.secBack := by unfold secBack; (set_option backward.isDefEq.respectTransparency false in
                                                               let q5 := fixed ℝ
                                                               let q7 := z.toSheets
                                                               let q9 := q7.toChassis
                                                               let q10 := w q9
                                                               let q12 := q9.toSettings
                                                               let q13 := q12.G
                                                               let q14 := sigX q9
                                                               let q15 := C q9
                                                               let q23 := H q9
                                                               let q29 := Stage.space q23
                                                               let q65 := q12.r
                                                               have q67 := @congrArg _ Prop _ _ (fun _a => Scale.Mod q65 (Scale.R.val _a)) (@height_bot z q10)
                                                               have q69 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                               let q70 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q69 }
                                                               have q72 := fun (q68 : @Not (@Scale.Mod q65 (@Scale.R.val q13 0))) => Tropic.Step.cmp_z q70 (Scale.v q65) (Tropic.Step.zero q70) (Tropic.Step.one q70) q68 (@Eq.refl (Hy ℝ)
                                                                 (Tropic.Step.zero q70))
                                                               have q102 := fun (q99 : NSA.Obj.El q5) (q100 : Probe) => have q101 := (@legal_auto _ _ _ (NSA.instAllLegalEl q5) q99 q100 :); (Plot.app (@legal_V₂ true q7 q100) q101 :)
                                                               have q115 := fun (q103 : NSA.Obj.El q5) (q104 : Probe) => have q113 := (fun (q105 : Probe) (q106 : NSA.Obj.El (Arr q105.obj q104.obj)) (q107 : NSA.Obj.El q105.obj → HPrime)
                                                                 (q108 : Plot q107) => have q109 := (@legal_auto _ _ _ (NSA.instAllLegalEl q5) q103 q105 :); have q110 := (Plot.app (Plot.app (@legal_V₂ true q7 q105) q109) q108 :);
                                                                 have q111 := (Plot.app (@Stage.legal_ofProj q13 q14 q23 q105) q110 :); (Plot.app (Plot.app q111 q110) (Plot.app (@Hom.legal_id q13 q14 q23 q105) q110) :) :);
                                                                 (@plot_fun q104 (fun i => HPrime) (fun i x => Stage (V₂ q7 q103 x).wire (V₂ q7 q103 x)) (internalSpace Dyn) q29 (fun i => instLawElInternalSpaceDyn hPrimes) (fun i x =>
                                                                    Stage.instLawSpace) (fun i p => Stage.ofProj (V₂ q7 q103 p) (Hom.id (V₂ q7 q103 p))) q113 :)
                                                               have q117 := fun (q116 : NSA.Obj.El q5) => @Stage.good_id q13 q14 q15 (V q7 q116)
                                                               have q121 := fun (q118 : NSA.Obj.El q5) {q119 : HPrime} (q120 : Settings.Has q12 q119) => @Stage.good_id q13 q14 q23 (V₂ q7 q118 q119)
                                                               have q122 := V_small z
                                                               have q126 := fun (q123 : NSA.Obj.El q5) => have q124 := (@congrArg _ Prop _ _ (fun _a => Scale.Mod q65 (Scale.R.val (height q9 _a))) (@Stage.pull_id q13 q14 q15
                                                                 (V q7 q123) ⊥) :); have q125 := (id (Eq.mpr (id q67) (Classical.byContradiction q72)) :); (Eq.mpr (id q124) q125 :)
                                                               have q130 := fun (q127 : NSA.Obj.El q5) => have q128 := (@congrArg _ Prop _ _ (fun _a => height q9 _a = 0) (@Stage.pull_id q13 q14 q15 (V q7 q127) ⊤) :); have q129 := (@ht_v _ _
                                                                 (@Pages.toSectionPage _ _ (@pages true z.toTrial)) q127 :); (Eq.mpr (id q128) q129 :)
                                                               have q136 := fun (q131 : NSA.Obj.El q5) {q132 : HPrime} => have q133 := (@congrArg _ Prop _ _ (fun _a => red₂ q9 q132 _a = Stage.pull (Stage.ofProj (V₂ q7 q131 q132) (Hom.id
                                                                 (V₂ q7 q131 q132))) ⊥) (@Stage.pull_id q13 q14 q15 (V q7 q131) ⊥) :); have q134 := (@congrArg _ Prop _ _ (fun (_a : q23.Zone (V₂ q7 q131 q132).wire) => @Eq (q23.Zone q10)
                                                                 (@red₂ q9 q132 q10 (@Sub.zone q13 q14 q15 (V q7 q131) ⊥)) _a) (@Stage.pull_id q13 q14 q23 (V₂ q7 q131 q132) ⊥) :); have q135 := (Eq.mpr (id q134)
                                                                 (@QBar.red_bot q13 _ _ _ _ _ q10 q132) :); (Eq.mpr (id q133) q135 :)
                                                               have q141 := fun (q137 : NSA.Obj.El q5) {q138 : HPrime} => have q139 := (@congrArg _ Prop _ _ (fun _a => red₂ q9 q138 _a = Stage.pull (Stage.ofProj (V₂ q7 q137 q138) (Hom.id
                                                                 (V₂ q7 q137 q138))) ⊤) (@Stage.pull_id q13 q14 q15 (V q7 q137) ⊤) :); have q140 := (@congrArg _ Prop _ _ (fun (_a : q23.Zone (V₂ q7 q137 q138).wire) => @Eq (q23.Zone q10)
                                                                 (@red₂ q9 q138 q10 (@Sub.zone q13 q14 q15 (V q7 q137) ⊤)) _a) (@Stage.pull_id q13 q14 q23 (V₂ q7 q137 q138) ⊤) :); (Eq.mpr (id q139) (Eq.mpr (id q140) rfl) :)
                                                               exact fun (q1 : Probe) => have q98 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El q5) (q6 : Plot q4) => have q8 := (Plot.app
                                                                 (@Back.legal_mk z q2) (Plot.app (@legal_V true q7 q2) q6) :); have q11 := (Plot.app (Plot.app q8 (Plot.app (@legal_V₂ true q7 q2) q6)) (@legal_auto _ _ _
                                                                 (@Knobs.allWire _) q10 q2) :); have q16 := (Plot.app (@Stage.legal_ofProj q13 q14 q15 q2) (Plot.app (@legal_V true q7 q2) q6) :); have q17 := (Plot.app
                                                                 (@Hom.legal_id q13 q14 q15 q2) (Plot.app (@legal_V true q7 q2) q6) :); have q18 := (Plot.app (Plot.app q16 (Plot.app (@legal_V true q7 q2) q6)) q17 :); have q28 := (fun
                                                                 (q19 : Probe) (q20 : NSA.Obj.El (Arr q19.obj q2.obj)) (q21 : NSA.Obj.El q19.obj → HPrime) (q22 : Plot q21) => have q24 := (Plot.app (@legal_ieval_const q19.obj q2.obj q20 q19)
                                                                 (plot_id q19) :); have q25 := (Plot.app (@legal_V₂ true q7 q19) (Plot.app (Plot.asLegal q6 q19) q24) :); have q26 := (Plot.app (@Stage.legal_ofProj q13 q14 q23 q19)
                                                                 (Plot.app q25 q22) :); have q27 := (Plot.app (@Hom.legal_id q13 q14 q23 q19) (Plot.app q25 q22) :); (Plot.app (Plot.app q26 (Plot.app q25 q22)) q27 :) :);
                                                                 have q30 := (@plot_fun q2 (fun i => HPrime) (fun i x => Stage (V₂ q7 (q4 i) x).wire (V₂ q7 (q4 i) x)) (internalSpace Dyn) q29 (fun i => instLawElInternalSpaceDyn hPrimes)
                                                                 (fun i x => Stage.instLawSpace) (fun i p => Stage.ofProj (V₂ q7 (q4 i) p) (Hom.id (V₂ q7 (q4 i) p))) q28 :); have q35 := (fun (q31 : NSA.Obj.El q2.obj) => fun (q32 : Probe) =>
                                                                 have q33 := (@legal_auto _ _ _ (NSA.instAllLegalEl q5) (q4 q31) q32 :); (Plot.app (@legal_V₂ true q7 q32) q33 :) :); have q36 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
                                                                 (Plot.app q11 q18) q30) q35 (@plot_proof q2 _ q35) :); have q50 := (fun (q37 : NSA.Obj.El q2.obj) => fun (q38 : Probe) => have q47 := (fun (q39 : Probe) (q40 : NSA.Obj.El
                                                                 (Arr q39.obj q38.obj)) (q41 : NSA.Obj.El q39.obj → HPrime) (q42 : Plot q41) => have q43 := (@legal_auto _ _ _ (NSA.instAllLegalEl q5) (q4 q37) q39 :); have q44 := (Plot.app
                                                                 (Plot.app (@legal_V₂ true q7 q39) q43) q42 :); have q45 := (Plot.app (@Stage.legal_ofProj q13 q14 q23 q39) q44 :); (Plot.app (Plot.app q45 q44) (Plot.app
                                                                 (@Hom.legal_id q13 q14 q23 q39) q44) :) :); (@plot_fun q38 (fun i => HPrime) (fun i x => Stage (V₂ q7 (q4 q37) x).wire (V₂ q7 (q4 q37) x)) (internalSpace Dyn) q29 (fun i =>
                                                                 instLawElInternalSpaceDyn hPrimes) (fun i x => Stage.instLawSpace) (fun i p => Stage.ofProj (V₂ q7 (q4 q37) p) (Hom.id (V₂ q7 (q4 q37) p))) q47 :) :);
                                                                 have q51 := (@Plot.app _ _ _ _ _ _ _ _ q36 q50 (@plot_proof q2 _ q50) :); have q53 := (fun (q52 : NSA.Obj.El q2.obj) => @Stage.good_id q13 q14 q15 (V q7 (q4 q52)) :);
                                                                 have q54 := (@Plot.app _ _ _ _ _ _ _ _ q51 q53 (@plot_proof q2 _ q53) :); have q59 := (fun (q55 : NSA.Obj.El q2.obj) =>
                                                                 have q58 := (fun {q56 : HPrime} (q57 : Settings.Has q12 q56) => @Stage.good_id q13 q14 q23 (V₂ q7 (q4 q55) q56) :); (@q58 :) :); have q60 := (@Plot.app _ _ _ _ _ _ _ _ q54 q59
                                                                 (@plot_proof q2 _ q59) :); have q62 := (fun (q61 : NSA.Obj.El q2.obj) => V_small z (q4 q61) :); have q63 := (@Plot.app _ _ _ _ _ _ _ _ q60 q62 (@plot_proof q2 _ q62) :);
                                                                 have q74 := (fun (q64 : NSA.Obj.El q2.obj) => have q66 := (@congrArg _ Prop _ _ (fun _a => Scale.Mod q65 (Scale.R.val (height q9 _a))) (@Stage.pull_id q13 q14 q15 (V q7
                                                                 (q4 q64)) ⊥) :); have q73 := (id (Eq.mpr (id q67) (Classical.byContradiction q72)) :); (Eq.mpr (id q66) q73 :) :); have q75 := (@Plot.app _ _ _ _ _ _ _ _ q63 q74
                                                                 (@plot_proof q2 _ q74) :); have q79 := (fun (q76 : NSA.Obj.El q2.obj) => have q77 := (@congrArg _ Prop _ _ (fun _a => height q9 _a = 0) (@Stage.pull_id q13 q14 q15 (V q7
                                                                 (q4 q76)) ⊤) :); have q78 := (@ht_v _ _ (@Pages.toSectionPage _ _ (@pages true z.toTrial)) (q4 q76) :); (Eq.mpr (id q77) q78 :) :);
                                                                 have q80 := (@Plot.app _ _ _ _ _ _ _ _ q75 q79 (@plot_proof q2 _ q79) :); have q88 := (fun (q81 : NSA.Obj.El q2.obj) {q82 : HPrime} (q83 : Settings.Has q12 q82) =>
                                                                 have q84 := (@congrArg _ Prop _ _ (fun _a => red₂ q9 q82 _a = Stage.pull (Stage.ofProj (V₂ q7 (q4 q81) q82) (Hom.id (V₂ q7 (q4 q81) q82))) ⊥) (@Stage.pull_id q13 q14 q15 (V q7
                                                                 (q4 q81)) ⊥) :); have q85 := (@Stage.pull_id q13 q14 q23 (V₂ q7 (q4 q81) q82) ⊥ :); have q86 := (@congrArg _ Prop _ _ (fun (_a : q23.Zone (V₂ q7 (q4 q81) q82).wire) => @Eq
                                                                 (q23.Zone q10) (@red₂ q9 q82 q10 (@Sub.zone q13 q14 q15 (V q7 (q4 q81)) ⊥)) _a) q85 :); have q87 := (Eq.mpr (id q86) (@QBar.red_bot q13 _ _ _ _ _ q10 q82) :); (Eq.mpr
                                                                 (id q84) q87 :) :); have q89 := (@Plot.app _ _ _ _ _ _ _ _ q80 q88 (@plot_proof q2 _ q88) :); have q96 := (fun
                                                                 (q90 : NSA.Obj.El q2.obj) {q91 : HPrime} (q92 : Settings.Has q12 q91) => have q93 := (@congrArg _ Prop _ _ (fun _a => red₂ q9 q91 _a = Stage.pull (Stage.ofProj (V₂ q7
                                                                 (q4 q90) q91) (Hom.id (V₂ q7 (q4 q90) q91))) ⊤) (@Stage.pull_id q13 q14 q15 (V q7 (q4 q90)) ⊤) :); have q94 := (@Stage.pull_id q13 q14 q23 (V₂ q7 (q4 q90) q91) ⊤ :);
                                                                 have q95 := (@congrArg _ Prop _ _ (fun (_a : q23.Zone (V₂ q7 (q4 q90) q91).wire) => @Eq (q23.Zone q10) (@red₂ q9 q91 q10 (@Sub.zone q13 q14 q15 (V q7 (q4 q90)) ⊤)) _a) q94 :);
                                                                 (Eq.mpr (id q93) (Eq.mpr (id q95) rfl) :) :); (@Plot.app _ _ _ _ _ _ _ _ q89 q96 (@plot_proof q2 _ q96) :) :);
                                                                 (@plot_fun q1 (fun i => NSA.Obj.El q5) (fun i x => Back z (V q7 x) (V₂ q7 x)) (internalSpace Dyn) (Back.space z) (fun i => instLawElInternalSpaceDyn q5) (fun i x =>
                                                                    Back.instLawSpace) (fun i x => { wire := q10, cold := Stage.ofProj (V q7 x) (Hom.id (V q7 x)), hot := fun p => Stage.ofProj (V₂ q7 x p) (Hom.id
                                                                                                       (V₂ q7 x p)), legal_out := q102 x, legal_hot' := q115 x, good := q117 x, good_hot := @q121 x, size := q122 x, cost := q126 x, flat := q130 x, bot := fun {p} x_1 =>
                                                                                                       q136 x, top := fun {p} x_1 => q141 x }) q98 :))

theorem slice_valid (x : ℝˢ) (p : HPrime) :
    (Portal.mount (z.slice x p)).Valid z.B := by
  apply Portal.valid_mount
  · exact (z.V₂ x p).rollIm_anti (by (set_option backward.isDefEq.respectTransparency false in
                                      let q2 := B z.toParams
                                      have q6 := fun (q1 : ¬q2 / 2 ≤ q2) => have q3 : (0 : (Scale.R z.G)) < q2 := ((B_pos z.toParams) :); have q4 : (q2 : (Scale.R z.G)) < (q2 / 2) := ((not_le.mp q1) :);
                                        (lt_irrefl _ (by linear_combination q3 + 2 * q4 : (0 : (Scale.R z.G)) < 0) :)
                                      exact Classical.byContradiction q6))
  · exact z.slice_surj _ _
  · exact ((z.film x p).obj.rollIm z.B).proj_ker

abbrev secCover (x : ℝˢ) : Cover z.yard (z.V x) (z.Vy x) where
  hot := z.V₂ x
  root := (z.secBack x).label
  way p := .mount (z.slice x p)
  legal_out := by exact fun I => Plot.app (legal_Vy z.toSheets I) (legal_auto x I)
  legal_way' := by exact fun I => plot_fun fun J r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Portal.legal_mount J) (Plot.app (Plot.app (legal_V₂ z.toSheets J) (legal_auto x J)) a)) (Plot.app (Plot.app (legal_Vy z.toSheets J)
                     (legal_auto x J)) a)) (Plot.app (Plot.app (legal_film z.toSheets J) (legal_auto x J)) a)) (Plot.app (Plot.app (legal_slice z.toSheets J) (legal_auto x J)) a)
  valid := fun {p} _ => z.slice_valid x p

set_option maxRecDepth 100000 in
theorem legal_secCover : Legal z.secCover := by unfold secCover; (set_option backward.isDefEq.respectTransparency false in
                                                                           let q5 := fixed ℝ
                                                                           let q7 := z.toSheets
                                                                           let q8 := q7.toChassis
                                                                           let q9 := q8.toSettings
                                                                           let q10 := q9.G
                                                                           let q11 := sigX q8
                                                                           let q12 := H q8
                                                                           have q13 := C._proof_2 q8
                                                                           let q14 := (Q q8).toQBar
                                                                           let q15 := Settings.roof q9
                                                                           let q34 := Portal.space q12
                                                                           let q62 := q15.primes
                                                                           have q69 := fun (q66 : NSA.Obj.El q5) (q67 : Probe) => have q68 := (@legal_auto _ _ _ (NSA.instAllLegalEl q5) q66 q67 :); (Plot.app (@legal_Vy true q7 q67) q68 :)
                                                                           have q84 := fun (q70 : NSA.Obj.El q5) (q71 : Probe) => have q82 := (fun (q72 : Probe) (q73 : NSA.Obj.El (Arr q72.obj q71.obj)) (q74 : NSA.Obj.El q72.obj → HPrime)
                                                                             (q75 : Plot q74) => have q76 := (@legal_auto _ _ _ (NSA.instAllLegalEl q5) q70 q72 :); have q77 := (Plot.app (Plot.app (@legal_V₂ true q7 q72) q76) q75 :);
                                                                             have q78 := (Plot.app (@Portal.legal_mount q10 q11 q12 q72) q77 :); have q79 := (Plot.app (Plot.app (@legal_Vy true q7 q72) q76) q75 :); have q80 := (Plot.app
                                                                             (Plot.app (@legal_film true q7 q72) q76) q75 :); have q81 := (Plot.app (Plot.app (@legal_slice true q7 q72) q76) q75 :); (Plot.app (Plot.app
                                                                             (Plot.app q78 q79) q80) q81 :) :); (@plot_fun q71 (fun i => HPrime) (fun i x => Portal (V₂ q7 q70 x) (Vy q7 q70 x)) (internalSpace Dyn) q34 (fun i =>
                                                                                                                   instLawElInternalSpaceDyn hPrimes) (fun i x => Portal.instLawSpace) (fun i p => Portal.mount (slice q7 q70 p)) q82 :)
                                                                           have q85 := slice_valid z
                                                                           exact fun (q1 : Probe) => have q65 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El q5) (q6 : Plot q4) =>
                                                                             have q16 := (@Cover.legal_mk q10 q11 (C q8) q11 q12 q14.rolls q15 (yard z) q2 :); have q17 := (Plot.app (Plot.app q16 (Plot.app (@legal_V true q7 q2) q6))
                                                                             (Plot.app (@legal_Vy true q7 q2) q6) :); have q18 := (Plot.app q17 (Plot.app (@legal_V₂ true q7 q2) q6) :); have q19 := (Plot.app (@Back.legal_label z q2)
                                                                             (Plot.app (@legal_V true q7 q2) q6) :); have q20 := (Plot.app q19 (Plot.app (@legal_V₂ true q7 q2) q6) :); have q21 := (Plot.app q18 (Plot.app q20 (Plot.app
                                                                             (legal_secBack z q2) q6)) :); have q33 := (fun (q22 : Probe) (q23 : NSA.Obj.El (Arr q22.obj q2.obj)) (q24 : NSA.Obj.El q22.obj → HPrime) (q25 : Plot q24) =>
                                                                             have q26 := (Plot.app (@legal_ieval_const q22.obj q2.obj q23 q22) (plot_id q22) :); have q27 := (Plot.app (@legal_V₂ true q7 q22) (Plot.app
                                                                             (Plot.asLegal q6 q22) q26) :); have q28 := (Plot.app (@Portal.legal_mount q10 q11 q12 q22) (Plot.app q27 q25) :); have q29 := (Plot.app (@legal_Vy true q7 q22)
                                                                             (Plot.app (Plot.asLegal q6 q22) q26) :); have q30 := (Plot.app (@legal_film true q7 q22) (Plot.app (Plot.asLegal q6 q22) q26) :); have q31 := (Plot.app
                                                                             (Plot.app q28 (Plot.app q29 q25)) (Plot.app q30 q25) :); have q32 := (Plot.app (@legal_slice true q7 q22) (Plot.app (Plot.asLegal q6 q22) q26) :); (Plot.app q31
                                                                             (Plot.app q32 q25) :) :); have q35 := (@plot_fun q2 (fun i => HPrime) (fun i x => Portal (V₂ q7 (q4 i) x) (Vy q7 (q4 i) x)) (internalSpace Dyn) q34 (fun i =>
                                                                             instLawElInternalSpaceDyn hPrimes) (fun i x => Portal.instLawSpace) (fun i p => Portal.mount (slice q7 (q4 i) p)) q33 :); have q40 := (fun
                                                                             (q36 : NSA.Obj.El q2.obj) => fun (q37 : Probe) => have q38 := (@legal_auto _ _ _ (NSA.instAllLegalEl q5) (q4 q36) q37 :); (Plot.app
                                                                             (@legal_Vy true q7 q37) q38 :) :); have q41 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q21 q35) q40 (@plot_proof q2 _ q40) :); have q57 := (fun
                                                                             (q42 : NSA.Obj.El q2.obj) => fun (q43 : Probe) => have q54 := (fun (q44 : Probe) (q45 : NSA.Obj.El (Arr q44.obj q43.obj)) (q46 : NSA.Obj.El q44.obj → HPrime)
                                                                             (q47 : Plot q46) => have q48 := (@legal_auto _ _ _ (NSA.instAllLegalEl q5) (q4 q42) q44 :); have q49 := (Plot.app (Plot.app (@legal_V₂ true q7 q44) q48) q47 :);
                                                                             have q50 := (Plot.app (@Portal.legal_mount q10 q11 q12 q44) q49 :); have q51 := (Plot.app (Plot.app (@legal_Vy true q7 q44) q48) q47 :); have q52 := (Plot.app
                                                                             (Plot.app (@legal_film true q7 q44) q48) q47 :); have q53 := (Plot.app (Plot.app (@legal_slice true q7 q44) q48) q47 :); (Plot.app (Plot.app
                                                                             (Plot.app q50 q51) q52) q53 :) :); (@plot_fun q43 (fun i => HPrime) (fun i x => Portal (V₂ q7 (q4 q42) x) (Vy q7 (q4 q42) x)) (internalSpace Dyn) q34 (fun i =>
                                                                             instLawElInternalSpaceDyn hPrimes) (fun i x => Portal.instLawSpace) (fun i p => Portal.mount (slice q7 (q4 q42) p)) q54 :) :);
                                                                             have q58 := (@Plot.app _ _ _ _ _ _ _ _ q41 q57 (@plot_proof q2 _ q57) :); have q63 := (fun (q59 : NSA.Obj.El q2.obj) {q60 : HPrime} (q61 : q60 ∈ q62) =>
                                                                             slice_valid z (q4 q59) q60 :); (@Plot.app _ _ _ _ _ _ _ _ q58 q63 (@plot_proof q2 _ q63) :) :);
                                                                             (@plot_fun q1 (fun i => NSA.Obj.El q5) (fun i x => Cover (yard z) (V q7 x) (Vy q7 x)) (internalSpace Dyn) (Cover.space (yard z)) (fun i =>
                                                                                instLawElInternalSpaceDyn q5) (fun i x => Cover.instLawSpace) (fun i x =>
                                                                                { hot := V₂ q7 x, root := Back.label (secBack z x), way := fun p => Portal.mount
                                                                                    (slice q7 x p), legal_out := q69 x, legal_way' := q84 x, valid := fun {p} x_1 => q85 x p }) q65 :))

/-- Section bundle. -/
def sec (x : ℝˢ) : z.curve.Bundle (z.V x) (z.Vy x) :=
  (z.secCover x).label

theorem legal_sec : Legal z.sec := by unfold sec; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Cover.legal_label J) (Plot.app (legal_V z.toSheets J) a)) (Plot.app (legal_Vy z.toSheets J) a)) (Plot.app
  (legal_secCover z J) a)

theorem sec_straight (x : ℝˢ) : (z.secCover x).Straight := by
  intro p _
  exact Portal.lattice_mount (z.slice x p)

theorem sec_pull (x : ℝˢ) (U : (z.V x).Sub) :
    (z.secCover x).base.cold.pull U = U.zone := Stage.pull_id U

theorem sec_vol (x : ℝˢ) (k : z.roof.Speed := z.roof.fast) : (z.sec x).vol k = 0 := by
  have h := z.sec_straight x
  have u := h.vol_le k
  rw [z.sec_pull] at u
  exact le_antisymm (u.trans_eq (z.height_bot (A := z.w))) (h.vol_nonneg k)

theorem sec_upper {x : ℝˢ} (U : (z.V x).Sub)
    (k : z.roof.Speed := z.roof.fast) : (z.sec x).d U k ≤ 0 := by
  rw [← z.sec_vol x k]
  exact (z.sec_straight x).le_vol U k

theorem sec_lower {x : ℝˢ} (U : (z.V x).Sub)
    (k : z.roof.Speed := z.roof.fast) :
    -(z.sec x).d U k ≤ z.height U.zone := by
  rw [← zero_sub,← z.sec_vol x k,← z.sec_pull]
  exact (z.sec_straight x).loss U k

theorem secBack_arrow {x y : ℝˢ} {A} (h : z.Pass x y A) :
    (z.secBack x).label.Arrow (z.secBack y).label
      (z.vx x y A) (fun p => z.vy₂ p x y A) := by
  refine ⟨z.track A, ?_, ?_⟩
  · exact z.maps_vx (f := z.vx x y A) (Hom.id _) (Hom.id _) h (by ext; simp)
  · intro p hp
    exact z.maps_vy (f := z.vy₂ p x y A) (Hom.id _) (Hom.id _) h hp (by ext; simp)

theorem sec_arrow {x y : ℝˢ} {A} (h : z.Pass x y A) :
    (z.sec x).Arrow (z.sec y) (z.vx x y A) (fun p => z.vy p x y A) :=
  ⟨fun p => z.vy₂ p x y A, z.secBack_arrow h, fun p hp =>
    Mounts.maps (f := z.vy₂ p x y A) (g := z.vy p x y A)
      (π := z.slice x p) (π' := z.slice y p) (z.slice_vy hp h)⟩

theorem sec_mark {x : ℝˢ} (U : (z.V x).Sub) :
    (z.sec x).mark U = -z.height U.zone := by
  rw [sec, (z.sec_straight x).mark,z.sec_pull,z.sec_pull]
  change z.height (⊥ : z.C.Zone z.w) - _ = _
  rw [height_bot,zero_sub]
  rfl

theorem secBack_red {x : ℝˢ} {p} (hp : z.Has p) (U : (z.V x).Sub) :
    ((z.secBack x).label.red p U).zone = z.red₂ p U.zone := by
  let D := (z.secBack x).label.red p U
  have e := (z.secBack x).pull_red hp U
  exact (Stage.pull_id D).symm.trans (e.trans (congrArg (z.red₂ p) (z.sec_pull x U)))

theorem sec_red {x : ℝˢ} (p : HPrime) (U : (z.V x).Sub) :
    (z.sec x).red p U =
      (z.slice x p).image ((z.film x p).inc.preimage ((z.secBack x).label.red p U)) :=
  rfl

end Station
end OAI.NumberTheory.RankCircuits.Square
