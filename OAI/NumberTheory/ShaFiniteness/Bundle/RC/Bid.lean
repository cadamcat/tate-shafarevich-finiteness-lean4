-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.ShaFiniteness.Bundle.Relax
public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Portal

import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Diagonal

/-!
# Degree under realification
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open RC
open OAI.NumberTheory.RankCircuits NSA Growth HX OAI.NumberTheory.RankCircuits.Square
open OAI.NumberTheory.HeckeWeil.AR Stage Tower WC
set_option synthInstance.maxSize 4096

variable {G : Scale}
  {κ : HX.Sig G} {C : HX G κ}
  {κH : HX.Sig G} {H : HX G κH}
  {t : Roof G} {R : Curve C H t}
  {K : Type} [Field K] [NumberField K]
  {wt : FinPlace K → ℝ}


namespace RC

theorem sat_nn [C.FullStock] (X : C.Obj) (f : X.Sub → G.R)
    (hf : Legal f)
    (h : ∀ e : ℝ, 0 < e → ∃ U, f U ≤ₐ[2] G.ofReal e) :
    ∃ U, f U ≤ₐ[2] 0 := by
  let r (n : ℕ) : ℝ := 1 / (n+1)
  obtain ⟨U,k⟩ := diagonal X (fun n U => f U - G.ofReal (r n))
    (fun _ => by (rename_i p4_1 p4_2; exact fun I => plot_fun fun J r_1 x a => Plot.app (Plot.app (Scale.legal_sub J) (Plot.app (hf J) ‹Plot x›)) (legal_auto (Scale.ofReal G (r p4_2)) J)))
    (fun n => by
      obtain ⟨U,hu⟩ := h (r n) (by unfold r; positivity)
      refine ⟨U,fun i hi => ?_⟩
      have he : G.ofReal (r n) ≤ G.ofReal (r i) :=
        (St.cast_le ..).mpr (one_div_le_one_div_of_le (by positivity) (by gcongr))
      (set_option backward.isDefEq.respectTransparency false in
       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       let q3 := f U - Scale.ofReal G (r i)
       have q5 := @Scale.instIsStrictOrderedRingR G
       let q6 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q5 }
       let q7 := q3 - 0
       let q8 := max q7 0
       let q9 := Tropic.Step.zero q6
       let q10 := Tropic.Op.sub q6 q8 q9
       let q11 := Scale.ofReal G (r n)
       let q12 := f U - q11
       let q13 := max q12 0
       let q14 := Tropic.Step.one q6
       let q15 := Tropic.Op.sub q6 q11 (Scale.ofReal G (r i))
       let q16 : (Tropic.Basis q6) := { base := 29, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q13) (Tropic.fork q6 1 (fun h => q14) fun h => q8)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q10) fun h => q3)
                                          (Tropic.fork q6 5 (fun h => Scale.ofReal G (r i)) fun h => f U))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => q7) (Tropic.fork q6 8 (fun h => q9) fun h => Tropic.Op.sub q6 q8 q7))
         (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => q12) fun h => q11) (Tropic.fork q6 12 (fun h => Tropic.Op.sub q6 q13 q12) fun h => q15))) }
       have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q16 7 q7 29 rfl rfl) _ _ (Tropic.spot_intro q6 q16 8 q9 29 rfl rfl) _ _ (Tropic.spot_intro q6 q16 4 q3 29 rfl rfl) (Tropic.Op.subRow q6 q3 q9)
       have q18 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q6 q16 9 _ 29 rfl rfl) _ _ (Tropic.spot_intro q6 q16 7 q7 29 rfl rfl) _ _ (Tropic.spot_intro q6 q16 2 q8 29 rfl rfl) (Tropic.Op.subRow q6 q8 q7)
       have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q17) _ q18
       have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 _ _ (@Tropic.Lin.radd q6 _ q3 _ (@Tropic.spot_intro q6 _ 4 q3 29 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 5 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 6 _ 29 rfl rfl)
         (@Tropic.Op.subRow q6 _ _))) _ q19
       have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q16 10 q12 29 rfl rfl) _ _ (Tropic.spot_intro q6 q16 11 q11 29 rfl rfl) _ _ (Tropic.spot_intro q6 q16 6 (f U) 29 rfl rfl) (Tropic.Op.subRow q6 (f U) q11)
       have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q16 _ (@Tropic.Lin.radd q6 q16 q10 _ (@Tropic.spot_intro q6 q16 3 q10 29 rfl rfl) q9 _ (Tropic.spot_intro q6 q16 8 q9 29 rfl rfl) q8 _
         (Tropic.spot_intro q6 q16 2 q8 29 rfl rfl) (@Tropic.Op.subRow q6 q8 q9))) _ q21
       have q23 := Tropic.spot_intro q6 q16 5 (Scale.ofReal G (r i)) 29 rfl rfl
       have q24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q16 13 q15 29 rfl rfl) _ _ q23 _ _ (Tropic.spot_intro q6 q16 11 q11 29 rfl rfl) (Tropic.Op.subRow q6 q11 (Scale.ofReal G (r i)))
       have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q16 _ (@Tropic.Lin.radd q6 q16 _ _ (@Tropic.spot_intro q6 q16 12 _ 29 rfl rfl) q12 _ (Tropic.spot_intro q6 q16 10 q12 29 rfl rfl) q13 _
         (@Tropic.spot_intro q6 q16 0 q13 29 rfl rfl) (@Tropic.Op.subRow q6 q13 q12))) _ q24
       have q26 := Tropic.Lin.rzPlus _ _ _ q20 _ (Tropic.Lin.rzPlus _ _ _ q22 _ q25)
       have q27 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R G) q9)
       have q28 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q6 q16 8 q9 29 rfl rfl) q27
       have q29 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 8)) q28 2
       let q32 := Tropic.Step.two q6
       have q33 := Tropic.Lin.ofZero _ _ false q8 _ (@Tropic.Lin.rzNeg q6 q16 _ (@Tropic.Lin.radd q6 q16 q10 _ (@Tropic.spot_intro q6 q16 3 q10 29 rfl rfl) q9 _ (Tropic.spot_intro q6 q16 8 q9 29 rfl rfl) q8 _
         (Tropic.spot_intro q6 q16 2 q8 29 rfl rfl) (@Tropic.Op.subRow q6 q8 q9)))
       have q34 := Tropic.Lin.ofGood _ _ false q8 false _ _ (Tropic.spot_intro q6 q16 8 q9 29 rfl rfl) rfl
       have q39 := @Iff.mp _ (¬Tropic.Cmp q6 q32 q14 q13) (@Iff.refl _) hu
       have q50 := @Iff.mp _ (Tropic.Good q6 true true q15) (Tropic.Op.leSub q6 q11 (Scale.ofReal G (r i))) he
       have q51 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q6 q16 13 q15 29 rfl rfl) q50
       have q52 := Tropic.Lin.ofGood _ _ true q10 false _ _ (@Tropic.spot_intro q6 q16 12 _ 29 rfl rfl) (Tropic.Op.maxX q6 q12 q9)
       have q53 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 12)) q52 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13))) q51
       have q65 := Tropic.checked q6 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))))))) 29 rfl rfl
       have q67 := fun (q1 : ¬AlmostLE 2 q3 0) => have q38 := (fun (q37 : ¬Tropic.Cmp q6 q32 q14 q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q37) :); have q40 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38)
         (Tropic.Step.cmp_z _ _ _ _ q39) :); have q42 := (fun (q31 : ¬Tropic.Cmp q6 q32 q8 q10) => have q35 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q16 3 q10 29 rfl rfl) q31 :);
         have q36 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 8)) q34 (Tropic.Pack.spot (Nat.pow 29 3)) q35 :); (Tropic.Lin.finish q6 q16 false q8 false (Tropic.Pack.spot (Nat.pow 29 2))
         (Tropic.spot_intro q6 q16 2 q8 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 3)))) (Tropic.Lin.plus _ _ _ _ _ q33 _ q36) 0 (@Tropic.checked q6 q16 _ 29 rfl rfl) q40 :) :); have q44 := (fun
         (q30 : ¬Tropic.Good q6 false false (Tropic.Op.sub q6 q8 q7)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q42) q40 (Tropic.Op.maxComp q6 q7 q9 q30) :); have q45 := (Tropic.Step.of_zero _ _ true
         (Classical.byContradiction q44) :); have q46 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _ (@Tropic.spot_intro q6 q16 9 _ 29 rfl rfl) q45 :); have q47 := (Tropic.Lin.plus _ _ _ _ _ q29 (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 29 9))) q46 :); have q48 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q26) _ q47 :); have q58 := (fun (q55 : Tropic.Good q6 true true q10) => have q56 := (Tropic.Step.sign_zero _ q10
         (Tropic.Op.maxY q6 q7 q9) q55 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q42) q40 q56 :) :); have q60 := (fun (q4 : ¬Tropic.Promo q6 true q10 q13) => have q49 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
         (Tropic.spot_intro q6 q16 0 q13 29 rfl rfl) q4 :); have q54 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))) q49 _ q53 :); (Tropic.Lin.finish q6 q16 true q10 true (Tropic.Pack.spot (Nat.pow 29 3))
         (@Tropic.spot_intro q6 _ 3 q10 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.spot
         (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 29 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 9)) (Tropic.Pack.spot (Nat.pow 29 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))))) (Tropic.Pack.plus
         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.Pack.spot (Nat.pow 29 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
         (Nat.pow 29 12)) (Tropic.Pack.spot (Nat.pow 29 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 13)) (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 29 11))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 8)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 29 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13)))))) (Tropic.Lin.plus _ _ _ _ _ q48 _ q54) 0 (@Tropic.checked q6 q16 _ 29 rfl rfl) q58 :) :);
         have q61 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q60) :); have q62 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q42) q40 :); have q63 := (Tropic.Mag.weak _ _ _ _ _ _
         (Tropic.spot_intro q6 q16 1 q14 29 rfl rfl) _ _ (Tropic.spot_intro q6 q16 2 q8 29 rfl rfl) (Classical.byContradiction q38) (Tropic.Step.cmp_z _ _ _ _ q39) (Tropic.Mag.rootMark q6 q32) :); have q64 := (Tropic.Mag.plus _ _ _ _ q63 _
         (@Tropic.Mag.plus q6 q16 q32 _ (@Tropic.Mag.weak q6 q16 q32 q32 q8 _ (Tropic.spot_intro q6 q16 2 q8 29 rfl rfl) q10 _ (Tropic.spot_intro q6 q16 3 q10 29 rfl rfl) (Classical.byContradiction q42) q40 (Tropic.Mag.rootMark q6 q32)) _
         (@Tropic.Mag.weak q6 q16 q32 q32 q10 _ (Tropic.spot_intro q6 q16 3 q10 29 rfl rfl) q13 _ (Tropic.spot_intro q6 q16 0 q13 29 rfl rfl) q61 q62 (Tropic.Mag.rootMark q6 q32))) :); have q66 := (Tropic.Mag.forceOut _ _ _ _ _ _
         (Tropic.spot_intro q6 q16 0 q13 29 rfl rfl) _ _ (Tropic.spot_intro q6 q16 1 q14 29 rfl rfl) q39 (Tropic.Step.cmp_link _ q32 _ _ q61 q62) _ q64 q65 :); (Tropic.Mag.finish _ _ q66 :)
       exact Classical.byContradiction q67))
  refine ⟨U,tiny_of_le_real (fun e he => ?_)⟩
  obtain ⟨i,hj⟩ : ∃ i, r i < e := exists_nat_one_div_lt he
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := f U - 0
   let q3 := max q2 0
   let q4 := |q3|
   have q5 := @Scale.instIsStrictOrderedRingR G
   let q6 : (Scale.R G) := EmbedStd.up e
   have q7 := @HasSt.le _ _ _ q5 _ _ _ _ _ (@HasSt.zero _ _ _ q5 _) (HasSt.ofReal G (r i))
   have q8 := @IsStrictOrderedRing.toPosMulStrictMono _ _ _ Real.instIsStrictOrderedRing
   have q9 := @PosMulReflectLE.toPosMulReflectLT _ _ _ (@PosMulStrictMono.toPosMulReflectLE _ _ _ _ q8)
   have q10 := @IsOrderedAddMonoid.toAddLeftMono _ _ _ Real.instIsOrderedAddMonoid
   have q11 := @Nat.cast_nonneg' _ _ _ q10 Real.instZeroLEOneClass i
   have q12 := @Right.add_pos_of_nonneg_of_pos _ _ _ (@covariant_swap_add_of_covariant_add _ _ _ q10) _ _ q11 (by positivity : (@LT.lt ℝ _ 0 1))
   have q13 := @div_pos _ _ _ q9 _ _ (by positivity : (@LT.lt ℝ _ 0 1)) q12
   let q14 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q5 }
   let q15 := Tropic.Step.two q14
   let q16 := Tropic.Step.one q14
   let q17 := Scale.ofReal G (r i)
   let q18 := 0 - q17
   let q19 := max q18 0
   have q20 := @Iff.mp _ (¬Tropic.Cmp q14 q15 q16 q19) (@Iff.refl _) (Iff.mp q7 (_root_.id (le_of_lt q13)))
   let q22 := q6 - q17
   let q23 := max q22 0
   let q24 := Tropic.Step.zero q14
   let q25 := Tropic.Op.sub q14 q23 q24
   let q26 := Tropic.Op.sub q14 q23 q22
   let q27 := Tropic.Op.sub q14 q4 q3
   let q28 := Tropic.Op.sub q14 q4 q6
   let q29 := Tropic.Op.sub q14 q3 q2
   let q30 := max (f U - q17 - 0) 0
   let q31 := Tropic.Op.sub q14 q4 (Tropic.Op.neg q14 q3)
   let q32 : (Tropic.Basis q14) := { base := 39, env := Tropic.fork q14 11 (Tropic.fork q14 5 (Tropic.fork q14 2 (Tropic.fork q14 0 (fun h => q19) (Tropic.fork q14 1 (fun h => q16) fun h => q23)) (Tropic.fork q14 3 (fun h => q25)
                                       (Tropic.fork q14 4 (fun h => q22) fun h => q17))) (Tropic.fork q14 8 (Tropic.fork q14 6 (fun h => q6) (Tropic.fork q14 7 (fun h => q26) fun h => q24)) (Tropic.fork q14 9 (fun h => q18)
                                       (Tropic.fork q14 10 (fun h => Tropic.Op.sub q14 q19 q18) fun h => Tropic.Op.sub q14 q3 q24)))) (Tropic.fork q14 17 (Tropic.fork q14 14 (Tropic.fork q14 12 (fun h => q3) (Tropic.fork q14 13 (fun h =>
     q27) fun h => q4)) (Tropic.fork q14 15 (fun h => q28) (Tropic.fork q14 16 (fun h => q2) fun h => f U))) (Tropic.fork q14 20 (Tropic.fork q14 18 (fun h => q29) (Tropic.fork q14 19 (fun h => f U - q17) fun h => f U - q17 - 0))
     (Tropic.fork q14 22 (Tropic.fork q14 21 (fun h => Tropic.Op.sub q14 q30 (f U - q17 - 0)) fun h => q30) (Tropic.fork q14 23 (fun h => Tropic.Op.neg q14 q3) fun h => q31)))) }
   have q33 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q14 q32 4 q22 39 rfl rfl) _ _ (Tropic.spot_intro q14 q32 5 q17 39 rfl rfl) _ _ (Tropic.spot_intro q14 q32 6 q6 39 rfl rfl) (Tropic.Op.subRow q14 q6 q17)
   have q34 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q14 q32 7 q26 39 rfl rfl) _ _ (Tropic.spot_intro q14 q32 4 q22 39 rfl rfl) _ _ (Tropic.spot_intro q14 q32 2 q23 39 rfl rfl) (Tropic.Op.subRow q14 q23 q22)
   have q35 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q33) _ q34
   have q36 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q14 q32 9 q18 39 rfl rfl) _ _ (Tropic.spot_intro q14 q32 5 q17 39 rfl rfl) _ _ (Tropic.spot_intro q14 q32 8 q24 39 rfl rfl) (Tropic.Op.subRow q14 q24 q17)
   have q37 := Tropic.Lin.rzPlus _ _ _ q36 _ (@Tropic.Lin.rzNeg q14 q32 _ (@Tropic.Lin.radd q14 q32 _ _ (@Tropic.spot_intro q14 q32 10 _ 39 rfl rfl) q18 _ (Tropic.spot_intro q14 q32 9 q18 39 rfl rfl) q19 _
     (@Tropic.spot_intro q14 q32 0 q19 39 rfl rfl) (@Tropic.Op.subRow q14 q19 q18)))
   have q38 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q14 q32 _ (@Tropic.Lin.radd q14 q32 q25 _ (@Tropic.spot_intro q14 q32 3 q25 39 rfl rfl) q24 _ (@Tropic.spot_intro q14 q32 8 q24 39 rfl rfl) q23 _
     (Tropic.spot_intro q14 q32 2 q23 39 rfl rfl) (@Tropic.Op.subRow q14 q23 q24))) _ q37
   have q39 := Tropic.Lin.ofZero _ _ true q25 _ (Tropic.Lin.rzPlus _ _ _ q35 _ q38)
   have q40 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R G) q24)
   have q41 := Tropic.Lin.ofGood _ _ _ q25 _ _ _ (Tropic.spot_intro q14 q32 8 q24 39 rfl rfl) q40
   have q42 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 8)) q41 2
   have q45 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q14 q32 13 q27 39 rfl rfl) _ _ (Tropic.spot_intro q14 q32 12 q3 39 rfl rfl) _ _ (Tropic.spot_intro q14 q32 14 q4 39 rfl rfl) (Tropic.Op.subRow q14 q4 q3)
   have q46 := Tropic.Lin.rzPlus _ _ _ q45 _ (@Tropic.Lin.rzNeg q14 q32 _ (@Tropic.Lin.radd q14 q32 q28 _ (Tropic.spot_intro q14 q32 15 q28 39 rfl rfl) q6 _ (Tropic.spot_intro q14 q32 6 q6 39 rfl rfl) q4 _
     (Tropic.spot_intro q14 q32 14 q4 39 rfl rfl) (@Tropic.Op.subRow q14 q4 q6)))
   have q47 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q14 q32 _ _ (@Tropic.spot_intro q14 q32 11 _ 39 rfl rfl) q24 _ (Tropic.spot_intro q14 q32 8 q24 39 rfl rfl) q3 _ (@Tropic.spot_intro q14 q32 12 q3 39 rfl rfl)
     (@Tropic.Op.subRow q14 q3 q24)) _ q46
   have q48 := Tropic.Step.of_zero _ _ true (@Eq.refl (Scale.R G) q24)
   have q49 := Tropic.Lin.ofGood _ _ _ q28 _ _ _ (Tropic.spot_intro q14 q32 8 q24 39 rfl rfl) q48
   have q50 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q28 _ q47) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 8))) q49
   have q56 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q14 q32 18 q29 39 rfl rfl) _ _ (Tropic.spot_intro q14 q32 16 q2 39 rfl rfl) _ _ (Tropic.spot_intro q14 q32 12 q3 39 rfl rfl) (Tropic.Op.subRow q14 q3 q2)
   have q57 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q14 q32 _ (@Tropic.Lin.radd q14 q32 q2 _ (@Tropic.spot_intro q14 q32 16 q2 39 rfl rfl) q24 _ (Tropic.spot_intro q14 q32 8 q24 39 rfl rfl) _ _
     (@Tropic.spot_intro q14 q32 17 _ 39 rfl rfl) (@Tropic.Op.subRow q14 _ q24))) _ q56
   have q58 := Tropic.spot_intro q14 q32 19 (f U - q17) 39 rfl rfl
   have q59 := Tropic.Lin.radd _ _ _ _ q58 _ _ (Tropic.spot_intro q14 q32 5 q17 39 rfl rfl) _ _ (Tropic.spot_intro q14 q32 17 (f U) 39 rfl rfl) (Tropic.Op.subRow q14 (f U) q17)
   have q60 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q14 q32 _ (@Tropic.Lin.radd q14 q32 q28 _ (Tropic.spot_intro q14 q32 15 q28 39 rfl rfl) q6 _ (Tropic.spot_intro q14 q32 6 q6 39 rfl rfl) q4 _
     (Tropic.spot_intro q14 q32 14 q4 39 rfl rfl) (@Tropic.Op.subRow q14 q4 q6))) _ q59
   have q61 := Tropic.Lin.rzPlus _ _ _ q57 _ (Tropic.Lin.rzPlus _ _ _ q45 _ q60)
   have q62 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q14 q32 _ _ (@Tropic.spot_intro q14 q32 20 _ 39 rfl rfl) q24 _ (Tropic.spot_intro q14 q32 8 q24 39 rfl rfl) _ _ q58 (@Tropic.Op.subRow q14 _ q24)) _ (@Tropic.Lin.rzNeg q14 q32 _
     (@Tropic.Lin.radd q14 q32 _ _ (@Tropic.spot_intro q14 q32 21 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q14 q32 20 _ 39 rfl rfl) q30 _ (@Tropic.spot_intro q14 q32 22 q30 39 rfl rfl) (@Tropic.Op.subRow q14 q30 _)))
   have q63 := Tropic.Lin.rzPlus _ _ _ q34 _ (@Tropic.Lin.rzNeg q14 q32 _ (@Tropic.Lin.radd q14 q32 q25 _ (Tropic.spot_intro q14 q32 3 q25 39 rfl rfl) q24 _ (Tropic.spot_intro q14 q32 8 q24 39 rfl rfl) q23 _
     (Tropic.spot_intro q14 q32 2 q23 39 rfl rfl) (@Tropic.Op.subRow q14 q23 q24)))
   have q64 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q33) _ q63
   have q65 := Tropic.Lin.rzPlus _ _ _ q61 _ (Tropic.Lin.rzPlus _ _ _ q62 _ q64)
   have q66 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q25 _ q65) (Tropic.Pack.spot (Nat.pow 39 8)) q41
   have q69 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q14 q32 _ (@Tropic.Lin.radd q14 q32 _ _ (@Tropic.spot_intro q14 q32 11 _ 39 rfl rfl) q24 _ (Tropic.spot_intro q14 q32 8 q24 39 rfl rfl) q3 _
     (Tropic.spot_intro q14 q32 12 q3 39 rfl rfl) (@Tropic.Op.subRow q14 q3 q24))) 2
   have q70 := Tropic.Lin.rzPlus _ _ _ q69 _ (@Tropic.Lin.rzNeg q14 q32 _ (@Tropic.Lin.radd q14 q32 _ _ (@Tropic.spot_intro q14 q32 23 _ 39 rfl rfl) q3 _ (Tropic.spot_intro q14 q32 12 q3 39 rfl rfl) q24 _
     (Tropic.spot_intro q14 q32 8 q24 39 rfl rfl) (@Tropic.Op.negRow q14 q3)))
   have q71 := Tropic.Lin.rzPlus _ _ _ q70 _ (@Tropic.Lin.rzPlus q14 q32 _ (@Tropic.Lin.rzNeg q14 q32 _ q45) _ (@Tropic.Lin.radd q14 q32 q31 _ (@Tropic.spot_intro q14 q32 24 q31 39 rfl rfl) _ _
     (@Tropic.spot_intro q14 q32 23 _ 39 rfl rfl) q4 _ (Tropic.spot_intro q14 q32 14 q4 39 rfl rfl) (@Tropic.Op.subRow q14 q4 _)))
   have q72 := Tropic.Lin.ofGood _ _ _ q27 _ _ _ (Tropic.spot_intro q14 q32 8 q24 39 rfl rfl) q40
   have q73 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q27 _ q71) (Tropic.Pack.spot (Nat.pow 39 8)) q72
   have q74 := Tropic.Lin.ofGood _ _ true q27 false _ _ (@Tropic.spot_intro q14 q32 11 _ 39 rfl rfl) (Tropic.Op.maxY q14 q2 q24)
   have q75 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 11)) q74 2
   have q83 := fun (q68 : ¬Tropic.Good q14 false false q27) => have q76 := (Tropic.Step.of_zero _ q31 true (@Tropic.Op.maxComp q14 q3 _ q68) :); have q77 := (Tropic.Lin.ofGood q14 q32 true q27 true q31 (Tropic.Pack.spot (Nat.pow 39 24))
     (Tropic.spot_intro q14 q32 24 q31 39 rfl rfl) q76 :); have q78 := (Tropic.Lin.plus q14 q32 true q27 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 11)) 2) q75 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 24))) q77 :);
     have q81 := (fun (q79 : Tropic.Good q14 true true q27) => have q80 := (Tropic.Step.sign_zero _ q27 (@Tropic.Op.maxX q14 q3 _) q79 :); (q68 q80 :) :);
     (Tropic.Lin.finish q14 q32 true q27 true (Tropic.Pack.spot (Nat.pow 39 13)) (Tropic.spot_intro q14 q32 13 q27 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 11)) (Tropic.Pack.spot (Nat.pow 39 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 12))))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 39 23)) (Tropic.Pack.spot (Nat.pow 39 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 8)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 39 13)) (Tropic.Pack.spot (Nat.pow 39 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 24)) (Tropic.Pack.spot (Nat.pow 39 23)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 14)))))) (Tropic.Pack.spot (Nat.pow 39 8))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 11)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 24)))))
        (Tropic.Lin.plus _ _ _ _ _ q73 _ q78) 0 (@Tropic.checked q14 q32 _ 39 rfl rfl) q81 :)
   have q84 := Tropic.Step.of_zero _ _ true (Classical.byContradiction q83)
   have q85 := Tropic.Lin.ofGood _ _ _ q25 _ _ _ (Tropic.spot_intro q14 q32 13 q27 39 rfl rfl) q84
   have q92 := @Iff.mp _ (¬Tropic.Cmp q14 q15 q16 q30) (@Iff.refl _) (k i)
   have q95 := Tropic.Lin.ofGood _ _ true q28 false _ _ (@Tropic.spot_intro q14 q32 21 _ 39 rfl rfl) (@Tropic.Op.maxX q14 _ q24)
   have q100 := Tropic.Lin.ofZero _ _ false q23 _ (@Tropic.Lin.rzNeg q14 q32 _ (@Tropic.Lin.radd q14 q32 q25 _ (Tropic.spot_intro q14 q32 3 q25 39 rfl rfl) q24 _ (Tropic.spot_intro q14 q32 8 q24 39 rfl rfl) q23 _
     (Tropic.spot_intro q14 q32 2 q23 39 rfl rfl) (@Tropic.Op.subRow q14 q23 q24)))
   have q101 := Tropic.Lin.ofGood _ _ false q23 false _ _ (Tropic.spot_intro q14 q32 8 q24 39 rfl rfl) rfl
   have q105 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q107 := fun (q104 : ¬Tropic.Cmp q14 q15 q16 q23) => @Iff.mp _ (¬¬Grow 2 1 q23) (@Iff.refl _) (@Iff.mp _ _ (@HasSt.lt _ _ _ q5 _ q17 q6 _ e (HasSt.ofReal G (r i)) (@HasSt.of_up _ _ _ q5 _ e)) hj) (@Iff.mpr _ _ (@Iff.refl _) q104)
   have q108 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q107) (Tropic.Step.cmp_z _ _ _ _ q20)
   have q110 := fun (q99 : ¬Tropic.Cmp q14 q15 q23 q25) => have q102 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q14 q32 3 q25 39 rfl rfl) q99 :); have q103 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 39 8)) q101 (Tropic.Pack.spot (Nat.pow 39 3)) q102 :); (Tropic.Lin.finish q14 q32 false q23 false (Tropic.Pack.spot (Nat.pow 39 2)) (Tropic.spot_intro q14 q32 2 q23 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 3)) (Tropic.Pack.spot (Nat.pow 39 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2)))))
                                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 8)) (Tropic.Pack.spot (Nat.pow 39 3)))) (Tropic.Lin.plus _ _ _ _ _ q100 _ q103) 0
                                                                        (@Tropic.checked q14 q32 _ 39 rfl rfl) q108 :)
   have q112 := fun (q98 : ¬Tropic.Good q14 false false q26) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q110) q108 (Tropic.Op.maxComp q14 q22 q24 q98)
   have q116 := Tropic.Lin.ofGood _ _ true q28 false _ _ (Tropic.spot_intro q14 q32 3 q25 39 rfl rfl) (Tropic.Op.maxY q14 q22 q24)
   have q119 := Tropic.Lin.ofGood _ _ _ q28 _ _ _ (Tropic.spot_intro q14 q32 13 q27 39 rfl rfl) q84
   have q121 := Tropic.Lin.ofGood _ _ _ q28 _ _ _ (Tropic.spot_intro q14 q32 8 q24 39 rfl rfl) q40
   have q122 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q14 q32 _ q28 _ q65) (Tropic.Pack.spot (Nat.pow 39 8)) q121
   have q130 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q32 1 q16 39 rfl rfl) _ _ (Tropic.spot_intro q14 q32 2 q23 39 rfl rfl) (Classical.byContradiction q107) (Tropic.Step.cmp_z _ _ _ _ q20) (Tropic.Mag.rootMark q14 q15)
   have q136 := Tropic.Step.of_zero _ _ true (Classical.byContradiction q112)
   have q137 := Tropic.Lin.ofGood _ _ _ q25 _ _ _ (Tropic.spot_intro q14 q32 7 q26 39 rfl rfl) q136
   have q138 := Tropic.Lin.ofGood _ _ true q25 false _ _ (@Tropic.spot_intro q14 q32 21 _ 39 rfl rfl) (@Tropic.Op.maxX q14 _ q24)
   have q139 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 21)) q138 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7))) q137
   have q144 := fun (q141 : Tropic.Good q14 true true q25) => have q142 := (Tropic.Step.sign_zero _ q25 (Tropic.Op.maxY q14 q22 q24) q141 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q110) q108 q142 :)
   have q165 := Tropic.Lin.ofGood _ _ true q25 false _ _ (@Tropic.spot_intro q14 q32 10 _ 39 rfl rfl) (Tropic.Op.maxX q14 q18 q24)
   have q172 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q110) q108
   have q174 := Tropic.checked q14 q32 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 3))))))) 39 rfl rfl
   have q176 := fun (q1 : ¬q4 ≤ q6) => have q54 := (fun (q52 : Tropic.Good q14 false false q28) => have q53 := (@Iff.mpr _ (Tropic.Good q14 true true q28) (Tropic.Op.leSub q14 q4 q6) (Tropic.Step.of_zero _ _ true q52) :); (q1 q53 :) :);
     have q89 := (fun (q87 : ¬Tropic.Good q14 true false q28) => q1 (@Iff.mpr _ _ (Tropic.Op.leSub q14 q4 q6) (@Tropic.Step.sign_cover q14 q28 q87)) :); have q90 := (Tropic.Lin.ofGood _ _ _ q25 _ _ _
     (Tropic.spot_intro q14 q32 15 q28 39 rfl rfl) (Classical.byContradiction q89) :); have q114 := (fun (q97 : Tropic.Cmp q14 q15 q28 q26) => Tropic.Step.cmp_link _ _ _ _ q97 q54 (Classical.byContradiction q112) :);
     have q115 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q14 q32 7 q26 39 rfl rfl) q114 :); have q117 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7))) q115 (Tropic.Pack.spot
     (Nat.pow 39 3)) q116 :); have q126 := (fun (q124 : Tropic.Good q14 true true q28) => q1 (@Iff.mpr _ _ (Tropic.Op.leSub q14 q4 q6) q124) :); have q146 := (fun (q55 : Tropic.Good q14 false false q29) =>
     have q67 := (Tropic.Lin.ofGood q14 q32 true q25 true q29 (Tropic.Pack.spot (Nat.pow 39 18)) (Tropic.spot_intro q14 q32 18 q29 39 rfl rfl) (Tropic.Step.of_zero _ _ true q55) :); have q86 := (Tropic.Lin.plus q14 q32 true q25
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 18))) q67 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 13))) q85 :); have q118 := (Tropic.Lin.ofGood _ _ _ q28 _ _ _ (Tropic.spot_intro q14 q32 18 q29 39 rfl rfl)
     (Tropic.Step.of_zero _ _ true q55) :); have q120 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 18))) q118 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 13))) q119 :); have q128 := (fun
     (q93 : ¬Tropic.Promo q14 true q28 q30) => have q94 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q32 22 q30 39 rfl rfl) q93 :); have q96 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 39 22))) q94 (Tropic.Pack.spot (Nat.pow 39 21)) q95 :); have q123 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q122 _ q120) _ (Tropic.Lin.plus _ _ _ _ _ q96 _ q117) :); (Tropic.Lin.finish q14 q32 true q28 true
     (Tropic.Pack.spot (Nat.pow 39 15)) (Tropic.spot_intro q14 q32 15 q28 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 16)) (Tropic.Pack.spot (Nat.pow 39 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 17))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 18)) (Tropic.Pack.spot
     (Nat.pow 39 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 13)) (Tropic.Pack.spot (Nat.pow 39 12))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 39 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 15)) (Tropic.Pack.spot (Nat.pow 39 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 14))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 19)) (Tropic.Pack.spot (Nat.pow 39 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 17))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 39 20)) (Tropic.Pack.spot (Nat.pow 39 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 19)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 21)) (Tropic.Pack.spot (Nat.pow 39 20)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 22)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 4)) (Tropic.Pack.spot (Nat.pow 39 5))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 39 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 7)) (Tropic.Pack.spot (Nat.pow 39 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 3)) (Tropic.Pack.spot (Nat.pow 39 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2))))))))) (Tropic.Pack.spot (Nat.pow 39 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 39 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 22))) (Tropic.Pack.spot (Nat.pow 39 21))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 39 7))) (Tropic.Pack.spot (Nat.pow 39 3))))) q123 0 (@Tropic.checked q14 q32 _ 39 rfl rfl) q126 :) :); have q129 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q128) :); have q133 := (fun
     (q91 : Tropic.Cmp q14 q15 q25 q30) => have q131 := (Tropic.Mag.plus _ _ _ _ q130 _ (@Tropic.Mag.plus q14 q32 q15 _ (@Tropic.Mag.weak q14 q32 q15 q15 q23 _ (Tropic.spot_intro q14 q32 2 q23 39 rfl rfl) q25 _
     (Tropic.spot_intro q14 q32 3 q25 39 rfl rfl) (Classical.byContradiction q110) q108 (Tropic.Mag.rootMark q14 q15)) _ (@Tropic.Mag.weak q14 q32 q15 q15 q25 _ (Tropic.spot_intro q14 q32 3 q25 39 rfl rfl) q30 _
     (Tropic.spot_intro q14 q32 22 q30 39 rfl rfl) q91 (@Tropic.Step.cmp_link q14 q15 q23 q25 (Classical.byContradiction q110) q108) (Tropic.Mag.rootMark q14 q15))) :); have q132 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q14 q32 22 q30 39 rfl rfl) _ _ (Tropic.spot_intro q14 q32 1 q16 39 rfl rfl) q92 (Tropic.Step.cmp_link _ q15 _ _ q129 q54) _ q131 (@Tropic.checked q14 q32 _ 39 rfl rfl) :); (Tropic.Mag.finish _ _ q132 :) :);
     have q134 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q14 q32 22 q30 39 rfl rfl) q133 :); have q135 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 15)) q90 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 39 22))) q134 :); have q140 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q66 _ q86) _ (Tropic.Lin.plus _ _ _ _ _ q135 _ q139) :); (Tropic.Lin.finish q14 q32 true q25 true (Tropic.Pack.spot (Nat.pow 39 3))
     (Tropic.spot_intro q14 q32 3 q25 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 39 16)) (Tropic.Pack.spot (Nat.pow 39 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 17))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 18)) (Tropic.Pack.spot (Nat.pow 39 16))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 39 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 13)) (Tropic.Pack.spot (Nat.pow 39 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 14)))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 15)) (Tropic.Pack.spot (Nat.pow 39 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 39 19)) (Tropic.Pack.spot (Nat.pow 39 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 17))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 20)) (Tropic.Pack.spot
     (Nat.pow 39 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 19)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 21)) (Tropic.Pack.spot (Nat.pow 39 20))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 39 22)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 4)) (Tropic.Pack.spot (Nat.pow 39 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 6))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 7)) (Tropic.Pack.spot (Nat.pow 39 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 39 3)) (Tropic.Pack.spot (Nat.pow 39 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2))))))))) (Tropic.Pack.spot (Nat.pow 39 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 18))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 39 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 22)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 21)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 39 7)))))) q140 0 (@Tropic.checked q14 q32 _ 39 rfl rfl) q144 :) :); have q148 := (fun (q51 : Tropic.Cmp q14 q15 q28 (Tropic.Op.sub q14 q3 q24)) => Tropic.Step.cmp_link _ _ _ _ q51 q54
     (Tropic.Op.maxComp q14 q2 q24 q146) :); have q149 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q14 q32 11 _ 39 rfl rfl) q148 :); have q152 := (fun (q150 : Tropic.Cmp q14 q15 q28 q27) =>
     Tropic.Step.cmp_link _ _ _ _ q150 q54 (Classical.byContradiction q83) :); have q153 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q14 q32 13 q27 39 rfl rfl) q152 :); have q158 := (fun
     (q44 : ¬Tropic.Promo q14 false q28 q6) => have q154 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q32 6 q6 39 rfl rfl) q44 :); have q155 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 39 13))) q153 (Tropic.Pack.spot (Nat.pow 39 6)) q154 :); have q156 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 11))) q149 _ q155 :); (Tropic.Lin.finish q14 q32 true q28 true (Tropic.Pack.spot
     (Nat.pow 39 15)) (Tropic.spot_intro q14 q32 15 q28 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 11)) (Tropic.Pack.spot (Nat.pow 39 8)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 13)) (Tropic.Pack.spot (Nat.pow 39 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 14))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 15)) (Tropic.Pack.spot (Nat.pow 39 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 14))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 8))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 11))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 13))) (Tropic.Pack.spot (Nat.pow 39 6))))) (Tropic.Lin.plus _ _ _ _ _ q50 _ q156) 0
     (@Tropic.checked q14 q32 _ 39 rfl rfl) q126 :) :); have q159 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q158) :); have q161 := (fun (q43 : Tropic.Promo q14 true q25 q6) => Tropic.Step.promo_sign _ _ _ _ q43
     (Tropic.Step.sign_cover _ _ q159) :); have q162 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q32 6 q6 39 rfl rfl) q161 :); have q163 := (Tropic.Lin.plus _ _ _ _ _ q42 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 39 6))) q162 :); have q170 := (fun (q21 : ¬Tropic.Promo q14 true q25 q19) => have q164 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q32 0 q19 39 rfl rfl) q21 :); have q166 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 0))) q164 (Tropic.Pack.spot (Nat.pow 39 10)) q165 :); have q167 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7))) q137 _ q166 :);
     have q168 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q39 _ q163) _ q167 :); (Tropic.Lin.finish q14 q32 true q25 true (Tropic.Pack.spot (Nat.pow 39 3)) (@Tropic.spot_intro q14 _ 3 q25 39 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 4)) (Tropic.Pack.spot (Nat.pow 39 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 6)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 7)) (Tropic.Pack.spot (Nat.pow 39 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 39 3)) (Tropic.Pack.spot (Nat.pow 39 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 9)) (Tropic.Pack.spot
     (Nat.pow 39 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 10)) (Tropic.Pack.spot (Nat.pow 39 9))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 39 0)))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 8)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7)))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 0))) (Tropic.Pack.spot (Nat.pow 39 10))))) q168 0 (@Tropic.checked q14 q32 _ 39 rfl rfl) q144 :) :); have q171 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q170) :); have q173 := (Tropic.Mag.plus _ _ _ _ q130 _ (@Tropic.Mag.plus q14 q32 q15 _ (@Tropic.Mag.weak q14 q32 q15 q15 q23 _ (Tropic.spot_intro q14 q32 2 q23 39 rfl rfl) q25 _
     (Tropic.spot_intro q14 q32 3 q25 39 rfl rfl) (Classical.byContradiction q110) q108 (Tropic.Mag.rootMark q14 q15)) _ (@Tropic.Mag.weak q14 q32 q15 q15 q25 _ (Tropic.spot_intro q14 q32 3 q25 39 rfl rfl) q19 _
     (Tropic.spot_intro q14 q32 0 q19 39 rfl rfl) q171 q172 (Tropic.Mag.rootMark q14 q15))) :); have q175 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q32 0 q19 39 rfl rfl) _ _ (Tropic.spot_intro q14 q32 1 q16 39 rfl rfl) q20
     (Tropic.Step.cmp_link _ q15 _ _ q171 q172) _ q173 q174 :); (Tropic.Mag.finish _ _ q175 :)
   exact Classical.byContradiction q176)


set_option maxHeartbeats 4000000 in
/-- Any Legal observable has closed joint range at standard precision. -/
theorem Cold.Link.closed {D : Stage} [D.Strict] {P : Cold C D} {X : C.Obj} {x}
    [C.FullStock] (l : P.Link X x) (f : X.Sub → G.R) (hf : Legal f) :
    IsClosed {z : x.Cut × ℝ | ∃ U, l.cut U = z.1 ∧ HasSt (f U) z.2} := by
  rw [← closure_subset_iff_isClosed]
  rintro ⟨v,r⟩ hz
  obtain ⟨V,rfl⟩ := l.cut_surj v
  have hd U : HasSt (V.delta U) (dist (l.cut V) (l.cut U)) :=
    (l.st_gap V U).add (l.st_gap U V)
  obtain ⟨U,h⟩ := sat_nn X (fun U => max (V.delta U) (|G.ofReal r - f U|))
    (by exact fun I => plot_fun fun J r_1 x a => Plot.app (Plot.app (Scale.legal_max J) (Plot.app (Plot.app (Plot.app (Obj.Sub.legal_delta J) (legal_auto X J)) (legal_auto V J)) ‹Plot x›)) (Plot.app (Scale.legal_abs J) (Plot.app (Plot.app
      (Scale.legal_sub J) (legal_auto (Scale.ofReal G r) J)) (Plot.app (hf J) ‹Plot x›))))
    (fun e he => by
      obtain ⟨⟨w,s⟩,⟨U,hw,hs⟩,hk⟩ := Metric.mem_closure_iff.mp hz e he
      obtain rfl : w = _ := hw.symm
      change HasSt (f U) s at hs
      rw [Prod.dist_eq,Real.dist_eq] at hk
      exact ⟨U,(((hd U).max ((HasSt.ofReal G r).sub hs).abs).le
        (HasSt.ofReal G e)).mp hk.le⟩)
  refine ⟨U, (dist_le_zero.mp (((hd U).le HasSt.zero).mpr ?_)).symm,
    (HasSt.ofReal G r).of_approx ?_⟩ <;> (first
                                          | (set_option backward.isDefEq.respectTransparency false in
                                             have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                             have q4 := @Scale.instIsStrictOrderedRingR G
                                             let q5 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q4 }
                                             let q6 := Obj.Sub.delta V U - 0
                                             let q7 := max q6 0
                                             let q8 := Tropic.Step.zero q5
                                             let q9 := Tropic.Op.sub q5 q7 q8
                                             let q10 := max (max (Obj.Sub.delta V U) |Scale.ofReal G r - f U| - 0) 0
                                             let q11 := Tropic.Step.one q5
                                             let q12 := Tropic.Op.sub q5 q7 q6
                                             let q13 : (Tropic.Basis q5) := { base := 25, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q10) (Tropic.fork q5 1 (fun h => q11) fun h => q7)) (Tropic.fork q5 3 (fun h =>
                                                                                q9) (Tropic.fork q5 4 (fun h => q6) fun h => q8))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => Obj.Sub.delta V U) (Tropic.fork q5 7 (fun h => q12) fun h =>
                                               Tropic.Op.sub q5 (max (Obj.Sub.delta V U) |Scale.ofReal G r - f U|) (Obj.Sub.delta V U))) (Tropic.fork q5 9 (fun h => max (Obj.Sub.delta V U) |Scale.ofReal G r - f U|) (Tropic.fork q5 10
                                               (fun h => max (Obj.Sub.delta V U) |Scale.ofReal G r - f U| - 0) fun h => Tropic.Op.sub q5 q10 (max (Obj.Sub.delta V U) |Scale.ofReal G r - f U| - 0)))) }
                                             have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q13 7 q12 25 rfl rfl) _ _ (Tropic.spot_intro q5 q13 4 q6 25 rfl rfl) _ _ (Tropic.spot_intro q5 q13 2 q7 25 rfl rfl)
                                               (Tropic.Op.subRow q5 q7 q6)
                                             have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q13 3 q9 25 rfl rfl) _ _ (Tropic.spot_intro q5 q13 5 q8 25 rfl rfl) _ _ (Tropic.spot_intro q5 q13 2 q7 25 rfl rfl)
                                               (Tropic.Op.subRow q5 q7 q8)
                                             have q16 := Tropic.Lin.rzPlus _ _ _ q14 _ (Tropic.Lin.rzNeg _ _ _ q15)
                                             have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ q6 _ (@Tropic.spot_intro q5 _ 4 q6 25 rfl rfl) q8 _ (@Tropic.spot_intro q5 _ 5 q8 25 rfl rfl) _ _
                                               (@Tropic.spot_intro q5 _ 6 _ 25 rfl rfl) (@Tropic.Op.subRow q5 _ q8))) _ q16
                                             have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 10 _ 25 rfl rfl) q8 _ (Tropic.spot_intro q5 q13 5 q8 25 rfl rfl) _ _
                                               (@Tropic.spot_intro q5 q13 9 _ 25 rfl rfl) (@Tropic.Op.subRow q5 _ q8)) _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 11 _ 25 rfl rfl) _ _
                                               (@Tropic.spot_intro q5 q13 10 _ 25 rfl rfl) q10 _ (@Tropic.spot_intro q5 q13 0 q10 25 rfl rfl) (@Tropic.Op.subRow q5 q10 _)))
                                             have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 8 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 6 _ 25 rfl rfl) _ _
                                               (@Tropic.spot_intro q5 q13 9 _ 25 rfl rfl) (@Tropic.Op.subRow q5 _ _))) _ q18
                                             have q20 := Tropic.Lin.ofZero _ _ true q9 _ (Tropic.Lin.rzPlus _ _ _ q17 _ q19)
                                             have q21 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R G) q8)
                                             have q22 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q5 q13 5 q8 25 rfl rfl) q21
                                             let q25 := Tropic.Step.two q5
                                             have q28 := @Iff.mp _ (¬Tropic.Cmp q5 q25 q11 q10) (@Iff.refl _) h
                                             have q30 := Tropic.Lin.ofGood _ _ false q7 false _ _ (Tropic.spot_intro q5 q13 5 q8 25 rfl rfl) rfl
                                             have q34 := Tropic.checked q5 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 5)))
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 3)))) (Tropic.Pack.swap (Tropic.Pack.times
                                               (Tropic.Pack.spot (Nat.pow 25 2)) 1))) 25 rfl rfl
                                             have q43 := Tropic.Lin.ofGood _ _ true q9 false _ _ (@Tropic.spot_intro q5 q13 11 _ 25 rfl rfl) (@Tropic.Op.maxX q5 _ q8)
                                             have q45 := Tropic.Op.maxX q5 (Obj.Sub.delta V U) (|Scale.ofReal G r - f U|)
                                             have q46 := Tropic.Lin.ofGood _ _ true q9 false _ _ (@Tropic.spot_intro q5 q13 8 _ 25 rfl rfl) q45
                                             have q59 := Tropic.checked q5 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 25 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))))))) 25 rfl rfl
                                             have q61 := fun (q1 : ¬AlmostLE 2 (Obj.Sub.delta V U) 0) => have q27 := (fun (q26 : ¬Tropic.Cmp q5 q25 q11 q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q26) :); have q29 := (Tropic.Step.cmp_link _ _ _ _
                                               (Classical.byContradiction q27) (Tropic.Step.cmp_z _ _ _ _ q28) :); have q36 := (fun (q24 : ¬Tropic.Cmp q5 q25 q7 q9) => have q31 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                               (Tropic.spot_intro q5 q13 3 q9 25 rfl rfl) q24 :); have q32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 5)) q30 (Tropic.Pack.spot (Nat.pow 25 3)) q31 :);
                                               have q33 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q13 _ q7 _ (Tropic.Lin.rzNeg _ _ _ q15)) _ q32 :); (Tropic.Lin.finish q5 q13 false q7 false (Tropic.Pack.spot (Nat.pow 25 2))
                                               (Tropic.spot_intro q5 q13 2 q7 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 5)))
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 3)))) q33 0 q34 q29 :) :); have q38 := (fun
                                               (q23 : ¬Tropic.Good q5 false false q12) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) q29 (Tropic.Op.maxComp q5 q6 q8 q23) :); have q39 := (Tropic.Step.of_zero _ _ true
                                               (Classical.byContradiction q38) :); have q40 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q5 q13 7 q12 25 rfl rfl) q39 :); have q41 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                               (Nat.pow 25 5)) q22 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))) q40 :); have q52 := (fun (q49 : Tropic.Good q5 true true q9) => have q50 := (Tropic.Step.sign_zero _ q9
                                               (Tropic.Op.maxY q5 q6 q8) q49 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) q29 q50 :) :); have q54 := (fun (q3 : ¬Tropic.Promo q5 true q9 q10) =>
                                               have q42 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q13 0 q10 25 rfl rfl) q3 :); have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) q42
                                               (Tropic.Pack.spot (Nat.pow 25 11)) q43 :); have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 8)) q46 _ q44 :); have q48 := (Tropic.Lin.plus _ _ _ _ _
                                               (Tropic.Lin.plus _ _ _ _ _ q20 _ q41) _ q47 :); (Tropic.Lin.finish q5 q13 true q9 true (Tropic.Pack.spot (Nat.pow 25 3)) (@Tropic.spot_intro q5 _ 3 q9 25 rfl rfl) (Tropic.Pack.plus
                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.spot (Nat.pow 25 5)))
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 4)))
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 5)))
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot
                                               (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot
                                               (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot
                                               (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7)))))
                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Pack.spot (Nat.pow 25 11))))) q48 0
                                               (@Tropic.checked q5 q13 _ 25 rfl rfl) q52 :) :); have q55 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q54) :); have q56 := (Tropic.Step.cmp_link _ _ _ _
                                               (Classical.byContradiction q36) q29 :); have q57 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 1 q11 25 rfl rfl) _ _ (Tropic.spot_intro q5 q13 2 q7 25 rfl rfl)
                                               (Classical.byContradiction q27) (Tropic.Step.cmp_z _ _ _ _ q28) (Tropic.Mag.rootMark q5 q25) :); have q58 := (Tropic.Mag.plus _ _ _ _ q57 _ (@Tropic.Mag.plus q5 q13 q25 _
                                               (@Tropic.Mag.weak q5 q13 q25 q25 q7 _ (Tropic.spot_intro q5 q13 2 q7 25 rfl rfl) q9 _ (Tropic.spot_intro q5 q13 3 q9 25 rfl rfl) (Classical.byContradiction q36) q29
                                               (Tropic.Mag.rootMark q5 q25)) _ (@Tropic.Mag.weak q5 q13 q25 q25 q9 _ (Tropic.spot_intro q5 q13 3 q9 25 rfl rfl) q10 _ (Tropic.spot_intro q5 q13 0 q10 25 rfl rfl) q55 q56
                                               (Tropic.Mag.rootMark q5 q25))) :); have q60 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q13 0 q10 25 rfl rfl) _ _ (Tropic.spot_intro q5 q13 1 q11 25 rfl rfl) q28
                                               (Tropic.Step.cmp_link _ q25 _ _ q55 q56) _ q58 q59 :); (Tropic.Mag.finish _ _ q60 :)
                                             exact Classical.byContradiction q61)
                                          | (set_option backward.isDefEq.respectTransparency false in
                                             have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                             have q3 := @Scale.instIsStrictOrderedRingR G
                                             let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
                                             let q5 := |Scale.ofReal G r - f U|
                                             let q6 := Tropic.Step.zero q4
                                             let q7 := Tropic.Op.sub q4 q5 (Tropic.Op.neg q4 (Scale.ofReal G r - f U))
                                             let q8 := max (Obj.Sub.delta V U) q5
                                             let q9 := Tropic.Op.sub q4 q8 q5
                                             let q10 := q8 - 0
                                             let q11 := max q10 0
                                             let q12 := Tropic.Op.sub q4 q11 q10
                                             let q13 := f U - Scale.ofReal G r
                                             let q14 : (Tropic.Basis q4) := { base := 45, env := Tropic.fork q4 7 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Op.neg q4 (Scale.ofReal G r - f U)) fun h =>
                                                                                Scale.ofReal G r - f U) (Tropic.fork q4 2 (fun h => q6) fun h => Tropic.Op.sub q4 q5 (Scale.ofReal G r - f U))) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h =>
                                                                                q5) fun h => q7) (Tropic.fork q4 6 (fun h => q9) fun h => q8))) (Tropic.fork q4 11 (Tropic.fork q4 9 (Tropic.fork q4 8 (fun h => q10) fun h => q12)
                                               (Tropic.fork q4 10 (fun h => q11) fun h => Tropic.Op.sub q4 q11 q6)) (Tropic.fork q4 13 (Tropic.fork q4 12 (fun h => q13) fun h => Scale.ofReal G r) (Tropic.fork q4 14 (fun h => f U) fun h =>
                                               Tropic.Step.one q4))) }
                                             have q15 := Tropic.spot_intro q4 q14 3 (Tropic.Op.sub q4 q5 (Scale.ofReal G r - f U)) 45 rfl rfl
                                             have q16 := Tropic.spot_intro q4 q14 1 (Scale.ofReal G r - f U) 45 rfl rfl
                                             have q17 := Tropic.Lin.radd _ _ _ _ q15 _ _ q16 _ _ (Tropic.spot_intro q4 q14 4 q5 45 rfl rfl) (Tropic.Op.subRow q4 q5 (Scale.ofReal G r - f U))
                                             have q18 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q4 q14 q7 _ (@Tropic.spot_intro q4 q14 5 q7 45 rfl rfl) _ _ (@Tropic.spot_intro q4 q14 0 _ 45 rfl rfl) q5 _
                                               (Tropic.spot_intro q4 q14 4 q5 45 rfl rfl) (@Tropic.Op.subRow q4 q5 _))
                                             have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q17) _ q18
                                             have q20 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q4 q14 0 _ 45 rfl rfl) _ _ q16 _ _ (Tropic.spot_intro q4 q14 2 q6 45 rfl rfl) (Tropic.Op.negRow q4 (Scale.ofReal G r - f U))
                                             have q21 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q4 q14 _ (@Tropic.Lin.radd q4 q14 q9 _ (@Tropic.spot_intro q4 q14 6 q9 45 rfl rfl) q5 _ (Tropic.spot_intro q4 q14 4 q5 45 rfl rfl) q8 _
                                               (@Tropic.spot_intro q4 q14 7 q8 45 rfl rfl) (@Tropic.Op.subRow q4 q8 q5))) 2
                                             have q22 := Tropic.Lin.rzPlus _ _ _ q21 _ (@Tropic.Lin.rzTimes q4 q14 _ (@Tropic.Lin.radd q4 q14 q10 _ (@Tropic.spot_intro q4 q14 8 q10 45 rfl rfl) q6 _
                                               (Tropic.spot_intro q4 q14 2 q6 45 rfl rfl) q8 _ (@Tropic.spot_intro q4 q14 7 q8 45 rfl rfl) (@Tropic.Op.subRow q4 q8 q6)) 2)
                                             have q23 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q4 q14 _ (@Tropic.Lin.radd q4 q14 q12 _ (@Tropic.spot_intro q4 q14 9 q12 45 rfl rfl) q10 _
                                               (@Tropic.spot_intro q4 q14 8 q10 45 rfl rfl) q11 _ (@Tropic.spot_intro q4 q14 10 q11 45 rfl rfl) (@Tropic.Op.subRow q4 q11 q10))) 2
                                             have q24 := Tropic.Lin.rzPlus _ _ _ q23 _ (@Tropic.Lin.rzTimes q4 q14 _ (@Tropic.Lin.radd q4 q14 _ _ (@Tropic.spot_intro q4 q14 11 _ 45 rfl rfl) q6 _
                                               (Tropic.spot_intro q4 q14 2 q6 45 rfl rfl) q11 _ (@Tropic.spot_intro q4 q14 10 q11 45 rfl rfl) (@Tropic.Op.subRow q4 q11 q6)) 2)
                                             have q25 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q20 _ q19) _ (Tropic.Lin.rzPlus _ _ _ q22 _ q24)
                                             have q26 := Tropic.Step.of_zero _ _ true (@Eq.refl (Scale.R G) q6)
                                             have q27 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q4 q14 2 q6 45 rfl rfl) q26
                                             have q28 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 2))) q27 3
                                             have q29 := Tropic.Lin.ofGood _ _ true q12 false _ _ q15 (@Tropic.Op.maxX q4 _ _)
                                             have q30 := Tropic.Lin.plus _ _ _ _ _ q28 (Tropic.Pack.spot (Nat.pow 45 3)) q29
                                             have q31 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q25) _ q30
                                             have q32 := Tropic.Lin.ofGood _ _ true q12 false _ _ (Tropic.spot_intro q4 q14 5 q7 45 rfl rfl) (@Tropic.Op.maxY q4 _ _)
                                             have q33 := Tropic.Lin.ofGood _ _ true q12 false _ _ (Tropic.spot_intro q4 q14 6 q9 45 rfl rfl) (Tropic.Op.maxY q4 (Obj.Sub.delta V U) q5)
                                             have q34 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 6)) q33 2
                                             let q36 := Tropic.Step.two q4
                                             have q37 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q14 _ (@Tropic.Lin.radd q4 q14 _ _ q16 _ _ (@Tropic.spot_intro q4 q14 14 _ 45 rfl rfl) _ _ (@Tropic.spot_intro q4 q14 13 _ 45 rfl rfl)
                                               (@Tropic.Op.subRow q4 _ _))) _ q20
                                             have q38 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q14 _ (@Tropic.Lin.radd q4 q14 q13 _ (Tropic.spot_intro q4 q14 12 q13 45 rfl rfl) _ _ (@Tropic.spot_intro q4 q14 13 _ 45 rfl rfl) _ _
                                               (@Tropic.spot_intro q4 q14 14 _ 45 rfl rfl) (@Tropic.Op.subRow q4 _ _))) _ q37
                                             have q39 := Tropic.Lin.rzPlus _ _ _ q18 _ (@Tropic.Lin.rzNeg q4 q14 _ (@Tropic.Lin.radd q4 q14 q9 _ (Tropic.spot_intro q4 q14 6 q9 45 rfl rfl) q5 _ (Tropic.spot_intro q4 q14 4 q5 45 rfl rfl) q8 _
                                               (@Tropic.spot_intro q4 q14 7 q8 45 rfl rfl) (@Tropic.Op.subRow q4 q8 q5)))
                                             have q40 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q14 8 q10 45 rfl rfl) _ _ (Tropic.spot_intro q4 q14 2 q6 45 rfl rfl) _ _ (Tropic.spot_intro q4 q14 7 q8 45 rfl rfl)
                                               (Tropic.Op.subRow q4 q8 q6)
                                             have q41 := Tropic.Lin.rzPlus _ _ _ q40 _ (@Tropic.Lin.rzNeg q4 q14 _ (@Tropic.Lin.radd q4 q14 q12 _ (@Tropic.spot_intro q4 q14 9 q12 45 rfl rfl) q10 _
                                               (Tropic.spot_intro q4 q14 8 q10 45 rfl rfl) q11 _ (@Tropic.spot_intro q4 q14 10 q11 45 rfl rfl) (@Tropic.Op.subRow q4 q11 q10)))
                                             have q42 := Tropic.Lin.rzPlus _ _ _ q38 _ (Tropic.Lin.rzPlus _ _ _ q39 _ q41)
                                             have q44 := Tropic.spot_intro q4 q14 15 (Tropic.Step.one q4) 45 rfl rfl
                                             have q46 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q20 _ q19) _ (@Tropic.Lin.rzPlus q4 q14 _ q21 _ (@Tropic.Lin.rzPlus q4 q14 _ (@Tropic.Lin.rzTimes q4 q14 _ q40 2) _ q23))
                                             have q47 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q4 q14 2 q6 45 rfl rfl) q26
                                             have q48 := Tropic.Lin.ofGood _ _ true q7 false _ _ q15 (@Tropic.Op.maxX q4 _ _)
                                             have q49 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 2))) q47 (Tropic.Pack.spot (Nat.pow 45 3)) q48
                                             have q50 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q46) _ q49
                                             have q51 := Tropic.Lin.ofGood _ _ true q7 false _ _ (Tropic.spot_intro q4 q14 6 q9 45 rfl rfl) (Tropic.Op.maxY q4 (Obj.Sub.delta V U) q5)
                                             have q52 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 6)) q51 2
                                             have q55 := Tropic.Lin.ofGood _ _ true q7 false _ _ (Tropic.spot_intro q4 q14 9 q12 45 rfl rfl) (Tropic.Op.maxX q4 q10 q6)
                                             have q56 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 9)) q55 2
                                             have q61 := @Iff.mp _ (¬Tropic.Cmp q4 q36 (Tropic.Step.one q4) q11) (@Iff.refl _) h
                                             have q71 := Tropic.checked q4 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 10)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.spot (Nat.pow 45 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 5)) (Tropic.Pack.swap
                                               (Tropic.Pack.spot (Nat.pow 45 12)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 5))))))) 45 rfl rfl
                                             have q75 := Tropic.Lin.ofZero _ _ false q13 _ q42
                                             have q79 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q4 q14 2 q6 45 rfl rfl) q26
                                             have q80 := Tropic.Lin.ofGood _ _ true q9 false _ _ q15 (@Tropic.Op.maxX q4 _ _)
                                             have q81 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 2))) q79 (Tropic.Pack.spot (Nat.pow 45 3)) q80
                                             have q82 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q14 _ q9 _ q46) _ q81
                                             have q83 := Tropic.Lin.ofGood _ _ true q9 false _ _ (Tropic.spot_intro q4 q14 5 q7 45 rfl rfl) (@Tropic.Op.maxY q4 _ _)
                                             have q86 := Tropic.Lin.ofGood _ _ true q9 false _ _ (Tropic.spot_intro q4 q14 9 q12 45 rfl rfl) (Tropic.Op.maxX q4 q10 q6)
                                             have q87 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 9)) q86 2
                                             have q118 := fun (q1 : ¬AlmostEq 2 (f U) (Scale.ofReal G r)) => have q60 := (fun (q59 : ¬Tropic.Cmp q4 q36 (Tropic.Step.one q4) q13) => q1 (@Iff.mpr _ _ (@Iff.refl _) q59) :);
                                               have q62 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q60) (Tropic.Step.cmp_z _ _ _ _ q61) :); have q69 := (Tropic.Mag.weak _ _ _ _ _ _ q44 _ _
                                               (Tropic.spot_intro q4 q14 12 q13 45 rfl rfl) (Classical.byContradiction q60) (Tropic.Step.cmp_z _ _ _ _ q61) (Tropic.Mag.rootMark q4 q36) :); have q73 := (fun
                                               (q43 : Tropic.Cmp q4 q36 q13 q7) => have q64 := (fun (q58 : Tropic.Good q4 true true q7) => have q63 := (Tropic.Step.sign_zero _ q7 (@Tropic.Op.maxY q4 _ _) q58 :);
                                               (Tropic.Step.cmp_link _ _ _ _ q43 q62 q63 :) :); have q66 := (fun (q45 : ¬Tropic.Promo q4 true q7 q11) => have q53 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                               (Tropic.spot_intro q4 q14 10 q11 45 rfl rfl) q45 :); have q54 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 10))) q53 2 :);
                                               have q57 := (Tropic.Lin.plus _ _ _ _ _ q52 _ (Tropic.Lin.plus _ _ _ _ _ q54 _ q56) :); (Tropic.Lin.finish q4 q14 true q7 true (Tropic.Pack.spot (Nat.pow 45 5))
                                               (Tropic.spot_intro q4 q14 5 q7 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 0))
                                               (Tropic.Pack.spot (Nat.pow 45 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                               (Nat.pow 45 3)) (Tropic.Pack.spot (Nat.pow 45 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 5))
                                               (Tropic.Pack.spot (Nat.pow 45 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 4))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.spot (Nat.pow 45 6)) (Tropic.Pack.spot (Nat.pow 45 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 7))))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 8)) (Tropic.Pack.spot (Nat.pow 45 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 7)))) 2) (Tropic.Pack.times (Tropic.Pack.swap
                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 9)) (Tropic.Pack.spot (Nat.pow 45 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 10))))) 2)))) (Tropic.Pack.plus
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 2))) (Tropic.Pack.spot (Nat.pow 45 3)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 6)) 2) (Tropic.Pack.plus
                                               (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 10))) 2) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 9)) 2)))) (Tropic.Lin.plus _ _ _ _ _ q50 _ q57) 0
                                               (@Tropic.checked q4 q14 _ 45 rfl rfl) q64 :) :); have q67 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q66) :); have q68 := (Tropic.Step.cmp_link _ q36 _ _ q67
                                               (Tropic.Step.cmp_link _ _ _ _ q43 q62) :); have q70 := (Tropic.Mag.plus _ _ _ _ q69 _ (@Tropic.Mag.plus q4 q14 q36 _ (@Tropic.Mag.weak q4 q14 q36 q36 q13 _
                                               (Tropic.spot_intro q4 q14 12 q13 45 rfl rfl) q7 _ (Tropic.spot_intro q4 q14 5 q7 45 rfl rfl) q43 q62 (Tropic.Mag.rootMark q4 q36)) _ (@Tropic.Mag.weak q4 q14 q36 q36 q7 _
                                               (Tropic.spot_intro q4 q14 5 q7 45 rfl rfl) q11 _ (Tropic.spot_intro q4 q14 10 q11 45 rfl rfl) q67 (Tropic.Step.cmp_link _ _ _ _ q43 q62) (Tropic.Mag.rootMark q4 q36))) :);
                                               have q72 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q14 10 q11 45 rfl rfl) _ _ q44 q61 q68 _ q70 q71 :); (Tropic.Mag.finish _ _ q72 :) :);
                                               have q74 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q14 5 q7 45 rfl rfl) q73 :); have q76 := (Tropic.Lin.plus _ _ _ _ _ q75 (Tropic.Pack.spot (Nat.pow 45 5)) q74 :);
                                               have q97 := (fun (q77 : Tropic.Cmp q4 q36 q13 q9) => have q91 := (fun (q89 : Tropic.Good q4 true true q9) => have q90 := (Tropic.Step.sign_zero _ _ (Tropic.Op.maxY q4
                                               (Obj.Sub.delta V U) q5) q89 :); (Tropic.Step.cmp_link _ _ _ _ q77 q62 q90 :) :); have q93 := (fun (q78 : ¬Tropic.Promo q4 true q9 q11) => have q84 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                               (Tropic.spot_intro q4 q14 10 q11 45 rfl rfl) q78 :); have q85 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 10))) q84 2 :); have q88 := (Tropic.Lin.plus _ _ _ _
                                               (Tropic.Pack.spot (Nat.pow 45 5)) q83 _ (Tropic.Lin.plus _ _ _ _ _ q85 _ q87) :); (Tropic.Lin.finish q4 q14 true q9 true (Tropic.Pack.spot (Nat.pow 45 6))
                                               (Tropic.spot_intro q4 q14 6 q9 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 0))
                                               (Tropic.Pack.spot (Nat.pow 45 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                               (Nat.pow 45 3)) (Tropic.Pack.spot (Nat.pow 45 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 5))
                                               (Tropic.Pack.spot (Nat.pow 45 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 4))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.spot (Nat.pow 45 6)) (Tropic.Pack.spot (Nat.pow 45 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 7))))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 8)) (Tropic.Pack.spot (Nat.pow 45 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 7)))) 2) (Tropic.Pack.times (Tropic.Pack.swap
                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 9)) (Tropic.Pack.spot (Nat.pow 45 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 10))))) 2)))) (Tropic.Pack.plus
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 2))) (Tropic.Pack.spot (Nat.pow 45 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 5)) (Tropic.Pack.plus (Tropic.Pack.times
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 10))) 2) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 9)) 2)))) (Tropic.Lin.plus _ _ _ _ _ q82 _ q88) 1
                                               (@Tropic.checked q4 q14 _ 45 rfl rfl) q91 :) :); have q94 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q93) :); have q95 := (Tropic.Step.cmp_link _ q36 _ _ q94
                                               (Tropic.Step.cmp_link _ _ _ _ q77 q62) :); have q96 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q14 10 q11 45 rfl rfl) _ _ q44 q61 q95 _ (@Tropic.Mag.plus q4 q14 q36 _ q69 _
                                               (@Tropic.Mag.plus q4 q14 q36 _ (@Tropic.Mag.weak q4 q14 q36 q36 q13 _ (Tropic.spot_intro q4 q14 12 q13 45 rfl rfl) q9 _ (Tropic.spot_intro q4 q14 6 q9 45 rfl rfl) q77 q62
                                               (Tropic.Mag.rootMark q4 q36)) _ (@Tropic.Mag.weak q4 q14 q36 q36 q9 _ (Tropic.spot_intro q4 q14 6 q9 45 rfl rfl) q11 _ (Tropic.spot_intro q4 q14 10 q11 45 rfl rfl) q94
                                               (Tropic.Step.cmp_link _ _ _ _ q77 q62) (Tropic.Mag.rootMark q4 q36)))) (@Tropic.checked q4 q14 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _ q96 :) :);
                                               have q98 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q14 6 q9 45 rfl rfl) q97 :); have q101 := (fun (q99 : Tropic.Cmp q4 q36 q13 q11) => Tropic.Mag.finish _ _
                                               (@Tropic.Mag.forceOut q4 q14 q36 q36 q11 _ (Tropic.spot_intro q4 q14 10 q11 45 rfl rfl) _ _ q44 q61 (@Tropic.Step.cmp_link q4 q36 q13 q11 q99 q62) _ (@Tropic.Mag.plus q4 q14 q36 _ q69 _
                                               (@Tropic.Mag.weak q4 q14 q36 q36 q13 _ (Tropic.spot_intro q4 q14 12 q13 45 rfl rfl) q11 _ (Tropic.spot_intro q4 q14 10 q11 45 rfl rfl) q99 q62 (Tropic.Mag.rootMark q4 q36)))
                                               (@Tropic.checked q4 q14 _ 45 rfl rfl)) :); have q102 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q14 10 q11 45 rfl rfl) q101 :); have q107 := (fun
                                               (q35 : ¬Tropic.Cmp q4 q36 q13 q12) => have q103 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q14 9 q12 45 rfl rfl) q35 :); have q104 := (Tropic.Lin.plus _ _ _ _
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 10))) q102 (Tropic.Pack.spot (Nat.pow 45 9)) q103 :); have q105 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 6)) q98 _ q104 :);
                                               (Tropic.Lin.finish q4 q14 false q13 true (Tropic.Pack.spot (Nat.pow 45 12)) (Tropic.spot_intro q4 q14 12 q13 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 12)) (Tropic.Pack.spot (Nat.pow 45 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 14)))))
                                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 1)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 45 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 0)) (Tropic.Pack.spot (Nat.pow 45 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 2))))))
                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 5)) (Tropic.Pack.spot (Nat.pow 45 0))) (Tropic.Pack.swap
                                               (Tropic.Pack.spot (Nat.pow 45 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 6)) (Tropic.Pack.spot (Nat.pow 45 4))) (Tropic.Pack.swap
                                               (Tropic.Pack.spot (Nat.pow 45 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 8)) (Tropic.Pack.spot (Nat.pow 45 2))) (Tropic.Pack.swap
                                               (Tropic.Pack.spot (Nat.pow 45 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 9)) (Tropic.Pack.spot (Nat.pow 45 8))) (Tropic.Pack.swap
                                               (Tropic.Pack.spot (Nat.pow 45 10)))))))) (Tropic.Pack.spot (Nat.pow 45 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 6)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 45 10))) (Tropic.Pack.spot (Nat.pow 45 9))))) (Tropic.Lin.plus _ _ _ _ _ q76 _ q105) 0 (@Tropic.checked q4 q14 _ 45 rfl rfl) q62 :) :); have q108 := (Tropic.Step.cmp_link _ _ _ _
                                               (Classical.byContradiction q107) q62 :); have q109 := (Tropic.Step.of_zero _ (Tropic.Op.sub q4 q11 q6) true (Tropic.Op.maxComp q4 q10 q6 q108) :);
                                               have q110 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _ (@Tropic.spot_intro q4 q14 11 _ 45 rfl rfl) q109 :); have q111 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 45 11))) q110 2 :); have q112 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 5)) q32 _ (Tropic.Lin.plus _ _ _ _ _ q34 _ q111) :); have q116 := (fun
                                               (q113 : Tropic.Good q4 true true q12) => have q114 := (Tropic.Step.sign_zero _ q12 (Tropic.Op.maxX q4 q10 q6) q113 :); (Tropic.Step.cmp_link _ _ _ _
                                               (Classical.byContradiction q107) q62 q114 :) :); (Tropic.Lin.finish q4 q14 true q12 true (Tropic.Pack.spot (Nat.pow 45 9)) (@Tropic.spot_intro _ _ 9 _ 45 rfl rfl) (Tropic.Pack.plus
                                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 0)) (Tropic.Pack.spot
                                                                                                   (Nat.pow 45 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 3)) (Tropic.Pack.spot (Nat.pow 45 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 4)))))
                                                                                                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 5)) (Tropic.Pack.spot (Nat.pow 45 0))) (Tropic.Pack.swap
                                                                                                   (Tropic.Pack.spot (Nat.pow 45 4))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 6)) (Tropic.Pack.spot (Nat.pow 45 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                   (Nat.pow 45 7))))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 8)) (Tropic.Pack.spot
                                                                                                   (Nat.pow 45 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 7)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 9)) (Tropic.Pack.spot (Nat.pow 45 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                   (Nat.pow 45 10))))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 11)) (Tropic.Pack.spot
                                                                                                   (Nat.pow 45 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 10)))) 2)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                                                                                                   (Tropic.Pack.spot (Nat.pow 45 2))) 3) (Tropic.Pack.spot (Nat.pow 45 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 5))
                                                                                                   (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 6)) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                   (Nat.pow 45 11))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q31 _ q112) 1 (@Tropic.checked q4 q14 _ 45 rfl rfl) q116 :)
                                             exact Classical.byContradiction q118))

end RC

namespace RCPortal.Deck
variable [H.Rolls] {V : Venue K R}
  {D : Stage} {hotStage : FinPlace K → Stage}
  {M : ∀ v, (hotStage v).Motion}
  {d : Deck V D M}

variable {X Y Z : C.Obj} {X' Y' Z' : HPrime → H.Obj}
  {a : R.Bundle X X'} {b : R.Bundle Y Y'}



namespace Seed

variable {F J : Contour D M} (s : d.Seed a F) (z : d.Seed b J)

/-- Standing bids for the degree of a cut. -/
def cap (u : F.obj.Cut) (r : ℝ) :=
  ∃ U, s.cold.cut U = u ∧ HasSt (a.d U) r

def deg := Relax.deg s.cap

theorem deg_bot : s.deg ⊥ = 0 := Relax.deg_bot ⟨⊥, s.cold.cut_bot, by rw [a.d_bot]; exact .zero⟩

theorem bdd : ∃ r, ∀ u e, s.cap u e → e ≤ r := by
  obtain ⟨c,b,k⟩ := s.fits.upper
  exact ⟨sts c,fun _ _ ⟨_,_,h⟩ => (h.le (has_sts b)).mpr (k _)⟩


variable [C.Compact] [D.Strict]

theorem cap_closed : IsClosed {p : F.obj.Cut × ℝ | s.cap p.1 p.2} := by
  have : Legal X' := a.legal_hot
  exact s.cold.closed (fun U => a.d U) (by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Curve.Bundle.legal_d J) (legal_auto X J)) (this J)) (legal_auto a J)) ‹Plot x›) (legal_auto
    (Roof.fast t) J))

theorem relax : Relax s.cap s.deg (Relax.bias s.cap) := Relax.relax_deg s.cap_closed s.bdd

theorem usc (r : ℝ) : IsClosed {u | ↑r ≤ s.deg u} := s.relax.usc s.cap_closed s.bdd r

theorem deg_bdd : ∃ r : ℝ, ∀ u, s.deg u ≤ ↑r := by
  obtain ⟨_,k⟩ := s.bdd
  exact ⟨_,fun u => s.relax.bound (k u)⟩

theorem good_top : s.deg ⊤ ≠ ⊥ := ne_bot_of_le_ne_bot WithBot.coe_ne_bot
  (s.relax.lower ⟨⊤,s.cold.cut_top,has_sts s.fits.vol⟩)


theorem lower (U) {r : ℝ} (h : G.ofReal r ≤ₐ[2] a.d U) :
    ↑(r - Relax.bias s.cap) ≤ s.deg (s.cold.cut U) := by
  obtain ⟨c,b,k⟩ := s.fits.upper
  have st := has_sts (show a.d U ≼ 1 by (set_option backward.isDefEq.respectTransparency false in
                                         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                         let q3 := Curve.Bundle.d a U
                                         have q5 := @Scale.instIsStrictOrderedRingR G
                                         let q6 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q5 }
                                         let q7 := Tropic.Step.two q6
                                         let q8 := Tropic.Step.one q6
                                         let q10 := max (Scale.ofReal G r - q3) 0
                                         let q11 := Tropic.Op.sub q6 q10 (Scale.ofReal G r - q3)
                                         let q12 := q3 - c
                                         let q13 := Tropic.Step.zero q6
                                         let q14 := Tropic.Op.sub q6 q10 q13
                                         let q15 : (Tropic.Basis q6) := { base := 27, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => EmbedStd.up r) (Tropic.fork q6 1 (fun h => q3) fun h => q11)) (Tropic.fork q6 4
                                                                            (Tropic.fork q6 3 (fun h => q8) fun h => q12) (Tropic.fork q6 5 (fun h => c) fun h => Tropic.Op.sub q6 (max q12 0) q12))) (Tropic.fork q6 9 (Tropic.fork q6 7
                                           (fun h => max q12 0) (Tropic.fork q6 8 (fun h => Scale.ofReal G r - q3) fun h => Scale.ofReal G r)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => q10) fun h => q14) (Tropic.fork q6 12 (fun h =>
                                           q13) fun h => Tropic.Op.sub q6 (EmbedStd.up r) (Scale.ofReal G r)))) }
                                         have q16 := Tropic.spot_intro q6 q15 0 (EmbedStd.up r) 27 rfl rfl
                                         have q19 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q8 q10) (@Iff.refl _) h
                                         have q20 := Tropic.checked q6 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 27 1)))))) 27 rfl rfl
                                         have q24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q15 4 q12 27 rfl rfl) _ _ (Tropic.spot_intro q6 q15 5 c 27 rfl rfl) _ _ (Tropic.spot_intro q6 q15 1 q3 27 rfl rfl) (Tropic.Op.subRow q6 q3 c)
                                         have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q15 _ (@Tropic.Lin.radd q6 q15 _ _ (@Tropic.spot_intro q6 q15 6 _ 27 rfl rfl) q12 _ (Tropic.spot_intro q6 q15 4 q12 27 rfl rfl) _ _
                                           (@Tropic.spot_intro q6 q15 7 _ 27 rfl rfl) (@Tropic.Op.subRow q6 _ q12))) _ (@Tropic.Lin.radd q6 q15 _ _ (@Tropic.spot_intro q6 q15 8 _ 27 rfl rfl) q3 _
                                           (Tropic.spot_intro q6 q15 1 q3 27 rfl rfl) _ _ (@Tropic.spot_intro q6 q15 9 _ 27 rfl rfl) (@Tropic.Op.subRow q6 _ q3))
                                         have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q15 _ (@Tropic.Lin.radd q6 q15 q11 _ (Tropic.spot_intro q6 q15 2 q11 27 rfl rfl) _ _ (@Tropic.spot_intro q6 q15 8 _ 27 rfl rfl) q10 _
                                           (@Tropic.spot_intro q6 q15 10 q10 27 rfl rfl) (@Tropic.Op.subRow q6 q10 _))) _ (@Tropic.Lin.rzPlus q6 q15 _ (@Tropic.Lin.radd q6 q15 q14 _ (@Tropic.spot_intro q6 q15 11 q14 27 rfl rfl) q13 _
                                           (@Tropic.spot_intro q6 q15 12 q13 27 rfl rfl) q10 _ (@Tropic.spot_intro q6 q15 10 q10 27 rfl rfl) (@Tropic.Op.subRow q6 q10 q13)) _ (@Tropic.Lin.radd q6 q15 _ _
                                           (@Tropic.spot_intro q6 q15 13 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q6 q15 9 _ 27 rfl rfl) _ _ q16 (@Tropic.Op.subRow q6 _ _)))
                                         have q27 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q24 _ q25) _ q26
                                         have q28 := Tropic.Step.of_zero _ _ true (@Eq.refl (Scale.R G) q13)
                                         have q29 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q6 q15 12 q13 27 rfl rfl) q28
                                         have q30 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q27) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))) q29
                                         have q33 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q15 _ (@Tropic.Lin.radd q6 q15 q11 _ (Tropic.spot_intro q6 q15 2 q11 27 rfl rfl) _ _ (@Tropic.spot_intro q6 q15 8 _ 27 rfl rfl) q10 _
                                           (@Tropic.spot_intro q6 q15 10 q10 27 rfl rfl) (@Tropic.Op.subRow q6 q10 _))) _ (@Tropic.Lin.radd q6 q15 _ _ (@Tropic.spot_intro q6 q15 13 _ 27 rfl rfl) _ _
                                           (@Tropic.spot_intro q6 q15 9 _ 27 rfl rfl) _ _ q16 (@Tropic.Op.subRow q6 _ _))
                                         have q34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q15 _ _ (@Tropic.spot_intro q6 q15 8 _ 27 rfl rfl) q3 _ (Tropic.spot_intro q6 q15 1 q3 27 rfl rfl) _ _
                                           (@Tropic.spot_intro q6 q15 9 _ 27 rfl rfl) (@Tropic.Op.subRow q6 _ q3)) _ q33
                                         have q35 := Tropic.Lin.ofZero _ _ false q3 _ q34
                                         have q43 := Tropic.Lin.ofGood _ _ false q3 true _ _ (@Tropic.spot_intro q6 q15 13 _ 27 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ _) (@EmbedStd.residue G r))
                                         have q56 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q8 (max q12 0)) (@Iff.refl _) (k U)
                                         have q63 := Tropic.Lin.ofGood _ _ true q11 false _ _ (@Tropic.spot_intro q6 q15 6 _ 27 rfl rfl) (Tropic.Op.maxX q6 q12 q13)
                                         have q67 := Tropic.spot_intro q6 q15 13 (Tropic.Op.sub q6 (EmbedStd.up r) (Scale.ofReal G r)) 27 rfl rfl
                                         have q68 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ _) (@EmbedStd.residue G r))
                                         have q80 := Tropic.checked q6 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 27 2)))))) 27 rfl rfl
                                         have q82 := fun (q1 : ¬Grow 2 q3 1) => have q22 := (fun (q4 : Tropic.Cmp q6 q7 q3 (EmbedStd.up r)) => have q9 := (Tropic.Step.cmp_link _ _ _ _ q4 (Tropic.Step.cmp_z q6 q7 q3 q8 q1) :);
                                           have q17 := (Tropic.Mag.weak _ _ _ q7 _ _ q16 _ _ (Tropic.spot_intro q6 q15 3 q8 27 rfl rfl) (And.left (@EmbedStd.estimates _ _ _ q5 _ r)) q9 (Tropic.Mag.rootMark q6 q7) :);
                                           have q18 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q15 1 q3 27 rfl rfl) _ _ q16 q4 (Tropic.Step.cmp_z q6 q7 q3 q8 q1) (Tropic.Mag.rootMark q6 q7) :);
                                           have q21 := (Tropic.Mag.forceOut _ _ _ q7 _ _ (Tropic.spot_intro q6 q15 3 q8 27 rfl rfl) _ _ (Tropic.spot_intro q6 q15 1 q3 27 rfl rfl) q1 (Tropic.Step.cmp_z _ _ _ _ q19) _
                                           (Tropic.Mag.plus _ _ _ _ q17 _ q18) q20 :); (Tropic.Mag.finish _ _ q21 :) :); have q36 := (Tropic.Lin.ofSmall _ _ false _ false _ _ q16 q22 :); have q37 := (Tropic.Lin.plus _ _ _ _ _ q35
                                           (Tropic.Pack.spot (Nat.pow 27 0)) q36 :); have q40 := (fun (q38 : Tropic.Cmp q6 q7 q3 q10) => have q39 := (Tropic.Mag.forceOut _ _ _ q7 _ _ (Tropic.spot_intro q6 q15 3 q8 27 rfl rfl) _ _
                                           (Tropic.spot_intro q6 q15 1 q3 27 rfl rfl) q1 (Tropic.Step.cmp_z _ _ _ _ q19) _ (@Tropic.Mag.plus q6 q15 q7 _ (@Tropic.Mag.strong q6 q15 q7 q7 q10 _
                                           (Tropic.spot_intro q6 q15 10 q10 27 rfl rfl) q8 _ (Tropic.spot_intro q6 q15 3 q8 27 rfl rfl) q19 (@Tropic.Step.cmp_link q6 q7 q3 q10 q38 (Tropic.Step.cmp_z q6 q7 q3 q8 q1))) _
                                           (@Tropic.Mag.weak q6 q15 q7 q7 q3 _ (Tropic.spot_intro q6 q15 1 q3 27 rfl rfl) q10 _ (Tropic.spot_intro q6 q15 10 q10 27 rfl rfl) q38 (Tropic.Step.cmp_z q6 q7 q3 q8 q1)
                                           (Tropic.Mag.rootMark q6 q7))) (@Tropic.checked q6 q15 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q39 :) :); have q41 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                           (Tropic.spot_intro q6 q15 10 q10 27 rfl rfl) q40 :); have q47 := (fun (q32 : ¬Tropic.Cmp q6 q7 q3 q11) => have q42 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                           (Tropic.spot_intro q6 q15 2 q11 27 rfl rfl) q32 :); have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 2)) q42 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13))) q43 :);
                                           have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))) q41 _ q44 :); (Tropic.Lin.finish q6 q15 false q3 false (Tropic.Pack.spot (Nat.pow 27 1))
                                           (Tropic.spot_intro q6 q15 1 q3 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot
                                           (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Pack.spot
                                           (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap
                                           (Tropic.Pack.spot (Nat.pow 27 0)))))) (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2))
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13)))))) (Tropic.Lin.plus _ _ _ _ _ q37 _ q45) 0 (@Tropic.checked q6 q15 _ 27 rfl rfl) (Tropic.Step.cmp_z q6 q7 q3 q8 q1) :) :);
                                           have q48 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q47) (Tropic.Step.cmp_z q6 q7 q3 q8 q1) :); have q53 := (fun (q31 : Tropic.Promo q6 true q11 c) =>
                                           have q49 := (Tropic.Step.cmp_link _ q7 _ _ (Tropic.Step.promo_cmp _ _ _ _ q31) q48 :); have q50 := (Tropic.Mag.weak _ _ _ q7 _ _ (Tropic.spot_intro q6 q15 5 c 27 rfl rfl) _ _
                                           (Tropic.spot_intro q6 q15 3 q8 27 rfl rfl) b q49 (Tropic.Mag.rootMark q6 q7) :); have q51 := (Tropic.Mag.plus _ _ _ _ q50 _ (@Tropic.Mag.plus q6 q15 q7 _ (@Tropic.Mag.weak q6 q15 q7 q7 q3 _
                                           (Tropic.spot_intro q6 q15 1 q3 27 rfl rfl) q11 _ (Tropic.spot_intro q6 q15 2 q11 27 rfl rfl) (Classical.byContradiction q47) (Tropic.Step.cmp_z q6 q7 q3 q8 q1) (Tropic.Mag.rootMark q6 q7)) _
                                           (@Tropic.Mag.weak q6 q15 q7 q7 q11 _ (Tropic.spot_intro q6 q15 2 q11 27 rfl rfl) c _ (Tropic.spot_intro q6 q15 5 c 27 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q31) q48
                                           (Tropic.Mag.rootMark q6 q7))) :); have q52 := (Tropic.Mag.forceOut _ _ _ q7 _ _ (Tropic.spot_intro q6 q15 3 q8 27 rfl rfl) _ _ (Tropic.spot_intro q6 q15 1 q3 27 rfl rfl) q1
                                           (Tropic.Step.cmp_z _ _ _ _ q19) _ q51 (@Tropic.checked q6 q15 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q52 :) :); have q54 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                           (Tropic.spot_intro q6 q15 5 c 27 rfl rfl) q53 :); have q60 := (fun (q55 : Tropic.Promo q6 true q11 (max q12 0)) => have q57 := (Tropic.Mag.strong _ _ q7 _ _ _
                                           (@Tropic.spot_intro q6 q15 7 _ 27 rfl rfl) _ _ (Tropic.spot_intro q6 q15 3 q8 27 rfl rfl) q56 (@Tropic.Step.cmp_link q6 q7 q11 _ (@Tropic.Step.promo_cmp q6 q11 _ _ q55) q48) :);
                                           have q58 := (Tropic.Mag.plus _ _ _ _ q57 _ (@Tropic.Mag.plus q6 q15 q7 _ (@Tropic.Mag.weak q6 q15 q7 q7 q3 _ (Tropic.spot_intro q6 q15 1 q3 27 rfl rfl) q11 _
                                           (Tropic.spot_intro q6 q15 2 q11 27 rfl rfl) (Classical.byContradiction q47) (Tropic.Step.cmp_z q6 q7 q3 q8 q1) (Tropic.Mag.rootMark q6 q7)) _ (@Tropic.Mag.weak q6 q15 q7 q7 q11 _
                                           (Tropic.spot_intro q6 q15 2 q11 27 rfl rfl) _ _ (@Tropic.spot_intro q6 q15 7 _ 27 rfl rfl) (@Tropic.Step.promo_cmp q6 q11 _ _ q55) q48 (Tropic.Mag.rootMark q6 q7))) :);
                                           have q59 := (Tropic.Mag.forceOut _ _ _ q7 _ _ (Tropic.spot_intro q6 q15 3 q8 27 rfl rfl) _ _ (Tropic.spot_intro q6 q15 1 q3 27 rfl rfl) q1 (Tropic.Step.cmp_z _ _ _ _ q19) _ q58
                                           (@Tropic.checked q6 q15 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q59 :) :); have q61 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q6 q15 7 _ 27 rfl rfl) q60 :);
                                           have q62 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))) q54 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) q61 :);
                                           have q65 := (Tropic.Step.of_zero _ q14 true (@Tropic.Op.maxComp q6 _ q13 q48) :); have q66 := (Tropic.Lin.ofGood q6 q15 true q11 true q14 (Tropic.Pack.spot (Nat.pow 27 11))
                                           (Tropic.spot_intro q6 q15 11 q14 27 rfl rfl) q65 :); have q69 := (Tropic.Lin.plus q6 q15 true q11 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))) q66 (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 27 13))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q67 q68) :); have q74 := (fun (q71 : Tropic.Good q6 true true q11) => have q72 := (Tropic.Step.sign_zero _ q11
                                           (@Tropic.Op.maxX q6 _ q13) q71 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q47) (Tropic.Step.cmp_z q6 q7 q3 q8 q1) q72 :) :); have q76 := (fun (q23 : ¬Tropic.Promo q6 false q11
                                           (EmbedStd.up r)) => have q64 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 6)) q63 (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q16 q23) :);
                                           have q70 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q30 _ q62) _ (Tropic.Lin.plus _ _ _ _ _ q64 _ q69) :); (Tropic.Lin.finish q6 q15 true q11 true (Tropic.Pack.spot (Nat.pow 27 2))
                                           (Tropic.spot_intro q6 q15 2 q11 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                           (Nat.pow 27 4)) (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                           (Nat.pow 27 6)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot
                                           (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Pack.spot
                                           (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 12)))
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 27 0))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 27 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11)))
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13)))))) q70 0 (@Tropic.checked q6 q15 _ 27 rfl rfl) q74 :) :); have q77 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q76) :);
                                           have q78 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q15 1 q3 27 rfl rfl) _ _ (Tropic.spot_intro q6 q15 2 q11 27 rfl rfl) (Classical.byContradiction q47)
                                           (Tropic.Step.cmp_z q6 q7 q3 q8 q1) (Tropic.Mag.rootMark q6 q7) :); have q79 := (Tropic.Mag.weak _ _ _ q7 _ _ (Tropic.spot_intro q6 q15 2 q11 27 rfl rfl) _ _ q16 q77 q48
                                           (Tropic.Mag.rootMark q6 q7) :); have q81 := (Tropic.Mag.forceOut _ _ _ _ _ _ q16 _ _ (Tropic.spot_intro q6 q15 1 q3 27 rfl rfl) q22 (Tropic.Step.cmp_link _ q7 _ _ q77 q48) _
                                           (Tropic.Mag.plus _ _ _ _ q78 _ q79) q80 :); (Tropic.Mag.finish _ _ q81 :)
                                         exact Classical.byContradiction q82))
  exact (WithBot.coe_le_coe.mpr (sub_le_sub_right
    (((HasSt.ofReal G r).le st).mpr h) _)).trans (s.relax.lower ⟨U,rfl,st⟩)


set_option maxHeartbeats 4000000 in
theorem two (f : X ⟶ₕ Y) (u v) (reb fee : ℝ)
    (step : ∀ {U T}, s.cold.cut U = u → z.cold.cut T = v →
      a.d U ≼ 1 → b.d T ≼ 1 →
      a.d U + b.d T + G.ofReal reb ≤ₐ[2]
        a.d (f.stop U T) + b.d (f.pass U T) + G.ofReal fee) :
    s.deg u + z.deg v + ↑reb ≤
      s.deg (u ⊓ (s.cold.map z.cold f).comap v) +
        z.deg ((s.cold.map z.cold f).map u ⊔ v) + ↑fee := by
  apply s.relax.two z.relax
  rintro _ _ ⟨U,rfl,p⟩ ⟨T,rfl,q⟩
  have le := step rfl rfl p.bdd q.bdd
  have bd : a.d (f.stop U T) ≼ 1 ∧ b.d (f.pass U T) ≼ 1 := by
    obtain ⟨_,_,k⟩ := s.fits.upper
    obtain ⟨_,_,w⟩ := z.fits.upper
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qqi1 qqi2 qqi3 qqi4 qqi5 qqi6
     have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let qq3 := Curve.Bundle.d a (Hom.stop f U T)
     let qq4 := Curve.Bundle.d b (Hom.pass f U T)
     have qq6 := @Scale.instIsStrictOrderedRingR G
     let qq7 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := qq6 }
     let qq8 := Tropic.Step.two qq7
     let qq9 := Tropic.Step.one qq7
     let qq12 := qq3 - qqi3
     let qq13 := max qq12 0
     let qq14 := Tropic.Op.sub qq7 qq13 qq12
     let qq15 := Curve.Bundle.d a U + Curve.Bundle.d b T + Scale.ofReal G reb - (qq3 + qq4 + Scale.ofReal G fee)
     let qq16 := max qq15 0
     let qq17 := Curve.Bundle.d b T - EmbedStd.up qqi2
     let qq18 := Tropic.Op.sub qq7 qq16 qq15
     let qq19 := max (qq4 - qqi5) 0
     let qq20 := Curve.Bundle.d a U - EmbedStd.up qqi1
     let qq21 := Tropic.Step.zero qq7
     let qq22 := Tropic.Op.sub qq7 qq13 qq21
     let qq23 := Tropic.Op.sub qq7 (EmbedStd.up reb) (Scale.ofReal G reb)
     let qq24 := Tropic.Op.sub qq7 qq16 qq21
     let qq25 : (Tropic.Basis qq7) := { base := 63, env := Tropic.fork qq7 15 (Tropic.fork qq7 7 (Tropic.fork qq7 3 (Tropic.fork qq7 1 (Tropic.fork qq7 0 (fun h => qq9) fun h => qq4) (Tropic.fork qq7 2 (fun h => qq17) fun h => qq18))
                                          (Tropic.fork qq7 5 (Tropic.fork qq7 4 (fun h => qq3) fun h => qqi3) (Tropic.fork qq7 6 (fun h => qq13) fun h => qq12))) (Tropic.fork qq7 11 (Tropic.fork qq7 9 (Tropic.fork qq7 8 (fun h => qq14)
                                          fun h => qqi5) (Tropic.fork qq7 10 (fun h => qq19) fun h => EmbedStd.up reb)) (Tropic.fork qq7 13 (Tropic.fork qq7 12 (fun h => EmbedStd.up fee) fun h => EmbedStd.up qqi1) (Tropic.fork qq7 14
                                          (fun h => qq20) fun h => EmbedStd.up qqi2)))) (Tropic.fork qq7 23 (Tropic.fork qq7 19 (Tropic.fork qq7 17 (Tropic.fork qq7 16 (fun h => qq22) fun h => qq21) (Tropic.fork qq7 18 (fun h => qq4 - qqi5)
       fun h => Tropic.Op.sub qq7 qq19 (qq4 - qqi5))) (Tropic.fork qq7 21 (Tropic.fork qq7 20 (fun h => Curve.Bundle.d a U) fun h => Curve.Bundle.d b T) (Tropic.fork qq7 22 (fun h => Curve.Bundle.d a U + Curve.Bundle.d b T) fun h =>
       Scale.ofReal G reb))) (Tropic.fork qq7 27 (Tropic.fork qq7 25 (Tropic.fork qq7 24 (fun h => Curve.Bundle.d a U + Curve.Bundle.d b T + Scale.ofReal G reb) fun h => qq3 + qq4) (Tropic.fork qq7 26 (fun h => Scale.ofReal G fee) fun h =>
       qq3 + qq4 + Scale.ofReal G fee)) (Tropic.fork qq7 29 (Tropic.fork qq7 28 (fun h => qq15) fun h => qq16) (Tropic.fork qq7 30 (fun h => qq23) (Tropic.fork qq7 31 (fun h => Tropic.Op.sub qq7 (EmbedStd.up fee) (Scale.ofReal G fee))
       fun h => qq24))))) }
     have qq26 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq7 qq25 8 qq14 63 rfl rfl) _ _ (Tropic.spot_intro qq7 qq25 7 qq12 63 rfl rfl) _ _ (Tropic.spot_intro qq7 qq25 6 qq13 63 rfl rfl) (Tropic.Op.subRow qq7 qq13 qq12)
     have qq27 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq7 qq25 16 qq22 63 rfl rfl) _ _ (Tropic.spot_intro qq7 qq25 17 qq21 63 rfl rfl) _ _ (Tropic.spot_intro qq7 qq25 6 qq13 63 rfl rfl) (Tropic.Op.subRow qq7 qq13 qq21)
     have qq28 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq26) _ qq27
     have qq29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq7 _ qq12 _ (@Tropic.spot_intro qq7 _ 7 qq12 63 rfl rfl) qqi3 _ (@Tropic.spot_intro qq7 _ 5 qqi3 63 rfl rfl) qq3 _ (@Tropic.spot_intro qq7 _ 4 qq3 63 rfl rfl)
       (@Tropic.Op.subRow qq7 qq3 qqi3)) _ qq28
     have qq30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq7 qq25 _ _ (@Tropic.spot_intro qq7 qq25 18 _ 63 rfl rfl) qqi5 _ (@Tropic.spot_intro qq7 qq25 9 qqi5 63 rfl rfl) qq4 _ (@Tropic.spot_intro qq7 qq25 1 qq4 63 rfl rfl)
       (@Tropic.Op.subRow qq7 qq4 qqi5)) _ (@Tropic.Lin.rzNeg qq7 qq25 _ (@Tropic.Lin.radd qq7 qq25 _ _ (@Tropic.spot_intro qq7 qq25 19 _ 63 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq25 18 _ 63 rfl rfl) qq19 _
       (@Tropic.spot_intro qq7 qq25 10 qq19 63 rfl rfl) (@Tropic.Op.subRow qq7 qq19 _)))
     have qq31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq7 qq25 _ (@Tropic.Lin.radd qq7 qq25 qq20 _ (@Tropic.spot_intro qq7 qq25 14 qq20 63 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq25 13 _ 63 rfl rfl) _ _
       (@Tropic.spot_intro qq7 qq25 20 _ 63 rfl rfl) (@Tropic.Op.subRow qq7 _ _))) _ (@Tropic.Lin.rzNeg qq7 qq25 _ (@Tropic.Lin.radd qq7 qq25 qq17 _ (@Tropic.spot_intro qq7 qq25 2 qq17 63 rfl rfl) _ _
       (@Tropic.spot_intro qq7 qq25 15 _ 63 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq25 21 _ 63 rfl rfl) (@Tropic.Op.subRow qq7 _ _)))
     have qq32 := Tropic.Lin.rzPlus _ _ _ qq29 _ (Tropic.Lin.rzPlus _ _ _ qq30 _ qq31)
     have qq33 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq7 qq25 _ (@Tropic.Lin.radd qq7 qq25 _ _ (@Tropic.spot_intro qq7 qq25 20 _ 63 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq25 21 _ 63 rfl rfl) _ _
       (@Tropic.spot_intro qq7 qq25 22 _ 63 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg qq7 qq25 _ (@Tropic.Lin.radd qq7 qq25 _ _ (@Tropic.spot_intro qq7 qq25 22 _ 63 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq25 23 _ 63 rfl rfl) _ _
       (@Tropic.spot_intro qq7 qq25 24 _ 63 rfl rfl) rfl))
     have qq34 := Tropic.Lin.rzPlus _ _ _ qq33 _ (@Tropic.Lin.rzPlus qq7 qq25 _ (@Tropic.Lin.radd qq7 qq25 qq3 _ (@Tropic.spot_intro qq7 qq25 4 qq3 63 rfl rfl) qq4 _ (@Tropic.spot_intro qq7 qq25 1 qq4 63 rfl rfl) _ _
       (@Tropic.spot_intro qq7 qq25 25 _ 63 rfl rfl) rfl) _ (@Tropic.Lin.radd qq7 qq25 _ _ (@Tropic.spot_intro qq7 qq25 25 _ 63 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq25 26 _ 63 rfl rfl) _ _
       (@Tropic.spot_intro qq7 qq25 27 _ 63 rfl rfl) rfl))
     have qq35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq7 qq25 qq15 _ (@Tropic.spot_intro qq7 qq25 28 qq15 63 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq25 27 _ 63 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq25 24 _ 63 rfl rfl)
       (@Tropic.Op.subRow qq7 _ _)) _ (@Tropic.Lin.rzNeg qq7 qq25 _ (@Tropic.Lin.radd qq7 qq25 qq18 _ (@Tropic.spot_intro qq7 qq25 3 qq18 63 rfl rfl) qq15 _ (@Tropic.spot_intro qq7 qq25 28 qq15 63 rfl rfl) qq16 _
       (@Tropic.spot_intro qq7 qq25 29 qq16 63 rfl rfl) (@Tropic.Op.subRow qq7 qq16 qq15)))
     have qq36 := Tropic.spot_intro qq7 qq25 23 (Scale.ofReal G reb) 63 rfl rfl
     have qq37 := Tropic.spot_intro qq7 qq25 11 (EmbedStd.up reb) 63 rfl rfl
     have qq38 := Tropic.Op.subRow qq7 (EmbedStd.up reb) (Scale.ofReal G reb)
     have qq39 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq7 qq25 30 qq23 63 rfl rfl) _ _ qq36 _ _ qq37 qq38
     have qq40 := Tropic.Lin.rzPlus _ _ _ qq39 _ (@Tropic.Lin.rzNeg qq7 qq25 _ (@Tropic.Lin.radd qq7 qq25 _ _ (@Tropic.spot_intro qq7 qq25 31 _ 63 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq25 26 _ 63 rfl rfl) _ _
       (@Tropic.spot_intro qq7 qq25 12 _ 63 rfl rfl) (@Tropic.Op.subRow qq7 _ _)))
     have qq41 := Tropic.Lin.rzPlus _ _ _ qq34 _ (Tropic.Lin.rzPlus _ _ _ qq35 _ qq40)
     have qq42 := Tropic.Lin.ofZero _ _ true qq14 _ (Tropic.Lin.rzPlus _ _ _ qq32 _ qq41)
     have qq43 := Tropic.Step.of_zero _ _ true (@Eq.refl (Scale.R G) qq21)
     have qq44 := Tropic.Lin.ofGood _ _ _ qq14 _ _ _ (Tropic.spot_intro qq7 qq25 17 qq21 63 rfl rfl) qq43
     have qq45 := Tropic.Lin.plus _ _ _ _ _ qq42 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 17))) qq44
     have qq48 := @Iff.mp _ (¬Tropic.Cmp qq7 qq8 qq9 qq16) (@Iff.refl _) le
     have qq55 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq7 qq25 _ (@Tropic.Lin.radd qq7 qq25 qq12 _ (Tropic.spot_intro qq7 qq25 7 qq12 63 rfl rfl) qqi3 _ (Tropic.spot_intro qq7 qq25 5 qqi3 63 rfl rfl) qq3 _
       (Tropic.spot_intro qq7 qq25 4 qq3 63 rfl rfl) (@Tropic.Op.subRow qq7 qq3 qqi3))) _ qq26
     have qq57 := Tropic.Lin.ofZero _ _ false qq3 _ qq55
     have qq60 := @Iff.mp _ (¬Tropic.Cmp qq7 qq8 qq9 qq13) (@Iff.refl _) (k (Hom.stop f U T))
     have qq87 := @Iff.mp _ (¬Tropic.Cmp qq7 qq8 qq9 qq19) (@Iff.refl _) (w (Hom.pass f U T))
     have qq101 := Tropic.Lin.ofGood _ _ true qq14 false _ _ (@Tropic.spot_intro qq7 qq25 19 _ 63 rfl rfl) (@Tropic.Op.maxX qq7 _ qq21)
     have qq104 := Tropic.spot_intro qq7 qq25 12 (EmbedStd.up fee) 63 rfl rfl
     have qq111 := Tropic.spot_intro qq7 qq25 13 (EmbedStd.up qqi1) 63 rfl rfl
     have qq126 := Tropic.spot_intro qq7 qq25 15 (EmbedStd.up qqi2) 63 rfl rfl
     have qq143 := Tropic.Lin.ofGood _ _ true qq14 false _ _ (Tropic.spot_intro qq7 qq25 3 qq18 63 rfl rfl) (Tropic.Op.maxX qq7 qq15 qq21)
     have qq144 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub qq7 _ _) (@EmbedStd.residue G reb))
     have qq145 := Tropic.Lin.ofGood qq7 qq25 true qq14 true qq23 (Tropic.Pack.spot (Nat.pow 63 30)) (Tropic.spot_intro qq7 qq25 30 qq23 63 rfl rfl) qq144
     have qq146 := Tropic.spot_intro qq7 qq25 31 (Tropic.Op.sub qq7 (EmbedStd.up fee) (Scale.ofReal G fee)) 63 rfl rfl
     have qq147 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub qq7 _ _) (@EmbedStd.residue G fee))
     have qq148 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 30))) qq145 (Tropic.Pack.spot (Nat.pow 63 31)) (Tropic.Lin.ofGood _ _ _ qq14 _ _ _ qq146 qq147)
     have qq149 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 3)) qq143 _ qq148
     have qq161 := fun (qq10 : ¬Tropic.Cmp qq7 qq8 qq3 qq9) => have qq53 := (fun (qq47 : Tropic.Cmp qq7 qq8 qq3 qqi3) => have qq49 := (Tropic.Step.cmp_link _ _ _ _ qq47 (Tropic.Step.cmp_z _ _ _ _ qq10) :);
       have qq50 := (Tropic.Mag.weak _ _ _ qq8 _ _ (Tropic.spot_intro qq7 qq25 5 qqi3 63 rfl rfl) _ _ (Tropic.spot_intro qq7 qq25 0 qq9 63 rfl rfl) qqi4 qq49 (Tropic.Mag.rootMark qq7 qq8) :); have qq51 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro qq7 qq25 4 qq3 63 rfl rfl) _ _ (Tropic.spot_intro qq7 qq25 5 qqi3 63 rfl rfl) qq47 (Tropic.Step.cmp_z _ _ _ _ qq10) (Tropic.Mag.rootMark qq7 qq8) :); have qq52 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro qq7 qq25 0 qq9 63 rfl rfl) _ _ (Tropic.spot_intro qq7 qq25 4 qq3 63 rfl rfl) qq10 (Tropic.Step.cmp_z _ _ _ _ qq48) _ (Tropic.Mag.plus _ _ _ _ qq50 _ qq51) (@Tropic.checked qq7 qq25 _ 63 rfl rfl) :);
       (Tropic.Mag.finish _ _ qq52 :) :); have qq56 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq7 qq25 5 qqi3 63 rfl rfl) qq53 :); have qq58 := (Tropic.Lin.plus _ _ _ _ _ qq57 (Tropic.Pack.spot (Nat.pow 63 5)) qq56 :);
       have qq65 := (fun (qq59 : Tropic.Cmp qq7 qq8 qq3 qq13) => have qq61 := (Tropic.Step.cmp_link _ _ _ _ qq59 (Tropic.Step.cmp_z _ _ _ _ qq10) :); have qq62 := (Tropic.Mag.strong _ _ qq8 _ _ _
       (Tropic.spot_intro qq7 qq25 6 qq13 63 rfl rfl) _ _ (Tropic.spot_intro qq7 qq25 0 qq9 63 rfl rfl) qq60 qq61 :); have qq63 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq7 qq25 4 qq3 63 rfl rfl) _ _
       (Tropic.spot_intro qq7 qq25 6 qq13 63 rfl rfl) qq59 (Tropic.Step.cmp_z _ _ _ _ qq10) (Tropic.Mag.rootMark qq7 qq8) :); have qq64 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq25 0 qq9 63 rfl rfl) _ _
       (Tropic.spot_intro qq7 qq25 4 qq3 63 rfl rfl) qq10 (Tropic.Step.cmp_z _ _ _ _ qq48) _ (Tropic.Mag.plus _ _ _ _ qq62 _ qq63) (@Tropic.checked qq7 qq25 _ 63 rfl rfl) :); (Tropic.Mag.finish _ _ qq64 :) :);
       have qq66 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq7 qq25 6 qq13 63 rfl rfl) qq65 :); have qq70 := (fun (qq54 : ¬Tropic.Cmp qq7 qq8 qq3 qq14) => have qq67 := (Tropic.Lin.ofSmall _ _ false _ true _ _
       (Tropic.spot_intro qq7 qq25 8 qq14 63 rfl rfl) qq54 :); have qq68 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 6)) qq66 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 8))) qq67 :);
       (Tropic.Lin.finish qq7 qq25 false qq3 false (Tropic.Pack.spot (Nat.pow 63 4)) (Tropic.spot_intro qq7 qq25 4 qq3 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 63 7)) (Tropic.Pack.spot (Nat.pow 63 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 8)) (Tropic.Pack.spot (Nat.pow 63 7)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 6))))) (Tropic.Pack.spot (Nat.pow 63 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 8)))))
       (Tropic.Lin.plus _ _ _ _ _ qq58 _ qq68) 0 (@Tropic.checked qq7 qq25 _ 63 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ qq10) :) :); have qq71 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq70)
       (Tropic.Step.cmp_z _ _ _ _ qq10) :); have qq74 := (fun (qq46 : Tropic.Promo qq7 true qq14 qqi3) => have qq72 := (Tropic.Step.cmp_link _ qq8 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq46) qq71 :);
       have qq73 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq25 5 qqi3 63 rfl rfl) _ _ (Tropic.spot_intro qq7 qq25 4 qq3 63 rfl rfl) qq53 qq72 _ (@Tropic.Mag.plus qq7 qq25 qq8 _ (@Tropic.Mag.weak qq7 qq25 qq8 qq8 qq3 _
       (Tropic.spot_intro qq7 qq25 4 qq3 63 rfl rfl) qq14 _ (Tropic.spot_intro qq7 qq25 8 qq14 63 rfl rfl) (Classical.byContradiction qq70) (Tropic.Step.cmp_z _ _ _ _ qq10) (Tropic.Mag.rootMark qq7 qq8)) _
       (@Tropic.Mag.weak qq7 qq25 qq8 qq8 qq14 _ (Tropic.spot_intro qq7 qq25 8 qq14 63 rfl rfl) qqi3 _ (Tropic.spot_intro qq7 qq25 5 qqi3 63 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq46) qq71 (Tropic.Mag.rootMark qq7 qq8)))
       (@Tropic.checked qq7 qq25 _ 63 rfl rfl) :); (Tropic.Mag.finish _ _ qq73 :) :); have qq75 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq7 qq25 5 qqi3 63 rfl rfl) qq74 :); have qq76 := (Tropic.Step.of_zero _ qq22 true
       (Tropic.Op.maxComp qq7 qq12 qq21 qq71) :); have qq77 := (Tropic.Lin.ofGood qq7 qq25 true qq14 true qq22 (Tropic.Pack.spot (Nat.pow 63 16)) (Tropic.spot_intro qq7 qq25 16 qq22 63 rfl rfl) qq76 :);
       have qq78 := (Tropic.Lin.plus qq7 qq25 true qq14 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 5))) qq75 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 16))) qq77 :); have qq84 := (fun (qq79 : Tropic.Promo qq7 true qq14 qqi5) =>
       have qq80 := (Tropic.Step.cmp_link _ qq8 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq79) qq71 :); have qq81 := (Tropic.Mag.weak _ _ _ qq8 _ _ (Tropic.spot_intro qq7 qq25 9 qqi5 63 rfl rfl) _ _
       (Tropic.spot_intro qq7 qq25 0 qq9 63 rfl rfl) qqi6 qq80 (Tropic.Mag.rootMark qq7 qq8) :); have qq82 := (Tropic.Mag.plus _ _ _ _ qq81 _ (@Tropic.Mag.plus qq7 qq25 qq8 _ (@Tropic.Mag.weak qq7 qq25 qq8 qq8 qq3 _
       (Tropic.spot_intro qq7 qq25 4 qq3 63 rfl rfl) qq14 _ (Tropic.spot_intro qq7 qq25 8 qq14 63 rfl rfl) (Classical.byContradiction qq70) (Tropic.Step.cmp_z _ _ _ _ qq10) (Tropic.Mag.rootMark qq7 qq8)) _
       (@Tropic.Mag.weak qq7 qq25 qq8 qq8 qq14 _ (Tropic.spot_intro qq7 qq25 8 qq14 63 rfl rfl) qqi5 _ (Tropic.spot_intro qq7 qq25 9 qqi5 63 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq79) qq71 (Tropic.Mag.rootMark qq7 qq8))) :);
       have qq83 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq25 0 qq9 63 rfl rfl) _ _ (Tropic.spot_intro qq7 qq25 4 qq3 63 rfl rfl) qq10 (Tropic.Step.cmp_z _ _ _ _ qq48) _ qq82 (@Tropic.checked qq7 qq25 _ 63 rfl rfl) :);
       (Tropic.Mag.finish _ _ qq83 :) :); have qq85 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq7 qq25 9 qqi5 63 rfl rfl) qq84 :); have qq92 := (fun (qq86 : Tropic.Promo qq7 true qq14 qq19) =>
       have qq88 := (Tropic.Step.cmp_link _ qq8 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq86) qq71 :); have qq89 := (Tropic.Mag.strong _ _ qq8 _ _ _ (Tropic.spot_intro qq7 qq25 10 qq19 63 rfl rfl) _ _
       (Tropic.spot_intro qq7 qq25 0 qq9 63 rfl rfl) qq87 qq88 :); have qq90 := (Tropic.Mag.plus _ _ _ _ qq89 _ (@Tropic.Mag.plus qq7 qq25 qq8 _ (@Tropic.Mag.weak qq7 qq25 qq8 qq8 qq3 _ (Tropic.spot_intro qq7 qq25 4 qq3 63 rfl rfl) qq14 _
       (Tropic.spot_intro qq7 qq25 8 qq14 63 rfl rfl) (Classical.byContradiction qq70) (Tropic.Step.cmp_z _ _ _ _ qq10) (Tropic.Mag.rootMark qq7 qq8)) _ (@Tropic.Mag.weak qq7 qq25 qq8 qq8 qq14 _
       (Tropic.spot_intro qq7 qq25 8 qq14 63 rfl rfl) qq19 _ (Tropic.spot_intro qq7 qq25 10 qq19 63 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq86) qq71 (Tropic.Mag.rootMark qq7 qq8))) :); have qq91 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro qq7 qq25 0 qq9 63 rfl rfl) _ _ (Tropic.spot_intro qq7 qq25 4 qq3 63 rfl rfl) qq10 (Tropic.Step.cmp_z _ _ _ _ qq48) _ qq90 (@Tropic.checked qq7 qq25 _ 63 rfl rfl) :); (Tropic.Mag.finish _ _ qq91 :) :);
       have qq93 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq7 qq25 10 qq19 63 rfl rfl) qq92 :); have qq94 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 9))) qq85 (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 63 10))) qq93 :); have qq100 := (fun (qq95 : Tropic.Promo qq7 false qq14 (EmbedStd.up reb)) => have qq96 := (Tropic.Step.cmp_link _ qq8 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq95) qq71 :);
       have qq97 := (Tropic.Mag.weak _ _ _ qq8 _ _ qq37 _ _ (Tropic.spot_intro qq7 qq25 0 qq9 63 rfl rfl) (@And.left _ _ (@EmbedStd.estimates _ _ _ qq6 _ reb)) qq96 (Tropic.Mag.rootMark qq7 qq8) :);
       have qq98 := (Tropic.Mag.plus _ _ _ _ qq97 _ (@Tropic.Mag.plus qq7 qq25 qq8 _ (@Tropic.Mag.weak qq7 qq25 qq8 qq8 qq3 _ (Tropic.spot_intro qq7 qq25 4 qq3 63 rfl rfl) qq14 _ (Tropic.spot_intro qq7 qq25 8 qq14 63 rfl rfl)
       (Classical.byContradiction qq70) (Tropic.Step.cmp_z _ _ _ _ qq10) (Tropic.Mag.rootMark qq7 qq8)) _ (@Tropic.Mag.weak qq7 qq25 qq8 qq8 qq14 _ (Tropic.spot_intro qq7 qq25 8 qq14 63 rfl rfl) _ _ qq37
       (Tropic.Step.promo_cmp _ _ _ _ qq95) qq71 (Tropic.Mag.rootMark qq7 qq8))) :); have qq99 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq25 0 qq9 63 rfl rfl) _ _ (Tropic.spot_intro qq7 qq25 4 qq3 63 rfl rfl) qq10
       (Tropic.Step.cmp_z _ _ _ _ qq48) _ qq98 (@Tropic.checked qq7 qq25 _ 63 rfl rfl) :); (Tropic.Mag.finish _ _ qq99 :) :); have qq102 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 19)) qq101 (Tropic.Pack.spot (Nat.pow 63 11))
       (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq37 qq100) :); have qq103 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ qq45 _ qq78) _ (Tropic.Lin.plus _ _ _ _ _ qq94 _ qq102) :); have qq110 := (fun (qq105 : Tropic.Promo qq7 true qq14
       (EmbedStd.up fee)) => have qq106 := (Tropic.Step.cmp_link _ qq8 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq105) qq71 :); have qq107 := (Tropic.Mag.weak _ _ _ qq8 _ _ qq104 _ _ (Tropic.spot_intro qq7 qq25 0 qq9 63 rfl rfl) (@And.left _ _
       (@EmbedStd.estimates _ _ _ qq6 _ fee)) qq106 (Tropic.Mag.rootMark qq7 qq8) :); have qq108 := (Tropic.Mag.plus _ _ _ _ qq107 _ (@Tropic.Mag.plus qq7 qq25 qq8 _ (@Tropic.Mag.weak qq7 qq25 qq8 qq8 qq3 _
       (Tropic.spot_intro qq7 qq25 4 qq3 63 rfl rfl) qq14 _ (Tropic.spot_intro qq7 qq25 8 qq14 63 rfl rfl) (Classical.byContradiction qq70) (Tropic.Step.cmp_z _ _ _ _ qq10) (Tropic.Mag.rootMark qq7 qq8)) _
       (@Tropic.Mag.weak qq7 qq25 qq8 qq8 qq14 _ (Tropic.spot_intro qq7 qq25 8 qq14 63 rfl rfl) _ _ qq104 (Tropic.Step.promo_cmp _ _ _ _ qq105) qq71 (Tropic.Mag.rootMark qq7 qq8))) :); have qq109 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro qq7 qq25 0 qq9 63 rfl rfl) _ _ (Tropic.spot_intro qq7 qq25 4 qq3 63 rfl rfl) qq10 (Tropic.Step.cmp_z _ _ _ _ qq48) _ qq108 (@Tropic.checked qq7 qq25 _ 63 rfl rfl) :); (Tropic.Mag.finish _ _ qq109 :) :);
       have qq117 := (fun (qq112 : Tropic.Promo qq7 false qq14 (EmbedStd.up qqi1)) => have qq113 := (Tropic.Step.cmp_link _ qq8 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq112) qq71 :); have qq114 := (Tropic.Mag.weak _ _ _ qq8 _ _ qq111 _ _
       (Tropic.spot_intro qq7 qq25 0 qq9 63 rfl rfl) (@And.left _ _ (@EmbedStd.estimates _ _ _ qq6 _ qqi1)) qq113 (Tropic.Mag.rootMark qq7 qq8) :); have qq115 := (Tropic.Mag.plus _ _ _ _ qq114 _ (@Tropic.Mag.plus qq7 qq25 qq8 _
       (@Tropic.Mag.weak qq7 qq25 qq8 qq8 qq3 _ (Tropic.spot_intro qq7 qq25 4 qq3 63 rfl rfl) qq14 _ (Tropic.spot_intro qq7 qq25 8 qq14 63 rfl rfl) (Classical.byContradiction qq70) (Tropic.Step.cmp_z _ _ _ _ qq10)
       (Tropic.Mag.rootMark qq7 qq8)) _ (@Tropic.Mag.weak qq7 qq25 qq8 qq8 qq14 _ (Tropic.spot_intro qq7 qq25 8 qq14 63 rfl rfl) _ _ qq111 (Tropic.Step.promo_cmp _ _ _ _ qq112) qq71 (Tropic.Mag.rootMark qq7 qq8))) :);
       have qq116 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq25 0 qq9 63 rfl rfl) _ _ (Tropic.spot_intro qq7 qq25 4 qq3 63 rfl rfl) qq10 (Tropic.Step.cmp_z _ _ _ _ qq48) _ qq115 (@Tropic.checked qq7 qq25 _ 63 rfl rfl) :);
       (Tropic.Mag.finish _ _ qq116 :) :); have qq118 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 12))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq104 qq110) (Tropic.Pack.spot (Nat.pow 63 13))
       (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq111 qq117) :); have qq124 := (fun (qq119 : Tropic.Promo qq7 false qq14 qq20) => have qq120 := (Tropic.Step.cmp_link _ qq8 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq119) qq71 :);
       have qq121 := (Tropic.Mag.strong _ _ qq8 _ _ _ (Tropic.spot_intro qq7 qq25 14 qq20 63 rfl rfl) _ _ (Tropic.spot_intro qq7 qq25 0 qq9 63 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) p) qq120 :); have qq122 := (Tropic.Mag.plus _ _ _ _ qq121 _
       (@Tropic.Mag.plus qq7 qq25 qq8 _ (@Tropic.Mag.weak qq7 qq25 qq8 qq8 qq3 _ (Tropic.spot_intro qq7 qq25 4 qq3 63 rfl rfl) qq14 _ (Tropic.spot_intro qq7 qq25 8 qq14 63 rfl rfl) (Classical.byContradiction qq70)
       (Tropic.Step.cmp_z _ _ _ _ qq10) (Tropic.Mag.rootMark qq7 qq8)) _ (@Tropic.Mag.weak qq7 qq25 qq8 qq8 qq14 _ (Tropic.spot_intro qq7 qq25 8 qq14 63 rfl rfl) qq20 _ (Tropic.spot_intro qq7 qq25 14 qq20 63 rfl rfl)
       (Tropic.Step.promo_cmp _ _ _ _ qq119) qq71 (Tropic.Mag.rootMark qq7 qq8))) :); have qq123 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq25 0 qq9 63 rfl rfl) _ _ (Tropic.spot_intro qq7 qq25 4 qq3 63 rfl rfl) qq10
       (Tropic.Step.cmp_z _ _ _ _ qq48) _ qq122 (@Tropic.checked qq7 qq25 _ 63 rfl rfl) :); (Tropic.Mag.finish _ _ qq123 :) :); have qq125 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq7 qq25 14 qq20 63 rfl rfl) qq124 :);
       have qq132 := (fun (qq127 : Tropic.Promo qq7 false qq14 (EmbedStd.up qqi2)) => have qq128 := (Tropic.Step.cmp_link _ qq8 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq127) qq71 :); have qq129 := (Tropic.Mag.weak _ _ _ qq8 _ _ qq126 _ _
       (Tropic.spot_intro qq7 qq25 0 qq9 63 rfl rfl) (@And.left _ _ (@EmbedStd.estimates _ _ _ qq6 _ qqi2)) qq128 (Tropic.Mag.rootMark qq7 qq8) :); have qq130 := (Tropic.Mag.plus _ _ _ _ qq129 _ (@Tropic.Mag.plus qq7 qq25 qq8 _
       (@Tropic.Mag.weak qq7 qq25 qq8 qq8 qq3 _ (Tropic.spot_intro qq7 qq25 4 qq3 63 rfl rfl) qq14 _ (Tropic.spot_intro qq7 qq25 8 qq14 63 rfl rfl) (Classical.byContradiction qq70) (Tropic.Step.cmp_z _ _ _ _ qq10)
       (Tropic.Mag.rootMark qq7 qq8)) _ (@Tropic.Mag.weak qq7 qq25 qq8 qq8 qq14 _ (Tropic.spot_intro qq7 qq25 8 qq14 63 rfl rfl) _ _ qq126 (Tropic.Step.promo_cmp _ _ _ _ qq127) qq71 (Tropic.Mag.rootMark qq7 qq8))) :);
       have qq131 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq25 0 qq9 63 rfl rfl) _ _ (Tropic.spot_intro qq7 qq25 4 qq3 63 rfl rfl) qq10 (Tropic.Step.cmp_z _ _ _ _ qq48) _ qq130 (@Tropic.checked qq7 qq25 _ 63 rfl rfl) :);
       (Tropic.Mag.finish _ _ qq131 :) :); have qq133 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 14)) qq125 (Tropic.Pack.spot (Nat.pow 63 15)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq126 qq132) :); have qq139 := (fun
       (qq134 : Tropic.Promo qq7 false qq14 qq17) => have qq135 := (Tropic.Step.cmp_link _ qq8 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq134) qq71 :); have qq136 := (Tropic.Mag.strong _ _ qq8 _ _ _
       (Tropic.spot_intro qq7 qq25 2 qq17 63 rfl rfl) _ _ (Tropic.spot_intro qq7 qq25 0 qq9 63 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) q) qq135 :); have qq137 := (Tropic.Mag.plus _ _ _ _ qq136 _ (@Tropic.Mag.plus qq7 qq25 qq8 _
       (@Tropic.Mag.weak qq7 qq25 qq8 qq8 qq3 _ (Tropic.spot_intro qq7 qq25 4 qq3 63 rfl rfl) qq14 _ (Tropic.spot_intro qq7 qq25 8 qq14 63 rfl rfl) (Classical.byContradiction qq70) (Tropic.Step.cmp_z _ _ _ _ qq10)
       (Tropic.Mag.rootMark qq7 qq8)) _ (@Tropic.Mag.weak qq7 qq25 qq8 qq8 qq14 _ (Tropic.spot_intro qq7 qq25 8 qq14 63 rfl rfl) qq17 _ (Tropic.spot_intro qq7 qq25 2 qq17 63 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq134) qq71
       (Tropic.Mag.rootMark qq7 qq8))) :); have qq138 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq25 0 qq9 63 rfl rfl) _ _ (Tropic.spot_intro qq7 qq25 4 qq3 63 rfl rfl) qq10 (Tropic.Step.cmp_z _ _ _ _ qq48) _ qq137
       (@Tropic.checked qq7 qq25 _ 63 rfl rfl) :); (Tropic.Mag.finish _ _ qq138 :) :); have qq140 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq7 qq25 2 qq17 63 rfl rfl) qq139 :); have qq154 := (fun
       (qq151 : Tropic.Good qq7 true true qq14) => have qq152 := (Tropic.Step.sign_zero _ qq14 (Tropic.Op.maxX qq7 qq12 qq21) qq151 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq70)
       (Tropic.Step.cmp_z _ _ _ _ qq10) qq152 :) :); have qq156 := (fun (qq11 : ¬Tropic.Promo qq7 true qq14 qq16) => have qq141 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq7 qq25 29 qq16 63 rfl rfl) qq11 :);
       have qq142 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 2)) qq140 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 29))) qq141 :); have qq150 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ qq118 _ qq133) _
       (Tropic.Lin.plus _ _ _ _ _ qq142 _ qq149) :); (Tropic.Lin.finish qq7 qq25 true qq14 true (Tropic.Pack.spot (Nat.pow 63 8)) (@Tropic.spot_intro qq7 _ 8 qq14 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 7)) (Tropic.Pack.spot (Nat.pow 63 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 4))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 8)) (Tropic.Pack.spot (Nat.pow 63 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 6))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 63 16)) (Tropic.Pack.spot (Nat.pow 63 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 18))
       (Tropic.Pack.spot (Nat.pow 63 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 19)) (Tropic.Pack.spot (Nat.pow 63 18))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 63 10)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 14)) (Tropic.Pack.spot (Nat.pow 63 13))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 63 20))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 2)) (Tropic.Pack.spot (Nat.pow 63 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 21)))))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 20)) (Tropic.Pack.spot (Nat.pow 63 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 22)))))
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 22)) (Tropic.Pack.spot (Nat.pow 63 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 24)))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 4)) (Tropic.Pack.spot (Nat.pow 63 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 25)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 25)) (Tropic.Pack.spot
       (Nat.pow 63 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 27)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 28)) (Tropic.Pack.spot (Nat.pow 63 27)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 24)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 3)) (Tropic.Pack.spot (Nat.pow 63 28))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 63 29)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 30)) (Tropic.Pack.spot (Nat.pow 63 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 11)))) (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 31)) (Tropic.Pack.spot (Nat.pow 63 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 12))))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 17))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 16))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 9))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 63 10)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 19)) (Tropic.Pack.spot (Nat.pow 63 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 63 12))) (Tropic.Pack.spot (Nat.pow 63 13))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 14)) (Tropic.Pack.spot (Nat.pow 63 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 2)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 63 29)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 3)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 30))) (Tropic.Pack.spot (Nat.pow 63 31)))))))
       (Tropic.Lin.plus _ _ _ _ _ qq103 _ qq150) 0 (@Tropic.checked qq7 qq25 _ 63 rfl rfl) qq154 :) :); have qq157 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq156) :); have qq158 := (Tropic.Mag.strong _ _ qq8 _ _ _
       (Tropic.spot_intro qq7 qq25 29 qq16 63 rfl rfl) _ _ (Tropic.spot_intro qq7 qq25 0 qq9 63 rfl rfl) qq48 (Tropic.Step.cmp_link _ qq8 _ _ qq157 qq71) :); have qq159 := (Tropic.Mag.plus _ _ _ _ qq158 _ (@Tropic.Mag.plus qq7 qq25 qq8 _
       (@Tropic.Mag.weak qq7 qq25 qq8 qq8 qq3 _ (Tropic.spot_intro qq7 qq25 4 qq3 63 rfl rfl) qq14 _ (Tropic.spot_intro qq7 qq25 8 qq14 63 rfl rfl) (Classical.byContradiction qq70) (Tropic.Step.cmp_z _ _ _ _ qq10)
       (Tropic.Mag.rootMark qq7 qq8)) _ (@Tropic.Mag.weak qq7 qq25 qq8 qq8 qq14 _ (Tropic.spot_intro qq7 qq25 8 qq14 63 rfl rfl) qq16 _ (Tropic.spot_intro qq7 qq25 29 qq16 63 rfl rfl) qq157 qq71 (Tropic.Mag.rootMark qq7 qq8))) :);
       have qq160 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro qq7 _ 0 qq9 63 rfl rfl) _ _ (@Tropic.spot_intro qq7 _ 4 qq3 63 rfl rfl) qq10 (@Tropic.Step.cmp_z qq7 qq8 qq9 _ (@Iff.mp _ _ (@Iff.refl _) le)) _ qq159
       (@Tropic.checked qq7 qq25 _ 63 rfl rfl) :); (Tropic.Mag.finish _ _ qq160 :)
     have qq165 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq7 qq25 _ (@Tropic.Lin.radd qq7 qq25 _ _ (@Tropic.spot_intro qq7 qq25 19 _ 63 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq25 18 _ 63 rfl rfl) qq19 _
       (Tropic.spot_intro qq7 qq25 10 qq19 63 rfl rfl) (@Tropic.Op.subRow qq7 qq19 _))) _ (@Tropic.Lin.rzNeg qq7 qq25 _ (@Tropic.Lin.radd qq7 qq25 qq20 _ (Tropic.spot_intro qq7 qq25 14 qq20 63 rfl rfl) _ _ qq111 _ _
       (@Tropic.spot_intro qq7 qq25 20 _ 63 rfl rfl) (@Tropic.Op.subRow qq7 _ _)))
     have qq166 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq7 qq25 _ _ (@Tropic.spot_intro qq7 qq25 18 _ 63 rfl rfl) qqi5 _ (Tropic.spot_intro qq7 qq25 9 qqi5 63 rfl rfl) qq4 _ (@Tropic.spot_intro qq7 qq25 1 qq4 63 rfl rfl)
       (@Tropic.Op.subRow qq7 qq4 qqi5)) _ qq165
     have qq167 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq7 qq25 _ (@Tropic.Lin.radd qq7 qq25 qq17 _ (Tropic.spot_intro qq7 qq25 2 qq17 63 rfl rfl) _ _ qq126 _ _ (@Tropic.spot_intro qq7 qq25 21 _ 63 rfl rfl)
       (@Tropic.Op.subRow qq7 _ _))) _ qq33
     have qq168 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq7 qq25 qq3 _ (Tropic.spot_intro qq7 qq25 4 qq3 63 rfl rfl) qq4 _ (@Tropic.spot_intro qq7 qq25 1 qq4 63 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq25 25 _ 63 rfl rfl) rfl) _
       (@Tropic.Lin.rzPlus qq7 qq25 _ (@Tropic.Lin.radd qq7 qq25 _ _ (@Tropic.spot_intro qq7 qq25 25 _ 63 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq25 26 _ 63 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq25 27 _ 63 rfl rfl) rfl) _
       (@Tropic.Lin.radd qq7 qq25 qq15 _ (@Tropic.spot_intro qq7 qq25 28 qq15 63 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq25 27 _ 63 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq25 24 _ 63 rfl rfl) (@Tropic.Op.subRow qq7 _ _)))
     have qq169 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq7 qq25 32 qq24 63 rfl rfl) _ _ (Tropic.spot_intro qq7 qq25 17 qq21 63 rfl rfl) _ _ (Tropic.spot_intro qq7 qq25 29 qq16 63 rfl rfl) (Tropic.Op.subRow qq7 qq16 qq21)
     have qq170 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq7 qq25 _ (@Tropic.Lin.radd qq7 qq25 qq18 _ (Tropic.spot_intro qq7 qq25 3 qq18 63 rfl rfl) qq15 _ (@Tropic.spot_intro qq7 qq25 28 qq15 63 rfl rfl) qq16 _
       (Tropic.spot_intro qq7 qq25 29 qq16 63 rfl rfl) (@Tropic.Op.subRow qq7 qq16 qq15))) _ qq169
     have qq171 := Tropic.Lin.rzPlus _ _ _ qq168 _ (Tropic.Lin.rzPlus _ _ _ qq170 _ qq40)
     have qq172 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq166 _ qq167) _ qq171
     have qq173 := Tropic.Lin.ofGood _ _ _ qq18 _ _ _ (Tropic.spot_intro qq7 qq25 17 qq21 63 rfl rfl) qq43
     have qq176 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq7 qq25 _ _ (@Tropic.spot_intro qq7 qq25 22 _ 63 rfl rfl) _ _ qq36 _ _ (@Tropic.spot_intro qq7 qq25 24 _ 63 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg qq7 qq25 _
       (@Tropic.Lin.radd qq7 qq25 qq3 _ (Tropic.spot_intro qq7 qq25 4 qq3 63 rfl rfl) qq4 _ (Tropic.spot_intro qq7 qq25 1 qq4 63 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq25 25 _ 63 rfl rfl) rfl))
     have qq177 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq7 qq25 _ _ (@Tropic.spot_intro qq7 qq25 20 _ 63 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq25 21 _ 63 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq25 22 _ 63 rfl rfl) rfl) _ qq176
     have qq178 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus qq7 qq25 _ (@Tropic.Lin.radd qq7 qq25 qq20 _ (Tropic.spot_intro qq7 qq25 14 qq20 63 rfl rfl) _ _ qq111 _ _ (@Tropic.spot_intro qq7 qq25 20 _ 63 rfl rfl)
       (@Tropic.Op.subRow qq7 _ _)) _ (@Tropic.Lin.radd qq7 qq25 qq17 _ (Tropic.spot_intro qq7 qq25 2 qq17 63 rfl rfl) _ _ qq126 _ _ (@Tropic.spot_intro qq7 qq25 21 _ 63 rfl rfl) (@Tropic.Op.subRow qq7 _ _))) _ qq177
     have qq179 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq7 qq25 _ (@Tropic.Lin.radd qq7 qq25 _ _ (@Tropic.spot_intro qq7 qq25 25 _ 63 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq25 26 _ 63 rfl rfl) _ _
       (@Tropic.spot_intro qq7 qq25 27 _ 63 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg qq7 qq25 _ (@Tropic.Lin.radd qq7 qq25 qq15 _ (@Tropic.spot_intro qq7 qq25 28 qq15 63 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq25 27 _ 63 rfl rfl) _ _
       (@Tropic.spot_intro qq7 qq25 24 _ 63 rfl rfl) (@Tropic.Op.subRow qq7 _ _)))
     have qq180 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq7 qq25 3 qq18 63 rfl rfl) _ _ (Tropic.spot_intro qq7 qq25 28 qq15 63 rfl rfl) _ _ (Tropic.spot_intro qq7 qq25 29 qq16 63 rfl rfl) (Tropic.Op.subRow qq7 qq16 qq15)
     have qq181 := Tropic.Lin.rzPlus _ _ _ qq180 _ (@Tropic.Lin.rzPlus qq7 qq25 _ (@Tropic.Lin.rzNeg qq7 qq25 _ qq39) _ (@Tropic.Lin.radd qq7 qq25 _ _ qq146 _ _ (@Tropic.spot_intro qq7 qq25 26 _ 63 rfl rfl) _ _ qq104
       (@Tropic.Op.subRow qq7 _ _)))
     have qq182 := Tropic.Lin.rzPlus _ _ _ qq178 _ (Tropic.Lin.rzPlus _ _ _ qq179 _ qq181)
     have qq198 := Tropic.Lin.ofZero _ _ false qq4 _ qq182
     have qq244 := Tropic.Op.eqSub qq7 (EmbedStd.up reb) (Scale.ofReal G reb)
     have qq245 := @Iff.mp _ (Tropic.Good qq7 false false qq23) qq244 (EmbedStd.residue G reb)
     have qq246 := Tropic.Lin.ofGood _ _ _ qq4 _ _ _ (Tropic.spot_intro qq7 qq25 30 qq23 63 rfl rfl) qq245
     have qq247 := Tropic.Lin.ofGood _ _ false qq4 true _ _ qq146 (@Iff.mp _ _ (@Tropic.Op.eqSub qq7 _ _) (@EmbedStd.residue G fee))
     have qq248 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 30)) qq246 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 31))) qq247
     have qq281 := Tropic.Lin.ofGood _ _ true qq18 false _ _ (@Tropic.spot_intro qq7 qq25 19 _ 63 rfl rfl) (@Tropic.Op.maxX qq7 _ qq21)
     have qq313 := Tropic.Lin.ofGood _ _ _ qq18 _ _ _ (Tropic.spot_intro qq7 qq25 30 qq23 63 rfl rfl) qq144
     have qq314 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 30))) qq313 (Tropic.Pack.spot (Nat.pow 63 31)) (@Tropic.Lin.ofGood qq7 qq25 _ qq18 _ _ _ qq146 qq147)
     have qq326 := fun (qq1 : ¬(Grow 2 qq3 1 ∧ Grow 2 qq4 1)) => have qq163 := (fun (qq5 : Tropic.Cmp qq7 qq8 qq4 qq9) => have qq162 := (@And.intro (Grow 2 qq3 1) (Grow 2 qq4 1) (Classical.byContradiction qq161) qq5 :); (qq1 qq162 :) :);
       have qq188 := (fun (qq183 : Tropic.Cmp qq7 qq8 qq4 qq3) => have qq184 := (Tropic.Step.cmp_link _ _ _ _ qq183 (Tropic.Step.cmp_z _ _ _ _ qq163) :); have qq185 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro qq7 qq25 4 qq3 63 rfl rfl) _ _ (Tropic.spot_intro qq7 qq25 0 qq9 63 rfl rfl) (Classical.byContradiction qq161) qq184 (Tropic.Mag.rootMark qq7 qq8) :); have qq186 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro qq7 qq25 1 qq4 63 rfl rfl) _ _ (Tropic.spot_intro qq7 qq25 4 qq3 63 rfl rfl) qq183 (Tropic.Step.cmp_z _ _ _ _ qq163) (Tropic.Mag.rootMark qq7 qq8) :); have qq187 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro qq7 qq25 0 qq9 63 rfl rfl) _ _ (Tropic.spot_intro qq7 qq25 1 qq4 63 rfl rfl) qq163 (Tropic.Step.cmp_z _ _ _ _ qq48) _ (Tropic.Mag.plus _ _ _ _ qq185 _ qq186) (@Tropic.checked qq7 qq25 _ 63 rfl rfl) :);
       (Tropic.Mag.finish _ _ qq187 :) :); have qq189 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq7 qq25 4 qq3 63 rfl rfl) qq188 :); have qq195 := (fun (qq190 : Tropic.Cmp qq7 qq8 qq4 (EmbedStd.up reb)) =>
       have qq191 := (Tropic.Step.cmp_link _ _ _ _ qq190 (Tropic.Step.cmp_z _ _ _ _ qq163) :); have qq192 := (Tropic.Mag.weak _ _ _ qq8 _ _ qq37 _ _ (Tropic.spot_intro qq7 qq25 0 qq9 63 rfl rfl) (@And.left _ _
       (@EmbedStd.estimates _ _ _ qq6 _ reb)) qq191 (Tropic.Mag.rootMark qq7 qq8) :); have qq193 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq7 qq25 1 qq4 63 rfl rfl) _ _ qq37 qq190 (Tropic.Step.cmp_z _ _ _ _ qq163)
       (Tropic.Mag.rootMark qq7 qq8) :); have qq194 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq25 0 qq9 63 rfl rfl) _ _ (Tropic.spot_intro qq7 qq25 1 qq4 63 rfl rfl) qq163 (Tropic.Step.cmp_z _ _ _ _ qq48) _
       (Tropic.Mag.plus _ _ _ _ qq192 _ qq193) (@Tropic.checked qq7 qq25 _ 63 rfl rfl) :); (Tropic.Mag.finish _ _ qq194 :) :); have qq196 := (Tropic.Lin.ofSmall _ _ false _ true _ _ qq37 qq195 :); have qq197 := (Tropic.Lin.plus _ _ _ _
       (Tropic.Pack.spot (Nat.pow 63 4)) qq189 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 11))) qq196 :); have qq204 := (fun (qq199 : Tropic.Cmp qq7 qq8 qq4 (EmbedStd.up fee)) => have qq200 := (Tropic.Step.cmp_link _ _ _ _ qq199
       (Tropic.Step.cmp_z _ _ _ _ qq163) :); have qq201 := (Tropic.Mag.weak _ _ _ qq8 _ _ qq104 _ _ (Tropic.spot_intro qq7 qq25 0 qq9 63 rfl rfl) (@And.left _ _ (@EmbedStd.estimates _ _ _ qq6 _ fee)) qq200 (Tropic.Mag.rootMark qq7 qq8) :);
       have qq202 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq7 qq25 1 qq4 63 rfl rfl) _ _ qq104 qq199 (Tropic.Step.cmp_z _ _ _ _ qq163) (Tropic.Mag.rootMark qq7 qq8) :); have qq203 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro qq7 qq25 0 qq9 63 rfl rfl) _ _ (Tropic.spot_intro qq7 qq25 1 qq4 63 rfl rfl) qq163 (Tropic.Step.cmp_z _ _ _ _ qq48) _ (Tropic.Mag.plus _ _ _ _ qq201 _ qq202) (@Tropic.checked qq7 qq25 _ 63 rfl rfl) :);
       (Tropic.Mag.finish _ _ qq203 :) :); have qq205 := (Tropic.Lin.ofSmall _ _ false _ false _ _ qq104 qq204 :); have qq211 := (fun (qq206 : Tropic.Cmp qq7 qq8 qq4 (EmbedStd.up qqi1)) => have qq207 := (Tropic.Step.cmp_link _ _ _ _ qq206
       (Tropic.Step.cmp_z _ _ _ _ qq163) :); have qq208 := (Tropic.Mag.weak _ _ _ qq8 _ _ qq111 _ _ (Tropic.spot_intro qq7 qq25 0 qq9 63 rfl rfl) (@And.left _ _ (@EmbedStd.estimates _ _ _ qq6 _ qqi1)) qq207 (Tropic.Mag.rootMark qq7 qq8) :);
       have qq209 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq7 qq25 1 qq4 63 rfl rfl) _ _ qq111 qq206 (Tropic.Step.cmp_z _ _ _ _ qq163) (Tropic.Mag.rootMark qq7 qq8) :); have qq210 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro qq7 qq25 0 qq9 63 rfl rfl) _ _ (Tropic.spot_intro qq7 qq25 1 qq4 63 rfl rfl) qq163 (Tropic.Step.cmp_z _ _ _ _ qq48) _ (Tropic.Mag.plus _ _ _ _ qq208 _ qq209) (@Tropic.checked qq7 qq25 _ 63 rfl rfl) :);
       (Tropic.Mag.finish _ _ qq210 :) :); have qq212 := (Tropic.Lin.ofSmall _ _ false _ true _ _ qq111 qq211 :); have qq218 := (fun (qq213 : Tropic.Cmp qq7 qq8 qq4 qq20) => have qq214 := (Tropic.Step.cmp_link _ _ _ _ qq213
       (Tropic.Step.cmp_z _ _ _ _ qq163) :); have qq215 := (Tropic.Mag.strong _ _ qq8 _ _ _ (Tropic.spot_intro qq7 qq25 14 qq20 63 rfl rfl) _ _ (Tropic.spot_intro qq7 qq25 0 qq9 63 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) p) qq214 :);
       have qq216 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq7 qq25 1 qq4 63 rfl rfl) _ _ (Tropic.spot_intro qq7 qq25 14 qq20 63 rfl rfl) qq213 (Tropic.Step.cmp_z _ _ _ _ qq163) (Tropic.Mag.rootMark qq7 qq8) :);
       have qq217 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq25 0 qq9 63 rfl rfl) _ _ (Tropic.spot_intro qq7 qq25 1 qq4 63 rfl rfl) qq163 (Tropic.Step.cmp_z _ _ _ _ qq48) _ (Tropic.Mag.plus _ _ _ _ qq215 _ qq216)
       (@Tropic.checked qq7 qq25 _ 63 rfl rfl) :); (Tropic.Mag.finish _ _ qq217 :) :); have qq219 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro qq7 qq25 14 qq20 63 rfl rfl) qq218 :); have qq220 := (Tropic.Lin.plus _ _ _ _
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 13))) qq212 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 14))) qq219 :); have qq221 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 12)) qq205 _ qq220 :);
       have qq222 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ qq198 _ qq197) _ qq221 :); have qq228 := (fun (qq223 : Tropic.Cmp qq7 qq8 qq4 (EmbedStd.up qqi2)) => have qq224 := (Tropic.Step.cmp_link _ _ _ _ qq223
       (Tropic.Step.cmp_z _ _ _ _ qq163) :); have qq225 := (Tropic.Mag.weak _ _ _ qq8 _ _ qq126 _ _ (Tropic.spot_intro qq7 qq25 0 qq9 63 rfl rfl) (@And.left _ _ (@EmbedStd.estimates _ _ _ qq6 _ qqi2)) qq224 (Tropic.Mag.rootMark qq7 qq8) :);
       have qq226 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq7 qq25 1 qq4 63 rfl rfl) _ _ qq126 qq223 (Tropic.Step.cmp_z _ _ _ _ qq163) (Tropic.Mag.rootMark qq7 qq8) :); have qq227 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro qq7 qq25 0 qq9 63 rfl rfl) _ _ (Tropic.spot_intro qq7 qq25 1 qq4 63 rfl rfl) qq163 (Tropic.Step.cmp_z _ _ _ _ qq48) _ (Tropic.Mag.plus _ _ _ _ qq225 _ qq226) (@Tropic.checked qq7 qq25 _ 63 rfl rfl) :);
       (Tropic.Mag.finish _ _ qq227 :) :); have qq229 := (Tropic.Lin.ofSmall _ _ false _ true _ _ qq126 qq228 :); have qq235 := (fun (qq230 : Tropic.Cmp qq7 qq8 qq4 qq17) => have qq231 := (Tropic.Step.cmp_link _ _ _ _ qq230
       (Tropic.Step.cmp_z _ _ _ _ qq163) :); have qq232 := (Tropic.Mag.strong _ _ qq8 _ _ _ (Tropic.spot_intro qq7 qq25 2 qq17 63 rfl rfl) _ _ (Tropic.spot_intro qq7 qq25 0 qq9 63 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) q) qq231 :);
       have qq233 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq7 qq25 1 qq4 63 rfl rfl) _ _ (Tropic.spot_intro qq7 qq25 2 qq17 63 rfl rfl) qq230 (Tropic.Step.cmp_z _ _ _ _ qq163) (Tropic.Mag.rootMark qq7 qq8) :);
       have qq234 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq25 0 qq9 63 rfl rfl) _ _ (Tropic.spot_intro qq7 qq25 1 qq4 63 rfl rfl) qq163 (Tropic.Step.cmp_z _ _ _ _ qq48) _ (Tropic.Mag.plus _ _ _ _ qq232 _ qq233)
       (@Tropic.checked qq7 qq25 _ 63 rfl rfl) :); (Tropic.Mag.finish _ _ qq234 :) :); have qq236 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro qq7 qq25 2 qq17 63 rfl rfl) qq235 :); have qq239 := (fun
       (qq237 : Tropic.Cmp qq7 qq8 qq4 qq16) => have qq238 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq25 0 qq9 63 rfl rfl) _ _ (Tropic.spot_intro qq7 qq25 1 qq4 63 rfl rfl) qq163 (Tropic.Step.cmp_z _ _ _ _ qq48) _
       (@Tropic.Mag.plus qq7 qq25 qq8 _ (@Tropic.Mag.strong qq7 qq25 qq8 qq8 qq16 _ (Tropic.spot_intro qq7 qq25 29 qq16 63 rfl rfl) qq9 _ (Tropic.spot_intro qq7 qq25 0 qq9 63 rfl rfl) qq48 (@Tropic.Step.cmp_link qq7 qq8 qq4 qq16 qq237
       (Tropic.Step.cmp_z _ _ _ _ qq163))) _ (@Tropic.Mag.weak qq7 qq25 qq8 qq8 qq4 _ (Tropic.spot_intro qq7 qq25 1 qq4 63 rfl rfl) qq16 _ (Tropic.spot_intro qq7 qq25 29 qq16 63 rfl rfl) qq237 (Tropic.Step.cmp_z _ _ _ _ qq163)
       (Tropic.Mag.rootMark qq7 qq8))) (@Tropic.checked qq7 qq25 _ 63 rfl rfl) :); (Tropic.Mag.finish _ _ qq238 :) :); have qq240 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq7 qq25 29 qq16 63 rfl rfl) qq239 :);
       have qq241 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 2))) qq236 (Tropic.Pack.spot (Nat.pow 63 29)) qq240 :); have qq242 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 63 15))) qq229 _ qq241 :); have qq252 := (fun (qq175 : ¬Tropic.Cmp qq7 qq8 qq4 qq18) => have qq243 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro qq7 qq25 3 qq18 63 rfl rfl) qq175 :);
       have qq249 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 3))) qq243 _ qq248 :); have qq250 := (Tropic.Lin.plus _ _ _ _ _ qq222 _ (Tropic.Lin.plus _ _ _ _ _ qq242 _ qq249) :);
       (Tropic.Lin.finish qq7 qq25 false qq4 true (Tropic.Pack.spot (Nat.pow 63 1)) (Tropic.spot_intro qq7 qq25 1 qq4 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 14)) (Tropic.Pack.spot (Nat.pow 63 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 20)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 2))
       (Tropic.Pack.spot (Nat.pow 63 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 21))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 20)) (Tropic.Pack.spot (Nat.pow 63 21)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 22)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 22)) (Tropic.Pack.spot (Nat.pow 63 23))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 63 24)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 4)) (Tropic.Pack.spot (Nat.pow 63 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 25)))))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 25)) (Tropic.Pack.spot (Nat.pow 63 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 27))))) (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 28)) (Tropic.Pack.spot (Nat.pow 63 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 24)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 63 3)) (Tropic.Pack.spot (Nat.pow 63 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 29)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 30))
       (Tropic.Pack.spot (Nat.pow 63 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 31)) (Tropic.Pack.spot (Nat.pow 63 26))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 63 12)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 11))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 12)) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 14)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 15))) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 2))) (Tropic.Pack.spot (Nat.pow 63 29)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 3))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 30)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 63 31))))))) qq250 0 (@Tropic.checked qq7 qq25 _ 63 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ qq163) :) :); have qq253 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq252)
       (Tropic.Step.cmp_z _ _ _ _ qq163) :); have qq258 := (fun (qq174 : Tropic.Promo qq7 true qq18 qq3) => have qq254 := (Tropic.Step.cmp_link _ qq8 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq174) qq253 :);
       have qq255 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq7 qq25 4 qq3 63 rfl rfl) _ _ (Tropic.spot_intro qq7 qq25 0 qq9 63 rfl rfl) (Classical.byContradiction qq161) qq254 (Tropic.Mag.rootMark qq7 qq8) :);
       have qq256 := (Tropic.Mag.plus _ _ _ _ qq255 _ (@Tropic.Mag.plus qq7 qq25 qq8 _ (@Tropic.Mag.weak qq7 qq25 qq8 qq8 qq4 _ (Tropic.spot_intro qq7 qq25 1 qq4 63 rfl rfl) qq18 _ (Tropic.spot_intro qq7 qq25 3 qq18 63 rfl rfl)
       (Classical.byContradiction qq252) (Tropic.Step.cmp_z _ _ _ _ qq163) (Tropic.Mag.rootMark qq7 qq8)) _ (@Tropic.Mag.weak qq7 qq25 qq8 qq8 qq18 _ (Tropic.spot_intro qq7 qq25 3 qq18 63 rfl rfl) qq3 _
       (Tropic.spot_intro qq7 qq25 4 qq3 63 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq174) qq253 (Tropic.Mag.rootMark qq7 qq8))) :); have qq257 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq25 0 qq9 63 rfl rfl) _ _
       (Tropic.spot_intro qq7 qq25 1 qq4 63 rfl rfl) qq163 (Tropic.Step.cmp_z _ _ _ _ qq48) _ qq256 (@Tropic.checked qq7 qq25 _ 63 rfl rfl) :); (Tropic.Mag.finish _ _ qq257 :) :); have qq259 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
       (Tropic.spot_intro qq7 qq25 4 qq3 63 rfl rfl) qq258 :); have qq260 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 17))) qq173 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 4))) qq259 :);
       have qq261 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq18 _ qq172) _ qq260 :); have qq267 := (fun (qq262 : Tropic.Promo qq7 true qq18 qqi5) => have qq263 := (Tropic.Step.cmp_link _ qq8 _ _
       (Tropic.Step.promo_cmp _ _ _ _ qq262) qq253 :); have qq264 := (Tropic.Mag.weak _ _ _ qq8 _ _ (Tropic.spot_intro qq7 qq25 9 qqi5 63 rfl rfl) _ _ (Tropic.spot_intro qq7 qq25 0 qq9 63 rfl rfl) qqi6 qq263
       (Tropic.Mag.rootMark qq7 qq8) :); have qq265 := (Tropic.Mag.plus _ _ _ _ qq264 _ (@Tropic.Mag.plus qq7 qq25 qq8 _ (@Tropic.Mag.weak qq7 qq25 qq8 qq8 qq4 _ (Tropic.spot_intro qq7 qq25 1 qq4 63 rfl rfl) qq18 _
       (Tropic.spot_intro qq7 qq25 3 qq18 63 rfl rfl) (Classical.byContradiction qq252) (Tropic.Step.cmp_z _ _ _ _ qq163) (Tropic.Mag.rootMark qq7 qq8)) _ (@Tropic.Mag.weak qq7 qq25 qq8 qq8 qq18 _
       (Tropic.spot_intro qq7 qq25 3 qq18 63 rfl rfl) qqi5 _ (Tropic.spot_intro qq7 qq25 9 qqi5 63 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq262) qq253 (Tropic.Mag.rootMark qq7 qq8))) :); have qq266 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro qq7 qq25 0 qq9 63 rfl rfl) _ _ (Tropic.spot_intro qq7 qq25 1 qq4 63 rfl rfl) qq163 (Tropic.Step.cmp_z _ _ _ _ qq48) _ qq265 (@Tropic.checked qq7 qq25 _ 63 rfl rfl) :); (Tropic.Mag.finish _ _ qq266 :) :);
       have qq268 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq7 qq25 9 qqi5 63 rfl rfl) qq267 :); have qq274 := (fun (qq269 : Tropic.Promo qq7 true qq18 qq19) => have qq270 := (Tropic.Step.cmp_link _ qq8 _ _
       (Tropic.Step.promo_cmp _ _ _ _ qq269) qq253 :); have qq271 := (Tropic.Mag.strong _ _ qq8 _ _ _ (Tropic.spot_intro qq7 qq25 10 qq19 63 rfl rfl) _ _ (Tropic.spot_intro qq7 qq25 0 qq9 63 rfl rfl) qq87 qq270 :);
       have qq272 := (Tropic.Mag.plus _ _ _ _ qq271 _ (@Tropic.Mag.plus qq7 qq25 qq8 _ (@Tropic.Mag.weak qq7 qq25 qq8 qq8 qq4 _ (Tropic.spot_intro qq7 qq25 1 qq4 63 rfl rfl) qq18 _ (Tropic.spot_intro qq7 qq25 3 qq18 63 rfl rfl)
       (Classical.byContradiction qq252) (Tropic.Step.cmp_z _ _ _ _ qq163) (Tropic.Mag.rootMark qq7 qq8)) _ (@Tropic.Mag.weak qq7 qq25 qq8 qq8 qq18 _ (Tropic.spot_intro qq7 qq25 3 qq18 63 rfl rfl) qq19 _
       (Tropic.spot_intro qq7 qq25 10 qq19 63 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq269) qq253 (Tropic.Mag.rootMark qq7 qq8))) :); have qq273 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq25 0 qq9 63 rfl rfl) _ _
       (Tropic.spot_intro qq7 qq25 1 qq4 63 rfl rfl) qq163 (Tropic.Step.cmp_z _ _ _ _ qq48) _ qq272 (@Tropic.checked qq7 qq25 _ 63 rfl rfl) :); (Tropic.Mag.finish _ _ qq273 :) :); have qq275 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
       (Tropic.spot_intro qq7 qq25 10 qq19 63 rfl rfl) qq274 :); have qq276 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 9))) qq268 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 10))) qq275 :);
       have qq280 := (fun (qq277 : Tropic.Promo qq7 false qq18 (EmbedStd.up reb)) => have qq278 := (Tropic.Step.cmp_link _ qq8 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq277) qq253 :); have qq279 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq37 _ _
       (Tropic.spot_intro qq7 qq25 1 qq4 63 rfl rfl) qq195 qq278 _ (@Tropic.Mag.plus qq7 qq25 qq8 _ (@Tropic.Mag.weak qq7 qq25 qq8 qq8 qq4 _ (Tropic.spot_intro qq7 qq25 1 qq4 63 rfl rfl) qq18 _ (Tropic.spot_intro qq7 qq25 3 qq18 63 rfl rfl)
       (Classical.byContradiction qq252) (Tropic.Step.cmp_z _ _ _ _ qq163) (Tropic.Mag.rootMark qq7 qq8)) _ (@Tropic.Mag.weak qq7 qq25 qq8 qq8 qq18 _ (Tropic.spot_intro qq7 qq25 3 qq18 63 rfl rfl) _ _ qq37
       (Tropic.Step.promo_cmp _ _ _ _ qq277) qq253 (Tropic.Mag.rootMark qq7 qq8))) (@Tropic.checked qq7 qq25 _ 63 rfl rfl) :); (Tropic.Mag.finish _ _ qq279 :) :); have qq282 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
       (Nat.pow 63 19)) qq281 (Tropic.Pack.spot (Nat.pow 63 11)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq37 qq280) :); have qq283 := (Tropic.Lin.plus _ _ _ _ _ qq261 _ (Tropic.Lin.plus _ _ _ _ _ qq276 _ qq282) :); have qq289 := (fun
       (qq284 : Tropic.Promo qq7 true qq18 (EmbedStd.up fee)) => have qq285 := (Tropic.Step.cmp_link _ qq8 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq284) qq253 :); have qq286 := (Tropic.Mag.weak _ _ _ qq8 _ _ qq104 _ _
       (Tropic.spot_intro qq7 qq25 0 qq9 63 rfl rfl) (@And.left _ _ (@EmbedStd.estimates _ _ _ qq6 _ fee)) qq285 (Tropic.Mag.rootMark qq7 qq8) :); have qq287 := (Tropic.Mag.plus _ _ _ _ qq286 _ (@Tropic.Mag.plus qq7 qq25 qq8 _
       (@Tropic.Mag.weak qq7 qq25 qq8 qq8 qq4 _ (Tropic.spot_intro qq7 qq25 1 qq4 63 rfl rfl) qq18 _ (Tropic.spot_intro qq7 qq25 3 qq18 63 rfl rfl) (Classical.byContradiction qq252) (Tropic.Step.cmp_z _ _ _ _ qq163)
       (Tropic.Mag.rootMark qq7 qq8)) _ (@Tropic.Mag.weak qq7 qq25 qq8 qq8 qq18 _ (Tropic.spot_intro qq7 qq25 3 qq18 63 rfl rfl) _ _ qq104 (Tropic.Step.promo_cmp _ _ _ _ qq284) qq253 (Tropic.Mag.rootMark qq7 qq8))) :);
       have qq288 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq25 0 qq9 63 rfl rfl) _ _ (Tropic.spot_intro qq7 qq25 1 qq4 63 rfl rfl) qq163 (Tropic.Step.cmp_z _ _ _ _ qq48) _ qq287 (@Tropic.checked qq7 qq25 _ 63 rfl rfl) :);
       (Tropic.Mag.finish _ _ qq288 :) :); have qq293 := (fun (qq290 : Tropic.Promo qq7 false qq18 (EmbedStd.up qqi1)) => have qq291 := (Tropic.Step.cmp_link _ qq8 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq290) qq253 :);
       have qq292 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq111 _ _ (Tropic.spot_intro qq7 qq25 1 qq4 63 rfl rfl) qq211 qq291 _ (@Tropic.Mag.plus qq7 qq25 qq8 _ (@Tropic.Mag.weak qq7 qq25 qq8 qq8 qq4 _
       (Tropic.spot_intro qq7 qq25 1 qq4 63 rfl rfl) qq18 _ (Tropic.spot_intro qq7 qq25 3 qq18 63 rfl rfl) (Classical.byContradiction qq252) (Tropic.Step.cmp_z _ _ _ _ qq163) (Tropic.Mag.rootMark qq7 qq8)) _
       (@Tropic.Mag.weak qq7 qq25 qq8 qq8 qq18 _ (Tropic.spot_intro qq7 qq25 3 qq18 63 rfl rfl) _ _ qq111 (Tropic.Step.promo_cmp _ _ _ _ qq290) qq253 (Tropic.Mag.rootMark qq7 qq8))) (@Tropic.checked qq7 qq25 _ 63 rfl rfl) :);
       (Tropic.Mag.finish _ _ qq292 :) :); have qq294 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 12))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq104 qq289) (Tropic.Pack.spot (Nat.pow 63 13))
       (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq111 qq293) :); have qq300 := (fun (qq295 : Tropic.Promo qq7 false qq18 qq20) => have qq296 := (Tropic.Step.cmp_link _ qq8 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq295) qq253 :);
       have qq297 := (Tropic.Mag.strong _ _ qq8 _ _ _ (Tropic.spot_intro qq7 qq25 14 qq20 63 rfl rfl) _ _ (Tropic.spot_intro qq7 qq25 0 qq9 63 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) p) qq296 :); have qq298 := (Tropic.Mag.plus _ _ _ _ qq297 _
       (@Tropic.Mag.plus qq7 qq25 qq8 _ (@Tropic.Mag.weak qq7 qq25 qq8 qq8 qq4 _ (Tropic.spot_intro qq7 qq25 1 qq4 63 rfl rfl) qq18 _ (Tropic.spot_intro qq7 qq25 3 qq18 63 rfl rfl) (Classical.byContradiction qq252)
       (Tropic.Step.cmp_z _ _ _ _ qq163) (Tropic.Mag.rootMark qq7 qq8)) _ (@Tropic.Mag.weak qq7 qq25 qq8 qq8 qq18 _ (Tropic.spot_intro qq7 qq25 3 qq18 63 rfl rfl) qq20 _ (Tropic.spot_intro qq7 qq25 14 qq20 63 rfl rfl)
       (Tropic.Step.promo_cmp _ _ _ _ qq295) qq253 (Tropic.Mag.rootMark qq7 qq8))) :); have qq299 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq25 0 qq9 63 rfl rfl) _ _ (Tropic.spot_intro qq7 qq25 1 qq4 63 rfl rfl) qq163
       (Tropic.Step.cmp_z _ _ _ _ qq48) _ qq298 (@Tropic.checked qq7 qq25 _ 63 rfl rfl) :); (Tropic.Mag.finish _ _ qq299 :) :); have qq301 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq7 qq25 14 qq20 63 rfl rfl) qq300 :);
       have qq307 := (fun (qq302 : Tropic.Promo qq7 false qq18 (EmbedStd.up qqi2)) => have qq303 := (Tropic.Step.cmp_link _ qq8 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq302) qq253 :); have qq304 := (Tropic.Mag.weak _ _ _ qq8 _ _ qq126 _ _
       (Tropic.spot_intro qq7 qq25 0 qq9 63 rfl rfl) (@And.left _ _ (@EmbedStd.estimates _ _ _ qq6 _ qqi2)) qq303 (Tropic.Mag.rootMark qq7 qq8) :); have qq305 := (Tropic.Mag.plus _ _ _ _ qq304 _ (@Tropic.Mag.plus qq7 qq25 qq8 _
       (@Tropic.Mag.weak qq7 qq25 qq8 qq8 qq4 _ (Tropic.spot_intro qq7 qq25 1 qq4 63 rfl rfl) qq18 _ (Tropic.spot_intro qq7 qq25 3 qq18 63 rfl rfl) (Classical.byContradiction qq252) (Tropic.Step.cmp_z _ _ _ _ qq163)
       (Tropic.Mag.rootMark qq7 qq8)) _ (@Tropic.Mag.weak qq7 qq25 qq8 qq8 qq18 _ (Tropic.spot_intro qq7 qq25 3 qq18 63 rfl rfl) _ _ qq126 (Tropic.Step.promo_cmp _ _ _ _ qq302) qq253 (Tropic.Mag.rootMark qq7 qq8))) :);
       have qq306 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq25 0 qq9 63 rfl rfl) _ _ (Tropic.spot_intro qq7 qq25 1 qq4 63 rfl rfl) qq163 (Tropic.Step.cmp_z _ _ _ _ qq48) _ qq305 (@Tropic.checked qq7 qq25 _ 63 rfl rfl) :);
       (Tropic.Mag.finish _ _ qq306 :) :); have qq308 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 14)) qq301 (Tropic.Pack.spot (Nat.pow 63 15)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq126 qq307) :);
       have qq310 := (Tropic.Step.of_zero _ qq24 true (Tropic.Op.maxComp qq7 qq15 qq21 qq253) :); have qq311 := (Tropic.Lin.ofGood qq7 qq25 true qq18 true qq24 (Tropic.Pack.spot (Nat.pow 63 32))
       (Tropic.spot_intro qq7 qq25 32 qq24 63 rfl rfl) qq310 :); have qq319 := (fun (qq316 : Tropic.Good qq7 true true qq18) => have qq317 := (Tropic.Step.sign_zero _ qq18 (Tropic.Op.maxX qq7 qq15 qq21) qq316 :);
       (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq252) (Tropic.Step.cmp_z _ _ _ _ qq163) qq317 :) :); have qq321 := (fun (qq164 : ¬Tropic.Promo qq7 false qq18 qq17) => have qq309 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
       (Tropic.spot_intro qq7 qq25 2 qq17 63 rfl rfl) qq164 :); have qq312 := (Tropic.Lin.plus qq7 qq25 true qq18 (Tropic.Pack.spot (Nat.pow 63 2)) qq309 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 32))) qq311 :);
       have qq315 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ qq294 _ qq308) _ (Tropic.Lin.plus _ _ _ _ _ qq312 _ qq314) :); (Tropic.Lin.finish qq7 qq25 true qq18 true (Tropic.Pack.spot (Nat.pow 63 3))
       (Tropic.spot_intro qq7 qq25 3 qq18 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 18))
       (Tropic.Pack.spot (Nat.pow 63 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 19)) (Tropic.Pack.spot (Nat.pow 63 18)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 10))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 14)) (Tropic.Pack.spot (Nat.pow 63 13))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 63 20))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 2)) (Tropic.Pack.spot (Nat.pow 63 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 21)))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 20)) (Tropic.Pack.spot (Nat.pow 63 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 22))))) (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 22)) (Tropic.Pack.spot (Nat.pow 63 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 24)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 4)) (Tropic.Pack.spot (Nat.pow 63 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 25)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 25))
       (Tropic.Pack.spot (Nat.pow 63 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 27)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 28)) (Tropic.Pack.spot (Nat.pow 63 27))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 63 24)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 3)) (Tropic.Pack.spot (Nat.pow 63 28))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 63 29))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 32)) (Tropic.Pack.spot (Nat.pow 63 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 29))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 30)) (Tropic.Pack.spot (Nat.pow 63 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 11)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 31))
       (Tropic.Pack.spot (Nat.pow 63 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 12))))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 4)))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 10)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 19)) (Tropic.Pack.spot
       (Nat.pow 63 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 12))) (Tropic.Pack.spot (Nat.pow 63 13))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 14))
       (Tropic.Pack.spot (Nat.pow 63 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 32)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 30)))
       (Tropic.Pack.spot (Nat.pow 63 31)))))) (Tropic.Lin.plus _ _ _ _ _ qq283 _ qq315) 0 (@Tropic.checked qq7 qq25 _ 63 rfl rfl) qq319 :) :); have qq322 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq321) :);
       have qq323 := (Tropic.Mag.strong _ _ qq8 _ _ _ (Tropic.spot_intro qq7 qq25 2 qq17 63 rfl rfl) _ _ (Tropic.spot_intro qq7 qq25 0 qq9 63 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) q) (Tropic.Step.cmp_link _ qq8 _ _ qq322 qq253) :);
       have qq324 := (Tropic.Mag.plus _ _ _ _ qq323 _ (@Tropic.Mag.plus qq7 qq25 qq8 _ (@Tropic.Mag.weak qq7 qq25 qq8 qq8 qq4 _ (Tropic.spot_intro qq7 qq25 1 qq4 63 rfl rfl) qq18 _ (Tropic.spot_intro qq7 qq25 3 qq18 63 rfl rfl)
       (Classical.byContradiction qq252) (Tropic.Step.cmp_z _ _ _ _ qq163) (Tropic.Mag.rootMark qq7 qq8)) _ (@Tropic.Mag.weak qq7 qq25 qq8 qq8 qq18 _ (Tropic.spot_intro qq7 qq25 3 qq18 63 rfl rfl) qq17 _
       (Tropic.spot_intro qq7 qq25 2 qq17 63 rfl rfl) qq322 qq253 (Tropic.Mag.rootMark qq7 qq8))) :); have qq325 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 63 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 qq4 63 rfl rfl) qq163
       (Tropic.Step.cmp_z _ _ _ _ qq48) _ qq324 (@Tropic.checked qq7 qq25 _ 63 rfl rfl) :); (Tropic.Mag.finish _ _ qq325 :)
     exact Classical.byContradiction qq326)
  rw [← s.cold.cut_image z.cold,← s.cold.cut_preimage z.cold,
    ← s.cold.cut_inf, ← z.cold.cut_sup]
  exact ⟨_,_,⟨_,rfl,has_sts bd.1⟩,⟨_,rfl,has_sts bd.2⟩,
    (((p.add q).add (HasSt.ofReal G reb)).le
      (((has_sts bd.1).add (has_sts bd.2)).add (HasSt.ofReal G fee))).mpr le⟩


set_option maxHeartbeats 4000000 in
theorem grade [R.Graded] (f : X ⟶ₕ Y) (u v) {r : ℝ} (h : a.pole b f ≤ₐ[2] G.ofReal r) :
    s.deg u + z.deg v ≤
      s.deg (u ⊓ (s.cold.map z.cold f).comap v) +
        z.deg ((s.cold.map z.cold f).map u ⊔ v) + ↑r := by
  simpa using s.two z f u v 0 r (fun {U T} _ _ _ _ => by
    rw [St.cast_zero, add_zero]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _ qi2 _ _ _ _
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q3 := Curve.Bundle.d a U + Curve.Bundle.d b T
     let q4 := Curve.Bundle.d a (Hom.stop f U T) + Curve.Bundle.d b (Hom.pass f U T)
     let q5 := q4 + Scale.ofReal G r
     have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
     let q9 := q3 - q5
     let q10 := @max (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val q9) (@Scale.R.val G 0)
     let q11 := Tropic.Step.zero q8
     let q12 := Tropic.Op.sub q8 q10 q11
     let q13 := Scale.R.val (Curve.Bundle.d a (Hom.stop f U T)) + Scale.R.val (Curve.Bundle.d b (Hom.pass f U T))
     let q14 := Curve.Bundle.pole a b f
     let q15 := max (Scale.R.val (Curve.Bundle.d a U) + Scale.R.val (Curve.Bundle.d b T) - (q13 + Scale.R.val q14)) 0
     let q16 := Tropic.Step.cost q8 2
     let q17 := Tropic.Step.one q8
     let q18 := Scale.R.val q3 - Scale.R.val q5
     let q19 := Scale.R.val q4 + Scale.R.val (Scale.ofReal G r)
     let q20 := Tropic.Op.sub q8 q10 q18
     let q21 := Scale.R.val q14 - Scale.R.val (Scale.ofReal G r)
     let q22 := @max (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (q14 - Scale.ofReal G r)) (@Scale.R.val G 0)
     let q23 : (Tropic.Basis q8) := { base := 31, env := Tropic.fork q8 9 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q16) fun h => q17) (Tropic.fork q8 2 (fun h => 2) (Tropic.fork q8 3 (fun h => q15) fun h => q10)))
                                        (Tropic.fork q8 6 (Tropic.fork q8 5 (fun h => q18) fun h => q12) (Tropic.fork q8 7 (fun h => q13) (Tropic.fork q8 8 (fun h => std r) fun h => q19)))) (Tropic.fork q8 14 (Tropic.fork q8 11
       (Tropic.fork q8 10 (fun h => Scale.R.val (Curve.Bundle.d a U) + Scale.R.val (Curve.Bundle.d b T)) fun h => q20) (Tropic.fork q8 12 (fun h => q11) (Tropic.fork q8 13 (fun h => q21) fun h => Scale.R.val q14))) (Tropic.fork q8 16
       (Tropic.fork q8 15 (fun h => q13 + Scale.R.val q14) fun h => Scale.R.val (Curve.Bundle.d a U) + Scale.R.val (Curve.Bundle.d b T) - (q13 + Scale.R.val q14)) (Tropic.fork q8 17 (fun h => Tropic.Op.sub q8 q15 (Scale.R.val
       (Curve.Bundle.d a U) + Scale.R.val (Curve.Bundle.d b T) - (q13 + Scale.R.val q14))) (Tropic.fork q8 18 (fun h => Tropic.Op.sub q8 q22 q21) fun h => q22)))) }
     have q24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q23 7 q13 31 rfl rfl) _ _ (Tropic.spot_intro q8 q23 8 (std r) 31 rfl rfl) _ _ (Tropic.spot_intro q8 q23 9 q19 31 rfl rfl) (@Eq.refl (Hy ℝ) q19)
     have q25 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q8 q23 q18 _ (@Tropic.spot_intro q8 q23 5 q18 31 rfl rfl) q19 _ (Tropic.spot_intro q8 q23 9 q19 31 rfl rfl) _ _ (@Tropic.spot_intro q8 q23 10 _ 31 rfl rfl)
       (@Tropic.Op.subRow q8 _ q19))
     have q26 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q24) _ q25
     have q27 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q23 11 q20 31 rfl rfl) _ _ (Tropic.spot_intro q8 q23 5 q18 31 rfl rfl) _ _ (Tropic.spot_intro q8 q23 4 q10 31 rfl rfl) (Tropic.Op.subRow q8 q10 q18)
     have q28 := Tropic.Lin.rzPlus _ _ _ q27 _ (@Tropic.Lin.rzNeg q8 q23 _ (@Tropic.Lin.radd q8 q23 q12 _ (@Tropic.spot_intro q8 q23 6 q12 31 rfl rfl) q11 _ (@Tropic.spot_intro q8 q23 12 q11 31 rfl rfl) q10 _
       (Tropic.spot_intro q8 q23 4 q10 31 rfl rfl) (@Tropic.Op.subRow q8 q10 q11)))
     have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q23 _ _ (@Tropic.spot_intro q8 q23 16 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q8 q23 15 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q8 q23 10 _ 31 rfl rfl) (@Tropic.Op.subRow q8 _ _)) _
       (@Tropic.Lin.rzNeg q8 q23 _ (@Tropic.Lin.radd q8 q23 _ _ (@Tropic.spot_intro q8 q23 17 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q8 q23 16 _ 31 rfl rfl) q15 _ (@Tropic.spot_intro q8 q23 3 q15 31 rfl rfl) (@Tropic.Op.subRow q8 q15 _)))
     have q30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q8 q23 _ (@Tropic.Lin.radd q8 q23 q21 _ (@Tropic.spot_intro q8 q23 13 q21 31 rfl rfl) _ _ (Tropic.spot_intro q8 q23 8 (std r) 31 rfl rfl) _ _
       (@Tropic.spot_intro q8 q23 14 _ 31 rfl rfl) (@Tropic.Op.subRow q8 _ _)) _ (@Tropic.Lin.radd q8 q23 q13 _ (Tropic.spot_intro q8 q23 7 q13 31 rfl rfl) _ _ (@Tropic.spot_intro q8 q23 14 _ 31 rfl rfl) _ _
       (@Tropic.spot_intro q8 q23 15 _ 31 rfl rfl) rfl)) _ q29
     have q31 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q26 _ q28) _ q30
     have q32 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q11)
     have q33 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q8 q23 12 q11 31 rfl rfl) q32
     have q35 := Tropic.Lin.ofZero _ _ false q10 _ (@Tropic.Lin.rzNeg q8 q23 _ (@Tropic.Lin.radd q8 q23 q12 _ (@Tropic.spot_intro q8 q23 6 q12 31 rfl rfl) q11 _ (Tropic.spot_intro q8 q23 12 q11 31 rfl rfl) q10 _
       (Tropic.spot_intro q8 q23 4 q10 31 rfl rfl) (@Tropic.Op.subRow q8 q10 q11)))
     have q36 := Tropic.Lin.ofGood _ _ false q10 false _ _ (Tropic.spot_intro q8 q23 12 q11 31 rfl rfl) rfl
     have q42 := @Curve.Bundle.grade _ _ _ _ _ _ _ X Y X' Y' a b qi1 qi2 f U T (Roof.fast t)
     have q43 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v t.h) q17 q15) (@Iff.refl _) q42
     have q54 := fun (q52 : Tropic.Cmp q8 2 q17 q22) => Iff.mp (@Iff.refl _) h (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q52)
     have q56 := Tropic.Lin.ofZero _ _ true q21 _ (@Tropic.Lin.rzNeg q8 q23 _ (@Tropic.Lin.radd q8 q23 _ _ (@Tropic.spot_intro q8 q23 18 _ 31 rfl rfl) q21 _ (Tropic.spot_intro q8 q23 13 q21 31 rfl rfl) q22 _
       (Tropic.spot_intro q8 q23 19 q22 31 rfl rfl) (@Tropic.Op.subRow q8 q22 q21)))
     have q58 := Tropic.Lin.ofGood _ _ true q21 false _ _ (@Tropic.spot_intro q8 q23 18 _ 31 rfl rfl) (Tropic.Op.maxX q8 q21 q11)
     let q66 := Tropic.Step.two q8
     have q81 := Tropic.Lin.ofZero _ _ false q18 _ (@Tropic.Lin.rzPlus q8 q23 _ (@Tropic.Lin.rzNeg q8 q23 _ q27) _ (@Tropic.Lin.radd q8 q23 q12 _ (Tropic.spot_intro q8 q23 6 q12 31 rfl rfl) q11 _
       (Tropic.spot_intro q8 q23 12 q11 31 rfl rfl) q10 _ (Tropic.spot_intro q8 q23 4 q10 31 rfl rfl) (@Tropic.Op.subRow q8 q10 q11)))
     have q82 := Tropic.Lin.ofGood _ _ false q18 true _ _ (Tropic.spot_intro q8 q23 12 q11 31 rfl rfl) rfl
     have q83 := Tropic.Lin.plus _ _ _ _ _ q81 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))) q82
     have q100 := Tropic.Lin.ofGood _ _ true q12 false _ _ (@Tropic.spot_intro q8 q23 17 _ 31 rfl rfl) (@Tropic.Op.maxX q8 _ q11)
     have q112 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q23 1 q17 31 rfl rfl)
     have q113 := Tropic.Mag.ofUnit _ _ (Scale.v t.h) _ (Tropic.Mag.negUnit _ _ _ q112)
     have q117 := fun (q115 : Tropic.Good q8 false false q16) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q115)
     have q127 := Tropic.Lin.ofZero _ _ true 2 _ (@Tropic.Lin.rzNeg q8 q23 _ (@Tropic.Lin.rscale q8 q23 _ _ (Tropic.spot_intro q8 q23 2 2 31 rfl rfl) q17 _ (Tropic.spot_intro q8 q23 1 q17 31 rfl rfl) 1 2 (@Tropic.Op.castRow q8 2)))
     have q130 := Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q8 2)
     have q132 := fun (q126 : ¬Tropic.Cmp q8 q66 2 q17) => have q128 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q23 1 q17 31 rfl rfl) q126 :); have q129 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 31 1))) q128 2 :); (Tropic.Lin.finish q8 q23 true 2 true (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.spot_intro q8 q23 2 2 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                      (Nat.pow 31 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 1)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1))) 2))
                                      (Tropic.Lin.plus _ _ _ _ _ q127 _ q129) 0 (@Tropic.checked q8 q23 _ 31 rfl rfl) q130 :)
     have q135 := fun (q133 : Tropic.Good q8 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q8 2) (Tropic.Step.of_zero _ _ true q133)
     have q136 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q23 2 2 31 rfl rfl) _ _ (Tropic.spot_intro q8 q23 1 q17 31 rfl rfl) (Classical.byContradiction q132) q135 (Tropic.Mag.twoMark q8 (Scale.v t.h))
     have q141 := Tropic.checked q8 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 31 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 31 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))))))) 31 rfl rfl
     have q143 := fun (q1 : ¬AlmostLE 2 q3 q5) => have q40 := (fun (q39 : ¬Grow 2 1 (max q9 0)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q39) :); have q41 := (@Iff.mp _ (Tropic.Cmp q8 2 q17 q10) (@RTrop.grow G _ _ _)
       (Classical.byContradiction q40) :); have q44 := (Tropic.Step.cmp_link q8 2 q17 q10 q41 (Tropic.Step.cmp_z _ _ _ _ q43) :); have q46 := (fun (q34 : ¬Tropic.Good q8 false false q20) =>
       have q37 := (Tropic.Lin.ofGood _ _ false q10 false _ _ (Tropic.spot_intro q8 q23 6 q12 31 rfl rfl) (Tropic.Op.maxComp q8 q18 q11 q34) :); have q38 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 12)) q36 (Tropic.Pack.spot
       (Nat.pow 31 6)) q37 :); (Tropic.Lin.finish q8 q23 false q10 false (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.spot_intro q8 q23 4 q10 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 31 6)) (Tropic.Pack.spot (Nat.pow 31 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.spot (Nat.pow 31 6))))
       (Tropic.Lin.plus _ _ _ _ _ q35 _ q38) 0 (@Tropic.checked q8 q23 _ 31 rfl rfl) q44 :) :); have q47 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q46) :); have q48 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _
       (Tropic.spot_intro q8 q23 11 q20 31 rfl rfl) q47 :); have q49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 12)) q33 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11))) q48 :); have q50 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.ofZero _ _ true q12 _ q31) _ q49 :); have q65 := (fun (q63 : Tropic.Good q8 false false q12) => Tropic.Lin.finish q8 q23 false q10 false (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.spot_intro q8 q23 4 q10 31 rfl rfl)
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.Pack.spot (Nat.pow 31 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))) (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 31 12)) (Tropic.Pack.spot (Nat.pow 31 6)))) (@Tropic.Lin.plus q8 q23 _ q10 _ q35 _ (@Tropic.Lin.plus q8 q23 _ q10 _ q36 _ (@Tropic.Lin.ofGood q8 q23 _ q10 _ q12 _ (Tropic.spot_intro q8 q23 6 q12 31 rfl rfl) q63))) 0
       (@Tropic.checked q8 q23 _ 31 rfl rfl) q44 :); have q68 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q23 1 q17 31 rfl rfl) _ _ (Tropic.spot_intro q8 q23 4 q10 31 rfl rfl) q41 (Tropic.Step.cmp_z _ _ _ _ q43)
       (Tropic.Mag.rootMark q8 2) :); have q73 := (fun (q71 : Tropic.Cmp q8 q66 q10 q20) => Tropic.Step.cmp_link _ _ _ _ q71 q44 (Classical.byContradiction q46) :); have q74 := (Tropic.Lin.ofSmall _ _ false _ false _ _
       (Tropic.spot_intro q8 q23 11 q20 31 rfl rfl) q73 :); have q78 := (fun (q69 : ¬Tropic.Cmp q8 q66 q10 q18) => have q70 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q23 5 q18 31 rfl rfl) q69 :);
       have q75 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 5)) q70 (Tropic.Pack.spot (Nat.pow 31 11)) q74 :); have q76 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q23 _ q10 _
       (@Tropic.Lin.rzNeg q8 q23 _ q27)) _ q75 :); (Tropic.Lin.finish q8 q23 false q10 false (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.spot_intro q8 q23 4 q10 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.spot
       (Nat.pow 31 11)))) q76 0 (@Tropic.checked q8 q23 _ 31 rfl rfl) q44 :) :); have q79 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q23 4 q10 31 rfl rfl) _ _ (Tropic.spot_intro q8 q23 5 q18 31 rfl rfl)
       (Classical.byContradiction q78) q44 (Tropic.Mag.twoMark q8 2) :); have q85 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q78) q44 :); have q87 := (fun (q84 : Tropic.Cmp q8 q66 q18 q20) =>
       Tropic.Step.cmp_link _ _ _ _ q84 q85 (Classical.byContradiction q46) :); have q88 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q23 11 q20 31 rfl rfl) q87 :); have q92 := (fun
       (q80 : ¬Tropic.Cmp q8 q66 q18 q12) => have q89 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q8 q23 6 q12 31 rfl rfl) q80 :); have q90 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 11)) q88
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))) q89 :); (Tropic.Lin.finish q8 q23 false q18 true (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.spot_intro q8 q23 5 q18 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 31 6)) (Tropic.Pack.spot (Nat.pow 31 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 31 6))))) (Tropic.Lin.plus _ _ _ _ _ q83 _ q90) 0 (@Tropic.checked q8 q23 _ 31 rfl rfl) q85 :) :); have q93 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q23 5 q18 31 rfl rfl) _ _
       (Tropic.spot_intro q8 q23 6 q12 31 rfl rfl) (Classical.byContradiction q92) q85 (Tropic.Mag.twoMark q8 2) :); have q97 := (fun (q51 : Tropic.Promo q8 true q12 q21) => have q61 := (fun (q55 : ¬Tropic.Promo q8 true q21 q22) =>
       have q57 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q23 19 q22 31 rfl rfl) q55 :); have q59 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 19))) q57 (Tropic.Pack.spot
       (Nat.pow 31 18)) q58 :); (Tropic.Lin.finish q8 q23 true q21 true (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.spot_intro q8 q23 13 q21 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 31 18)) (Tropic.Pack.spot (Nat.pow 31 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 19))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 19))) (Tropic.Pack.spot
       (Nat.pow 31 18)))) (Tropic.Lin.plus _ _ _ _ _ q56 _ q59) 0 (@Tropic.checked q8 q23 _ 31 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q51) :) :); have q62 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q61) :);
       have q67 := (Tropic.Step.cmp_link _ q66 _ _ (Tropic.Step.promo_cmp _ _ _ _ q51) q65 :); have q94 := (Tropic.Mag.plus _ _ _ _ q93 _ (@Tropic.Mag.plus q8 q23 _ _ (@Tropic.Mag.weak q8 q23 _ q66 q12 _
       (Tropic.spot_intro q8 q23 6 q12 31 rfl rfl) q21 _ (Tropic.spot_intro q8 q23 13 q21 31 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q51) q65 (Tropic.Mag.twoMark q8 2)) _ (@Tropic.Mag.weak q8 q23 _ q66 q21 _
       (Tropic.spot_intro q8 q23 13 q21 31 rfl rfl) q22 _ (Tropic.spot_intro q8 q23 19 q22 31 rfl rfl) q62 q67 (Tropic.Mag.twoMark q8 2))) :); have q95 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q68 _ q79) _ q94 :);
       have q96 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q23 19 q22 31 rfl rfl) _ _ (Tropic.spot_intro q8 q23 1 q17 31 rfl rfl) q54 (Tropic.Step.cmp_link _ q66 _ _ q62 q67) _ q95 (@Tropic.checked q8 q23 _ 31 rfl rfl) :);
       (Tropic.Mag.finish _ _ q96 :) :); have q98 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q23 13 q21 31 rfl rfl) q97 :); have q108 := (fun (q103 : Tropic.Good q8 true true q12) =>
       have q104 := (Tropic.Step.sign_zero _ q12 (Tropic.Op.maxY q8 q18 q11) q103 :); have q105 := (Tropic.Lin.ofGood _ _ false q10 false _ _ (Tropic.spot_intro q8 q23 6 q12 31 rfl rfl) q104 :); have q106 := (Tropic.Lin.plus _ _ _ _
       (Tropic.Pack.spot (Nat.pow 31 12)) q36 (Tropic.Pack.spot (Nat.pow 31 6)) q105 :); (Tropic.Lin.finish q8 q23 false q10 false (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.spot_intro q8 q23 4 q10 31 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.Pack.spot (Nat.pow 31 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 12))
       (Tropic.Pack.spot (Nat.pow 31 6)))) (Tropic.Lin.plus _ _ _ _ _ q35 _ q106) 0 (@Tropic.checked q8 q23 _ 31 rfl rfl) q44 :) :); have q110 := (fun (q6 : ¬Tropic.Promo q8 true q12 q15) => have q99 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
       (Tropic.spot_intro q8 q23 3 q15 31 rfl rfl) q6 :); have q101 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))) q99 (Tropic.Pack.spot (Nat.pow 31 17)) q100 :); have q102 := (Tropic.Lin.plus _ _ _ _
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13))) q98 _ q101 :); (Tropic.Lin.finish q8 q23 true q12 true (Tropic.Pack.spot (Nat.pow 31 6)) (@Tropic.spot_intro q8 _ 6 q12 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9)))))
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.spot (Nat.pow 31 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.Pack.spot
       (Nat.pow 31 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.Pack.spot (Nat.pow 31 8)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.spot (Nat.pow 31 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15)))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 16)) (Tropic.Pack.spot (Nat.pow 31 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 31 17)) (Tropic.Pack.spot (Nat.pow 31 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 31 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Pack.spot (Nat.pow 31 17)))))
       (Tropic.Lin.plus _ _ _ _ _ q50 _ q102) 0 (@Tropic.checked q8 q23 _ 31 rfl rfl) q108 :) :); have q111 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q110) :); have q121 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q8 q23 4 q10 31 rfl rfl) _ _ (Tropic.spot_intro q8 q23 5 q18 31 rfl rfl) (Classical.byContradiction q78) q44 (Tropic.Mag.twoMark q8 (Scale.v t.h)) :); have q124 := (fun (q114 : Tropic.Cmp q8 q66 q16 q17) =>
       have q118 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q23 0 q16 31 rfl rfl) _ _ (Tropic.spot_intro q8 q23 1 q17 31 rfl rfl) q114 q117 (Tropic.Mag.twoMark q8 (Scale.v t.h)) :); have q119 := (Tropic.Mag.forceMark _ _ _ _ _
       (Tropic.spot_intro q8 q23 0 q16 31 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q113 _ q118) (@Tropic.checked q8 q23 _ 31 rfl rfl) :); have q120 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q23 1 q17 31 rfl rfl) _ _
       (Tropic.spot_intro q8 q23 4 q10 31 rfl rfl) q41 (Tropic.Step.cmp_z _ _ _ _ q43) q119 :); have q122 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q120 _ q121) _ (@Tropic.Mag.plus q8 q23 _ _ (@Tropic.Mag.weak q8 q23 _ q66 q18 _
       (Tropic.spot_intro q8 q23 5 q18 31 rfl rfl) q12 _ (Tropic.spot_intro q8 q23 6 q12 31 rfl rfl) (Classical.byContradiction q92) q85 (Tropic.Mag.twoMark q8 (Scale.v t.h))) _ (@Tropic.Mag.weak q8 q23 _ q66 q12 _
       (Tropic.spot_intro q8 q23 6 q12 31 rfl rfl) q15 _ (Tropic.spot_intro q8 q23 3 q15 31 rfl rfl) q111 q65 (Tropic.Mag.twoMark q8 (Scale.v t.h)))) :); have q123 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q8 q23 3 q15 31 rfl rfl) _ _ (Tropic.spot_intro q8 q23 1 q17 31 rfl rfl) q43 (Tropic.Step.cmp_link _ q66 _ _ q111 q65) _ q122 (@Tropic.checked q8 q23 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q123 :) :);
       have q125 := (Tropic.Mag.weak _ _ _ q66 _ _ (Tropic.spot_intro q8 q23 0 q16 31 rfl rfl) _ _ (Tropic.spot_intro q8 q23 2 2 31 rfl rfl) (Tropic.Step.cost_ub _ _ q124) q117 (Tropic.Mag.twoMark q8 (Scale.v t.h)) :);
       have q137 := (Tropic.Mag.plus _ _ _ _ q113 _ (Tropic.Mag.plus _ _ _ _ q125 _ q136) :); have q138 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q23 0 q16 31 rfl rfl) _ q137 (@Tropic.checked q8 q23 _ 31 rfl rfl) :);
       have q139 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q23 1 q17 31 rfl rfl) _ _ (Tropic.spot_intro q8 q23 4 q10 31 rfl rfl) q41 (Tropic.Step.cmp_z _ _ _ _ q43) q138 :); have q140 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.plus _ _ _ _ q139 _ q121) _ (@Tropic.Mag.plus q8 q23 _ _ (@Tropic.Mag.weak q8 q23 _ q66 q18 _ (Tropic.spot_intro q8 q23 5 q18 31 rfl rfl) q12 _ (Tropic.spot_intro q8 q23 6 q12 31 rfl rfl)
       (Classical.byContradiction q92) q85 (Tropic.Mag.twoMark q8 (Scale.v t.h))) _ (@Tropic.Mag.weak q8 q23 _ q66 q12 _ (Tropic.spot_intro q8 q23 6 q12 31 rfl rfl) q15 _ (Tropic.spot_intro q8 q23 3 q15 31 rfl rfl) q111 q65
       (Tropic.Mag.twoMark q8 (Scale.v t.h)))) :); have q142 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q23 3 q15 31 rfl rfl) _ _ (Tropic.spot_intro q8 q23 1 q17 31 rfl rfl) q43
       (Tropic.Step.cmp_link _ q66 _ _ q111 q65) _ q140 q141 :); (Tropic.Mag.finish _ _ q142 :)
     exact Classical.byContradiction q143))

end OAI.NumberTheory.ShaFiniteness.RCPortal.Deck.Seed
