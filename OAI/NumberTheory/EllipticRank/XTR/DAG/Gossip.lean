-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.DAG.Mean
public import OAI.NumberTheory.EllipticRank.XTR.DAG.Consensus

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096
variable {G H D : Scale} {κ : HX.Sig G} {C : HX G κ} {κ₂ : HX.Sig H} {E : HX H κ₂}
variable {V : E.Obj} {O : C.Obj} (v : Vertical D V O)

/-- Midpoint iteration in the bounded cube, to any precision. -/
def Gossip (O : C.Obj) : Prop :=
  ∀ {n}, n ≤ iterCap → ∀ {I : NSA.Obj.{0}} [Testable I]
    (a b : ℕˢ → I → I), Legal a → Legal b →
  ∀ {X : I → O.Flag}, Legal X → (∀ i, (X i).Within 0 1) →
  ∀ {ε : G.R}, 0 < ε →
  ∃ Y : ℕˢ → I → O.Flag, Legal Y ∧ (∀ t i, (Y t i).Within 0 1) ∧
    Y 0 = X ∧ ∀ t < n, ∀ i, (Y (t+1) i).d ((Y t (a t i)).mid (Y t (b t i))) ≤ ε

private theorem mesh {ε r : G.R} (p : 0 < ε) (nn : 0 ≤ r) :
    ∃ m : ℤˢ, FitsZ G m ∧ (1 : ℝˢ) ≤ m ∧
      G.res (m:ℝˢ)⁻¹ * r ≤ ε := by
  let x := 1 + r/ε
  let m := hceil x.val
  have a : 1 ≤ x.val := by
    have : 1 ≤ x := by unfold x; exact le_add_of_nonneg_right (by positivity)
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
     let q4 := Tropic.Step.one q3
     have q5 := @Iff.mpr (1 ≤ Scale.R.val x) (Tropic.Good q3 true true (Tropic.Op.sub q3 q4 (Scale.R.val x))) (Tropic.Op.leSub q3 q4 (Scale.R.val x)) (@Iff.mp _ _ (Tropic.Op.leSub q3 q4 (Scale.R.val x)) (@Iff.mp _ _ (@RTrop.le G _ x) this))
     exact Classical.byContradiction (fun (q1 : ¬1 ≤ Scale.R.val x) => q1 q5))
  have u := le_hceil x.val
  have t : (1:ℝˢ) ≤ m := a.trans u
  have mm : G.Mod m := by
    have : (m:ℝˢ) ≤ x.val+1 := by unfold m; (suffices q0 : ∀ (capture : ℝ), Int.cast ⌈capture⌉ ≤ capture + 1 from (by
                                                set_option backward.isDefEq.respectTransparency false in
                                                have q4 := @hintCast._proof_1 ℝ Real.instIntCast (hceil (Scale.R.val x))
                                                have q9 := @instAddHy._proof_1 ℝ Real.instAdd (Scale.R.val x) 1
                                                have q17 := fun (q1 : ShelfModel.Stage) => have q15 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 (Scale.R.val x) q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
                                                  (Scale.R.val x) _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (hceil._proof_1 (Scale.R.val x)) _ q5 :); have q7 := (Transfer.Prog.models_push _
                                                  (fun ρ => ℤ) (fixed ℤ) _ (hceil (Scale.R.val x)) _ (fun i => ⌈q2 i⌉) (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hintCast (hceil
                                                  (Scale.R.val x))) _ (fun i => Int.cast ⌈q2 i⌉) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q4 _ q7) :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _ q9 _
                                                  (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ q5 (@Transfer.tr_std q1 ℝ _)) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Scale.R.val x + 1) _ (fun i =>
                                                  q2 i + 1) q8 q10 :); have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q11 :); have q14 := (Transfer.finish _ _ q12 (fun (q13 : ShelfModel.Sample) => q0 (q2 q13)) :);
                                                  (Transfer.doneBase q1 _ q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q15 :)
                                                exact Transfer.doneClose _ _ q17); intro capture); exact (Int.ceil_lt_add_one _).le
    (set_option backward.isDefEq.respectTransparency false in
     let q2 : (Hy ℝ) := hintCast m
     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
     let q6 := Tropic.Step.one q5
     have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
     let q10 := Tropic.Op.sub q5 q6 q2
     let q11 : (Tropic.Basis q5) := { base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Scale.R.val x)) (Tropic.fork q5 3 (fun h => q10) (Tropic.fork q5 4 (fun h =>
       Scale.R.val x + 1) fun h => Tropic.Op.sub q5 q2 (Scale.R.val x + 1))) }
     have q12 := Tropic.spot_intro q5 q11 2 (Scale.R.val x) 13 rfl rfl
     have q13 := Tropic.spot_intro q5 q11 4 (Scale.R.val x + 1) 13 rfl rfl
     have q14 := Tropic.Lin.radd _ _ _ _ q12 _ _ (Tropic.spot_intro q5 q11 0 q6 13 rfl rfl) _ _ q13 (@Eq.refl (Hy ℝ) (Scale.R.val x + 1))
     have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q11 3 q10 13 rfl rfl) _ _ (Tropic.spot_intro q5 q11 1 q2 13 rfl rfl) _ _ (Tropic.spot_intro q5 q11 0 q6 13 rfl rfl) (Tropic.Op.subRow q5 q6 q2)
     have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q11 _ _ (@Tropic.spot_intro q5 q11 5 _ 13 rfl rfl) _ _ q13 q2 _ (@Tropic.spot_intro q5 q11 1 q2 13 rfl rfl) (@Tropic.Op.subRow q5 q2 _)) _ q15
     have q17 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzPlus _ _ _ q14 _ q16)
     have q18 := Tropic.spot_intro q5 q11 5 (Tropic.Op.sub q5 q2 (Scale.R.val x + 1)) 13 rfl rfl
     have q19 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 (Scale.R.val x + 1))) (Tropic.Op.leSub q5 q2 (Scale.R.val x + 1)) this
     let q23 := Tropic.Step.two q5
     have q42 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))))) 13 rfl rfl
     have q44 := fun (q1 : ¬Scale.Mod G q2) => have q26 := (fun (q24 : Tropic.Cmp q5 q23 q2 q6) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q5 q11 _ _ q6 _ (Tropic.spot_intro q5 q11 0 q6 13 rfl rfl) q2 _
       (Tropic.spot_intro q5 q11 1 q2 13 rfl rfl) q1 q8 _ (@Tropic.Mag.weak q5 q11 _ q23 q2 _ (Tropic.spot_intro q5 q11 1 q2 13 rfl rfl) q6 _ (Tropic.spot_intro q5 q11 0 q6 13 rfl rfl) q24 (@Tropic.Step.cmp_z q5 _ q2 q6 q1)
       (@Tropic.Mag.twoMark q5 _)) (@Tropic.checked q5 q11 _ 13 rfl rfl)) :); have q27 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q11 0 q6 13 rfl rfl) q26 :); have q32 := (fun (q22 : ¬Tropic.Cmp q5 q23 q2 q10) =>
       have q28 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q11 3 q10 13 rfl rfl) q22 :); have q29 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) q27 (Tropic.Pack.spot
       (Nat.pow 13 3)) q28 :); have q30 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q11 _ q2 _ (@Tropic.Lin.rzNeg q5 q11 _ q15)) _ q29 :); (Tropic.Lin.finish q5 q11 false q2 true (Tropic.Pack.spot (Nat.pow 13 1))
       (Tropic.spot_intro q5 q11 1 q2 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 13 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.spot (Nat.pow 13 3)))) q30 0 (@Tropic.checked q5 q11 _ 13 rfl rfl) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :) :);
       have q35 := (fun (q21 : Tropic.Good q5 true false q10) => have q33 := (Tropic.Step.sign_zero _ _ q21 (@Iff.mp _ _ (@Tropic.Op.leSub q5 q6 q2) t) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q32) (Tropic.Step.cmp_z q5
       (Scale.v G) q2 q6 q1) q33 :) :); have q37 := (fun (q9 : ¬Tropic.Promo q5 true q10 (Scale.R.val x)) => have q20 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))
       (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q12 q9) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q18 q19) :); (Tropic.Lin.finish q5 q11 true q10 false (Tropic.Pack.spot (Nat.pow 13 3))
       (@Tropic.spot_intro q5 _ 3 q10 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 13 5))))) (Tropic.Lin.plus _ _ _ _ _ q17 _ q20) 0 (@Tropic.checked q5 q11 _ 13 rfl rfl) q35 :) :); have q38 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q37) :); have q39 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q32) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :); have q40 := (Tropic.Mag.weak _ _ _ _ _ _ q12 _ _ (Tropic.spot_intro q5 q11 0 q6 13 rfl rfl) (@Scale.R.mod G x) (Tropic.Step.cmp_link _ q23 _ _ q38 q39)
       (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q41 := (Tropic.Mag.plus _ _ _ _ q40 _ (@Tropic.Mag.plus q5 q11 _ _ (@Tropic.Mag.weak q5 q11 _ q23 q2 _ (Tropic.spot_intro q5 q11 1 q2 13 rfl rfl) q10 _
       (Tropic.spot_intro q5 q11 3 q10 13 rfl rfl) (Classical.byContradiction q32) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q11 _ q23 q10 _
       (Tropic.spot_intro q5 q11 3 q10 13 rfl rfl) _ _ q12 q38 q39 (@Tropic.Mag.twoMark q5 _))) :); have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q11 0 q6 13 rfl rfl) _ _
       (Tropic.spot_intro q5 q11 1 q2 13 rfl rfl) q1 q8 _ q41 q42 :); (Tropic.Mag.finish _ _ q43 :)
     exact Classical.byContradiction q44)
  refine ⟨m,⟨by exact_mod_cast (zero_le_one.trans t),mm⟩,t,?_⟩
  have l : x ≤ G.res m := by unfold m at *; (set_option backward.isDefEq.respectTransparency false in
                                             let q2 := Scale.res G (hintCast (hceil (Scale.R.val x)))
                                             have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                             let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                             let q5 := Scale.R.val q2
                                             let q6 := Tropic.Op.sub q4 (Scale.R.val x) q5
                                             have q7 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h => Scale.R.val x)) (Tropic.fork q4 4 (Tropic.fork q4 3
                                               (fun h => Tropic.Op.sub q4 (Scale.R.val x) (hintCast (hceil (Scale.R.val x)))) fun h => hintCast (hceil (Scale.R.val x))) (Tropic.fork q4 5 (fun h => hintCast (hceil (Scale.R.val x)) - q5)
                                               fun h => Tropic.Step.one q4)) }) 0 q6 13 rfl rfl
                                             have q8 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h => Scale.R.val x)) (Tropic.fork q4 4 (Tropic.fork q4 3
                                               (fun h => Tropic.Op.sub q4 (Scale.R.val x) (hintCast (hceil (Scale.R.val x)))) fun h => hintCast (hceil (Scale.R.val x))) (Tropic.fork q4 5 (fun h => hintCast (hceil (Scale.R.val x)) - q5)
                                               fun h => Tropic.Step.one q4)) }) 1 q5 13 rfl rfl
                                             have q9 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h => Scale.R.val x)) (Tropic.fork q4 4 (Tropic.fork q4 3
                                               (fun h => Tropic.Op.sub q4 (Scale.R.val x) (hintCast (hceil (Scale.R.val x)))) fun h => hintCast (hceil (Scale.R.val x))) (Tropic.fork q4 5 (fun h => hintCast (hceil (Scale.R.val x)) - q5)
                                               fun h => Tropic.Step.one q4)) }) 2 (Scale.R.val x) 13 rfl rfl
                                             have q10 := Tropic.Lin.radd _ _ _ _ q7 _ _ q8 _ _ q9 (Tropic.Op.subRow q4 (Scale.R.val x) q5)
                                             have q11 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 3 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 4 _ 13 rfl rfl) _ _ q9 (@Tropic.Op.subRow q4 _ _)) _
                                               (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 5 _ 13 rfl rfl) q5 _ q8 _ _ (@Tropic.spot_intro q4 _ 4 _ 13 rfl rfl) (@Tropic.Op.subRow q4 _ q5))
                                             have q12 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q10) _ q11
                                             have q26 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) (Tropic.Step.one q4) (hintCast (hceil (Scale.R.val x)) - q5)) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) mm)
                                             have q31 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h => Scale.R.val x)) (Tropic.fork q4 4
                                               (Tropic.fork q4 3 (fun h => Tropic.Op.sub q4 (Scale.R.val x) (hintCast (hceil (Scale.R.val x)))) fun h => hintCast (hceil (Scale.R.val x))) (Tropic.fork q4 5 (fun h => hintCast (hceil
                                               (Scale.R.val x)) - q5) fun h => Tropic.Step.one q4)) }) 5 (hintCast (hceil (Scale.R.val x)) - q5) 13 rfl rfl
                                             have q32 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h => Scale.R.val x)) (Tropic.fork q4 4
                                               (Tropic.fork q4 3 (fun h => Tropic.Op.sub q4 (Scale.R.val x) (hintCast (hceil (Scale.R.val x)))) fun h => hintCast (hceil (Scale.R.val x))) (Tropic.fork q4 5 (fun h => hintCast (hceil
                                               (Scale.R.val x)) - q5) fun h => Tropic.Step.one q4)) }) 3 (Tropic.Op.sub q4 (Scale.R.val x) (hintCast (hceil (Scale.R.val x)))) 13 rfl rfl
                                             have q33 := Tropic.Op.leSub q4 (Scale.R.val x) (hintCast (hceil (Scale.R.val x)))
                                             have q34 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (Scale.R.val x) (hintCast (hceil (Scale.R.val x))))) q33 u
                                             have q41 := fun (q1 : ¬x ≤ q2) => have q16 := (fun (q14 : Tropic.Good q4 false false q6) => have q15 := (@Iff.mpr _ (Tropic.Good q4 true true q6) (Tropic.Op.leSub q4 (Scale.R.val x) q5)
                                               (Tropic.Step.of_zero _ _ true q14) :); (q1 (Iff.mpr (@RTrop.le G x q2) q15) :) :); have q22 := (fun (q19 : Scale.R.val x = q5) => have q20 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _
                                               (@Tropic.Op.eqSub q4 _ q5) q19) :); have q21 := (@Iff.mpr _ (Tropic.Good q4 true true q6) (Tropic.Op.leSub q4 (Scale.R.val x) q5) q20 :); (q1 (Iff.mpr (@RTrop.le G x q2) q21) :) :);
                                               have q23 := (Tropic.Op.impApp _ _ (@Scale.R.gap G x q2) (Iff.mpr (@Iff.refl _) q22) :); have q25 := (fun (q18 : ¬Tropic.Cmp q4 (Scale.v G) (Tropic.Step.one q4) q6) => @Iff.mp _ (¬¬Grow
                                               (Scale.v G) 1 (Scale.R.val x - q5)) (@Iff.refl _) q23 (@Iff.mpr _ _ (@Iff.refl _) q18) :); have q27 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 6 _ 13 rfl rfl) _ _ q7
                                               (Classical.byContradiction q25) (Tropic.Step.cmp_z _ _ _ _ q26) (Tropic.Mag.rootMark q4 (Scale.v G)) :); have q30 := (fun (q13 : Tropic.Promo q4 true q6 (hintCast (hceil
                                               (Scale.R.val x)) - q5)) => have q17 := (Tropic.Step.cmp_link _ (Tropic.Step.two q4) _ _ (@Tropic.Step.promo_cmp q4 q6 _ _ q13) q16 :); have q28 := (Tropic.Mag.plus _ _ _ _ q27 _
                                               (@Tropic.Mag.weak q4 _ _ _ q6 _ q7 _ _ (@Tropic.spot_intro q4 _ 5 _ 13 rfl rfl) (@Tropic.Step.promo_cmp q4 q6 _ _ q13) q16 (@Tropic.Mag.twoMark q4 _)) :);
                                               have q29 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 5 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 6 _ 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _
                                               (@Scale.res_approx G _) mm)) q17 _ q28 (@Tropic.checked q4 _ _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q29 :) :); have q35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 13 3))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q32 q34) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q31 q30) :);
                                               have q36 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q12) _ q35 :); have q39 := (fun (q37 : Tropic.Good q4 true true q6) => q1 (@Iff.mpr _ _ (@RTrop.le G x q2) (@Iff.mpr _ _
                                               (Tropic.Op.leSub q4 (Scale.R.val x) q5) q37)) :); (Tropic.Lin.finish q4 ({ base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h =>
                                                                                                                            Scale.R.val x)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => Tropic.Op.sub q4 (Scale.R.val x) (hintCast (hceil
                                                                                                    (Scale.R.val x)))) fun h => hintCast (hceil (Scale.R.val x))) (Tropic.fork q4 5 (fun h => hintCast (hceil (Scale.R.val x)) - q5) fun h =>
                                                                                                    Tropic.Step.one q4)) }) true q6 true (Tropic.Pack.spot (Nat.pow 13 0)) (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) (Tropic.Pack.plus
                                                                                                    (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1)))
                                                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                    (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                    (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))))
                                                                                                    (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) q36 0
                                                                                                    (@Tropic.checked q4 _ _ 13 rfl rfl) q39 :)
                                             exact Classical.byContradiction q41)
  have b : 0 < G.res m := by (set_option backward.isDefEq.respectTransparency false in
                              have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                              let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                              let q5 := Tropic.Step.one q4
                              have q6 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => hintCast m - Scale.R.val (Scale.res G (hintCast m))) fun h => q5) (Tropic.fork q4 2 (fun h =>
                                Tropic.Op.sub q4 q5 (hintCast m)) (Tropic.fork q4 3 (fun h => hintCast m) fun h => Scale.R.val (Scale.res G (hintCast m)))) }) 2 (Tropic.Op.sub q4 q5 (hintCast m)) 11 rfl rfl
                              have q7 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => hintCast m - Scale.R.val (Scale.res G (hintCast m))) fun h => q5) (Tropic.fork q4 2 (fun h =>
                                Tropic.Op.sub q4 q5 (hintCast m)) (Tropic.fork q4 3 (fun h => hintCast m) fun h => Scale.R.val (Scale.res G (hintCast m)))) }) 3 (hintCast m) 11 rfl rfl
                              have q8 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => hintCast m - Scale.R.val (Scale.res G (hintCast m))) fun h => q5) (Tropic.fork q4 2 (fun h =>
                                Tropic.Op.sub q4 q5 (hintCast m)) (Tropic.fork q4 3 (fun h => hintCast m) fun h => Scale.R.val (Scale.res G (hintCast m)))) }) 1 q5 11 rfl rfl
                              have q9 := Tropic.Lin.radd _ _ _ _ q6 _ _ q7 _ _ q8 (Tropic.Op.subRow q4 q5 (hintCast m))
                              have q10 := Tropic.Op.subRow q4 (hintCast m) (Scale.R.val (Scale.res G (hintCast m)))
                              have q11 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q4 _ 0 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 4 _ 11 rfl rfl) _ _ q7 q10
                              have q12 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzPlus _ _ _ q9 _ q11)
                              have q16 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => hintCast m - Scale.R.val (Scale.res G (hintCast m))) fun h => q5) (Tropic.fork q4 2 (fun h =>
                                Tropic.Op.sub q4 q5 (hintCast m)) (Tropic.fork q4 3 (fun h => hintCast m) fun h => Scale.R.val (Scale.res G (hintCast m)))) }) 4 (Scale.R.val (Scale.res G (hintCast m))) 11 rfl rfl
                              have q19 := @Iff.mp (@LE.le (NSA.Obj.El (fixed ℝ)) _ 1 (hintCast m)) (Tropic.Good q4 true true (Tropic.Op.sub q4 q5 (hintCast m))) (Tropic.Op.leSub q4 q5 (hintCast m)) t
                              have q20 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => hintCast m - Scale.R.val (Scale.res G (hintCast m))) fun h => q5) (Tropic.fork q4 2 (fun h =>
                                Tropic.Op.sub q4 q5 (hintCast m)) (Tropic.fork q4 3 (fun h => hintCast m) fun h => Scale.R.val (Scale.res G (hintCast m)))) }) 0 (hintCast m - Scale.R.val (Scale.res G (hintCast m))) 11 rfl rfl
                              have q25 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q5 (hintCast m - Scale.R.val (Scale.res G (hintCast m)))) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) mm)
                              have q28 := Tropic.checked q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => hintCast m - Scale.R.val (Scale.res G (hintCast m))) fun h => q5) (Tropic.fork q4 2 (fun h => Tropic.Op.sub q4 q5
                                (hintCast m)) (Tropic.fork q4 3 (fun h => hintCast m) fun h => Scale.R.val (Scale.res G (hintCast m)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap
                                (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) 11 rfl rfl
                              have q30 := fun (q1 : ¬0 < Scale.res G (hintCast m)) => have q15 := (fun (q13 : ¬Tropic.Good q4 true true (Scale.R.val (Scale.res G (hintCast m)))) => q1 (@Iff.mpr _ _ (@RTrop.lt G _ _) (@Iff.mpr _ _
                                (@Tropic.Op.ltNot q4 _ _) q13)) :); have q17 := (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q16 (Classical.byContradiction q15) :); have q18 := (Tropic.Lin.plus _ _ _ _ _ q12 (Tropic.Pack.swap (Tropic.Pack.spot
                                (Nat.pow 11 4))) q17 :); have q23 := (fun (q2 : ¬Tropic.Promo q4 true q5 (hintCast m - Scale.R.val (Scale.res G (hintCast m)))) => have q21 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                (Nat.pow 11 2))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q6 q19) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q20 q2) :); (Tropic.Lin.finish q4
                                ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => hintCast m - Scale.R.val (Scale.res G (hintCast m))) fun h => q5) (Tropic.fork q4 2 (fun h => Tropic.Op.sub q4 q5 (hintCast m))
                                (Tropic.fork q4 3 (fun h => hintCast m) fun h => Scale.R.val (Scale.res G (hintCast m)))) }) true q5 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q4 _ 1 q5 11 rfl rfl) (Tropic.Pack.plus
                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))
                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) (Tropic.Lin.plus _ _ _ _ _ q18 _ q21) 0
                                (@Tropic.checked q4 _ _ 11 rfl rfl) (Tropic.Step.pos_one q4) :) :); have q24 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q23) :); have q26 := (Tropic.Step.cmp_link _
                                (Tropic.Step.two q4) _ _ q24 (Tropic.Step.cmp_z _ _ _ _ q25) :); have q27 := (Tropic.Mag.weak _ _ _ (Tropic.Step.two q4) _ _ q8 _ _ q20 q24 (Tropic.Step.cmp_z _ _ _ _ q25) (Tropic.Mag.twoMark q4
                                (Scale.v G)) :); have q29 := (Tropic.Mag.forceOut _ _ _ _ _ _ q20 _ _ q8 q25 q26 _ q27 q28 :); (Tropic.Mag.finish _ _ q29 :)
                              exact Classical.byContradiction q30)
  rw [Scale.res_inv mm (by (set_option backward.isDefEq.respectTransparency false in
                            have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                            let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                            let q6 := Tropic.Step.one q5
                            have q9 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => hintCast m) (Tropic.fork q5 1 (fun h => q6) fun h => Tropic.Op.sub q5 q6 (hintCast m)) }) 0 (hintCast m) 7 rfl rfl
                            have q10 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => hintCast m) (Tropic.fork q5 1 (fun h => q6) fun h => Tropic.Op.sub q5 q6 (hintCast m)) }) 2 (Tropic.Op.sub q5 q6
                              (hintCast m)) 7 rfl rfl
                            have q11 := @Iff.mp (@LE.le (NSA.Obj.El (fixed ℝ)) _ 1 (hintCast m)) (Tropic.Good q5 true true (Tropic.Op.sub q5 q6 (hintCast m))) (Tropic.Op.leSub q5 q6 (hintCast m)) t
                            have q15 := fun (q8 : ¬Tropic.Promo q5 true q6 (hintCast m)) => have q12 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q9 q8) (Tropic.Pack.swap
                              (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q10 q11) :); have q13 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q6 _ (@Tropic.Lin.radd q5 _ _ _
                              (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 0 _ 7 rfl rfl) q6 _ (@Tropic.spot_intro q5 _ 1 q6 7 rfl rfl) (@Tropic.Op.subRow q5 q6 _))) _ q12 :);
                              (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q5 _ 1 q6 7 rfl rfl) _ q13 0 (@Tropic.checked q5 _ _ 7 rfl rfl) (Tropic.Step.pos_one q5) :)
                            have q16 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q15)
                            have q18 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => hintCast m) (Tropic.fork q5 1 (fun h => q6) fun h => Tropic.Op.sub q5 q6 (hintCast m)) }) 1 q6 7 rfl rfl
                            have q20 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => hintCast m) (Tropic.fork q5 1 (fun h => q6) fun h => Tropic.Op.sub q5 q6 (hintCast m)) }) (Tropic.Pack.plus (Tropic.Pack.plus
                              (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
                            have q22 := fun (q1 : ¬¬Scale.Tiny G (hintCast m)) => have q3 := (fun (q2 : ¬¬Grow (Scale.v G) 1 (hintCast m)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q2) :); have q7 := (@Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6
                              (hintCast m)) (Iff.refl (¬Grow (Scale.v G) 1 (hintCast m))) (Classical.byContradiction q3) :); have q17 := (Tropic.Step.cmp_link _ (Tropic.Step.two q5) _ _ q16 (Tropic.Step.cmp_z _ _ _ _ q7) :);
                              have q19 := (Tropic.Mag.weak _ _ _ (Tropic.Step.two q5) _ _ q18 _ _ q9 q16 (Tropic.Step.cmp_z _ _ _ _ q7) (Tropic.Mag.twoMark q5 (Scale.v G)) :);
                              have q21 := (Tropic.Mag.forceOut _ _ _ _ _ _ q9 _ _ q18 q7 q17 _ q19 q20 :); (Tropic.Mag.finish _ _ q21 :)
                            exact Classical.byContradiction q22)), inv_mul_le_iff₀ b]
  exact (div_le_iff₀ p).mp ((show r/ε ≤ x by unfold x; linarith).trans l)

private theorem scale_mid (X Y : O.Flag) {c : ℝˢ} (p : 0 < c) (mc : G.Mod c) :
    (X.mid Y).scale c mc = (X.scale c mc).mid (Y.scale c mc) := by
  rw [Flag.mid, Flag.mid, ← Flag.scale_add]
  apply HX.Obj.Flag.ext; intro
  rw [Flag.cut_scale p, Flag.cut_scale (by norm_num), Flag.cut_scale (by norm_num),
    Flag.cut_scale p]; ring_nf

include v in
theorem Vertical.gossip (coarse : ledgerD ≤ G) (idc : V.IDC iterCap) :
    Gossip O := by
  intro n nc I _ a b la lb X lx bx ε p
  have cast : 0 ≤ (n:ℝˢ) ∧ (n:ℝˢ) ≤ iterCap := ⟨by (suffices q0 : ∀ {x26 : ℕ}, @LE.le ℝ _ 0 (Nat.cast x26) from (by
                                                       set_option backward.isDefEq.respectTransparency false in
                                                       have q13 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1)
                                                         (@Transfer.tr_std q1 ℝ 0) :); have q11 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
                                                         (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q5 :); have q7 := (Transfer.Prog.models_push _
                                                         (fun ρ => ℝ) (fixed ℝ) _ (hnatCast n) _ (fun i => Nat.cast (q2 i)) q4 q6 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q7 :);
                                                         have q10 := (Transfer.finish _ _ q8 (fun (q9 : ShelfModel.Sample) => @q0 (q2 q9)) :); (Transfer.doneBase q1 _ q10 :) :);
                                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q11 :)
                                                       exact Transfer.doneClose _ _ q13); clear n nc; intro n); simp, by exact_mod_cast nc⟩
  have mn : G.Mod n := by (set_option backward.isDefEq.respectTransparency false in
                           let q2 : (Hy ℝ) := hnatCast n
                           have q3 := @Nat.le_of_ble_eq_true (Nat.succ 509999999) 510000000 rfl
                           have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                           let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                           let q6 := Tropic.Step.one q5
                           have q7 := @Iff.mp _ (¬Tropic.Cmp q5 (ScaleSeq.Q 509999999) (ScaleSeq.Q 510000000) q6) (@Iff.refl _) (ScaleSeq.Q_gap q3)
                           have q8 := Tropic.Step.cmp_link q5 (Scale.v ledgerD) (ScaleSeq.Q 510000000) q6 (@And.right _ _ (@ScaleSeq.QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q7)
                           let q10 := Tropic.Step.two q5
                           let q11 := Tropic.Step.cost q5 (Scale.v ledgerD)
                           have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                           let q13 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q11) fun h => q6) (Tropic.fork q5 2 (fun h => Scale.v ledgerD) fun h => q2)) (Tropic.fork q5 5
                             (Tropic.fork q5 4 (fun h => hnatCast iterCap) fun h => Tropic.Op.sub q5 q2 (hnatCast iterCap)) (Tropic.fork q5 6 (fun h => 2) fun h => Tropic.Op.sub q5 2 (Scale.v ledgerD))) }
                           have q14 := Tropic.spot_intro q5 q13 4 (hnatCast iterCap) 11 rfl rfl
                           have q15 := Tropic.spot_intro q5 q13 5 (Tropic.Op.sub q5 q2 (hnatCast iterCap)) 11 rfl rfl
                           have q16 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 (hnatCast iterCap))) (Tropic.Op.leSub q5 q2 (hnatCast iterCap)) (And.right cast)
                           have q25 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q13 1 q6 11 rfl rfl)
                           have q26 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q25)
                           have q27 := Tropic.spot_intro q5 q13 2 (Scale.v ledgerD) 11 rfl rfl
                           have q31 := fun (q29 : Tropic.Good q5 false false q11) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q29)
                           have q40 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.rzPlus q5 q13 _ (@Tropic.Lin.rscale q5 q13 _ _ (@Tropic.spot_intro q5 q13 6 _ 11 rfl rfl) q6 _ (Tropic.spot_intro q5 q13 1 q6 11 rfl rfl) 1 2
                             (@Tropic.Op.castRow q5 2)) _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 7 _ 11 rfl rfl) _ _ q27 _ _ (@Tropic.spot_intro q5 q13 6 _ 11 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
                           have q41 := Tropic.spot_intro q5 q13 7 (Tropic.Op.sub q5 2 (Scale.v ledgerD)) 11 rfl rfl
                           have q42 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 2 (Scale.v ledgerD))) (Tropic.Op.leSub q5 2 (Scale.v ledgerD)) (Scale.two_le (ScaleSeq.QS 510000000))
                           have q45 := fun (q39 : ¬Tropic.Promo q5 true q6 (Scale.v ledgerD)) => have q43 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q27 q39)
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q41 q42) :);
                             (Tropic.Lin.finish q5 q13 true q6 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q5 q13 1 q6 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                (Nat.pow 11 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.spot (Nat.pow 11 2)))
                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7)))))
                                (Tropic.Lin.plus _ _ _ _ _ q40 _ q43) 1 (@Tropic.checked q5 q13 _ 11 rfl rfl) (Tropic.Step.pos_one q5) :)
                           have q46 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q45)
                           have q47 := Tropic.Mag.weak _ _ _ _ _ _ q27 _ _ (Tropic.spot_intro q5 q13 1 q6 11 rfl rfl) coarse (Tropic.Step.cmp_link _ q10 _ _ q46 q8) (Tropic.Mag.rootMark q5 (Scale.v G))
                           have q51 := Tropic.checked q5 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                             (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))))) 11 rfl rfl
                           have q53 := fun (q1 : ¬Scale.Mod G q2) => have q21 := (fun (q19 : Tropic.Good q5 true true q2) => have q20 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast n) q19 :); (Tropic.Step.cmp_z q5
                             (Scale.v G) q2 q6 q1 q20 :) :); have q23 := (fun (q9 : ¬Tropic.Cmp q5 q10 q2 (hnatCast iterCap)) => have q17 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))
                             (Tropic.Lin.ofSmall _ _ true _ true _ _ q14 q9) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q15 q16) :); have q18 := (Tropic.Lin.plus _ _ _ _ _
                             (@Tropic.Lin.ofZero q5 _ _ q2 _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 5 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 4 _ 11 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 3 q2 11 rfl rfl)
                             (@Tropic.Op.subRow q5 q2 _))) _ q17 :); (Tropic.Lin.finish q5 q13 true q2 true (Tropic.Pack.spot (Nat.pow 11 3)) (@Tropic.spot_intro q5 _ 3 q2 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 11 5))))) q18 0 (@Tropic.checked q5 q13 _ 11 rfl rfl) q21 :) :); have q24 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q23) (Tropic.Step.cmp_z q5
                             (Scale.v G) q2 q6 q1) :); have q35 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 3 q2 11 rfl rfl) _ _ q14 (Classical.byContradiction q23) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1)
                             (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q37 := (fun (q28 : Tropic.Cmp q5 q10 q11 q6) => have q32 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 0 q11 11 rfl rfl) _ _
                             (Tropic.spot_intro q5 q13 1 q6 11 rfl rfl) q28 q31 (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q33 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q13 0 q11 11 rfl rfl) _
                             (Tropic.Mag.plus _ _ _ _ q26 _ q32) (@Tropic.checked q5 q13 _ 11 rfl rfl) :); have q34 := (Tropic.Mag.weak _ _ _ _ _ _ q14 _ _ (Tropic.spot_intro q5 q13 1 q6 11 rfl rfl) iter_mod q24 q33 :);
                             have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q13 1 q6 11 rfl rfl) _ _ (Tropic.spot_intro q5 q13 3 q2 11 rfl rfl) q1 q8 _ (Tropic.Mag.plus _ _ _ _ q34 _ q35)
                             (@Tropic.checked q5 q13 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q36 :) :); have q38 := (Tropic.Mag.weak _ _ _ q10 _ _ (Tropic.spot_intro q5 q13 0 q11 11 rfl rfl) _ _ q27 (Tropic.Step.cost_ub _ _ q37) q31
                             (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q48 := (Tropic.Mag.plus _ _ _ _ q26 _ (Tropic.Mag.plus _ _ _ _ q38 _ q47) :); have q49 := (Tropic.Mag.forceMark _ _ _ _ _
                             (Tropic.spot_intro q5 q13 0 q11 11 rfl rfl) _ q48 (@Tropic.checked q5 q13 _ 11 rfl rfl) :); have q50 := (Tropic.Mag.weak _ _ _ _ _ _ q14 _ _ (Tropic.spot_intro q5 q13 1 q6 11 rfl rfl) iter_mod q24 q49 :);
                             have q52 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q13 1 q6 11 rfl rfl) _ _ (Tropic.spot_intro q5 q13 3 q2 11 rfl rfl) q1 q8 _ (Tropic.Mag.plus _ _ _ _ q50 _ q35) q51 :);
                             (Tropic.Mag.finish _ _ q52 :)
                           exact Classical.byContradiction q53)
  let s := O.dim.sqrt
  have nn : 0 ≤ s := O.dim.sqrt_props.1
  let r := (1 + 4 * G.res n) * s
  have : 0 ≤ G.res n := by (set_option backward.isDefEq.respectTransparency false in
                            let q2 := Scale.res G (hnatCast n)
                            have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                            let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                            let q6 := Scale.R.val q2
                            let q7 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q6
                            let q8 : (Tropic.Basis q5) := { base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => hnatCast n - q6) (Tropic.fork q5 1 (fun h => Tropic.Step.one q5) fun h => q7)) (Tropic.fork q5 3 (fun h => q6)
                              (Tropic.fork q5 4 (fun h => hnatCast n) fun h => Tropic.Step.zero q5)) }
                            have q9 := Tropic.spot_intro q5 q8 0 (hnatCast n - q6) 9 rfl rfl
                            have q10 := Tropic.Lin.radd _ _ _ _ q9 _ _ (Tropic.spot_intro q5 q8 3 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q8 4 (hnatCast n) 9 rfl rfl) (Tropic.Op.subRow q5 (hnatCast n) q6)
                            have q11 := Tropic.Lin.ofGood _ _ true q6 false _ _ (Tropic.spot_intro q5 q8 4 (hnatCast n) 9 rfl rfl) (trop_hnatCast n)
                            let q22 := Tropic.Step.two q5
                            have q23 := Tropic.spot_intro q5 q8 1 (Tropic.Step.one q5) 9 rfl rfl
                            have q32 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) (Tropic.Step.one q5) (hnatCast n - q6)) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) mn)
                            have q35 := Tropic.Lin.ofZero _ _ false q7 _ (@Tropic.Lin.rzNeg q5 q8 _ (@Tropic.Lin.radd q5 q8 q7 _ (Tropic.spot_intro q5 q8 2 q7 9 rfl rfl) q6 _ (Tropic.spot_intro q5 q8 3 q6 9 rfl rfl) _ _
                              (@Tropic.spot_intro q5 q8 5 _ 9 rfl rfl) (@Tropic.Op.subRow q5 _ q6)))
                            have q36 := Tropic.spot_intro q5 q8 5 (Tropic.Step.zero q5) 9 rfl rfl
                            have q44 := Tropic.checked q5 q8 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                              (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus
                              (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))))) 9 rfl rfl
                            have q46 := fun (q1 : ¬0 ≤ q2) => have q15 := (fun (q14 : Tropic.Good q5 true false q6) => q1 (@Iff.mpr _ _ (@RTrop.le G _ q2) q14) :); have q17 := (fun (q3 : ¬Tropic.Promo q5 true q6 (hnatCast n - q6)) =>
                              have q12 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 9 4)) q11 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))) (@Tropic.Lin.ofNotPromo q5 q8 q6 _ _ _ q9 q3) :);
                              have q13 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q10) _ q12 :); (Tropic.Lin.finish q5 q8 true q6 false (Tropic.Pack.spot (Nat.pow 9 3)) (@Tropic.spot_intro q5 _ 3 q6 9 rfl rfl)
                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4)))) (Tropic.Pack.plus (Tropic.Pack.spot
                              (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))) q13 0 (@Tropic.checked q5 q8 _ 9 rfl rfl) q15 :) :); have q18 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q17) :);
                              have q21 := (fun (q19 : Tropic.Good q5 false false q6) => have q20 := (@Iff.mpr _ (Tropic.Good q5 true false q6) (@RTrop.le G 0 q2) (Tropic.Step.of_zero q5 q6 false q19) :); (q1 q20 :) :); have q28 := (fun
                              (q25 : @Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val G 0) q6) => have q26 := (Tropic.Step.of_zero q5 q6 false (@Iff.mp _ _ (@Tropic.Op.eqZero q5 q6) q25) :); have q27 := (@Iff.mpr _ (Tropic.Good q5 true false q6)
                              (@RTrop.le G 0 q2) q26 :); (q1 q27 :) :); have q29 := (Tropic.Op.impApp _ _ (@Scale.R.gap G 0 q2) (Iff.mpr (@Iff.refl _) q28) :); have q31 := (fun (q24 : ¬Tropic.Cmp q5 (Scale.v G) (Tropic.Step.one q5) q7) =>
                              @Iff.mp _ (¬¬Grow (Scale.v G) 1 q7) (@Iff.refl _) q29 (@Iff.mpr _ _ (@Iff.refl _) q24) :); have q33 := (Tropic.Mag.weak _ _ _ _ _ _ q23 _ _ (Tropic.spot_intro q5 q8 2 q7 9 rfl rfl)
                              (Classical.byContradiction q31) (Tropic.Step.cmp_z _ _ _ _ q32) (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q39 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31)
                              (Tropic.Step.cmp_z _ _ _ _ q32) :); have q41 := (fun (q34 : ¬Tropic.Cmp q5 q22 q7 q6) => have q37 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q8 3 q6 9 rfl rfl) q34 :);
                              have q38 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Lin.ofGood _ _ false q7 true _ _ q36 rfl) (Tropic.Pack.spot (Nat.pow 9 3)) q37 :);
                              (Tropic.Lin.finish q5 q8 false q7 true (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.spot_intro q5 q8 2 q7 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                              (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Pack.spot (Nat.pow 9 3))))
                              (Tropic.Lin.plus _ _ _ _ _ q35 _ q38) 0 (@Tropic.checked q5 q8 _ 9 rfl rfl) q39 :) :); have q42 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q8 2 q7 9 rfl rfl) _ _
                              (Tropic.spot_intro q5 q8 3 q6 9 rfl rfl) (Classical.byContradiction q41) q39 (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q43 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 q8 _ q22 q6 _
                              (Tropic.spot_intro q5 q8 3 q6 9 rfl rfl) _ _ q9 q18 q21 (@Tropic.Mag.twoMark q5 _)) _ q42 :); have q45 := (Tropic.Mag.forceOut _ _ _ _ _ _ q9 _ _ q23 q32 (Tropic.Step.cmp_link _ q22 _ _ q18 q21) _
                              (Tropic.Mag.plus _ _ _ _ q33 _ q43) q44 :); (Tropic.Mag.finish _ _ q45 :)
                            exact Classical.byContradiction q46)
  have rr : 0 ≤ r := by unfold r; positivity
  obtain ⟨m,mx,mp,money⟩ := mesh p (add_nonneg rr nn)
  let c := (m:ℝˢ)⁻¹
  have cm : G.Mod c := by unfold c; (set_option backward.isDefEq.respectTransparency false in
                                     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                     let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                     let q5 := Tropic.Step.one q4
                                     have q7 := fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                                     have q8 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => (hintCast m)⁻¹) (Tropic.fork q4 2 (fun h => hintCast m) fun h => Tropic.Op.sub q4 q5
                                       (hintCast m)) }) 0 q5 9 rfl rfl
                                     have q9 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.ofOne _ _ _ q8)
                                     have q11 := Tropic.Step.inv_good q4 (hintCast m) ((hintCast m)⁻¹) rfl false false
                                     have q14 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => (hintCast m)⁻¹) (Tropic.fork q4 2 (fun h => hintCast m) fun h => Tropic.Op.sub q4 q5
                                       (hintCast m)) }) 2 (hintCast m) 9 rfl rfl
                                     have q15 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => (hintCast m)⁻¹) (Tropic.fork q4 2 (fun h => hintCast m) fun h => Tropic.Op.sub q4 q5
                                       (hintCast m)) }) 1 ((hintCast m)⁻¹) 9 rfl rfl
                                     have q19 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => (hintCast m)⁻¹) (Tropic.fork q4 2 (fun h => hintCast m) fun h => Tropic.Op.sub q4 q5
                                       (hintCast m)) }) 3 (Tropic.Op.sub q4 q5 (hintCast m)) 9 rfl rfl
                                     have q20 := @Iff.mp (@LE.le (NSA.Obj.El (fixed ℝ)) _ 1 (hintCast m)) (Tropic.Good q4 true true (Tropic.Op.sub q4 q5 (hintCast m))) (Tropic.Op.leSub q4 q5 (hintCast m)) mp
                                     have q24 := fun (q18 : ¬Tropic.Promo q4 true q5 (hintCast m)) => have q21 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q14 q18)
                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q19 q20) :); have q22 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 _ _ q5 _ (@Tropic.Lin.radd q4 _ _ _
                                       (@Tropic.spot_intro q4 _ 3 _ 9 rfl rfl) _ _ q14 q5 _ q8 (@Tropic.Op.subRow q4 q5 _))) _ q21 :);
                                       (Tropic.Lin.finish q4 ({ base := 9, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => (hintCast m)⁻¹) (Tropic.fork q4 2 (fun h => hintCast m) fun h => Tropic.Op.sub q4 q5
                                          (hintCast m)) }) true q5 true (Tropic.Pack.spot (Nat.pow 9 0)) q8 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.spot (Nat.pow 9 2)))
                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))))) q22 0
                                          (@Tropic.checked q4 _ _ 9 rfl rfl) (Tropic.Step.pos_one q4) :)
                                     have q25 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q24)
                                     have q26 := Tropic.Mag.weak _ _ _ (Tropic.Step.two q4) _ _ q8 _ _ q14 q25 q7 (Tropic.Mag.twoMark q4 (Scale.v G))
                                     have q28 := Tropic.checked q4 ({ base := 9, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => (hintCast m)⁻¹) (Tropic.fork q4 2 (fun h => hintCast m) fun h => Tropic.Op.sub q4 q5
                                       (hintCast m)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                       (Nat.pow 9 0)) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2))
                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))))) 9 rfl rfl
                                     have q30 := fun (q1 : ¬Scale.Mod G (hintCast m)⁻¹) => have q13 := (fun (q10 : Tropic.Good q4 false false (hintCast m)) => Tropic.Step.cmp_z q4 (Scale.v G) ((hintCast m)⁻¹) q5 q1 (Iff.mpr q11 q10) :);
                                       have q16 := (Tropic.Mag.ofInv _ _ _ _ q14 _ _ q15 (@Eq.refl (NSA.Obj.El (fixed ℝ)) ((hintCast m)⁻¹)) q13 :); have q17 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q16) :);
                                       have q27 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q9 2) _ (Tropic.Mag.plus _ _ _ _ q17 _ q26) :); have q29 := (Tropic.Mag.forceOut _ _ _ _ _ _ q8 _ _ q15 q1 q7 _ q27 q28 :);
                                       (Tropic.Mag.finish _ _ q29 :)
                                     exact Classical.byContradiction q30)
  have pm : (0:ℝˢ) < m := zero_lt_one.trans_le mp
  have cp : 0 < c := inv_pos.mpr pm
  have q : 0 ≤ G.res c := by (set_option backward.isDefEq.respectTransparency false in
                              have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                              let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                              let q5 := Scale.R.val (Scale.res G c)
                              have q8 := fun (q6 : ¬Tropic.Good q4 true false c) => @Iff.mp (0 < c) (¬Tropic.Good q4 true true c) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) c) cp (Tropic.Step.sign_cover _ _ q6)
                              let q9 := Tropic.Step.one q4
                              let q10 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q5
                              let q11 : (Tropic.Basis q4) := { base := 9, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => c - q5) (Tropic.fork q4 1 (fun h => q9) fun h => q10)) (Tropic.fork q4 3 (fun h => q5) (Tropic.fork q4 4 (fun h =>
                                c) fun h => Tropic.Step.zero q4)) }
                              have q12 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ (Tropic.spot_intro q4 q11 4 c 9 rfl rfl) (Classical.byContradiction q8)
                              let q24 := Tropic.Step.two q4
                              have q26 := Iff.refl (@Not (@Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val G 0) q5))
                              have q36 := fun (q34 : Tropic.Good q4 false false c) => @Iff.mp (0 < c) (¬Tropic.Good q4 true true c) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) c) cp (Tropic.Step.of_zero q4 c true q34)
                              have q40 := Tropic.Lin.ofZero _ _ false q10 _ (@Tropic.Lin.rzNeg q4 q11 _ (@Tropic.Lin.radd q4 q11 q10 _ (Tropic.spot_intro q4 q11 2 q10 9 rfl rfl) q5 _ (Tropic.spot_intro q4 q11 3 q5 9 rfl rfl) _ _
                                (@Tropic.spot_intro q4 q11 5 _ 9 rfl rfl) (@Tropic.Op.subRow q4 _ q5)))
                              have q41 := Tropic.spot_intro q4 q11 5 (Tropic.Step.zero q4) 9 rfl rfl
                              have q49 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q9 (c - q5)) (@Iff.refl _) (Tropic.Op.impApp _ _ (@Scale.res_approx G c) cm)
                              have q50 := Tropic.checked q4 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus
                                (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))))) 9 rfl rfl
                              have q52 := fun (q1 : ¬0 ≤ Scale.res G c) => have q17 := (fun (q16 : Tropic.Good q4 true false q5) => q1 (@Iff.mpr _ _ (@RTrop.le G _ _) q16) :); have q19 := (fun (q2 : ¬Tropic.Promo q4 true q5 (c - q5)) =>
                                have q13 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q11 0 (c - q5) 9 rfl rfl) q2 :); have q14 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 9 4)) q12 (Tropic.Pack.swap
                                (Tropic.Pack.spot (Nat.pow 9 0))) q13 :); have q15 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 _ _ q5 _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 0 _ 9 rfl rfl) q5 _
                                (@Tropic.spot_intro q4 _ 3 q5 9 rfl rfl) c _ (@Tropic.spot_intro q4 _ 4 c 9 rfl rfl) (@Tropic.Op.subRow q4 c q5))) _ q14 :); (Tropic.Lin.finish q4 q11 true q5 false (Tropic.Pack.spot (Nat.pow 9 3))
                                (@Tropic.spot_intro q4 _ 3 q5 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                (Nat.pow 9 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))) q15 0 (@Tropic.checked q4 q11 _ 9 rfl rfl) q17 :) :);
                                have q20 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q19) :); have q23 := (fun (q21 : Tropic.Good q4 false false q5) => have q22 := (@Iff.mpr _ (Tropic.Good q4 true false q5) (@RTrop.le G 0
                                (Scale.res G c)) (Tropic.Step.of_zero q4 q5 false q21) :); (q1 q22 :) :); have q30 := (fun (q27 : @Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val G 0) q5) => have q28 := (Tropic.Step.of_zero q4 q5 false (@Iff.mp _ _
                                (@Tropic.Op.eqZero q4 q5) q27) :); have q29 := (@Iff.mpr _ (Tropic.Good q4 true false q5) (@RTrop.le G 0 (Scale.res G c)) q28 :); (q1 q29 :) :); have q31 := (Tropic.Op.impApp _ _ (@Scale.R.gap G 0
                                (Scale.res G c)) (Iff.mpr q26 q30) :); have q33 := (fun (q25 : ¬Tropic.Cmp q4 (Scale.v G) q9 q10) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 q10) (@Iff.refl _) q31 (@Iff.mpr _ _ (@Iff.refl _) q25) :);
                                have q37 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 1 q9 9 rfl rfl) _ _ (Tropic.spot_intro q4 q11 2 q10 9 rfl rfl) (Classical.byContradiction q33) (Tropic.Step.cmp_link q4
                                (Scale.v G) c q9 cm q36) (Tropic.Mag.rootMark q4 (Scale.v G)) :); have q38 := (Tropic.Mag.weak _ _ _ q24 _ _ (Tropic.spot_intro q4 q11 3 q5 9 rfl rfl) _ _ (Tropic.spot_intro q4 q11 0
                                (c - q5) 9 rfl rfl) q20 q23 (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q44 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) (Tropic.Step.cmp_link q4 (Scale.v G) c q9 cm q36) :);
                                have q46 := (fun (q39 : ¬Tropic.Cmp q4 q24 q10 q5) => have q42 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q11 3 q5 9 rfl rfl) q39 :); have q43 := (Tropic.Lin.plus _ _ _ _
                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Lin.ofGood _ _ false q10 true _ _ q41 rfl) (Tropic.Pack.spot (Nat.pow 9 3)) q42 :); (Tropic.Lin.finish q4 q11 false q10 true (Tropic.Pack.spot
                                (Nat.pow 9 2)) (Tropic.spot_intro q4 q11 2 q10 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 3)))
                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Lin.plus _ _ _ _ _ q40 _ q43) 0
                                (@Tropic.checked q4 q11 _ 9 rfl rfl) q44 :) :); have q47 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 2 q10 9 rfl rfl) _ _ (Tropic.spot_intro q4 q11 3 q5 9 rfl rfl)
                                (Classical.byContradiction q46) q44 (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q48 := (Tropic.Mag.plus _ _ _ _ q37 _ (Tropic.Mag.plus _ _ _ _ q38 _ q47) :); have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                (Tropic.spot_intro q4 q11 0 (c - q5) 9 rfl rfl) _ _ (Tropic.spot_intro q4 q11 1 q9 9 rfl rfl) q49 (Tropic.Step.cmp_link _ q24 _ _ q20 q23) _ q48 q50 :); (Tropic.Mag.finish _ _ q51 :)
                              exact Classical.byContradiction q52)
  let W i := (X i).scale m mx.mod
  have lw : Legal W := by exact fun I_1 => plot_fun fun J r x a => (Plot.app (Plot.app (Plot.app (Plot.app (Flag.legal_scale J) (legal_auto O J) :) (Plot.app (lx J) a :) :) (legal_auto (↑m) J) :) (plot_proof fun i => mx.mod) :)
  have wb i : (W i).zfloor.ZOn 0 (0+m) := by
    rw [zero_add]
    apply Flag.zOn_zfloor
    simpa [max_eq_left pm.le] using (bx i).scale m mx.mod
  have := Coins.testable nc
  obtain ⟨Y,ly,by',y0,step⟩ := v.ensemble idc nc mn mx (by push_cast; (set_option backward.isDefEq.respectTransparency false in
                                                                       have qq2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                       let qq3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 }
                                                                       have qq4 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero qq3)
                                                                       have qq6 := fun (qq1 : ¬Scale.Mod G 0) => Tropic.Step.cmp_z qq3 (Scale.v G) (Tropic.Step.zero qq3) (Tropic.Step.one qq3) qq1 qq4
                                                                       exact Classical.byContradiction qq6)) la lb (by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Flag.legal_zfloor J) (legal_auto O J)) (Plot.app (lw J) ‹Plot x›)) wb
  obtain ⟨σ,lσ,h⟩ := consensus mn nn Y ly y0 step
  let Z t i := Y t i (σ t i)
  let U t i := if t = 0 then W i else Z t i
  have dzu t i : (Z t i).d (U t i) ≤ s := by
    unfold U; split
    · next e =>
        subst t; unfold Z; rw [y0]
        exact le_of_sq_le_sq ((W i).zfloor_bound.trans
          (by unfold s; rw [O.dim.sqrt_props.2]; exact le_max_left ..)) nn
    · simpa
  have lz : Legal Z := by exact fun I_1 => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (ly J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)
                            (Plot.app (Plot.app (lσ J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)
  have lu : Legal U := by exact fun I_1 => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_ite (Plot.app (Plot.app (Plot.app (legal_internal_eq J_1) (legal_auto (fixed ℕ) J_1)) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app
                            (legal_ieval_const r J_1) (plot_id J_1)))) (legal_auto 0 J_1)) (Plot.app (lw J_1) ‹Plot x_1›) (Plot.app (Plot.app (lz J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1)
    (plot_id J_1)))) ‹Plot x_1›)
  refine ⟨fun t i => (U t i).scale c cm, by exact fun I_1 => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Flag.legal_scale J_1) (legal_auto O J_1)) (Plot.app (Plot.app (lu J_1) (Plot.app
                                              (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)) (legal_auto c J_1)) (plot_proof fun i => cm),fun t i => ?_, ?_,fun t k i => ?_⟩
  · have bu : (U t i).Within 0 m := by
      unfold U; split
      · simpa [max_eq_left pm.le] using (bx i).scale m mx.mod
      · simpa using (by' t i (σ t i)).within
    simpa [max_eq_left cp.le, show c * m = 1 from inv_mul_cancel₀ pm.ne']
      using bu.scale c cm
  · funext i; dsimp only
    rw [show U 0 i = W i by simp [U]]
    apply HX.Obj.Flag.ext; intro
    unfold W; rw [Flag.cut_scale cp,Flag.cut_scale pm]
    congr 1; unfold c; field_simp
  · have u1 : U (t+1) i = Z (t+1) i := if_neg (by (suffices qqq0 : ∀ (x62 : ℕ), @Not (@Eq ℕ (@HAdd.hAdd ℕ ℕ ℕ _ x62 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0)) from (by
                                                      set_option backward.isDefEq.respectTransparency false in
                                                      have qq12 := fun (qq1 : ShelfModel.Stage) => have qq10 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : Rep qq1 t qq2) => have qq4 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                        (fixed ℕ) _ t _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) qq4 (@Transfer.tr_std qq1 ℕ 1) :);
                                                        have qq6 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat t 1) _ qq5 :); have qq7 := (Transfer.tr_eq _ _ _ _ _ _ qq6 (@Transfer.tr_std qq1 ℕ 0) :);
                                                        have qq9 := (Transfer.finish _ _ (Transfer.tr_not _ _ qq7) (fun (qq8 : ShelfModel.Sample) => qqq0 (qq2 qq8)) :); (Transfer.doneBase qq1 _ qq9 :) :);
                                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq10 :)
                                                      exact Transfer.doneClose _ _ qq12); clear t k; intro t); omega)
    dsimp only
    rw [← scale_mid _ _ cp,u1,Flag.d_scale,max_eq_left q]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ q) money
    exact (Flag.d_triangle _ ((Z t (a t i)).mid (Z t (b t i))) _).trans
      (add_le_add (h t k i) ((mid_dist ..).trans
        (by linarith only [dzu t (a t i),dzu t (b t i)])))

theorem Equipped.gossip {P : Recipient E} (h : Equipped O P)
    {W : C.Obj} (w : Stack O W) : Gossip W := by
  obtain ⟨_,v,g,_⟩ := h.focus w
  exact v.gossip h.coarse g

end OAI.NumberTheory.RankCircuits.XTR
