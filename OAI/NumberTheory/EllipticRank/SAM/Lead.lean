-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.SAM.Fourier
public import OAI.NumberTheory.RankCircuits.NSA.RSumMore

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}
variable {c : Clock G} {X Z : C.Obj} {I : NSA.Obj.{0}} [G.Small I]
open scoped Clock Classical
open Hom

theorem sum_eq_mul_ravg [Nonempty I] (f : I → G.R) (h : Legal f) :
    Scale.sum f = G.res (hcard I) * ravg f := by
  have := G.small_hFinite I
  have hpos : 1 ≤ (hcard I : ℝˢ) := by
    have n : Nonempty I := inferInstance
    (suffices q0 : ∀ {x9 : Type}, (Nonempty x9) → (Finite x9) → @LE.le ℝ _ 1 (Nat.cast (Nat.card x9)) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q20 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), Nonempty (q2 (q4.run i))) =>
          have q6 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ I q2 q3 q4))) :); have q19 := (fun
          (q7 : Reidx q4.stage) (q8 : ∀ (i : ShelfModel.Sample), Finite (q2 (q4.run (q7.run i)))) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q7.stage)
          (@Transfer.tr_std q7.stage ℝ 1) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx
          (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 I) _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard I) _ (fun i => Nat.card (q2 (q4.run (q7.run i))))
          (@Transfer.Prog.models_empty q7.stage) q11 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hcard I)) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast
          (hcard I)) _ (fun i => Nat.cast (Nat.card (q2 (q4.run (q7.run i))))) q9 q13 :); have q15 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q14 :); have q17 := (fun (q16 : ShelfModel.Sample) => q0 (q5 (q7.run q16))
          (q8 q16) :); (Transfer.doneBase q7.stage _ (Transfer.finish _ _ q15 q17) :) :); (Transfer.dischargeProof _ _ _ this _ q6 q19 :) :); (Transfer.dischargeProof _ _ _ n _ (Transfer.tr_nonempty _ _ q3) q20 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q22 :)
        exact Transfer.doneClose _ _ q24); rename_i qc1 qc0; clear I qc1 sum_eq_mul_ravg qc0 f h this n; intro I n this)
    exact_mod_cast Nat.card_pos (α:=I)
  rw [ravg,rexpect_unif h,mul_div_cancel₀]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 _
   let q2 := Scale.res G (hnatCast (hcard I))
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Tropic.Step.one q5
   let q7 := Scale.R.val q2
   have q8 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => hnatCast (hcard I) - q7) fun h => q6) (Tropic.fork q5 2 (fun h => Tropic.Op.sub q5 q6 (hnatCast (hcard I))) (Tropic.fork q5 3 (fun h =>
     hnatCast (hcard I)) fun h => q7)) }) 2 (Tropic.Op.sub q5 q6 (hnatCast (hcard I))) 11 rfl rfl
   have q9 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => hnatCast (hcard I) - q7) fun h => q6) (Tropic.fork q5 2 (fun h => Tropic.Op.sub q5 q6 (hnatCast (hcard I))) (Tropic.fork q5 3 (fun h =>
     hnatCast (hcard I)) fun h => q7)) }) 3 (hnatCast (hcard I)) 11 rfl rfl
   have q10 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => hnatCast (hcard I) - q7) fun h => q6) (Tropic.fork q5 2 (fun h => Tropic.Op.sub q5 q6 (hnatCast (hcard I))) (Tropic.fork q5 3 (fun h =>
     hnatCast (hcard I)) fun h => q7)) }) 1 q6 11 rfl rfl
   have q11 := Tropic.Lin.radd _ _ _ _ q8 _ _ q9 _ _ q10 (Tropic.Op.subRow q5 q6 (hnatCast (hcard I)))
   have q12 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q5 _ 0 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 4 q7 11 rfl rfl) _ _ q9 (Tropic.Op.subRow q5 (hnatCast (hcard I)) q7)
   have q13 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzPlus _ _ _ q11 _ q12)
   have q17 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => hnatCast (hcard I) - q7) fun h => q6) (Tropic.fork q5 2 (fun h => Tropic.Op.sub q5 q6 (hnatCast (hcard I))) (Tropic.fork q5 3 (fun h =>
     hnatCast (hcard I)) fun h => q7)) }) 4 q7 11 rfl rfl
   have q20 := @Iff.mp (@LE.le (Hy ℝ) _ 1 (hnatCast (hcard I))) (Tropic.Good q5 true true (Tropic.Op.sub q5 q6 (hnatCast (hcard I)))) (Tropic.Op.leSub q5 q6 (hnatCast (hcard I))) hpos
   have q21 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => hnatCast (hcard I) - q7) fun h => q6) (Tropic.fork q5 2 (fun h => Tropic.Op.sub q5 q6 (hnatCast (hcard I))) (Tropic.fork q5 3 (fun h =>
     hnatCast (hcard I)) fun h => q7)) }) 0 (hnatCast (hcard I) - q7) 11 rfl rfl
   have q26 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 (hnatCast (hcard I) - q7)) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) (@Scale.small_mod G I qi1))
   have q29 := Tropic.checked q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => hnatCast (hcard I) - q7) fun h => q6) (Tropic.fork q5 2 (fun h => Tropic.Op.sub q5 q6 (hnatCast (hcard I))) (Tropic.fork q5 3 (fun h =>
     hnatCast (hcard I)) fun h => q7)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 11 1))))) 11 rfl rfl
   have q31 := fun (q1 : ¬q2 ≠ 0) => have q15 := (fun (q14 : ¬q2 = 0) => q1 (@Iff.mpr _ _ (@Iff.refl _) q14) :); have q16 := (@Iff.mp _ (Tropic.Good q5 false false q7) (@RTrop.eq G q2 0) (Classical.byContradiction q15) :);
     have q18 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q17 (Tropic.Step.of_zero q5 q7 true q16) :); have q19 := (Tropic.Lin.plus _ _ _ _ _ q13 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) q18 :); have q24 := (fun
     (q3 : ¬Tropic.Promo q5 true q6 (hnatCast (hcard I) - q7)) => have q22 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q8 q20) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 0))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q21 q3) :); (Tropic.Lin.finish q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => hnatCast (hcard I) - q7) fun h => q6) (Tropic.fork q5 2 (fun h =>
     Tropic.Op.sub q5 q6 (hnatCast (hcard I))) (Tropic.fork q5 3 (fun h => hnatCast (hcard I)) fun h => q7)) }) true q6 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q5 _ 1 q6 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) (Tropic.Lin.plus _ _ _ _ _ q19 _ q22) 0 (@Tropic.checked q5 _ _ 11 rfl rfl) (Tropic.Step.pos_one q5) :) :); have q25 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q24) :); have q27 := (Tropic.Step.cmp_link _ (Tropic.Step.two q5) _ _ q25 (Tropic.Step.cmp_z _ _ _ _ q26) :); have q28 := (Tropic.Mag.weak _ _ _ (Tropic.Step.two q5) _ _ q10 _ _ q21 q25
     (Tropic.Step.cmp_z _ _ _ _ q26) (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _ q21 _ _ q10 q26 q27 _ q28 q29 :); (Tropic.Mag.finish _ _ q30 :)
   exact Classical.byContradiction q31)

/-- After the convolution rank comparison between T inputs and N
frequencies, the small deficit (lost lanes) is negligible. -/
theorem Clock.lost {x y : G.R} (h : G.res c.T * x ≤ G.res c.N * y)
    (hx : x ≼ₐ[c.d] 1) : x ≤ₐ[c.d] y := by
  have a : G.res c.T = G.res c.N - (G.res c.M)^2 := by
    rw [c.T_trigger, Scale.res_sub, Scale.res_pow] <;> (first
                                                        | (set_option backward.isDefEq.respectTransparency false in
                                                           have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                           let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                           have q4 := @Iff.mp _ (¬Tropic.Cmp q3 (hnatCast (M c)) (hnatCast (N c)) (Tropic.Step.one q3)) (@Iff.refl _) (@And.right _ _ (@N_trigger G c))
                                                           have q5 := Tropic.Step.cmp_link q3 (Scale.v G) (hnatCast (N c)) (Tropic.Step.one q3) (@And.left _ _ (@N_trigger G c)) (Tropic.Step.cmp_z _ _ _ _ q4)
                                                           have q6 := @Iff.mp _ (¬Tropic.Cmp q3 (hnatCast (q c)) (Scale.v G) (Tropic.Step.one q3)) (@Iff.refl _) (@And.left _ _ (@q_trigger G c))
                                                           let q7 := Tropic.Step.two q3
                                                           have q8 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) fun h => Scale.v G) (Tropic.fork q3 2 (fun h =>
                                                             Tropic.Step.cost q3 (Scale.v G)) (Tropic.fork q3 3 (fun h => hnatCast (M c)) fun h => Tropic.Step.cost q3 (hnatCast (M c)))) }) 1 (Scale.v G) 7 rfl rfl
                                                           have q9 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) fun h => Scale.v G) (Tropic.fork q3 2 (fun h =>
                                                             Tropic.Step.cost q3 (Scale.v G)) (Tropic.fork q3 3 (fun h => hnatCast (M c)) fun h => Tropic.Step.cost q3 (hnatCast (M c)))) }) 2 (Tropic.Step.cost q3 (Scale.v G)) 7 rfl rfl
                                                           have q10 := Tropic.Mag.twoMark q3 (Tropic.Mag.join q3 (hnatCast (M c)) (Scale.v G))
                                                           have q11 := Tropic.Mag.weak _ _ _ q7 _ _ q8 _ _ q9 (Tropic.Step.cost_lb q3 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q6) q10
                                                           have q12 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q3 _ _ _ _ (@Tropic.spot_intro q3 _ 2 _ 7 rfl rfl) (@Tropic.Mag.rightMark q3 _ _ _ (@Tropic.Mag.rootMark q3 _))) _ q11
                                                           have q13 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 _ _ _ (@Tropic.Mag.ofOne q3 _ _ (@Tropic.spot_intro q3 _ 0 _ 7 rfl rfl))) _ q12
                                                           have q14 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) fun h => Scale.v G) (Tropic.fork q3 2 (fun h =>
                                                             Tropic.Step.cost q3 (Scale.v G)) (Tropic.fork q3 3 (fun h => hnatCast (M c)) fun h => Tropic.Step.cost q3 (hnatCast (M c)))) }) 0 (Tropic.Step.one q3) 7 rfl rfl
                                                           have q15 := @Iff.mp _ (¬Tropic.Cmp q3 (hnatCast (M c)) (Scale.v G) (Tropic.Step.one q3)) (@Iff.refl _) (@And.left _ _ (@M_trigger G c))
                                                           have q16 := Tropic.checked q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) fun h => Scale.v G) (Tropic.fork q3 2 (fun h =>
                                                             Tropic.Step.cost q3 (Scale.v G)) (Tropic.fork q3 3 (fun h => hnatCast (M c)) fun h => Tropic.Step.cost q3 (hnatCast (M c)))) }) (Tropic.Pack.plus (Tropic.Pack.plus
                                                             (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.plus (Tropic.Pack.swap
                                                             (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))))) 7 rfl rfl
                                                           have q17 := Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ q8 q15 q5 _ q13 q16
                                                           have q18 := @Iff.mp _ (¬Tropic.Cmp q3 (hnatCast (S c)) (hnatCast (M c)) (Tropic.Step.one q3)) (@Iff.refl _) (@And.right _ _ (@M_trigger G c))
                                                           have q19 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) fun h => Scale.v G) (Tropic.fork q3 2 (fun h =>
                                                             Tropic.Step.cost q3 (Scale.v G)) (Tropic.fork q3 3 (fun h => hnatCast (M c)) fun h => Tropic.Step.cost q3 (hnatCast (M c)))) }) 3 (hnatCast (M c)) 7 rfl rfl
                                                           have q20 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) fun h => Scale.v G) (Tropic.fork q3 2 (fun h =>
                                                             Tropic.Step.cost q3 (Scale.v G)) (Tropic.fork q3 3 (fun h => hnatCast (M c)) fun h => Tropic.Step.cost q3 (hnatCast (M c)))) }) 4 (Tropic.Step.cost q3 (hnatCast (M c))) 7 rfl rfl
                                                           have q21 := Tropic.Mag.weak _ _ _ q7 _ _ q19 _ _ q20 (Tropic.Step.cost_lb q3 (hnatCast (M c))) (Tropic.Step.cmp_z _ _ _ _ q18) q10
                                                           have q22 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q3 _ _ _ _ (@Tropic.spot_intro q3 _ 4 _ 7 rfl rfl) (@Tropic.Mag.leftMark q3 _ _ _ (@Tropic.Mag.rootMark q3 _))) _ q21
                                                           have q23 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 _ _ _ (@Tropic.Mag.ofOne q3 _ _ q14)) _ q22
                                                           have q26 := fun (q1 : ¬Scale.Mod G (hnatCast (M c))) => have q24 := (Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ (@Tropic.spot_intro q3 _ 3 _ 7 rfl rfl) q1 q5 _ q23
                                                             (@Tropic.checked q3 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q17 q24) :)
                                                           exact Classical.byContradiction q26)
                                                        | (set_option backward.isDefEq.respectTransparency false in
                                                           have q2 := fun (q1 : ¬Scale.Mod G (hnatCast (N c))) => q1 (@And.left _ _ (@N_trigger G c))
                                                           exact Classical.byContradiction q2)
                                                        | (set_option backward.isDefEq.respectTransparency false in
                                                           have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                           let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                           have q4 := @Iff.mp _ (¬Tropic.Cmp q3 (hnatCast (M c)) (hnatCast (N c)) (Tropic.Step.one q3)) (@Iff.refl _) (@And.right _ _ (@N_trigger G c))
                                                           have q5 := Tropic.Step.cmp_link q3 (Scale.v G) (hnatCast (N c)) (Tropic.Step.one q3) (@And.left _ _ (@N_trigger G c)) (Tropic.Step.cmp_z _ _ _ _ q4)
                                                           have q6 := @Iff.mp _ (¬Tropic.Cmp q3 (hnatCast (q c)) (Scale.v G) (Tropic.Step.one q3)) (@Iff.refl _) (@And.left _ _ (@q_trigger G c))
                                                           have q7 := Tropic.spot_intro q3 (({ base := 13, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) (Tropic.fork q3 1 (fun h => Scale.v G) fun h =>
                                                                                                 Tropic.Step.cost q3 (Scale.v G))) (Tropic.fork q3 3 (fun h => hnatCast (M c) ^ 2) (Tropic.fork q3 4 (fun h => hnatCast (M c)) fun h =>
                                                             Tropic.Step.cost q3 (hnatCast (M c)))) } : (Tropic.Basis q3)) :) 1 (Scale.v G) 13 rfl rfl
                                                           have q8 := Tropic.spot_intro q3 (({ base := 13, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) (Tropic.fork q3 1 (fun h => Scale.v G) fun h =>
                                                                                                 Tropic.Step.cost q3 (Scale.v G))) (Tropic.fork q3 3 (fun h => hnatCast (M c) ^ 2) (Tropic.fork q3 4 (fun h => hnatCast (M c)) fun h =>
                                                             Tropic.Step.cost q3 (hnatCast (M c)))) } : (Tropic.Basis q3)) :) 2 (Tropic.Step.cost q3 (Scale.v G)) 13 rfl rfl
                                                           have q9 := Tropic.Mag.twoMark q3 (Tropic.Mag.join q3 (hnatCast (M c)) (Scale.v G))
                                                           have q10 := Tropic.Mag.weak _ _ _ (Tropic.Step.two q3) _ _ q7 _ _ q8 (Tropic.Step.cost_lb q3 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q6) q9
                                                           have q11 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q3 _ _ _ _ (@Tropic.spot_intro q3 _ 2 _ 13 rfl rfl) (@Tropic.Mag.rightMark q3 _ _ _ (@Tropic.Mag.rootMark q3 _))) _ q10
                                                           have q12 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 _ _ _ (@Tropic.Mag.ofOne q3 _ _ (@Tropic.spot_intro q3 _ 0 _ 13 rfl rfl))) _ q11
                                                           have q13 := Tropic.spot_intro q3 (({ base := 13, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) (Tropic.fork q3 1 (fun h => Scale.v G) fun h =>
                                                                                                  Tropic.Step.cost q3 (Scale.v G))) (Tropic.fork q3 3 (fun h => hnatCast (M c) ^ 2) (Tropic.fork q3 4 (fun h => hnatCast (M c)) fun h =>
                                                             Tropic.Step.cost q3 (hnatCast (M c)))) } : (Tropic.Basis q3)) :) 0 (Tropic.Step.one q3) 13 rfl rfl
                                                           have q14 := @Iff.mp _ (¬Tropic.Cmp q3 (hnatCast (M c)) (Scale.v G) (Tropic.Step.one q3)) (@Iff.refl _) (@And.left _ _ (@M_trigger G c))
                                                           have q15 := Tropic.checked q3 (({ base := 13, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) (Tropic.fork q3 1 (fun h => Scale.v G) fun h =>
                                                                                               Tropic.Step.cost q3 (Scale.v G))) (Tropic.fork q3 3 (fun h => hnatCast (M c) ^ 2) (Tropic.fork q3 4 (fun h => hnatCast (M c)) fun h =>
                                                             Tropic.Step.cost q3 (hnatCast (M c)))) } : (Tropic.Basis q3)) :) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                             (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                             (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))))) 13 rfl rfl
                                                           have q16 := Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ q7 q14 q5 _ q12 q15
                                                           have q17 := @Iff.mp _ (¬Tropic.Cmp q3 (hnatCast (S c)) (hnatCast (M c)) (Tropic.Step.one q3)) (@Iff.refl _) (@And.right _ _ (@M_trigger G c))
                                                           have q18 := Tropic.spot_intro q3 (({ base := 13, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) (Tropic.fork q3 1 (fun h => Scale.v G) fun h =>
                                                                                                  Tropic.Step.cost q3 (Scale.v G))) (Tropic.fork q3 3 (fun h => hnatCast (M c) ^ 2) (Tropic.fork q3 4 (fun h => hnatCast (M c)) fun h =>
                                                             Tropic.Step.cost q3 (hnatCast (M c)))) } : (Tropic.Basis q3)) :) 4 (hnatCast (M c)) 13 rfl rfl
                                                           have q19 := Tropic.spot_intro q3 (({ base := 13, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) (Tropic.fork q3 1 (fun h => Scale.v G) fun h =>
                                                                                                  Tropic.Step.cost q3 (Scale.v G))) (Tropic.fork q3 3 (fun h => hnatCast (M c) ^ 2) (Tropic.fork q3 4 (fun h => hnatCast (M c)) fun h =>
                                                             Tropic.Step.cost q3 (hnatCast (M c)))) } : (Tropic.Basis q3)) :) 3 ((hnatCast (M c) ^ 2 : (Hy ℝ)) :) 13 rfl rfl
                                                           have q20 := @Eq.refl (Hy ℝ) ((hnatCast (M c) ^ 2 : (Hy ℝ)) :)
                                                           have q21 := Tropic.Mag.ofPow _ _ _ _ q18 _ _ q19 _ q20 (Tropic.Step.cmp_z _ _ _ _ q17)
                                                           have q22 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q3 (hnatCast (M c)) (Scale.v G)) _ q21
                                                           have q23 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 _ _ _ (@Tropic.Mag.ofOne q3 _ _ q13)) _ q22
                                                           have q24 := Tropic.spot_intro q3 (({ base := 13, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) (Tropic.fork q3 1 (fun h => Scale.v G) fun h =>
                                                                                                  Tropic.Step.cost q3 (Scale.v G))) (Tropic.fork q3 3 (fun h => hnatCast (M c) ^ 2) (Tropic.fork q3 4 (fun h => hnatCast (M c)) fun h =>
                                                             Tropic.Step.cost q3 (hnatCast (M c)))) } : (Tropic.Basis q3)) :) 5 (Tropic.Step.cost q3 (hnatCast (M c))) 13 rfl rfl
                                                           have q25 := Tropic.Mag.rootMark q3 (Tropic.Mag.join q3 (hnatCast (M c)) (Scale.v G))
                                                           have q26 := Tropic.Mag.marked _ _ _ _ _ q24 (Tropic.Mag.leftMark _ _ _ _ q25)
                                                           have q27 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q26 2) _ (@Tropic.Mag.times q3 _ _ _ (@Tropic.Mag.weak q3 _ _ _ _ _ q18 _ _ q24 (@Tropic.Step.cost_lb q3 _)
                                                             (Tropic.Step.cmp_z _ _ _ _ q17) q9) 2)
                                                           have q30 := fun (q1 : (¬Scale.Mod G (hnatCast (M c) ^ 2) :)) => have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ (@Tropic.spot_intro q3 _ 3 _ 13 rfl rfl) q1 q5 _
                                                             (Tropic.Mag.plus _ _ _ _ q23 _ q27) (@Tropic.checked q3 _ _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q16 q28) :)
                                                           exact Classical.byContradiction q30))
  have e : G.res c.N * (x-y) ≤ (G.res c.M)^2 * x := by
    rw [a] at h; linarith only [h]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : (Hy ℝ) := hnatCast (q c)
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Tropic.Step.one q5
   let q7 : (Hy ℝ) := hnatCast (M c)
   let q8 : (Hy ℝ) := hnatCast (N c)
   have q9 := @Iff.mp _ (¬Tropic.Cmp q5 q7 q8 q6) (@Iff.refl _) (@And.right _ _ (@N_trigger G c))
   have q10 := Tropic.Step.cmp_link q5 (Scale.v G) q8 q6 (@And.left _ _ (@N_trigger G c)) (Tropic.Step.cmp_z _ _ _ _ q9)
   have q11 := @Iff.mp _ (¬Tropic.Cmp q5 (hnatCast (S c)) (Scale.v G) q6) (@Iff.refl _) (@And.left _ _ (@S_trigger G c))
   let q12 := Tropic.Step.two q5
   let q13 := Scale.R.val (Scale.res G q2)
   let q14 := q2 - q13
   let q15 := Tropic.Step.cost q5 q13
   let q16 := @max (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (x - y)) (@Scale.R.val G 0)
   let q17 := Scale.R.val x - Scale.R.val y
   let q18 := Tropic.Op.sub q5 q16 q17
   let q19 := Tropic.Op.sub q5 q16 (Tropic.Step.zero q5)
   let q20 := Scale.R.val (Scale.res G q8)
   let q21 := q20 * Scale.R.val (x - y)
   let q22 := Scale.R.val (Scale.res G q7)
   let q23 := q22 ^ 2
   let q24 := q8 - q20
   let q25 : (Hy ℝ) := hnatCast (T c)
   let q26 := Scale.R.val (Scale.res G q25)
   let q27 := q25 - q26
   let q28 : (Tropic.Basis q5) := { base := 33, env := Tropic.fork q5 16 (Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q14) fun h => q6) (Tropic.fork q5 2 (fun h => q15) fun h => q13)) (Tropic.fork q5 5
                                      (Tropic.fork q5 4 (fun h => Scale.v G) fun h => Tropic.Step.cost q5 (Scale.v G)) (Tropic.fork q5 6 (fun h => q2) fun h => Tropic.Step.cost q5 q2))) (Tropic.fork q5 11 (Tropic.fork q5 9 (Tropic.fork q5 8
                                      (fun h => q18) fun h => q17) (Tropic.fork q5 10 (fun h => q16) fun h => q19)) (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h => Tropic.Step.zero q5) fun h => Tropic.Op.sub q5 q21 (Scale.R.val
                                      (Scale.res G q7 ^ 2) * Scale.R.val x)) (Tropic.fork q5 14 (fun h => Scale.R.val (Scale.res G q7 ^ 2) * Scale.R.val x) (Tropic.fork q5 15 (fun h => q21) fun h => q8))))) (Tropic.fork q5 24
     (Tropic.fork q5 20 (Tropic.fork q5 18 (Tropic.fork q5 17 (fun h => Scale.R.val x) fun h => q22) (Tropic.fork q5 19 (fun h => q23) fun h => q20)) (Tropic.fork q5 22 (Tropic.fork q5 21 (fun h => Tropic.Step.cost q5 q7) fun h => q7)
     (Tropic.fork q5 23 (fun h => hnatCast (S c)) fun h => Tropic.Step.cost q5 (hnatCast (S c))))) (Tropic.fork q5 28 (Tropic.fork q5 26 (Tropic.fork q5 25 (fun h => q24) fun h => q7 ^ 2) (Tropic.fork q5 27 (fun h => q20 - Scale.R.val
     (Scale.res G q7 ^ 2)) fun h => Tropic.Op.sub q5 q26 (q20 - Scale.R.val (Scale.res G q7 ^ 2)))) (Tropic.fork q5 30 (Tropic.fork q5 29 (fun h => q26) fun h => q27) (Tropic.fork q5 31 (fun h => q25) (Tropic.fork q5 32 (fun h =>
     q8 - q7 ^ 2) fun h => Tropic.Op.sub q5 q25 (q8 - q7 ^ 2)))))) }
   have q29 := Tropic.spot_intro q5 q28 4 (Scale.v G) 33 rfl rfl
   have q30 := Tropic.spot_intro q5 q28 5 (Tropic.Step.cost q5 (Scale.v G)) 33 rfl rfl
   have q31 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 q2 (Scale.v G))
   have q32 := Tropic.Mag.weak _ _ _ q12 _ _ q29 _ _ q30 (Tropic.Step.cost_lb q5 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q11) q31
   have q33 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 5 _ 33 rfl rfl) (@Tropic.Mag.rightMark q5 _ q2 _ (@Tropic.Mag.rootMark q5 _))) _ q32
   have q34 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 1 q6 33 rfl rfl))) _ q33
   have q35 := @Iff.mp _ (¬Tropic.Cmp q5 q2 (Scale.v G) q6) (@Iff.refl _) (@And.left _ _ (@q_trigger G c))
   have q36 := Tropic.checked q5 q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))))))) 33 rfl rfl
   have q37 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q28 1 q6 33 rfl rfl) _ _ q29 q35 q10 _ q34 q36
   have q38 := Tropic.spot_intro q5 q28 7 (Tropic.Step.cost q5 q2) 33 rfl rfl
   have q39 := @Iff.mp _ (¬Tropic.Cmp q5 q12 q2 q6) (@Iff.refl _) (@And.right _ _ (@q_trigger G c))
   have q40 := Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q5 q28 6 q2 33 rfl rfl) _ _ q38 (Tropic.Step.cost_lb q5 q2) (Tropic.Step.cmp_z _ _ _ _ q39) q31
   have q41 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q28 _ q2 _ (@Tropic.spot_intro q5 q28 7 _ 33 rfl rfl) (@Tropic.Mag.leftMark q5 _ q2 _ (@Tropic.Mag.rootMark q5 _))) _ q40
   have q42 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q28 _ _ (@Tropic.Mag.ofOne q5 q28 _ (Tropic.spot_intro q5 q28 1 q6 33 rfl rfl))) _ q41
   have q45 := fun (q3 : ¬Tropic.Cmp q5 (Scale.v G) q2 q6) => have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q28 1 q6 33 rfl rfl) _ _ (Tropic.spot_intro q5 q28 6 q2 33 rfl rfl) q3 q10 _ q42
     (@Tropic.checked q5 q28 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q37 q43) :)
   have q46 := Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q45)
   have q47 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 q14) (@Iff.refl _) q46
   have q49 := Tropic.Lin.ofZero _ _ true q13 _ (@Tropic.Lin.rzNeg q5 q28 _ (@Tropic.Lin.radd q5 q28 q14 _ (@Tropic.spot_intro q5 q28 0 q14 33 rfl rfl) q13 _ (Tropic.spot_intro q5 q28 3 q13 33 rfl rfl) q2 _
     (Tropic.spot_intro q5 q28 6 q2 33 rfl rfl) (@Tropic.Op.subRow q5 q2 q13)))
   have q54 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q28 _ (@Tropic.Lin.radd q5 q28 _ _ (@Tropic.spot_intro q5 q28 27 _ 33 rfl rfl) q23 _ (Tropic.spot_intro q5 q28 19 q23 33 rfl rfl) q20 _
     (@Tropic.spot_intro q5 q28 20 q20 33 rfl rfl) (@Tropic.Op.subRow q5 q20 q23))) _ (@Tropic.Lin.rzPlus q5 q28 _ (@Tropic.Lin.radd q5 q28 _ _ (@Tropic.spot_intro q5 q28 28 _ 33 rfl rfl) _ _
     (@Tropic.spot_intro q5 q28 27 _ 33 rfl rfl) q26 _ (@Tropic.spot_intro q5 q28 29 q26 33 rfl rfl) (@Tropic.Op.subRow q5 q26 _)) _ (@Tropic.Lin.radd q5 q28 q27 _ (Tropic.spot_intro q5 q28 30 q27 33 rfl rfl) q26 _
     (@Tropic.spot_intro q5 q28 29 q26 33 rfl rfl) q25 _ (Tropic.spot_intro q5 q28 31 q25 33 rfl rfl) (@Tropic.Op.subRow q5 q25 q26)))
   have q55 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q28 _ _ (@Tropic.spot_intro q5 q28 32 _ 33 rfl rfl) _ _ (@Tropic.spot_intro q5 q28 26 _ 33 rfl rfl) q8 _ (@Tropic.spot_intro q5 q28 16 q8 33 rfl rfl) (@Tropic.Op.subRow q5 q8 _)) _
     (@Tropic.Lin.rzNeg q5 q28 _ (@Tropic.Lin.radd q5 q28 _ _ (@Tropic.spot_intro q5 q28 33 _ 33 rfl rfl) _ _ (@Tropic.spot_intro q5 q28 32 _ 33 rfl rfl) q25 _ (Tropic.spot_intro q5 q28 31 q25 33 rfl rfl) (@Tropic.Op.subRow q5 q25 _)))
   have q56 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q28 _ (@Tropic.Lin.radd q5 q28 q24 _ (@Tropic.spot_intro q5 q28 25 q24 33 rfl rfl) q20 _ (@Tropic.spot_intro q5 q28 20 q20 33 rfl rfl) q8 _
     (@Tropic.spot_intro q5 q28 16 q8 33 rfl rfl) (@Tropic.Op.subRow q5 q8 q20))) _ q55
   have q57 := Tropic.Lin.ofZero _ _ true q23 _ (Tropic.Lin.rzPlus _ _ _ q54 _ q56)
   have q58 := @Iff.mp (q26 = Scale.R.val (Scale.res G q8 - Scale.res G q7 ^ 2) :) (Tropic.Good q5 false false (Tropic.Op.sub q5 q26 (q20 - Scale.R.val (Scale.res G q7 ^ 2))) :) (@Tropic.Op.eqSub q5 q26 _) (@Iff.mp _ _ (@RTrop.eq G _ _) a)
   have q59 := Tropic.Lin.ofGood _ _ _ q23 _ _ _ (@Tropic.spot_intro q5 q28 28 _ 33 rfl rfl) (Tropic.Step.of_zero _ _ true q58)
   have q63 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 q24) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q8) (@And.left _ _ (@N_trigger G c)))
   have q66 := Tropic.spot_intro q5 q28 13 (Tropic.Op.sub q5 q21 (Scale.R.val (Scale.res G q7 ^ 2) * Scale.R.val x) :) 33 rfl rfl
   have q67 := @Iff.mp (Scale.R.val (Scale.res G q8 * (x - y)) ≤ Scale.R.val (Scale.res G q7 ^ 2 * x) :) (Tropic.Good q5 true true (Tropic.Op.sub q5 q21 (Scale.R.val (Scale.res G q7 ^ 2) * Scale.R.val x)) :) (@Tropic.Op.leSub q5 q21 _)
     (@Iff.mp _ _ (@RTrop.le G _ _) e)
   have q75 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q5 q28 1 q6 33 rfl rfl) _ _ (Tropic.spot_intro q5 q28 16 q8 33 rfl rfl) q9 q10
   have q77 := Tropic.checked q5 q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 25)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 16))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 25)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 16)))))) 33 rfl rfl
   have q79 := fun (q73 : Tropic.Promo q5 true q8 q24) => have q74 := (Tropic.Step.cmp_link _ q12 _ _ (Tropic.Step.promo_cmp _ _ _ _ q73) (Tropic.Step.cmp_z _ _ _ _ q9) :); have q76 := (Tropic.Mag.weak _ _ _ q12 _ _
     (Tropic.spot_intro q5 q28 16 q8 33 rfl rfl) _ _ (Tropic.spot_intro q5 q28 25 q24 33 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q73) (Tropic.Step.cmp_z _ _ _ _ q9) (Tropic.Mag.twoMark q5 (Scale.v G)) :);
     have q78 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q28 25 q24 33 rfl rfl) _ _ (Tropic.spot_intro q5 q28 1 q6 33 rfl rfl) q63 q74 _ (Tropic.Mag.plus _ _ _ _ q75 _ q76) q77 :); (Tropic.Mag.finish _ _ q78 :)
   have q80 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q28 25 q24 33 rfl rfl) q79
   have q85 := fun (q83 : Tropic.Good q5 true true q8) => have q84 := (Tropic.Step.sign_zero q5 q8 (trop_hnatCast (N c)) q83 :); (Tropic.Step.cmp_z _ _ _ _ q9 q84 :)
   have q87 := fun (q71 : ¬Tropic.Promo q5 true q8 q20) => have q72 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q28 20 q20 33 rfl rfl) q71 :); have q81 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 33 20))) q72 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 25))) q80 :); have q82 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q28 _ q8 _ (@Tropic.Lin.radd q5 q28 q24 _
     (Tropic.spot_intro q5 q28 25 q24 33 rfl rfl) q20 _ (@Tropic.spot_intro q5 q28 20 q20 33 rfl rfl) q8 _ (Tropic.spot_intro q5 q28 16 q8 33 rfl rfl) (@Tropic.Op.subRow q5 q8 q20))) _ q81 :);
     (Tropic.Lin.finish q5 q28 true q8 true (Tropic.Pack.spot (Nat.pow 33 16)) (Tropic.spot_intro q5 q28 16 q8 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 25)) (Tropic.Pack.spot
        (Nat.pow 33 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 16)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 25))))) q82 0
        (@Tropic.checked q5 q28 _ 33 rfl rfl) q85 :)
   have q88 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q87)
   have q89 := Tropic.Step.cmp_link _ q12 _ _ q88 (Tropic.Step.cmp_z _ _ _ _ q9)
   have q97 := Tropic.Lin.ofZero _ _ false q16 _ (@Tropic.Lin.rzNeg q5 q28 _ (@Tropic.Lin.radd q5 q28 q19 _ (@Tropic.spot_intro q5 q28 11 q19 33 rfl rfl) _ _ (@Tropic.spot_intro q5 q28 12 _ 33 rfl rfl) q16 _
     (Tropic.spot_intro q5 q28 10 q16 33 rfl rfl) (@Tropic.Op.subRow q5 q16 _)))
   have q98 := Tropic.spot_intro q5 q28 12 (Tropic.Step.zero q5) 33 rfl rfl
   have q99 := Tropic.Lin.ofGood _ _ false q16 false _ _ q98 rfl
   have q115 := fun (q113 : ¬Tropic.Good q5 true false q20) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q87) (Tropic.Step.sign_cover _ _ q113)
   have q118 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q28 8 q18 33 rfl rfl) _ _ (Tropic.spot_intro q5 q28 9 q17 33 rfl rfl) _ _ (Tropic.spot_intro q5 q28 10 q16 33 rfl rfl) (Tropic.Op.subRow q5 q16 q17)
   have q119 := Tropic.Lin.rzPlus _ _ _ q118 _ (@Tropic.Lin.rzNeg q5 q28 _ (@Tropic.Lin.radd q5 q28 q19 _ (Tropic.spot_intro q5 q28 11 q19 33 rfl rfl) _ _ q98 q16 _ (Tropic.spot_intro q5 q28 10 q16 33 rfl rfl) (@Tropic.Op.subRow q5 q16 _)))
   have q120 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q5))
   have q121 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q19 _ q119) (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q98 q120)
   have q145 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q28 1 q6 33 rfl rfl)
   have q151 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ q145
   have q152 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q5 q28 1 q6 33 rfl rfl) _ _ (Tropic.spot_intro q5 q28 22 q7 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@M_trigger G c))) q10
   have q155 := Tropic.Mag.ofUnit _ _ q12 _ (Tropic.Mag.negUnit _ _ _ q145)
   have q158 := fun (q156 : Tropic.Good q5 false false q15) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q156)
   have q168 := fun (q165 : Tropic.Promo q5 true q2 q14) => have q166 := (Tropic.Step.cmp_link _ q12 _ _ (Tropic.Step.promo_cmp _ _ _ _ q165) (Tropic.Step.cmp_z _ _ _ _ q39) :); have q167 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q5 q28 0 q14 33 rfl rfl) _ _ (Tropic.spot_intro q5 q28 1 q6 33 rfl rfl) q47 q166 _ (@Tropic.Mag.plus q5 q28 _ _ (@Tropic.Mag.strong q5 q28 _ q12 q6 _ (Tropic.spot_intro q5 q28 1 q6 33 rfl rfl) q2 _
     (Tropic.spot_intro q5 q28 6 q2 33 rfl rfl) q39 q10) _ (@Tropic.Mag.weak q5 q28 _ q12 q2 _ (Tropic.spot_intro q5 q28 6 q2 33 rfl rfl) q14 _ (Tropic.spot_intro q5 q28 0 q14 33 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q165)
     (Tropic.Step.cmp_z _ _ _ _ q39) (Tropic.Mag.twoMark q5 (Scale.v G)))) (@Tropic.checked q5 q28 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q167 :)
   have q169 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q28 0 q14 33 rfl rfl) q168
   have q174 := fun (q172 : Tropic.Good q5 true true q2) => have q173 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (q c)) q172 :); (Tropic.Step.cmp_z _ _ _ _ q39 q173 :)
   have q176 := fun (q163 : ¬Tropic.Promo q5 true q2 q13) => have q164 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q28 3 q13 33 rfl rfl) q163 :); have q170 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 33 3))) q164 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0))) q169 :); have q171 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q28 _ q2 _ (@Tropic.Lin.radd q5 q28 q14 _
     (@Tropic.spot_intro q5 q28 0 q14 33 rfl rfl) q13 _ (Tropic.spot_intro q5 q28 3 q13 33 rfl rfl) q2 _ (Tropic.spot_intro q5 q28 6 q2 33 rfl rfl) (@Tropic.Op.subRow q5 q2 q13))) _ q170 :);
     (Tropic.Lin.finish q5 q28 true q2 true (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.spot_intro q5 q28 6 q2 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot
        (Nat.pow 33 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0))))) q171 0
        (@Tropic.checked q5 q28 _ 33 rfl rfl) q174 :)
   have q177 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q176)
   have q178 := Tropic.Step.cmp_link _ q12 _ _ q177 (Tropic.Step.cmp_z _ _ _ _ q39)
   have q179 := Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q5 q28 3 q13 33 rfl rfl) _ _ (Tropic.spot_intro q5 q28 2 q15 33 rfl rfl) (Tropic.Step.cost_lb q5 q13) q178 (Tropic.Mag.rootMark q5 q12)
   have q180 := Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q5 q28 6 q2 33 rfl rfl) _ _ (Tropic.spot_intro q5 q28 3 q13 33 rfl rfl) q177 (Tropic.Step.cmp_z _ _ _ _ q39) (Tropic.Mag.rootMark q5 q12)
   have q183 := fun (q154 : Tropic.Cmp q5 q12 q15 q6) => have q159 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q28 2 q15 33 rfl rfl) _ _ (Tropic.spot_intro q5 q28 1 q6 33 rfl rfl) q154 q158 (Tropic.Mag.rootMark q5 q12) :);
     have q160 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q28 2 q15 33 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q155 _ q159) (@Tropic.checked q5 q28 _ 33 rfl rfl) :); have q161 := (Tropic.Mag.marked _ _ _ _ _
     (Tropic.spot_intro q5 q28 2 q15 33 rfl rfl) q160 :); have q162 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q12 _ q145) _ q161 :); have q181 := (Tropic.Mag.plus _ _ _ _ q162 _ (Tropic.Mag.plus _ _ _ _ q179 _ q180) :);
     have q182 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q28 1 q6 33 rfl rfl) _ _ (Tropic.spot_intro q5 q28 6 q2 33 rfl rfl) q39 q10 _ q181 (@Tropic.checked q5 q28 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q182 :)
   let q184 := Tropic.Mag.join q5 (Tropic.Mag.join q5 q7 q2) (hnatCast (S c))
   have q185 := Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q5 q28 2 q15 33 rfl rfl) _ _ (Tropic.spot_intro q5 q28 3 q13 33 rfl rfl) (Tropic.Step.cost_ub _ _ q183) q158 (Tropic.Mag.twoMark q5 q184)
   have q186 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q5 q184 _ _ (@Tropic.Mag.rootMark q5 q184))
   have q187 := Tropic.Mag.plus _ _ _ _ q185 _ (Tropic.Mag.marked _ _ _ _ _ q38 q186)
   have q191 := Tropic.spot_intro q5 q28 17 (Scale.R.val x) 33 rfl rfl
   have q195 := @Iff.mp _ (Tropic.Cmp q5 q13 (Scale.R.val x) q6) (@RTrop.grow G (d c) x 1) hx
   have q200 := Tropic.spot_intro q5 q28 21 (Tropic.Step.cost q5 q7) 33 rfl rfl
   have q201 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q5 q184 _ _ (@Tropic.Mag.rootMark q5 q184))
   have q202 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q200 q201) 2
   have q203 := @Iff.mp _ (¬Tropic.Cmp q5 (hnatCast (S c)) q7 q6) (@Iff.refl _) (@And.right _ _ (@M_trigger G c))
   have q204 := Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q5 q28 22 q7 33 rfl rfl) _ _ q200 (Tropic.Step.cost_lb q5 q7) (Tropic.Step.cmp_z _ _ _ _ q203) (Tropic.Mag.twoMark q5 q184)
   have q205 := Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q5 q28 16 q8 33 rfl rfl) _ _ (Tropic.spot_intro q5 q28 20 q20 33 rfl rfl) q88 (Tropic.Step.cmp_z _ _ _ _ q9) (Tropic.Mag.twoMark q5 q184)
   have q206 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q204 2) _ q205
   have q212 := Tropic.spot_intro q5 q28 23 (hnatCast (S c)) 33 rfl rfl
   have q213 := Tropic.spot_intro q5 q28 24 (Tropic.Step.cost q5 (hnatCast (S c))) 33 rfl rfl
   have q214 := Tropic.Mag.marked _ _ _ _ _ q213 (@Tropic.Mag.rightMark q5 q184 _ _ (@Tropic.Mag.rootMark q5 q184))
   have q215 := @Iff.mp _ (¬Tropic.Cmp q5 q2 (hnatCast (S c)) q6) (@Iff.refl _) (@And.right _ _ (@S_trigger G c))
   have q216 := Tropic.Mag.weak _ _ _ q12 _ _ q212 _ _ q213 (Tropic.Step.cost_lb q5 (hnatCast (S c))) (Tropic.Step.cmp_z _ _ _ _ q215) (Tropic.Mag.twoMark q5 q184)
   have q217 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q184 _ q145) _ (Tropic.Mag.plus _ _ _ _ q214 _ q216)
   have q218 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q28 1 q6 33 rfl rfl) _ _ q212 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@S_trigger G c))) q10 _ q217 (@Tropic.checked q5 q28 _ 33 rfl rfl)
   have q229 := Tropic.spot_intro q5 q28 26 (q7 ^ 2 :) 33 rfl rfl
   have q239 := Tropic.spot_intro q5 q28 33 (Tropic.Op.sub q5 q25 (q8 - q7 ^ 2) :) 33 rfl rfl
   have q240 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q25 _) (@T_trigger G c))
   have q250 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q145)
   have q253 := Tropic.Mag.ofUnit _ _ (hnatCast (S c)) _ (Tropic.Mag.negUnit _ _ _ q145)
   have q254 := Tropic.Step.cmp_link _ q12 _ _ (Tropic.Step.cost_lb q5 q7) (Tropic.Step.cmp_z _ _ _ _ q203)
   have q256 := Tropic.checked q5 q28 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 21)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 33 21)))))) 33 rfl rfl
   have q258 := Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q5 q28 22 q7 33 rfl rfl) _ _ q200 (Tropic.Step.cost_lb q5 q7) (Tropic.Step.cmp_z _ _ _ _ q203) (Tropic.Mag.twoMark q5 (hnatCast (S c)))
   have q260 := Tropic.Mag.ofUnit _ _ (hnatCast (S c)) _ q145
   have q262 := fun (q252 : Tropic.Cmp q5 q12 (Tropic.Step.cost q5 q7) q6) => have q255 := (Tropic.Mag.weak _ _ _ _ _ _ q200 _ _ (Tropic.spot_intro q5 q28 1 q6 33 rfl rfl) q252 q254 (Tropic.Mag.twoMark q5 (hnatCast (S c))) :);
     have q257 := (Tropic.Mag.forceMark _ _ _ _ _ q200 _ (Tropic.Mag.plus _ _ _ _ q253 _ q255) q256 :); have q259 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q200 q257) _ q258 :); have q261 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q5 q28 1 q6 33 rfl rfl) _ _ (Tropic.spot_intro q5 q28 22 q7 33 rfl rfl) q203 q10 _ (Tropic.Mag.plus _ _ _ _ q260 _ q259) (@Tropic.checked q5 q28 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q261 :)
   have q263 := Tropic.Mag.weak _ _ _ q12 _ _ q200 _ _ (Tropic.spot_intro q5 q28 22 q7 33 rfl rfl) (Tropic.Step.cost_ub _ _ q262) q254 (Tropic.Mag.twoMark q5 (Scale.v G))
   have q270 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q28 25 q24 33 rfl rfl) _ _ (Tropic.spot_intro q5 q28 20 q20 33 rfl rfl) _ _ (Tropic.spot_intro q5 q28 16 q8 33 rfl rfl) (Tropic.Op.subRow q5 q8 q20)
   have q271 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q28 _ (@Tropic.Lin.radd q5 q28 q27 _ (Tropic.spot_intro q5 q28 30 q27 33 rfl rfl) q26 _ (@Tropic.spot_intro q5 q28 29 q26 33 rfl rfl) q25 _
     (Tropic.spot_intro q5 q28 31 q25 33 rfl rfl) (@Tropic.Op.subRow q5 q25 q26))) _ q270
   have q272 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q28 _ (@Tropic.Lin.radd q5 q28 _ _ (@Tropic.spot_intro q5 q28 32 _ 33 rfl rfl) _ _ q229 q8 _ (Tropic.spot_intro q5 q28 16 q8 33 rfl rfl) (@Tropic.Op.subRow q5 q8 _))) _
     (@Tropic.Lin.radd q5 q28 _ _ q239 _ _ (@Tropic.spot_intro q5 q28 32 _ 33 rfl rfl) q25 _ (Tropic.spot_intro q5 q28 31 q25 33 rfl rfl) (@Tropic.Op.subRow q5 q25 _))
   have q273 := Tropic.Lin.ofZero _ _ true q27 _ (Tropic.Lin.rzPlus _ _ _ q271 _ q272)
   have q298 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q28 20 q20 33 rfl rfl) _ _ (Tropic.spot_intro q5 q28 1 q6 33 rfl rfl) (@Scale.R.mod G (Scale.res G q8)) q89 (Tropic.Mag.rootMark q5 (Scale.v G))
   have q321 := Tropic.Lin.ofGood _ _ true q27 false _ _ q229 (Tropic.Step.pow_even q5 q7 (q7 ^ 2 :) 1 rfl)
   have q322 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q25 _) (@T_trigger G c))
   have q323 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 26)) q321 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 33))) (Tropic.Lin.ofGood _ _ _ q27 _ _ _ q239 q322)
   have q338 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q176)
   have q342 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q5 q28 2 q15 33 rfl rfl)
   have q344 := Tropic.checked q5 q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 33 1))) (Tropic.Pack.spot (Nat.pow 33 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3))))))) 33 rfl rfl
   have q346 := fun (q1 : ¬AlmostLE (d c) x y) => have q94 := (fun (q93 : ¬Grow (d c) 1 (max (x - y) 0)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q93) :); have q95 := (@Iff.mp _ (Tropic.Cmp q5 q13 q6 q16) (@RTrop.grow G (d c) 1 (max (x - y) 0))
     (Classical.byContradiction q94) :); have q104 := (fun (q96 : ¬Tropic.Good q5 false false q18) => have q100 := (Tropic.Op.maxComp q5 q17 (Tropic.Step.zero q5) q96 :); have q101 := (Tropic.Lin.ofGood _ _ false q16 false _ _
     (Tropic.spot_intro q5 q28 11 q19 33 rfl rfl) q100 :); have q102 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 12)) q99 (Tropic.Pack.spot (Nat.pow 33 11)) q101 :); (Tropic.Lin.finish q5 q28 false q16 false (Tropic.Pack.spot
     (Nat.pow 33 10)) (Tropic.spot_intro q5 q28 10 q16 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.Pack.spot (Nat.pow 33 12))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 33 10))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.Pack.spot (Nat.pow 33 11)))) (Tropic.Lin.plus _ _ _ _ _ q97 _ q102) 0 (@Tropic.checked q5 q28 _ 33 rfl rfl)
     (Tropic.Step.cmp_link _ _ _ _ q95 q10) :) :); have q106 := (fun (q92 : Tropic.Cmp q5 q12 q16 q18) => Tropic.Step.cmp_link _ _ _ _ q92 (Tropic.Step.cmp_link _ _ _ _ q95 q10) (Classical.byContradiction q104) :);
     have q107 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q28 8 q18 33 rfl rfl) q106 :); have q111 := (fun (q90 : ¬Tropic.Cmp q5 q12 q16 q17) => have q91 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q5 q28 9 q17 33 rfl rfl) q90 :); have q108 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))) q91 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))) q107 :);
     have q109 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q28 _ q16 _ (@Tropic.Lin.radd q5 q28 q18 _ (@Tropic.spot_intro q5 q28 8 q18 33 rfl rfl) q17 _ (@Tropic.spot_intro q5 q28 9 q17 33 rfl rfl) q16 _
     (Tropic.spot_intro q5 q28 10 q16 33 rfl rfl) (@Tropic.Op.subRow q5 q16 q17))) _ q108 :); (Tropic.Lin.finish q5 q28 false q16 true (Tropic.Pack.spot (Nat.pow 33 10)) (Tropic.spot_intro q5 q28 10 q16 33 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 8)) (Tropic.Pack.spot (Nat.pow 33 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))))) q109 0 (@Tropic.checked q5 q28 _ 33 rfl rfl) (Tropic.Step.cmp_link _ _ _ _ q95 q10) :) :); have q112 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q111)
     (Tropic.Step.cmp_link _ _ _ _ q95 q10) :); have q123 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q104) :); have q124 := (Tropic.Lin.ofGood _ _ _ q19 _ _ _ (Tropic.spot_intro q5 q28 8 q18 33 rfl rfl) q123 :);
     have q131 := (fun (q126 : Tropic.Good q5 true true q19) => have q127 := (Tropic.Step.sign_zero _ q19 (Tropic.Op.maxY q5 q17 (Tropic.Step.zero q5)) q126 :); have q128 := (Tropic.Lin.ofGood _ _ false q16 false _ _
     (Tropic.spot_intro q5 q28 11 q19 33 rfl rfl) q127 :); have q129 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 12)) q99 (Tropic.Pack.spot (Nat.pow 33 11)) q128 :); (Tropic.Lin.finish q5 q28 false q16 false (Tropic.Pack.spot
     (Nat.pow 33 10)) (Tropic.spot_intro q5 q28 10 q16 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.Pack.spot (Nat.pow 33 12))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 33 10))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.Pack.spot (Nat.pow 33 11)))) (Tropic.Lin.plus _ _ _ _ _ q97 _ q129) 0 (@Tropic.checked q5 q28 _ 33 rfl rfl)
     (Tropic.Step.cmp_link _ _ _ _ q95 q10) :) :); have q133 := (fun (q117 : ¬Tropic.Promo q5 true q19 q17) => have q122 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q28 9 q17 33 rfl rfl) q117 :);
     have q125 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))) q122 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))) q124 :); (Tropic.Lin.finish q5 q28 true q19 true (Tropic.Pack.spot (Nat.pow 33 11))
     (Tropic.spot_intro q5 q28 11 q19 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 8)) (Tropic.Pack.spot (Nat.pow 33 9))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 33 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.Pack.spot (Nat.pow 33 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))))))
     (Tropic.Pack.spot (Nat.pow 33 12))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))))) (Tropic.Lin.plus _ _ _ _ _ q121 _ q125) 0
     (@Tropic.checked q5 q28 _ 33 rfl rfl) q131 :) :); have q135 := (fun (q116 : ¬Tropic.Good q5 true false q17) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q133) (Tropic.Step.sign_cover _ _ q116) :);
     have q136 := (Tropic.Step.prod_sign q5 q20 q17 q21 rfl false false (Classical.byContradiction q115) (Classical.byContradiction q135) :); have q138 := (fun (q70 : Tropic.Good q5 true true q21) =>
     Tropic.Step.prod_nz q5 q20 q17 q21 rfl q89 q112 (Tropic.Step.sign_zero _ _ q136 q70) :); have q140 := (fun (q65 : (¬Tropic.Promo q5 true q21 (Scale.R.val (Scale.res G q7 ^ 2) * Scale.R.val x) :)) => have q68 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14))) (@Tropic.Lin.ofNotPromo q5 q28 q21 _ _ _ (@Tropic.spot_intro q5 q28 14 _ 33 rfl rfl) q65) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 13)))
     (Tropic.Lin.ofGood _ _ _ q21 _ _ _ q66 q67) :); have q69 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q28 _ q21 _ (@Tropic.Lin.radd q5 q28 _ _ (@Tropic.spot_intro q5 q28 13 _ 33 rfl rfl) _ _
     (@Tropic.spot_intro q5 q28 14 _ 33 rfl rfl) q21 _ (Tropic.spot_intro q5 q28 15 q21 33 rfl rfl) (@Tropic.Op.subRow q5 q21 _))) _ q68 :); (Tropic.Lin.finish q5 q28 true q21 true (Tropic.Pack.spot (Nat.pow 33 15))
     (Tropic.spot_intro q5 q28 15 q21 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 13)) (Tropic.Pack.spot (Nat.pow 33 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 15))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 13))))) q69 0 (@Tropic.checked q5 q28 _ 33 rfl rfl) q138 :) :); have q141 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q140) :); have q143 := (fun (q64 : Tropic.Good q5 false false q23) => Tropic.Step.cmp_link _ q12 _ _ q141 (Tropic.Step.prod_nz q5 q20 q17 q21 rfl q89 q112) (@Tropic.Step.prod_left q5 q23 _ _ rfl q64) :);
     have q148 := (fun (q146 : Tropic.Good q5 false false q22) => Tropic.Step.cmp_link _ q12 _ _ q141 (Tropic.Step.prod_nz q5 q20 q17 q21 rfl q89 q112) (@Tropic.Step.prod_left q5 q23 _ _ rfl (@Iff.mpr _ _
     (@Tropic.Step.pow_zero_link q5 q22 q23 1 rfl) q146)) :); have q149 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q5 q28 18 q22 33 rfl rfl) _ _ (Tropic.spot_intro q5 q28 19 q23 33 rfl rfl) _ rfl q148 :);
     have q150 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q149) :); have q194 := (fun (q192 : Tropic.Good q5 false false (Scale.R.val x)) => Tropic.Step.cmp_link _ q12 _ _ q141
     (Tropic.Step.prod_nz q5 q20 q17 q21 rfl q89 q112) (@Tropic.Step.prod_right q5 q23 _ _ rfl q192) :); have q198 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q28 q184 _ (@Tropic.Mag.negUnit q5 q28 _ (@Tropic.Mag.ofMul q5 q28 q20 _
     (Tropic.spot_intro q5 q28 20 q20 33 rfl rfl) q17 _ (Tropic.spot_intro q5 q28 9 q17 33 rfl rfl) q21 _ (Tropic.spot_intro q5 q28 15 q21 33 rfl rfl) rfl (Tropic.Step.prod_nz q5 q20 q17 q21 rfl q89 q112)))) _
     (@Tropic.Mag.ofUnit q5 q28 q184 _ (@Tropic.Mag.ofMul q5 q28 q23 _ (Tropic.spot_intro q5 q28 19 q23 33 rfl rfl) _ _ q191 _ _ (@Tropic.spot_intro q5 q28 14 _ 33 rfl rfl) rfl (@Tropic.Step.cmp_link q5 q12 q21 _ q141
     (Tropic.Step.prod_nz q5 q20 q17 q21 rfl q89 q112)))) :); have q199 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q28 q184 _ q149) _ q198 :); have q207 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q5 q28 10 q16 33 rfl rfl) _ _ (Tropic.spot_intro q5 q28 9 q17 33 rfl rfl) (Classical.byContradiction q111) (Tropic.Step.cmp_link _ _ _ _ q95 q10) (Tropic.Mag.twoMark q5 q184) :); have q231 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q5 q28 q184 _ (@Tropic.Mag.ofMul q5 q28 q23 _ (Tropic.spot_intro q5 q28 19 q23 33 rfl rfl) _ _ q191 _ _ (@Tropic.spot_intro q5 q28 14 _ 33 rfl rfl) rfl (@Tropic.Step.cmp_link q5 q12 q21 _ q141
     (Tropic.Step.prod_nz q5 q20 q17 q21 rfl q89 q112)))) _ (@Tropic.Mag.ofUnit q5 q28 q184 _ (@Tropic.Mag.ofPow q5 q28 q7 _ (Tropic.spot_intro q5 q28 22 q7 33 rfl rfl) _ _ q229 2 rfl (Tropic.Step.cmp_z _ _ _ _ q203))) :);
     have q232 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q28 q184 _ (@Tropic.Mag.negUnit q5 q28 _ (@Tropic.Mag.ofMul q5 q28 q20 _ (Tropic.spot_intro q5 q28 20 q20 33 rfl rfl) q17 _ (Tropic.spot_intro q5 q28 9 q17 33 rfl rfl) q21 _
     (Tropic.spot_intro q5 q28 15 q21 33 rfl rfl) rfl (Tropic.Step.prod_nz q5 q20 q17 q21 rfl q89 q112)))) _ q231 :); have q246 := (fun (q244 : Tropic.Good q5 true true q23) => Tropic.Step.cmp_link _ q12 _ _ q141
     (Tropic.Step.prod_nz q5 q20 q17 q21 rfl q89 q112) (@Tropic.Step.prod_left q5 q23 _ _ rfl (@Tropic.Step.sign_zero q5 q23 (@Tropic.Step.pow_even q5 q22 q23 1 rfl) q244)) :); have q251 := (Tropic.Mag.plus _ _ _ _ q250 _
     (@Tropic.Mag.plus q5 q28 _ _ q150 _ (@Tropic.Mag.times q5 q28 _ _ (@Tropic.Mag.scaleLB q5 q28 _ q7 _ q200) 2)) :); have q334 := (fun (q50 : Tropic.Cmp q5 q12 q13 q2) => have q188 := (Tropic.Mag.plus _ _ _ _ q187 _
     (@Tropic.Mag.plus q5 q28 q184 _ (@Tropic.Mag.weak q5 q28 q184 q12 q2 _ (Tropic.spot_intro q5 q28 6 q2 33 rfl rfl) _ _ q38 (Tropic.Step.cost_lb q5 q2) (Tropic.Step.cmp_z _ _ _ _ q39) (Tropic.Mag.twoMark q5 q184)) _
     (@Tropic.Mag.weak q5 q28 q184 q12 q13 _ (Tropic.spot_intro q5 q28 3 q13 33 rfl rfl) q2 _ (Tropic.spot_intro q5 q28 6 q2 33 rfl rfl) q50 q178 (Tropic.Mag.twoMark q5 q184))) :); have q189 := (Tropic.Mag.forceMark _ _ _ _ _
     (Tropic.spot_intro q5 q28 2 q15 33 rfl rfl) _ q188 (@Tropic.checked q5 q28 _ 33 rfl rfl) :); have q190 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q28 1 q6 33 rfl rfl) _ _
     (Tropic.spot_intro q5 q28 10 q16 33 rfl rfl) q95 q10 q189 :); have q196 := (Tropic.Mag.weak _ _ _ _ _ _ q191 _ _ (Tropic.spot_intro q5 q28 1 q6 33 rfl rfl) q195 q194 q189 :); have q197 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q5 q28 _ _ q145) _ (Tropic.Mag.plus _ _ _ _ q190 _ q196) :); have q220 := (fun (q153 : Tropic.Cmp q5 q12 q22 q7) => have q208 := (Tropic.Mag.plus _ _ _ _ q207 _ (@Tropic.Mag.plus q5 q28 q184 _
     (@Tropic.Mag.weak q5 q28 q184 q12 q21 _ (Tropic.spot_intro q5 q28 15 q21 33 rfl rfl) _ _ (@Tropic.spot_intro q5 q28 14 _ 33 rfl rfl) q141 (Tropic.Step.prod_nz q5 q20 q17 q21 rfl q89 q112) (Tropic.Mag.twoMark q5 q184)) _
     (@Tropic.Mag.times q5 q28 q184 _ (@Tropic.Mag.weak q5 q28 q184 q12 q22 _ (Tropic.spot_intro q5 q28 18 q22 33 rfl rfl) q7 _ (Tropic.spot_intro q5 q28 22 q7 33 rfl rfl) q153 q148 (Tropic.Mag.twoMark q5 q184)) 2)) :);
     have q209 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q202 _ q206) _ q208 :); have q210 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q197 _ q199) _ q209 :); have q211 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q5 q28 1 q6 33 rfl rfl) _ _ (Tropic.spot_intro q5 q28 16 q8 33 rfl rfl) q9 q10 _ q210 (@Tropic.checked q5 q28 _ 33 rfl rfl) :); have q219 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q211 q218)
     (@Tropic.Mag.forceOut q5 q28 q184 _ q6 _ (Tropic.spot_intro q5 q28 1 q6 33 rfl rfl) q7 _ (Tropic.spot_intro q5 q28 22 q7 33 rfl rfl) q203 q10 _ (@Tropic.Mag.plus q5 q28 q184 _ (Tropic.Mag.ofUnit _ _ q184 _ q145) _
     (@Tropic.Mag.plus q5 q28 q184 _ (Tropic.Mag.marked _ _ _ _ _ q200 q201) _ q204)) (@Tropic.checked q5 q28 _ 33 rfl rfl)) :); (Tropic.Mag.finish _ _ q219 :) :); have q221 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _
     (Tropic.spot_intro q5 q28 22 q7 33 rfl rfl) _ _ (Tropic.spot_intro q5 q28 18 q22 33 rfl rfl) q220 (Tropic.Step.cmp_z _ _ _ _ q203) :); have q227 := (fun (q62 : Tropic.Promo q5 false q23 q24) =>
     have q144 := (Tropic.Step.cmp_link _ q12 _ _ (Tropic.Step.promo_cmp _ _ _ _ q62) q143 :); have q222 := (Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q5 q28 19 q23 33 rfl rfl) _ _ (Tropic.spot_intro q5 q28 25 q24 33 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q62) q143 (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q223 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q221 2) _ q222 :); have q224 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.times _ _ _ _ q152 2) _ q223 :); have q225 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q151 _ q150) _ q224 :); have q226 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q28 25 q24 33 rfl rfl) _ _
     (Tropic.spot_intro q5 q28 1 q6 33 rfl rfl) q63 q144 _ q225 (@Tropic.checked q5 q28 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q226 :) :); have q228 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q5 q28 25 q24 33 rfl rfl) q227 :); have q238 := (fun (q230 : (Tropic.Cmp q5 q12 q23 (q7 ^ 2) :)) => have q233 := (Tropic.Mag.plus _ _ _ _ q207 _ (@Tropic.Mag.plus q5 q28 q184 _ (@Tropic.Mag.weak q5 q28 q184 q12 q21 _
     (Tropic.spot_intro q5 q28 15 q21 33 rfl rfl) _ _ (@Tropic.spot_intro q5 q28 14 _ 33 rfl rfl) q141 (Tropic.Step.prod_nz q5 q20 q17 q21 rfl q89 q112) (Tropic.Mag.twoMark q5 q184)) _ (@Tropic.Mag.weak q5 q28 q184 q12 q23 _
     (Tropic.spot_intro q5 q28 19 q23 33 rfl rfl) _ _ q229 q230 q143 (Tropic.Mag.twoMark q5 q184))) :); have q234 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q202 _ q206) _ q233 :); have q235 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q197 _ q232) _ q234 :); have q236 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q28 1 q6 33 rfl rfl) _ _ (Tropic.spot_intro q5 q28 16 q8 33 rfl rfl) q9 q10 _ q235
     (@Tropic.checked q5 q28 _ 33 rfl rfl) :); have q237 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q236 q218) (@Tropic.Mag.forceOut q5 q28 q184 _ q6 _ (Tropic.spot_intro q5 q28 1 q6 33 rfl rfl) q7 _
     (Tropic.spot_intro q5 q28 22 q7 33 rfl rfl) q203 q10 _ (@Tropic.Mag.plus q5 q28 q184 _ (Tropic.Mag.ofUnit _ _ q184 _ q145) _ (@Tropic.Mag.plus q5 q28 q184 _ (Tropic.Mag.marked _ _ _ _ _ q200 q201) _ q204))
     (@Tropic.checked q5 q28 _ 33 rfl rfl)) :); (Tropic.Mag.finish _ _ q237 :) :); have q241 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 26))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q229 q238)
     (Tropic.Pack.spot (Nat.pow 33 33)) (Tropic.Lin.ofGood _ _ _ q23 _ _ _ q239 q240) :); have q242 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 25)) q228 _ q241 :); have q248 := (fun (q53 : ¬Tropic.Promo q5 true q23 q27) =>
     have q60 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q28 30 q27 33 rfl rfl) q53 :); have q61 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 28))) q59 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 33 30))) q60 :); have q243 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q57 _ q61) _ q242 :); (Tropic.Lin.finish q5 q28 true q23 true (Tropic.Pack.spot (Nat.pow 33 19)) (Tropic.spot_intro q5 q28 19 q23 33 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 27)) (Tropic.Pack.spot (Nat.pow 33 19))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 33 20))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 28)) (Tropic.Pack.spot (Nat.pow 33 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 29)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 33 30)) (Tropic.Pack.spot (Nat.pow 33 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 31)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 25))
     (Tropic.Pack.spot (Nat.pow 33 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 16))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 32)) (Tropic.Pack.spot (Nat.pow 33 26))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 33 16)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 33)) (Tropic.Pack.spot (Nat.pow 33 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 31))))))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 30))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 25)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 33 26))) (Tropic.Pack.spot (Nat.pow 33 33))))) q243 0 (@Tropic.checked q5 q28 _ 33 rfl rfl) q246 :) :); have q249 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q248) :); have q264 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.times _ _ _ _ q263 2) _ (@Tropic.Mag.plus q5 q28 _ _ (Tropic.Mag.times _ _ _ _ q221 2) _ (@Tropic.Mag.weak q5 q28 _ q12 q23 _ (Tropic.spot_intro q5 q28 19 q23 33 rfl rfl) q27 _
     (Tropic.spot_intro q5 q28 30 q27 33 rfl rfl) q249 q143 (Tropic.Mag.twoMark q5 (Scale.v G)))) :); have q266 := (fun (q52 : ¬Tropic.Cmp q5 (Scale.v G) q6 q27) => have q265 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q5 q28 30 q27 33 rfl rfl) _ _ (Tropic.spot_intro q5 q28 1 q6 33 rfl rfl) q52 (Tropic.Step.cmp_link _ q12 _ _ q249 q143) _ (Tropic.Mag.plus _ _ _ _ q251 _ q264) (@Tropic.checked q5 q28 _ 33 rfl rfl) :);
     (Tropic.Mag.finish _ _ q265 :) :); have q268 := (fun (q51 : Tropic.Cmp q5 (Scale.v G) q25 q6) => @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 q27) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q25) q51)
     (Classical.byContradiction q266) :); have q287 := (fun (q285 : Tropic.Good q5 true true q25) => have q286 := (Tropic.Step.sign_zero q5 q25 (trop_hnatCast (T c)) q285 :); (Tropic.Step.cmp_z _ _ _ _ q268 q286 :) :); have q295 := (fun
     (q274 : Tropic.Promo q5 false q27 q26) => have q275 := (Tropic.Step.cmp_link _ q12 _ _ (Tropic.Step.promo_cmp _ _ _ _ q274) (Tropic.Step.cmp_link _ q12 _ _ q249 q143) :); have q276 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q5 q28 29 q26 33 rfl rfl) _ _ (Tropic.spot_intro q5 q28 1 q6 33 rfl rfl) (@Scale.R.mod G (Scale.res G q25)) q275 (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q280 := (fun (q278 : Tropic.Promo q5 true q25 q26) =>
     have q279 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q28 1 q6 33 rfl rfl) _ _ (Tropic.spot_intro q5 q28 31 q25 33 rfl rfl) q268 q10 _ (@Tropic.Mag.plus q5 q28 _ _ q276 _ (@Tropic.Mag.weak q5 q28 _ q12 q25 _
     (Tropic.spot_intro q5 q28 31 q25 33 rfl rfl) q26 _ (Tropic.spot_intro q5 q28 29 q26 33 rfl rfl) (@Tropic.Step.promo_cmp q5 q25 q26 _ q278) (@Tropic.Step.cmp_z q5 _ q25 q6 q268) (Tropic.Mag.twoMark q5 (Scale.v G))))
     (@Tropic.checked q5 q28 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q279 :) :); have q281 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q28 29 q26 33 rfl rfl) q280 :); have q289 := (fun
     (q277 : ¬Tropic.Promo q5 true q25 q27) => have q282 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q28 30 q27 33 rfl rfl) q277 :); have q283 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 33 29))) q281 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 30))) q282 :); have q284 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q28 _ q25 _ (@Tropic.Lin.radd q5 q28 q27 _
     (Tropic.spot_intro q5 q28 30 q27 33 rfl rfl) q26 _ (Tropic.spot_intro q5 q28 29 q26 33 rfl rfl) q25 _ (Tropic.spot_intro q5 q28 31 q25 33 rfl rfl) (@Tropic.Op.subRow q5 q25 q26))) _ q283 :); (Tropic.Lin.finish q5 q28 true q25 true
     (Tropic.Pack.spot (Nat.pow 33 31)) (Tropic.spot_intro q5 q28 31 q25 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 30)) (Tropic.Pack.spot (Nat.pow 33 29))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 33 31)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 30))))) q284 0 (@Tropic.checked q5 q28 _ 33 rfl rfl) q287 :) :);
     have q290 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q289) :); have q291 := (Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q5 q28 31 q25 33 rfl rfl) _ _ (Tropic.spot_intro q5 q28 30 q27 33 rfl rfl) q290
     (Tropic.Step.cmp_z _ _ _ _ q268) (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q292 := (Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q5 q28 30 q27 33 rfl rfl) _ _ (Tropic.spot_intro q5 q28 29 q26 33 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q274) (Tropic.Step.cmp_link _ q12 _ _ q249 q143) (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q293 := (Tropic.Mag.plus _ _ _ _ q276 _ (Tropic.Mag.plus _ _ _ _ q291 _ q292) :);
     have q294 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q28 1 q6 33 rfl rfl) _ _ (Tropic.spot_intro q5 q28 31 q25 33 rfl rfl) q268 q10 _ q293 (@Tropic.checked q5 q28 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q294 :) :);
     have q296 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q28 29 q26 33 rfl rfl) q295 :); have q305 := (fun (q300 : Tropic.Promo q5 true q25 q26) => have q301 := (Tropic.Step.cmp_link _ q12 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q300) (Tropic.Step.cmp_z _ _ _ _ q268) :); have q302 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q28 29 q26 33 rfl rfl) _ _ (Tropic.spot_intro q5 q28 1 q6 33 rfl rfl) (@Scale.R.mod G
     (Scale.res G q25)) q301 (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q303 := (Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q5 q28 31 q25 33 rfl rfl) _ _ (Tropic.spot_intro q5 q28 29 q26 33 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q300) (Tropic.Step.cmp_z _ _ _ _ q268) (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q304 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q28 1 q6 33 rfl rfl) _ _
     (Tropic.spot_intro q5 q28 31 q25 33 rfl rfl) q268 q10 _ (Tropic.Mag.plus _ _ _ _ q302 _ q303) (@Tropic.checked q5 q28 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q304 :) :); have q306 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q5 q28 29 q26 33 rfl rfl) q305 :); have q311 := (fun (q299 : ¬Tropic.Promo q5 true q25 q27) => have q307 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q28 30 q27 33 rfl rfl) q299 :);
     have q308 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 29))) q306 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 30))) q307 :); have q309 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q28 _ q25 _
     (@Tropic.Lin.radd q5 q28 q27 _ (Tropic.spot_intro q5 q28 30 q27 33 rfl rfl) q26 _ (Tropic.spot_intro q5 q28 29 q26 33 rfl rfl) q25 _ (Tropic.spot_intro q5 q28 31 q25 33 rfl rfl) (@Tropic.Op.subRow q5 q25 q26))) _ q308 :);
     (Tropic.Lin.finish q5 q28 true q25 true (Tropic.Pack.spot (Nat.pow 33 31)) (Tropic.spot_intro q5 q28 31 q25 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 30)) (Tropic.Pack.spot
     (Nat.pow 33 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 31)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 30))))) q309 0
     (@Tropic.checked q5 q28 _ 33 rfl rfl) q287 :) :); have q312 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q311) :); have q313 := (Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q5 q28 31 q25 33 rfl rfl) _ _
     (Tropic.spot_intro q5 q28 30 q27 33 rfl rfl) q312 (Tropic.Step.cmp_z _ _ _ _ q268) (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q317 := (fun (q297 : Tropic.Cmp q5 q12 q27 q20) => have q314 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q5 q28 30 q27 33 rfl rfl) _ _ (Tropic.spot_intro q5 q28 20 q20 33 rfl rfl) q297 (Tropic.Step.cmp_link _ q12 _ _ q249 q143) (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q315 := (Tropic.Mag.plus _ _ _ _ q298 _
     (Tropic.Mag.plus _ _ _ _ q313 _ q314) :); have q316 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q28 1 q6 33 rfl rfl) _ _ (Tropic.spot_intro q5 q28 31 q25 33 rfl rfl) q268 q10 _ q315
     (@Tropic.checked q5 q28 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q316 :) :); have q318 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q28 20 q20 33 rfl rfl) q317 :); have q319 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 33 29)) q296 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 20))) q318 :); have q326 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q311) :); have q328 := (fun
     (q269 : ¬Tropic.Promo q5 true q27 q24) => have q320 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q28 25 q24 33 rfl rfl) q269 :); have q324 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 33 25))) q320 _ q323 :); have q325 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q273 _ q319) _ q324 :); (Tropic.Lin.finish q5 q28 true q27 true (Tropic.Pack.spot (Nat.pow 33 30))
     (Tropic.spot_intro q5 q28 30 q27 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 30)) (Tropic.Pack.spot
     (Nat.pow 33 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 31))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 25)) (Tropic.Pack.spot (Nat.pow 33 20))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 33 16))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 32)) (Tropic.Pack.spot (Nat.pow 33 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 16)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 33)) (Tropic.Pack.spot (Nat.pow 33 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 31)))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 29)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 33 20))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 25))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 26)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 33)))))) q325 0
     (@Tropic.checked q5 q28 _ 33 rfl rfl) q326 :) :); have q329 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q328) :); have q330 := (Tropic.Step.cmp_link _ q12 _ _ q329 (Tropic.Step.cmp_link _ q12 _ _ q249 q143) :);
     have q331 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q5 q28 25 q24 33 rfl rfl) _ _ (Tropic.spot_intro q5 q28 1 q6 33 rfl rfl) q63 q330 :); have q332 := (Tropic.Mag.plus _ _ _ _ q331 _
     (@Tropic.Mag.plus q5 q28 _ _ q313 _ (@Tropic.Mag.weak q5 q28 _ q12 q27 _ (Tropic.spot_intro q5 q28 30 q27 33 rfl rfl) q24 _ (Tropic.spot_intro q5 q28 25 q24 33 rfl rfl) q329 (Tropic.Step.cmp_link _ q12 _ _ q249 q143)
     (Tropic.Mag.twoMark q5 (Scale.v G)))) :); have q333 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q28 1 q6 33 rfl rfl) _ _ (Tropic.spot_intro q5 q28 31 q25 33 rfl rfl) q268 q10 _ q332
     (@Tropic.checked q5 q28 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q333 :) :); have q335 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q28 6 q2 33 rfl rfl) q334 :); have q340 := (fun
     (q48 : ¬Tropic.Promo q5 false q13 q14) => have q336 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q28 0 q14 33 rfl rfl) q48 :); have q337 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 33 6))) q335 (Tropic.Pack.spot (Nat.pow 33 0)) q336 :); (Tropic.Lin.finish q5 q28 true q13 true (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.spot_intro q5 q28 3 q13 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6)))
     (Tropic.Pack.spot (Nat.pow 33 0)))) (Tropic.Lin.plus _ _ _ _ _ q49 _ q337) 0 (@Tropic.checked q5 q28 _ 33 rfl rfl) q338 :) :); have q341 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q340) :);
     have q343 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q250 _ q342) _ (@Tropic.Mag.plus q5 q28 _ _ (@Tropic.Mag.weak q5 q28 _ q12 q15 _ (Tropic.spot_intro q5 q28 2 q15 33 rfl rfl) q13 _
     (Tropic.spot_intro q5 q28 3 q13 33 rfl rfl) (Tropic.Step.cost_ub _ _ q183) q158 (Tropic.Mag.twoMark q5 (Scale.v G))) _ (@Tropic.Mag.weak q5 q28 _ q12 q13 _ (Tropic.spot_intro q5 q28 3 q13 33 rfl rfl) q14 _
     (Tropic.spot_intro q5 q28 0 q14 33 rfl rfl) q341 q178 (Tropic.Mag.twoMark q5 (Scale.v G)))) :); have q345 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q28 0 q14 33 rfl rfl) _ _
     (Tropic.spot_intro q5 q28 1 q6 33 rfl rfl) q47 (Tropic.Step.cmp_link _ q12 _ _ q341 q178) _ q343 q344 :); (Tropic.Mag.finish _ _ q345 :)
   exact Classical.byContradiction q346)

namespace Convolution.Good
variable {d : I → ℕˢ} {f : I → (X ⟶ₕ Z)}
variable {u : Beat c X} {v : Beat c Z} (h : Good c d f u v)
include h

theorem early (j : I) (hz : d j = 0) (hl : ∀ i, i ≠ j → d i ≠ 0)
    (s t : c.Lane) (le : hval s ≤ hval t) :
    (Hom.eval _ (c.encode (hval s))).comp (ray c d f t) =
      if s = t then f j else 0 := by
  have ld := h.ld
  have lf := h.lf
  have key (i) (e : c.encode (hval s) = c.encode (hval t + d i)) :
      s = t ∧ d i = 0 := by
    have a : hval s < c.N := by
      have := c.lane_bound s (h.bound i)
      (suffices q0 : ∀ (capture : ℕ) (s : Fin capture) (capture_1 capture_2 : ℕ), s.val + capture_1 < capture_2 → s.val < capture_2 from (by
          set_option backward.isDefEq.respectTransparency false in
          have q38 := fun (q1 : ShelfModel.Stage) => have q36 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (Clock.T c) q2) => have q34 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fin (q2 (q4.run i)))
            (q6 : Rep q4.stage s q5) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.T c) _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
            have q12 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin (Clock.T c)) _ s _ q5 q11 q6 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 (Clock.T c) s) _ q12 :); have q14 := (Transfer.Prog.models_push _
            (fun ρ => ℕ) (fixed ℕ) _ (hval s) _ (fun i => (q5 i).val) (@Transfer.Prog.models_empty q4.stage) q13 :); have q32 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q4.stage (d i) q7) => have q15 := (Transfer.Prog.models_push _
            (fun ρ => ℕ) (fixed ℕ) _ (d i) _ q7 q14 q8 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (hval s) (d i)) _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
            (hval s + d i) _ (fun i => (q5 i).val + q7 i) (@Transfer.Prog.models_empty q4.stage) q16 :); have q30 := (fun (q9 : ShelfModel.Sample → ℕ) (q10 : Rep q4.stage (Clock.N c) q9) => have q18 := (Transfer.Prog.models_push _ (fun ρ =>
            ℕ) (fixed ℕ) _ (Clock.N c) _ q9 q17 q10 :); have q19 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q18 :); have q29 := (fun (q20 : Reidx q4.stage) (q21 : ∀ (i : ShelfModel.Sample), (q5 (q20.run i)).val + q7
            (q20.run i) < q9 (q20.run i)) => have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 (Clock.T c) s) _ (@Transfer.Prog.models_push _ _ _ _ _ s _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
            (@Transfer.Prog.models_empty q20.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx q3 q4) q20)) (@Rep.reidx _ _ _ s q5 q6 q20)) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval s) _ (fun i => (q5
            (q20.run i)).val) (@Transfer.Prog.models_empty q20.stage) q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.N c) _ (fun i => q9 (q20.run i)) q23 (Rep.reidx q10 q20) :);
            have q25 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q24 :); have q27 := (fun (q26 : ShelfModel.Sample) => q0 _ _ _ _ (q21 q26) :); (Transfer.doneBase q20.stage _ (Transfer.finish _ _ q25 q27) :) :);
            (Transfer.dischargeProof _ _ _ this _ q19 q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage Type ℕ) q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage Type ℕ) q32 :) :);
            (Transfer.discharge _ _ (Clock.Lane c) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q34 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q36 :)
          exact Transfer.doneClose _ _ q38); clear s le e this; intro capture s capture capture this); omega
    have b := congrArg hval e
    rw [c.val_encode a,c.val_encode (c.lane_bound _ (h.bound _))] at b
    generalize d i = n at *
    (suffices q0 : ∀ (capture : ℕ), ∀ (x29 : Fin capture), ∀ (x30 : Fin capture), (x29.val ≤ x30.val) → ∀ (x32 : ℕ), (x29.val = x30.val + x32) → @And (x29 = x30) (@Eq ℕ x32 (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0)) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q45 := fun (q1 : ShelfModel.Stage) => have q43 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (Clock.T c) q2) => have q41 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fin (q2 (q4.run i)))
          (q6 : Rep q4.stage s q5) => have q39 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Fin (q2 (q4.run (q7.run i)))) (q9 : Rep q7.stage t q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
          (Clock.T c) _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin (Clock.T c)) _ s _ (fun i => q5
          (q7.run i)) q10 (Rep.reidx q6 q7) :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 (Clock.T c) s) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval s) _ (fun i => (q5
          (q7.run i)).val) (@Transfer.Prog.models_empty q7.stage) q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin (Clock.T c)) _ t _ q8 q10 q9 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1
          (Clock.T c) t) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval t) _ (fun i => (q8 i).val) q13 q15 :); have q17 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q16 :); have q38 := (fun
          (q18 : Reidx q7.stage) (q19 : ∀ (i : ShelfModel.Sample), (q5 (q7.run (q18.run i))).val ≤ (q8 (q18.run i)).val) => have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 (Clock.T c) s) _
          (@Transfer.Prog.models_push _ _ _ _ _ s _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q4) q7) q18)) (@Rep.reidx _ _ _ s _
          (Rep.reidx q6 q7) q18)) :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 (Clock.T c) t) _ (@Transfer.Prog.models_push _ _ _ _ _ t _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
          (@Transfer.Prog.models_empty q18.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q4) q7) q18)) (@Rep.reidx _ _ _ t q8 q9 q18)) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval t) _ (fun i => (q8
          (q18.run i)).val) (@Transfer.Prog.models_empty q18.stage) q23 :); have q36 := (fun (q20 : ShelfModel.Sample → ℕ) (q21 : Rep q18.stage n q20) => have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q20 q24 q21 :);
          have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (hval t) n) _ q25 :); have q34 := (fun (q27 : Reidx q18.stage) (q28 : ∀ (i : ShelfModel.Sample), (q5 (q7.run (q18.run (q27.run i)))).val = (q8
          (q18.run (q27.run i))).val + q20 (q27.run i)) => have q29 := (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx q21 q27) (@Transfer.tr_std q27.stage ℕ 0) :); have q30 := (Transfer.tr_and _ _ _ _ (@Transfer.tr_eq _ _ _ s t _ _
          (@Rep.reidx _ _ _ s _ (@Rep.reidx _ _ _ s _ (Rep.reidx q6 q7) q18) q27) (@Rep.reidx _ _ _ t _ (@Rep.reidx _ _ _ t q8 q9 q18) q27)) q29 :); have q32 := (fun (q31 : ShelfModel.Sample) => q0 _ _ _ (q19 (q27.run q31)) _ (q28 q31) :);
          (Transfer.doneBase q27.stage _ (Transfer.finish _ _ q30 q32) :) :); (Transfer.dischargeProof _ _ _ b _ (Transfer.tr_eq _ _ (hval s) _ _ _ q22 q26) q34 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q18.stage Type ℕ) q36 :) :); (Transfer.dischargeProof _ _ _ le _ q17 q38 :) :); (Transfer.discharge _ _ (Clock.Lane c) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q4))) q39 :) :); (Transfer.discharge _ _ (Clock.Lane c) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
          (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q41 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q43 :)
        exact Transfer.doneClose _ _ q45); clear s t le a n e b; intro capture s t le n b); omega
  rw [ray,comp_sum (hf := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp J) (legal_auto X J)) (legal_auto Z J)) (legal_auto (Obj.pi fun j => Z) J)) (Plot.app (Plot.app (Plot.app
                               (Plot.app (legal_single J) (legal_auto (Clock.Time c) J)) (plot_proof fun i => Clock.small_Time c)) (plot_fun fun J_1 r x a => legal_auto Z J_1)) (Plot.app (Clock.legal_encode c J) (Transfer.Prog.plot_read
                               ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
                               (fixed ℕ) Transfer.Prog.empty (hval t)) J) (Plot.app (ld J) a)))))) (Plot.app (lf J) a)), Hom.sum_eq_single j]
  · by_cases e : s = t
    · subst t; rw [if_pos rfl,hz,show hval s + 0 = hval s by (suffices q0 : ∀ (capture : ℕ), ∀ (x23 : Fin capture), @Eq ℕ (@HAdd.hAdd ℕ ℕ ℕ _ x23.val (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0)) x23.val from (by
                                                                 set_option backward.isDefEq.respectTransparency false in
                                                                 have q20 := fun (q1 : ShelfModel.Stage) => have q18 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (Clock.T c) q2) => have q16 := (fun (q4 : Reidx q1)
                                                                   (q5 : (i : ShelfModel.Sample) → Fin (q2 (q4.run i))) (q6 : Rep q4.stage s q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.T c) _ (fun i => q2
                                                                   (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin (Clock.T c)) _ s _ q5 q7 q6 :);
                                                                   have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 (Clock.T c) s) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval s) _ (fun i =>
                                                                   (q5 i).val) (@Transfer.Prog.models_empty q4.stage) q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) q10
                                                                   (@Transfer.tr_std q4.stage ℕ 0) :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (hval s) 0) _ q11 :); have q14 := (fun
                                                                   (q13 : ShelfModel.Sample) => q0 (q2 (q4.run q13)) (q5 q13) :); have q15 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ (hval s) _ _ q12 q9) q14 :);
                                                                   (Transfer.doneBase q4.stage _ q15 :) :); (Transfer.discharge _ _ (Clock.Lane c) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                                                                   (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q18 :)
                                                                 exact Transfer.doneClose _ _ q20); clear s le key; intro capture s); simp]
      ext; (rename_i p4_1 p4_2; exact of_eq_true (Eq.trans (congrFun' (congrArg Eq (Eq.trans (comp_apply (eval (fun a => Z) (Clock.encode c (hval s))) (comp (single (fun x => Z) (Clock.encode c (hval s))) (f j)) p4_2) (Eq.trans (congrArg
        (apply (eval (fun a => Z) (Clock.encode c (hval s)))) (comp_apply (single (fun x => Z) (Clock.encode c (hval s))) (f j) p4_2)) (eval_single_self (_root_.id fun I => plot_fun fun J r x a => legal_auto Z J))))) (apply (f j) p4_2))
        (eq_self (apply (f j) p4_2))))
    rw [if_neg e]
    ext; simp only [comp_apply,eval_apply,zero_apply]
    exact eval_single_of_ne (hA := by exact fun I => plot_fun fun J r x a => legal_auto Z J) fun n => e (key j n).1
  intro i hi; ext
  simp only [comp_apply,eval_apply,zero_apply]
  exact eval_single_of_ne (hA := by exact fun I => plot_fun fun J r x a => legal_auto Z J) fun n => hl i hi (key i n).2

theorem conv_image (U : X.Sub) :
    (conv c d f).image (Sub.pi fun _ => U) = ⋁ₕ t, (ray c d f t).image U := by
  have ld := h.ld
  have lf := h.lf
  rw [conv,image_copi_pi (hA := by exact fun I => plot_fun fun J r x a => legal_auto X J) (hf := by exact fun I_1 => Plot.app (Plot.app (legal_ray c I_1) (ld I_1)) (lf I_1)) (hU := by exact fun I => plot_fun fun J r x a => legal_auto U J)]

/-- Leading-term rank: unique zero delay gives triangular rank lower bound. -/
theorem leading (j : I) (hz : d j = 0) (hl : ∀ i, i ≠ j → d i ≠ 0)
    (U : X.Sub) (hu : u.Stable U) :
    G.res c.T * ((f j).image U).dim ≤ G.res c.N *
      ravg fun z => ((tuned c v d f z).image U).dim := by
  have ld := h.ld
  have lf := h.lf
  have a := h.bound_dim U hu
  rw [h.conv_image, sum_eq_mul_ravg (h := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Sub.legal_dim J) (legal_auto Z J)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_image J) (legal_auto X J)) (legal_auto Z J))
    (Plot.app (Plot.app (Plot.app (legal_tuned c v J) (ld J)) (lf J)) a)) (legal_auto U J))) _, hcard_hFin] at a
  apply le_trans _ a
  have k : (Scale.sum fun _ : c.Lane => ((f j).image U).dim) = _ :=
    Scale.sum_const _
  rw [hcard_hFin] at k
  rw [← k]
  refine Sub.peel (hw := by exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℝ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J)
    (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
    (fixed ℕ) Transfer.Prog.empty (Clock.T c)) J) a)))) (hU := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (legal_image J) (legal_auto X J)) (legal_auto (Stage Z (Clock.N c)) J)) (Plot.app (Plot.app
                                                                    (Plot.app (legal_ray c J) (ld J)) (lf J)) a)) (legal_auto U J)) (hr := by exact fun I => plot_fun fun J r x a => legal_auto (Sub.dim (image (f j) U)) J) (fun s =>
    hval s) _ _ ?_
  intro s
  refine ⟨Z, Hom.eval _ (c.encode (hval s)), ?_, ?_⟩
  · intro t ne le
    rw [Hom.image_le, ker, ←preimage_comp, h.early j hz hl s t (hnatCast_le.mp le),
      if_neg ne]
    intro _ _ _; simp
  rw [←image_comp,h.early j hz hl s s le_rfl, if_pos rfl]

end Convolution.Good

end OAI.NumberTheory.EllipticRank.SAM
