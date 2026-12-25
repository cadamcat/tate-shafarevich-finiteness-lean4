-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.RankCircuits.NSA.RAvg
public import OAI.NumberTheory.RankCircuits.Tally.NSA

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G H : Scale} {I S : NSA.Obj} [Testable I] [Testable S] [HFinite S] [Nonempty S]
open Classical

theorem typical {f : I → S → H.R} (lf : Legal f) (p : ∀ i s, 0 ≤ f i s)
    (gh : G ≤ H) (low : ∀ i, ravg (f i) ≤ₐ[H.res G.v] 0) :
    ∃ ok : I → S → Prop, Legal ok ∧ (∀ i s, ok i s → f i s ≤ₐ[H.res G.v] 0) ∧
      ∀ i, ravg (fun s => if ok i s then 0 else (1 : G.R)) = 0 := by
  obtain ⟨ε,pos,tiny⟩ := G.exists_tiny
  obtain ⟨g,lg,r⟩ := lf.approxRes2 (by exact fun I_1 => plot_fun fun J r x a => legal_auto S J)
  let z i s := max (g i s) 0
  have lz : Legal z := by exact fun I_1 => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => max ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ)
    (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_1) (Plot.app (Plot.app (Plot.app (Plot.app (legal_ieval J_1) (legal_auto S J_1)) (legal_auto (fixed ℝ) J_1)) (Plot.app (lg J_1) (Plot.app
    (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) ‹Plot x_1›)) (legal_auto 0 J_1))
  have rz i s : z i s =ₐ[H.v] (f i s).val := by
    unfold z; (set_option backward.isDefEq.respectTransparency false in
               let q2 := max (ieval (g i) s) 0
               have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
               let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
               let q5 := Tropic.Step.one q4
               let q6 := ieval (g i) s - Scale.R.val (f i s)
               have q7 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v H) q5 q6) (@Iff.refl _) (r i s)
               let q9 := Tropic.Op.sub q4 q2 (ieval (g i) s)
               let q10 := q2 - Scale.R.val (f i s)
               let q11 := Tropic.Step.zero q4
               let q12 := @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (@Scale.R.val H 0) (Scale.R.val (f i s))
               let q13 : (Tropic.Basis q4) := { base := 17, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q5) (Tropic.fork q4 2 (fun h => q10) (Tropic.fork q4 3 (fun h => q9) fun h => ieval (g i) s)))
                                                  (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => q2) fun h => Tropic.Op.sub q4 q2 q11) (Tropic.fork q4 7 (fun h => q11) (Tropic.fork q4 8 (fun h => Scale.R.val (f i s)) fun h => q12))) }
               have q14 := Tropic.spot_intro q4 q13 4 (ieval (g i) s) 17 rfl rfl
               have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q13 3 q9 17 rfl rfl) _ _ q14 _ _ (Tropic.spot_intro q4 q13 5 q2 17 rfl rfl) (Tropic.Op.subRow q4 q2 (ieval (g i) s))
               have q16 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q4 q13 6 _ 17 rfl rfl) _ _ (Tropic.spot_intro q4 q13 7 q11 17 rfl rfl) _ _ (Tropic.spot_intro q4 q13 5 q2 17 rfl rfl) (Tropic.Op.subRow q4 q2 q11)
               have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q15) _ q16
               have q18 := Tropic.spot_intro q4 q13 8 (Scale.R.val (f i s)) 17 rfl rfl
               have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q13 9 q12 17 rfl rfl) _ _ q18 _ _ (Tropic.spot_intro q4 q13 7 q11 17 rfl rfl) (Tropic.Op.subRow q4 q11 (Scale.R.val (f i s)))
               have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q13 _ (@Tropic.Lin.radd q4 q13 q6 _ (@Tropic.spot_intro q4 q13 0 q6 17 rfl rfl) _ _ (@Tropic.spot_intro q4 q13 8 _ 17 rfl rfl) _ _ q14
                 (@Tropic.Op.subRow q4 _ _))) _ q19
               have q21 := Tropic.Lin.ofZero _ _ true q9 _ (Tropic.Lin.rzPlus _ _ _ q17 _ q20)
               let q23 := Tropic.Step.two q4
               have q24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q13 2 q10 17 rfl rfl) _ _ q18 _ _ (Tropic.spot_intro q4 q13 5 q2 17 rfl rfl) (Tropic.Op.subRow q4 q2 (Scale.R.val (f i s)))
               have q25 := Tropic.Lin.rzPlus _ _ _ q24 _ (@Tropic.Lin.rzNeg q4 q13 _ (@Tropic.Lin.radd q4 q13 q6 _ (@Tropic.spot_intro q4 q13 0 q6 17 rfl rfl) _ _ q18 _ _ q14 (@Tropic.Op.subRow q4 _ _)))
               have q26 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q15) _ q25
               have q46 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) q11)
               have q47 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q4 q13 7 q11 17 rfl rfl) q46
               have q48 := @Iff.mp _ (Tropic.Good q4 true false (Scale.R.val (f i s))) (@RTrop.le H 0 (f i s)) (p i s)
               have q49 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))) q47 (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q18 q48)
               have q50 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q13 _ q12 _ (@Tropic.Lin.rzNeg q4 q13 _ q19)) _ q49
               have q52 := fun (q45 : ¬Tropic.Good q4 true true q12) => Tropic.Lin.finish q4 q13 true q12 true (Tropic.Pack.spot (Nat.pow 17 9)) (Tropic.spot_intro q4 q13 9 q12 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 9)) (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                 (Nat.pow 17 7))) (Tropic.Pack.spot (Nat.pow 17 8)))) q50 0 (@Tropic.checked q4 q13 _ 17 rfl rfl) q45
               have q54 := fun (q44 : Tropic.Promo q4 true q9 q12) => Tropic.Step.promo_sign _ _ _ _ q44 (byContradiction q52)
               have q55 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q13 9 q12 17 rfl rfl) q54
               have q66 := Tropic.checked q4 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                 (Nat.pow 17 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.plus
                 (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))))))) 17 rfl rfl
               have q68 := fun (q1 : ¬AlmostEq (Scale.v H) q2 (Scale.R.val (f i s))) => have q30 := (fun (q29 : ¬Tropic.Cmp q4 (Scale.v H) q5 q10) => q1 (@Iff.mpr _ _ (@Iff.refl _) q29) :); have q31 := (Tropic.Step.cmp_link _ _ _ _
                 (byContradiction q30) (Tropic.Step.cmp_z _ _ _ _ q7) :); have q33 := (fun (q28 : Tropic.Cmp q4 q23 q10 q6) => have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q13 0 q6 17 rfl rfl) _ _
                 (Tropic.spot_intro q4 q13 1 q5 17 rfl rfl) q7 (Tropic.Step.cmp_link _ _ _ _ q28 q31) _ (@Tropic.Mag.plus q4 q13 _ _ (@Tropic.Mag.weak q4 q13 _ _ q5 _ (Tropic.spot_intro q4 q13 1 q5 17 rfl rfl) q10 _
                 (Tropic.spot_intro q4 q13 2 q10 17 rfl rfl) (byContradiction q30) (Tropic.Step.cmp_z _ _ _ _ q7) (@Tropic.Mag.rootMark q4 _)) _ (@Tropic.Mag.weak q4 q13 _ q23 q10 _ (Tropic.spot_intro q4 q13 2 q10 17 rfl rfl) q6 _
                 (Tropic.spot_intro q4 q13 0 q6 17 rfl rfl) q28 q31 (@Tropic.Mag.twoMark q4 _))) (@Tropic.checked q4 q13 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q32 :) :); have q34 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                 (Tropic.spot_intro q4 q13 0 q6 17 rfl rfl) q33 :); have q38 := (fun (q22 : ¬Tropic.Cmp q4 q23 q10 q9) => have q27 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q13 3 q9 17 rfl rfl) q22 :);
                 have q35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 3)) q27 (Tropic.Pack.spot (Nat.pow 17 0)) q34 :); have q36 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q10 _ q26) _ q35 :);
                 (Tropic.Lin.finish q4 q13 false q10 false (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.spot_intro q4 q13 2 q10 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                 (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2))
                 (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 8)))
                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 0)))) q36 0 (@Tropic.checked q4 q13 _ 17 rfl rfl) q31 :) :);
                 have q39 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q38) q31 :); have q40 := (Tropic.Step.of_zero _ (Tropic.Op.sub q4 q2 q11) true (Tropic.Op.maxComp q4 (ieval (g i) s) q11 q39) :);
                 have q41 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (@Tropic.spot_intro q4 q13 6 _ 17 rfl rfl) q40 :); have q42 := (Tropic.Lin.plus _ _ _ _ _ q21 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))) q41 :); have q60 := (fun
                 (q57 : Tropic.Good q4 true true q9) => have q58 := (Tropic.Step.sign_zero _ q9 (Tropic.Op.maxX q4 (ieval (g i) s) q11) q57 :); (Tropic.Step.cmp_link _ _ _ _ (byContradiction q38) q31 q58 :) :); have q62 := (fun
                 (q8 : ¬Tropic.Promo q4 false q9 q6) => have q43 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q13 0 q6 17 rfl rfl) q8 :); have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 0)) q43
                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 9))) q55 :); (Tropic.Lin.finish q4 q13 true q9 true (Tropic.Pack.spot (Nat.pow 17 3)) (@Tropic.spot_intro q4 _ 3 q9 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))))
                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 9))
                 (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap
                 (Tropic.Pack.spot (Nat.pow 17 9))))) (Tropic.Lin.plus _ _ _ _ _ q42 _ q56) 0 (@Tropic.checked q4 q13 _ 17 rfl rfl) q60 :) :); have q63 := (Tropic.Step.promo_cmp _ _ _ _ (byContradiction q62) :);
                 have q64 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q13 1 q5 17 rfl rfl) _ _ (Tropic.spot_intro q4 q13 2 q10 17 rfl rfl) (byContradiction q30) (Tropic.Step.cmp_z _ _ _ _ q7) (Tropic.Mag.rootMark q4
                 (Scale.v H)) :); have q65 := (Tropic.Mag.plus _ _ _ _ q64 _ (@Tropic.Mag.plus q4 q13 _ _ (@Tropic.Mag.weak q4 q13 _ q23 q10 _ (Tropic.spot_intro q4 q13 2 q10 17 rfl rfl) q9 _ (Tropic.spot_intro q4 q13 3 q9 17 rfl rfl)
                 (byContradiction q38) q31 (@Tropic.Mag.twoMark q4 _)) _ (@Tropic.Mag.weak q4 q13 _ q23 q9 _ (Tropic.spot_intro q4 q13 3 q9 17 rfl rfl) q6 _ (Tropic.spot_intro q4 q13 0 q6 17 rfl rfl) q63 q39 (@Tropic.Mag.twoMark q4 _))) :);
                 have q67 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q13 0 q6 17 rfl rfl) _ _ (Tropic.spot_intro q4 q13 1 q5 17 rfl rfl) q7 (Tropic.Step.cmp_link _ q23 _ _ q63 q39) _ q65 q66 :); (Tropic.Mag.finish _ _ q67 :)
               exact byContradiction q68)
  let b i := hexpect (HDist.unif S) (z i)
  have b0 i : 0 ≤ b i := by
    unfold b; (suffices q0 : ∀ (i_1 : Obj.El S), 0 ≤ z i i_1 from (by
                  set_option backward.isDefEq.respectTransparency false in
                  rename_i qi1 qi2 qi3
                  have q1 := @HMeasure.slim_of_testable _ (HDist.measure (HDist.unif S)) qi1
                  have q2 := @Display.probability _ _ _ _ _ _ (@instDisplayElFixedRealHexpectOfNat _ _ q1) 0 rfl
                  have q7 := fun (q3 : Probe) (q4 : Obj.El q3.obj → Obj.El S) (q5 : Plot q4) => have q6 := (Plot.app (lz q3) (@legal_auto _ _ _ (instAllLegalEl I) i q3) :); (Plot.app q6 q5 :)
                  have q8 := @legal_fun (Obj.El S) (fun x => Obj.El (fixed ℝ)) (internalSpace Dyn) (internalSpace Dyn) (instLawElInternalSpaceDyn S) (fun x => instLawElInternalSpaceDyn (fixed ℝ)) (fun i_1 => z i i_1) q7
                  have q9 := @Sums.self (Obj.El (fixed ℝ)) instFieldHy (Obj.El S) (hexpect (HDist.unif S)) (instSummatorElFixedRealHeval (HDist.measure (HDist.unif S))) (fun i_1 => z i i_1) q8
                  have q10 := @instSupportSupp S (HDist.measure (HDist.unif S))
                  have q11 := @instAttainsElFixedRealHevalFalseForallForallMemHFinsetOfSupport _ _ q1 _ q10
                  have q12 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                  exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe (hexpect (HDist.unif S)) false) _ _ _ _ q2 q9 True.intro q0)); intro; exact le_max_right ..
  have tb i : G.Tiny (b i) := by
    have u : b i =ₐ[H.v] (ravg (f i)).val := reval_approx _ (by exact fun I_1 => Plot.app (lz I_1) (legal_auto i I_1)) (rz i)
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2
     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
     let q5 := Scale.R.val (Scale.res H (Scale.v G))
     let q6 := Tropic.Step.one q4
     let q7 := @max (Obj.El (fixed ℝ)) _ (Scale.R.val (ravg (f i) - 0)) (@Scale.R.val H 0)
     have q9 := fun (q2 : Tropic.Cmp q4 q5 q6 q7) => Iff.mp (@Iff.refl _) (low i) (@Iff.mpr _ _ (@RTrop.grow H _ _ _) q2)
     let q11 := @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (Scale.R.val (ravg (f i))) (@Scale.R.val H 0)
     let q12 := Tropic.Step.cost q4 (Scale.v G)
     let q13 := Scale.v G - q5
     have q14 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q15 : (Tropic.Basis q4) := { base := 15, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q12) (Tropic.fork q4 1 (fun h => q6) fun h => q7)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => b i) fun h => q11)
                                        (Tropic.fork q4 5 (fun h => q13) fun h => Scale.v G))) (Tropic.fork q4 10 (Tropic.fork q4 8 (Tropic.fork q4 7 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v G)) (Tropic.fork q4 9 (fun h => q5)
       fun h => Tropic.Op.sub q4 q7 q11)) (Tropic.fork q4 12 (Tropic.fork q4 11 (fun h => b i - Scale.R.val (ravg (f i))) fun h => Scale.R.val (ravg (f i))) (Tropic.fork q4 13 (fun h => Tropic.Step.zero q4) fun h =>
       Tropic.Step.cost q4 q5))) }
     have q16 := Tropic.spot_intro q4 q15 10 (Tropic.Op.sub q4 q7 q11) 15 rfl rfl
     have q17 := Tropic.Lin.radd _ _ _ _ q16 _ _ (Tropic.spot_intro q4 q15 4 q11 15 rfl rfl) _ _ (Tropic.spot_intro q4 q15 2 q7 15 rfl rfl) (Tropic.Op.subRow q4 q7 q11)
     have q18 := Tropic.Lin.ofZero _ _ true q11 _ (Tropic.Lin.rzNeg _ _ _ q17)
     have q20 := Tropic.Lin.ofGood _ _ true q11 false _ _ q16 (Tropic.Op.maxX q4 q11 (Tropic.Step.zero q4))
     have q23 := Tropic.Lin.ofZero _ _ true (b i) _ (@Tropic.Lin.rzPlus q4 q15 _ (@Tropic.Lin.radd q4 q15 _ _ (@Tropic.spot_intro q4 q15 11 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q4 q15 12 _ 15 rfl rfl) _ _ (Tropic.spot_intro q4 q15 3
       (b i) 15 rfl rfl) (@Tropic.Op.subRow q4 _ _)) _ (@Tropic.Lin.radd q4 q15 q11 _ (Tropic.spot_intro q4 q15 4 q11 15 rfl rfl) _ _ (@Tropic.spot_intro q4 q15 13 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q4 q15 12 _ 15 rfl rfl)
       (@Tropic.Op.subRow q4 _ _)))
     have q24 := Tropic.spot_intro q4 q15 13 (Tropic.Step.zero q4) 15 rfl rfl
     have q25 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) (Tropic.Step.zero q4))
     have q26 := Tropic.Lin.plus _ _ _ _ _ q23 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))) (Tropic.Lin.ofGood _ _ _ (b i) _ _ _ q24 q25)
     have q27 := Tropic.spot_intro q4 q15 11 (b i - Scale.R.val (ravg (f i))) 15 rfl rfl
     let q32 := Tropic.Step.two q4
     have q34 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q15 1 q6 15 rfl rfl)
     have q35 := Tropic.Mag.ofUnit _ _ (Scale.v H) _ (Tropic.Mag.negUnit _ _ _ q34)
     have q36 := Tropic.spot_intro q4 q15 6 (Scale.v G) 15 rfl rfl
     have q40 := fun (q38 : Tropic.Good q4 false false q12) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q38)
     have q49 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.rzPlus q4 q15 _ (@Tropic.Lin.rscale q4 q15 _ _ (@Tropic.spot_intro q4 q15 7 _ 15 rfl rfl) q6 _ (Tropic.spot_intro q4 q15 1 q6 15 rfl rfl) 1 2 (@Tropic.Op.castRow q4 2)) _
       (@Tropic.Lin.radd q4 q15 _ _ (@Tropic.spot_intro q4 q15 8 _ 15 rfl rfl) _ _ q36 _ _ (@Tropic.spot_intro q4 q15 7 _ 15 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
     have q50 := Tropic.spot_intro q4 q15 8 (Tropic.Op.sub q4 2 (Scale.v G)) 15 rfl rfl
     have q51 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 2 (Scale.v G))) (Tropic.Op.leSub q4 2 (Scale.v G)) (Scale.two_le G)
     have q54 := fun (q48 : ¬Tropic.Promo q4 true q6 (Scale.v G)) => have q52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q36 q48) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 15 8))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q50 q51) :); (Tropic.Lin.finish q4 q15 true q6 true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q4 q15 1 q6 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                          (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2))) (Tropic.Pack.plus
                                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))))) (Tropic.Pack.plus
                                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))))) (Tropic.Lin.plus _ _ _ _ _ q49 _ q52) 1
                                                                          (@Tropic.checked q4 q15 _ 15 rfl rfl) (Tropic.Step.pos_one q4) :)
     have q55 := Tropic.Step.promo_cmp _ _ _ _ (byContradiction q54)
     have q56 := Tropic.Step.cmp_link _ q32 _ _ q55 (Tropic.Step.cmp_z _ _ _ _ q9)
     have q57 := Tropic.Mag.weak _ _ _ _ _ _ q36 _ _ (Tropic.spot_intro q4 q15 1 q6 15 rfl rfl) gh q56 (Tropic.Mag.rootMark q4 (Scale.v H))
     have q76 := Tropic.Mag.ofUnit _ _ q5 _ (Tropic.Mag.negUnit _ _ _ q34)
     have q79 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q4 q15 7 2 15 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 q6 15 rfl rfl) _ _ (Tropic.Op.castRow q4 2)
     have q80 := Tropic.Lin.rzPlus _ _ _ q79 _ (@Tropic.Lin.rzPlus q4 q15 _ (@Tropic.Lin.radd q4 q15 _ _ q50 _ _ q36 _ _ (Tropic.spot_intro q4 q15 7 2 15 rfl rfl) (@Tropic.Op.subRow q4 _ _)) _ (@Tropic.Lin.radd q4 q15 q13 _
       (Tropic.spot_intro q4 q15 5 q13 15 rfl rfl) q5 _ (@Tropic.spot_intro q4 q15 9 q5 15 rfl rfl) _ _ q36 (@Tropic.Op.subRow q4 _ q5)))
     have q92 := Tropic.spot_intro q4 q15 14 (Tropic.Step.cost q4 q5) 15 rfl rfl
     have q93 := Tropic.Mag.marked _ _ _ _ _ q92 (Tropic.Mag.rootMark q4 q5)
     have q104 := Tropic.Step.promo_sign _ _ _ _ (byContradiction q54)
     have q120 := Tropic.Mag.scaleLB _ _ (Scale.v H) _ _ (Tropic.spot_intro q4 q15 0 q12 15 rfl rfl)
     have q142 := fun (q1 : ¬Scale.Tiny G (b i)) => have q30 := (fun (q29 : ¬Tropic.Cmp q4 (Scale.v G) q6 (b i)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q29) :); have q31 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q30)
       (Tropic.Step.cmp_z _ _ _ _ q9) :); have q62 := (fun (q28 : Tropic.Promo q4 true (b i) (b i - Scale.R.val (ravg (f i)))) => have q33 := (Tropic.Step.cmp_link _ q32 _ _ (Tropic.Step.promo_cmp _ _ _ _ q28) q31 :);
       have q44 := (Tropic.Mag.weak _ _ _ q32 _ _ (Tropic.spot_intro q4 q15 3 (b i) 15 rfl rfl) _ _ q27 (Tropic.Step.promo_cmp _ _ _ _ q28) q31 (Tropic.Mag.twoMark q4 (Scale.v H)) :); have q46 := (fun (q37 : Tropic.Cmp q4 q32 q12 q6) =>
       have q41 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 0 q12 15 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 q6 15 rfl rfl) q37 q40 (Tropic.Mag.twoMark q4 (Scale.v H)) :); have q42 := (Tropic.Mag.forceMark _ _ _ _ _
       (Tropic.spot_intro q4 q15 0 q12 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q35 _ q41) (@Tropic.checked q4 q15 _ 15 rfl rfl) :); have q43 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 1 q6 15 rfl rfl) _ _
       (Tropic.spot_intro q4 q15 3 (b i) 15 rfl rfl) (byContradiction q30) (Tropic.Step.cmp_z _ _ _ _ q9) q42 :); have q45 := (Tropic.Mag.forceOut _ _ _ _ _ _ q27 _ _ (Tropic.spot_intro q4 q15 1 q6 15 rfl rfl) (@Iff.mp _ _
       (@Iff.refl _) u) q33 _ (Tropic.Mag.plus _ _ _ _ q43 _ q44) (@Tropic.checked q4 q15 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q45 :) :); have q47 := (Tropic.Mag.weak _ _ _ q32 _ _ (Tropic.spot_intro q4 q15 0 q12 15 rfl rfl) _ _ q36
       (Tropic.Step.cost_ub _ _ q46) q40 (Tropic.Mag.twoMark q4 (Scale.v H)) :); have q58 := (Tropic.Mag.plus _ _ _ _ q35 _ (Tropic.Mag.plus _ _ _ _ q47 _ q57) :); have q59 := (Tropic.Mag.forceMark _ _ _ _ _
       (Tropic.spot_intro q4 q15 0 q12 15 rfl rfl) _ q58 (@Tropic.checked q4 q15 _ 15 rfl rfl) :); have q60 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 1 q6 15 rfl rfl) _ _ (Tropic.spot_intro q4 q15 3 (b i) 15 rfl rfl)
       (byContradiction q30) (Tropic.Step.cmp_z _ _ _ _ q9) q59 :); have q61 := (Tropic.Mag.forceOut _ _ _ _ _ _ q27 _ _ (Tropic.spot_intro q4 q15 1 q6 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) u) q33 _ (Tropic.Mag.plus _ _ _ _ q60 _ q44)
       (@Tropic.checked q4 q15 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q61 :) :); have q67 := (fun (q65 : Tropic.Good q4 true true (b i)) => Tropic.Step.cmp_link _ _ _ _ (byContradiction q30) (Tropic.Step.cmp_z _ _ _ _ q9)
       (Tropic.Step.sign_zero q4 (b i) (b0 i) q65) :); have q69 := (fun (q22 : ¬Tropic.Promo q4 true (b i) q11) => have q63 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q15 4 q11 15 rfl rfl) q22 :);
       have q64 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q27 q62) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) q63 :); (Tropic.Lin.finish q4 q15 true
       (b i) true (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.spot_intro q4 q15 3 (b i) 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 11)) (Tropic.Pack.spot
       (Nat.pow 15 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12)))))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Lin.plus _ _ _ _ _ q26 _ q64) 0
       (@Tropic.checked q4 q15 _ 15 rfl rfl) q67 :) :); have q70 := (Tropic.Step.promo_sign _ _ _ _ (byContradiction q69) :); have q72 := (fun (q10 : ¬Tropic.Promo q4 true q11 q7) => have q19 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
       (Tropic.spot_intro q4 q15 2 q7 15 rfl rfl) q10 :); have q21 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) q19 (Tropic.Pack.spot (Nat.pow 15 10)) q20 :); (Tropic.Lin.finish q4 q15 true q11 true
       (Tropic.Pack.spot (Nat.pow 15 4)) (@Tropic.spot_intro q4 _ 4 q11 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.Pack.spot (Nat.pow 15 4)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.spot (Nat.pow 15 10)))) (Tropic.Lin.plus _ _ _ _ _ q18 _ q21) 0
       (@Tropic.checked q4 q15 _ 15 rfl rfl) q70 :) :); have q73 := (Tropic.Step.promo_cmp _ _ _ _ (byContradiction q72) :); have q74 := (Tropic.Step.promo_cmp _ _ _ _ (byContradiction q69) :);
       have q75 := (Tropic.Step.cmp_link _ q32 _ _ q73 (Tropic.Step.cmp_link _ q32 _ _ q74 q31) :); have q90 := (fun (q85 : Tropic.Cmp q4 q32 q12 q6) => have q86 := (Tropic.Mag.forceMark _ _ _ _ _
       (Tropic.spot_intro q4 q15 0 q12 15 rfl rfl) _ (@Tropic.Mag.plus q4 q15 q5 _ q76 _ (@Tropic.Mag.weak q4 q15 q5 q32 q12 _ (Tropic.spot_intro q4 q15 0 q12 15 rfl rfl) q6 _ (Tropic.spot_intro q4 q15 1 q6 15 rfl rfl) q85 q40
       (@Tropic.Mag.twoMark q4 q5))) (@Tropic.checked q4 q15 _ 15 rfl rfl) :); have q87 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 1 q6 15 rfl rfl) _ _ (Tropic.spot_intro q4 q15 3 (b i) 15 rfl rfl) (byContradiction q30)
       (Tropic.Step.cmp_z _ _ _ _ q9) q86 :); have q88 := (Tropic.Mag.plus _ _ _ _ q87 _ (@Tropic.Mag.plus q4 q15 q5 _ (@Tropic.Mag.weak q4 q15 q5 q32 _ _ (Tropic.spot_intro q4 q15 3 (b i) 15 rfl rfl) q11 _
       (Tropic.spot_intro q4 q15 4 q11 15 rfl rfl) q74 q31 (@Tropic.Mag.twoMark q4 q5)) _ (@Tropic.Mag.weak q4 q15 q5 q32 q11 _ (Tropic.spot_intro q4 q15 4 q11 15 rfl rfl) q7 _ (Tropic.spot_intro q4 q15 2 q7 15 rfl rfl) q73
       (Tropic.Step.cmp_link _ q32 _ _ q74 q31) (@Tropic.Mag.twoMark q4 q5))) :); have q89 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 2 q7 15 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 q6 15 rfl rfl) q9 q75 _ q88
       (@Tropic.checked q4 q15 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q89 :) :); have q91 := (Tropic.Mag.weak _ _ _ q32 _ _ (Tropic.spot_intro q4 q15 0 q12 15 rfl rfl) _ _ q36 (Tropic.Step.cost_ub _ _ q90) q40
       (Tropic.Mag.twoMark q4 q5) :); have q109 := (fun (q82 : ¬Tropic.Good q4 false false q5) => have q99 := (fun (q84 : Tropic.Cmp q4 q32 (Scale.v G) q5) => have q94 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q91 _ q93) _
       (@Tropic.Mag.plus q4 q15 q5 _ (@Tropic.Mag.weak q4 q15 q5 q32 q5 _ (Tropic.spot_intro q4 q15 9 q5 15 rfl rfl) _ _ q92 (@Tropic.Step.cost_lb q4 q5) q82 (Tropic.Mag.twoMark q4 q5)) _ (@Tropic.Mag.weak q4 q15 q5 q32 _ _ q36 q5 _
       (Tropic.spot_intro q4 q15 9 q5 15 rfl rfl) q84 q56 (Tropic.Mag.twoMark q4 q5))) :); have q95 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q15 0 q12 15 rfl rfl) _ q94 (@Tropic.checked q4 q15 _ 15 rfl rfl) :);
       have q96 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 1 q6 15 rfl rfl) _ _ (Tropic.spot_intro q4 q15 3 (b i) 15 rfl rfl) (byContradiction q30) (Tropic.Step.cmp_z _ _ _ _ q9) q95 :);
       have q97 := (Tropic.Mag.plus _ _ _ _ q96 _ (@Tropic.Mag.plus q4 q15 q5 _ (@Tropic.Mag.weak q4 q15 q5 q32 _ _ (Tropic.spot_intro q4 q15 3 (b i) 15 rfl rfl) q11 _ (Tropic.spot_intro q4 q15 4 q11 15 rfl rfl) q74 q31
       (Tropic.Mag.twoMark q4 q5)) _ (@Tropic.Mag.weak q4 q15 q5 q32 q11 _ (Tropic.spot_intro q4 q15 4 q11 15 rfl rfl) q7 _ (Tropic.spot_intro q4 q15 2 q7 15 rfl rfl) q73 (Tropic.Step.cmp_link _ q32 _ _ q74 q31)
       (Tropic.Mag.twoMark q4 q5))) :); have q98 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 2 q7 15 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 q6 15 rfl rfl) q9 q75 _ q97 (@Tropic.checked q4 q15 _ 15 rfl rfl) :);
       (Tropic.Mag.finish _ _ q98 :) :); have q100 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q15 9 q5 15 rfl rfl) q99 :); have q106 := (fun (q83 : ¬Tropic.Promo q4 true (Scale.v G) q13) =>
       have q101 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q15 5 q13 15 rfl rfl) q83 :); have q102 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))) q100 (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 15 5))) q101 :); have q103 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q15 _ _ _ (@Tropic.Lin.radd q4 q15 q13 _ (Tropic.spot_intro q4 q15 5 q13 15 rfl rfl) q5 _ (Tropic.spot_intro q4 q15 9 q5 15 rfl rfl) _ _ q36
       (@Tropic.Op.subRow q4 _ q5))) _ q102 :); (Tropic.Lin.finish q4 q15 true (Scale.v G) true (Tropic.Pack.spot (Nat.pow 15 6)) q36 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot
       (Nat.pow 15 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) q103 0
       (@Tropic.checked q4 q15 _ 15 rfl rfl) q104 :) :); have q107 := (Tropic.Step.promo_cmp _ _ _ _ (byContradiction q106) :); have q108 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 5 q13 15 rfl rfl) _ _
       (Tropic.spot_intro q4 q15 1 q6 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx H _) gh)) (Tropic.Step.cmp_link _ q32 _ _ q107 q56) _ (@Tropic.Mag.plus q4 q15 _ _ (@Tropic.Mag.plus q4 q15 _ _ q35 _
       (@Tropic.Mag.scaleLB q4 q15 _ _ _ (Tropic.spot_intro q4 q15 0 q12 15 rfl rfl))) _ (@Tropic.Mag.plus q4 q15 _ _ (@Tropic.Mag.weak q4 q15 _ q32 q12 _ (Tropic.spot_intro q4 q15 0 q12 15 rfl rfl) _ _ q36 (Tropic.Step.cost_ub _ _ q90) q40
       (Tropic.Mag.twoMark q4 (Scale.v H))) _ (@Tropic.Mag.weak q4 q15 _ q32 _ _ q36 q13 _ (Tropic.spot_intro q4 q15 5 q13 15 rfl rfl) q107 q56 (Tropic.Mag.twoMark q4 (Scale.v H))))) (@Tropic.checked q4 q15 _ 15 rfl rfl) :);
       (Tropic.Mag.finish _ _ q108 :) :); have q110 := (Tropic.Step.of_zero q4 q5 true (byContradiction q109) :); have q111 := (fun (q81 : Tropic.Promo q4 true q6 q5) => Tropic.Step.promo_sign _ _ _ _ q81 q110 :);
       have q112 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q15 9 q5 15 rfl rfl) q111 :); have q113 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q80) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 15 9))) q112 :); have q117 := (fun (q78 : ¬Tropic.Promo q4 true q6 q13) => have q114 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q15 5 q13 15 rfl rfl) q78 :); have q115 := (Tropic.Lin.plus _ _ _ _
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q50 q51) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) q114 :); (Tropic.Lin.finish q4 q15 true q6 true (Tropic.Pack.spot (Nat.pow 15 1))
       (Tropic.spot_intro q4 q15 1 q6 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 15 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Lin.plus _ _ _ _ _ q113 _ q115) 1 (@Tropic.checked q4 q15 _ 15 rfl rfl) (Tropic.Step.pos_one q4) :) :); have q118 := (Tropic.Step.promo_cmp _ _ _ _
       (byContradiction q117) :); have q119 := (Tropic.Step.cmp_link _ q32 _ _ q118 (Tropic.Step.cmp_z _ _ _ _ q9) :); have q125 := (fun (q123 : Tropic.Cmp q4 q32 (Scale.v G) q5) => Tropic.Step.cmp_link _ _ _ _ q123 q56
       (byContradiction q109) :); have q126 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q15 9 q5 15 rfl rfl) q125 :); have q131 := (fun (q122 : ¬Tropic.Promo q4 true (Scale.v G) q13) =>
       have q127 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q15 5 q13 15 rfl rfl) q122 :); have q128 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))) q126 (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 15 5))) q127 :); have q129 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q15 _ _ _ (@Tropic.Lin.radd q4 q15 q13 _ (Tropic.spot_intro q4 q15 5 q13 15 rfl rfl) q5 _ (Tropic.spot_intro q4 q15 9 q5 15 rfl rfl) _ _ q36
       (@Tropic.Op.subRow q4 _ q5))) _ q128 :); (Tropic.Lin.finish q4 q15 true (Scale.v G) true (Tropic.Pack.spot (Nat.pow 15 6)) q36 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot
       (Nat.pow 15 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) q129 0
       (@Tropic.checked q4 q15 _ 15 rfl rfl) q104 :) :); have q132 := (Tropic.Step.promo_cmp _ _ _ _ (byContradiction q131) :); have q133 := (Tropic.Mag.weak _ _ _ q32 _ _ q36 _ _ (Tropic.spot_intro q4 q15 5 q13 15 rfl rfl) q132 q56
       (Tropic.Mag.twoMark q4 (Scale.v H)) :); have q136 := (fun (q77 : ¬Tropic.Cmp q4 q32 q12 q6) => have q121 := (Tropic.Mag.weak _ _ _ q32 _ _ (Tropic.spot_intro q4 q15 0 q12 15 rfl rfl) _ _ q36 (Tropic.Step.cost_ub _ _ q77) q40
       (Tropic.Mag.twoMark q4 (Scale.v H)) :); have q134 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q35 _ q120) _ (Tropic.Mag.plus _ _ _ _ q121 _ q133) :); have q135 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q4 q15 5 q13 15 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 q6 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx H _) gh)) q119 _ q134 (@Tropic.checked q4 q15 _ 15 rfl rfl) :);
       (Tropic.Mag.finish _ _ q135 :) :); have q137 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 0 q12 15 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 q6 15 rfl rfl) (byContradiction q136) q40 (Tropic.Mag.twoMark q4 q5) :);
       have q138 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q15 0 q12 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q76 _ q137) (@Tropic.checked q4 q15 _ 15 rfl rfl) :); have q139 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q4 q15 1 q6 15 rfl rfl) _ _ (Tropic.spot_intro q4 q15 3 (b i) 15 rfl rfl) (byContradiction q30) (Tropic.Step.cmp_z _ _ _ _ q9) q138 :); have q140 := (Tropic.Mag.plus _ _ _ _ q139 _ (@Tropic.Mag.plus q4 q15 q5 _
       (@Tropic.Mag.weak q4 q15 q5 q32 _ _ (Tropic.spot_intro q4 q15 3 (b i) 15 rfl rfl) q11 _ (Tropic.spot_intro q4 q15 4 q11 15 rfl rfl) q74 q31 (Tropic.Mag.twoMark q4 q5)) _ (@Tropic.Mag.weak q4 q15 q5 q32 q11 _
       (Tropic.spot_intro q4 q15 4 q11 15 rfl rfl) q7 _ (Tropic.spot_intro q4 q15 2 q7 15 rfl rfl) q73 (Tropic.Step.cmp_link _ q32 _ _ q74 q31) (Tropic.Mag.twoMark q4 q5))) :); have q141 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (@Tropic.spot_intro _ _ 2 _ 15 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 15 rfl rfl) q9 q75 _ q140 (@Tropic.checked q4 q15 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q141 :)
     exact byContradiction q142)
  let c i := hsqrt (b i + ε)
  have lb : Legal b := by exact fun I_1 => plot_fun fun J r x a => plot_heval (legal_auto S J) (legal_auto (HDist.measure (HDist.unif S)) J) (Plot.app (lz J) ‹Plot x›)
  have lc : Legal c := by exact fun I_1 => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (fun ρ => √ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J)
    (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J)
    (Plot.app (lb J) ‹Plot x›)) (legal_auto ε J))))
  have cp i : 0 < c i ∧ G.Tiny (c i) ∧ b i ≤ c i * c i := by
    unfold c; (set_option backward.isDefEq.respectTransparency false in
               let q2 := b i + ε
               let q3 := hsqrt q2
               let q4 := q3 * q3
               have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
               let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
               let q7 := Tropic.Step.zero q6
               let q8 := Tropic.Op.sub q6 (b i) q4
               let q9 := Tropic.Step.one q6
               let q10 : (Tropic.Basis q6) := { base := 21, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => b i) (Tropic.fork q6 1 (fun h => ε) fun h => q2)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h =>
                                                  Tropic.Op.sub q6 (max q2 0) q2) fun h => max q2 0) (Tropic.fork q6 5 (fun h => Tropic.Op.sub q6 (max q2 0) q7) fun h => q7))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Op.sub q6
                 (q3 ^ 2) (max q2 0)) (Tropic.fork q6 8 (fun h => q3 ^ 2) fun h => q4)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Op.mul q6 q3 q3) fun h => q8) (Tropic.fork q6 12 (fun h => q9) fun h => q3))) }
               have q11 := Tropic.spot_intro q6 q10 3 (Tropic.Op.sub q6 (max q2 0) q2) 21 rfl rfl
               have q12 := Tropic.Lin.radd _ _ _ _ q11 _ _ (Tropic.spot_intro q6 q10 2 q2 21 rfl rfl) _ _ (Tropic.spot_intro q6 q10 4 (max q2 0) 21 rfl rfl) (Tropic.Op.subRow q6 (max q2 0) q2)
               have q13 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q6 q10 5 _ 21 rfl rfl) _ _ (Tropic.spot_intro q6 q10 6 q7 21 rfl rfl) _ _ (Tropic.spot_intro q6 q10 4 (max q2 0) 21 rfl rfl) (Tropic.Op.subRow q6 (max q2 0) q7)
               have q14 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q12) _ q13
               have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q10 0 (b i) 21 rfl rfl) _ _ (Tropic.spot_intro q6 q10 1 ε 21 rfl rfl) _ _ (Tropic.spot_intro q6 q10 2 q2 21 rfl rfl) rfl
               have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q15) _ q14
               have q17 := Tropic.Step.of_zero _ _ true (@Eq.refl (Obj.El (fixed ℝ)) q7)
               have q18 := Tropic.Lin.ofGood _ _ _ ε _ _ _ (Tropic.spot_intro q6 q10 6 q7 21 rfl rfl) q17
               have q19 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true ε _ q16) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))) q18
               have q20 := Tropic.Lin.ofGood _ _ true ε false _ _ (Tropic.spot_intro q6 q10 0 (b i) 21 rfl rfl) (b0 i)
               let q22 := Tropic.Step.two q6
               have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q10 _ (@Tropic.Lin.req q6 q10 q4 _ (Tropic.spot_intro q6 q10 9 q4 21 rfl rfl) _ _ (@Tropic.spot_intro q6 q10 10 _ 21 rfl rfl)
                 (@Tropic.Expand.root q6 q3 q3 q4 _ rfl rfl))) _ (@Tropic.Lin.req q6 q10 _ _ (@Tropic.spot_intro q6 q10 8 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q6 q10 10 _ 21 rfl rfl) (@Tropic.Expand.root q6 q3 q3 _ _
                 (@Tropic.Op.powTwo q6 q3) rfl))
               have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q10 _ _ (@Tropic.spot_intro q6 q10 7 _ 21 rfl rfl) _ _ (Tropic.spot_intro q6 q10 4 (max q2 0) 21 rfl rfl) _ _ (@Tropic.spot_intro q6 q10 8 _ 21 rfl rfl)
                 (@Tropic.Op.subRow q6 _ _)) _ q23
               have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q6 q10 _ q15 _ q12) _ q24
               have q27 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q9 (b i)) (Iff.refl (¬Grow (Scale.v G) 1 (b i))) (tb i)
               have q29 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req q6 q10 _ _ (@Tropic.spot_intro q6 q10 8 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q6 q10 10 _ 21 rfl rfl) (@Tropic.Expand.root q6 q3 q3 _ _ (@Tropic.Op.powTwo q6 q3) rfl))
               have q30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.req q6 q10 q4 _ (Tropic.spot_intro q6 q10 9 q4 21 rfl rfl) _ _ (@Tropic.spot_intro q6 q10 10 _ 21 rfl rfl) (@Tropic.Expand.root q6 q3 q3 q4 _ rfl rfl)) _ q29
               have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q10 _ (@Tropic.Lin.radd q6 q10 _ _ (@Tropic.spot_intro q6 q10 7 _ 21 rfl rfl) _ _ (Tropic.spot_intro q6 q10 4 (max q2 0) 21 rfl rfl) _ _
                 (@Tropic.spot_intro q6 q10 8 _ 21 rfl rfl) (@Tropic.Op.subRow q6 _ _))) _ q30
               have q32 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q6 q10 _ (Tropic.Lin.rzNeg _ _ _ q15) _ (Tropic.Lin.rzNeg _ _ _ q12)) _ q31
               have q33 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true ε _ q32) (Tropic.Pack.spot (Nat.pow 21 0)) q20
               have q35 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ _) (@And.right _ _ (@trop_hsqrt q2)))
               have q36 := Tropic.Lin.ofGood _ _ _ ε _ _ _ (@Tropic.spot_intro q6 q10 7 _ 21 rfl rfl) q35
               have q37 := Tropic.Lin.ofGood _ _ true ε false _ _ q11 (Tropic.Op.maxX q6 q2 q7)
               have q38 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 3)) q37 (Tropic.Pack.spot (Nat.pow 21 7)) q36
               have q41 := fun (q28 : ¬Tropic.Cmp q6 q22 ε q4) => have q34 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q10 9 q4 21 rfl rfl) q28 :); have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                 (Tropic.Pack.spot (Nat.pow 21 9))) q34 _ q38 :); (Tropic.Lin.finish q6 q10 true ε true (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.spot_intro q6 q10 1 ε 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap
                                                                     (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 2)))
                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7))
                                                                     (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9))
                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                     (Nat.pow 21 10)))))))) (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                     (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 7))))) (Tropic.Lin.plus _ _ _ _ _ q33 _ q39) 0 (@Tropic.checked q6 q10 _ 21 rfl rfl) (@Iff.mp _ _
                 (@Tropic.Op.ltNot q6 q7 ε) pos) :)
               have q44 := fun (q42 : Tropic.Good q6 false false ε) => @Iff.mp (0 < ε) (¬Tropic.Good q6 true true ε) (Tropic.Op.ltNot q6 q7 ε) pos (Tropic.Step.of_zero q6 ε true q42)
               have q45 := Tropic.Step.cmp_link _ _ _ _ (byContradiction q41) q44
               have q46 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q10 12 q9 21 rfl rfl)
               have q51 := fun (q48 : Tropic.Good q6 true true q3) => have q49 := (Tropic.Step.sign_zero q6 q3 (@And.left _ _ (@trop_hsqrt q2)) q48 :);
                 (Tropic.Step.cmp_link _ _ _ _ (byContradiction q41) q44 (Tropic.Step.prod_left q6 q3 q3 q4 rfl q49) :)
               have q52 := @Iff.mpr (0 < q3) (¬Tropic.Good q6 true true q3) (Tropic.Op.ltNot q6 q7 q3) q51
               have q54 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q10 _ (@Tropic.Lin.radd q6 q10 q8 _ (@Tropic.spot_intro q6 q10 11 q8 21 rfl rfl) q4 _ (Tropic.spot_intro q6 q10 9 q4 21 rfl rfl) _ _ (Tropic.spot_intro q6 q10 0
                 (b i) 21 rfl rfl) (@Tropic.Op.subRow q6 _ q4))) _ (@Tropic.Lin.rzPlus q6 q10 _ (Tropic.Lin.rzNeg _ _ _ q15) _ (Tropic.Lin.rzNeg _ _ _ q12))
               have q55 := Tropic.Lin.ofZero _ _ true ε _ (Tropic.Lin.rzPlus _ _ _ q54 _ q31)
               have q59 := fun (q53 : ¬Tropic.Promo q6 false ε q8) => have q56 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q10 11 q8 21 rfl rfl) q53 :); have q57 := (Tropic.Lin.plus _ _ _ _ _ q55 (Tropic.Pack.spot
                 (Nat.pow 21 11)) q56 :); (Tropic.Lin.finish q6 q10 true ε true (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.spot_intro q6 q10 1 ε 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                             (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 11)) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))))
                                             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))))
                                             (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))))))
                                             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8)))))
                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8))
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10)))))))) (Tropic.Pack.spot (Nat.pow 21 11))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 7))))
                                             (Tropic.Lin.plus _ _ _ _ _ q57 _ q38) 0 (@Tropic.checked q6 q10 _ 21 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 q7 ε) pos) :)
               have q60 := Tropic.Step.promo_sign _ _ _ _ (byContradiction q59)
               have q61 := @Iff.mpr _ (Tropic.Good q6 true true q8) (Tropic.Op.leSub q6 (b i) q4) (Tropic.Step.sign_cover _ _ q60)
               have q64 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q9 ε) (Iff.refl (¬Grow (Scale.v G) 1 ε)) tiny
               have q66 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ q46
               have q82 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ _) (@And.right _ _ (@trop_hsqrt q2)))
               have q83 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ (@Tropic.spot_intro q6 q10 7 _ 21 rfl rfl) q82
               have q89 := fun (q86 : Tropic.Good q6 true true q4) => have q87 := (Tropic.Step.sign_zero _ _ (Tropic.Step.square q6 q3 q4 rfl) q86 :); (Tropic.Step.cmp_link _ _ _ _ (byContradiction q41) q44 q87 :)
               have q97 := Tropic.checked q6 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot
                 (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 2)))
                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))))
                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))))))
                 (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1))) 1))) 21 rfl rfl
               have q98 := @Iff.mp (0 < ε) (¬Tropic.Good q6 true true ε) (Tropic.Op.ltNot q6 q7 ε) pos
               have q100 := fun (q1 : ¬(0 < q3 ∧ Scale.Tiny G q3 ∧ b i ≤ q4)) => have q63 := (fun (q47 : ¬Tropic.Cmp q6 (Scale.v G) q9 q3) => have q62 := (@And.intro (Scale.Tiny G q3) _ (@Iff.mpr _ _ (@Iff.refl _) q47) q61 :); (q1
                 (And.intro q52 q62) :) :); have q65 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q10 12 q9 21 rfl rfl) _ _ (Tropic.spot_intro q6 q10 13 q3 21 rfl rfl) (byContradiction q63) (Tropic.Step.cmp_z _ _ _ _ q64)
                 (Tropic.Mag.rootMark q6 (Scale.v G)) :); have q67 := (Tropic.Mag.times _ _ _ _ q65 2 :); have q72 := (fun (q26 : Tropic.Cmp q6 q22 q4 (b i)) => have q68 := (Tropic.Mag.weak _ _ _ _ _ _
                 (Tropic.spot_intro q6 q10 9 q4 21 rfl rfl) _ _ (Tropic.spot_intro q6 q10 0 (b i) 21 rfl rfl) q26 q45 (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q69 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q10 _ _
                 (@Tropic.Mag.negUnit q6 q10 _ (@Tropic.Mag.ofMul q6 q10 q3 _ (Tropic.spot_intro q6 q10 13 q3 21 rfl rfl) q3 _ (Tropic.spot_intro q6 q10 13 q3 21 rfl rfl) q4 _ (Tropic.spot_intro q6 q10 9 q4 21 rfl rfl) rfl q45))) _ q68 :);
                 have q70 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q66 _ q67) _ q69 :); have q71 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q10 0 (b i) 21 rfl rfl) _ _
                 (Tropic.spot_intro q6 q10 12 q9 21 rfl rfl) q27 (Tropic.Step.cmp_link _ _ _ _ q26 q45) _ q70 (@Tropic.checked q6 q10 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q71 :) :); have q73 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                 (Tropic.spot_intro q6 q10 0 (b i) 21 rfl rfl) q72 :); have q74 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q25) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) q73 :); have q80 := (fun
                 (q75 : Tropic.Cmp q6 q22 q4 ε) => have q76 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q10 9 q4 21 rfl rfl) _ _ (Tropic.spot_intro q6 q10 1 ε 21 rfl rfl) q75 q45 (Tropic.Mag.twoMark q6 (Scale.v G)) :);
                 have q77 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q10 _ _ (@Tropic.Mag.negUnit q6 q10 _ (@Tropic.Mag.ofMul q6 q10 q3 _ (Tropic.spot_intro q6 q10 13 q3 21 rfl rfl) q3 _
                 (Tropic.spot_intro q6 q10 13 q3 21 rfl rfl) q4 _ (Tropic.spot_intro q6 q10 9 q4 21 rfl rfl) rfl q45))) _ q76 :); have q78 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q66 _ q67) _ q77 :);
                 have q79 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q10 1 ε 21 rfl rfl) _ _ (Tropic.spot_intro q6 q10 12 q9 21 rfl rfl) q64 q44 _ q78 (@Tropic.checked q6 q10 _ 21 rfl rfl) :);
                 (Tropic.Mag.finish _ _ q79 :) :); have q81 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q10 1 ε 21 rfl rfl) q80 :); have q91 := (fun (q21 : ¬Tropic.Cmp q6 q22 q4 (Tropic.Op.sub q6 (max q2 0) q2)) =>
                 have q84 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q11 q21) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))) q83 :);
                 have q85 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1))) q81 _ q84 :); (Tropic.Lin.finish q6 q10 true q4 true (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.spot_intro q6 q10 9 q4 21 rfl rfl)
                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                 (Nat.pow 21 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))) (Tropic.Pack.plus (Tropic.Pack.plus
                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot
                 (Nat.pow 21 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))))))) (Tropic.Pack.swap (Tropic.Pack.spot
                 (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))))))
                 (Tropic.Lin.plus _ _ _ _ _ q74 _ q85) 0 (@Tropic.checked q6 q10 _ 21 rfl rfl) q89 :) :); have q92 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q91) q45 :); have q93 := (Tropic.Step.of_zero _ (Tropic.Op.sub q6
                 (max q2 0) q7) true (Tropic.Op.maxComp q6 q2 q7 q92) :); have q94 := (Tropic.Lin.ofGood _ _ _ ε _ _ _ (@Tropic.spot_intro q6 q10 5 _ 21 rfl rfl) q93 :); have q95 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                 (Nat.pow 21 3)) q37 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))) q94 :); have q96 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 0)) q20 _ q95 :);
                 (Tropic.Lin.finish q6 q10 true ε true (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.spot_intro q6 q10 1 ε 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                    (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                    (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 6)))
                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3))
                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5)))))) (Tropic.Lin.plus _ _ _ _ _ q19 _ q96) 0 q97 q98 :)
               exact byContradiction q100)
  let ok i s := z i s ≤ c i
  have lo : Legal ok := by exact fun I_1 => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
    (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_1) (Plot.app (Plot.app (lz J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)) (Plot.app (lc J_1)
    (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))
  refine ⟨ok,lo,fun i s h => ?_,fun i => ?_⟩
  · change z i s ≤ c i at h
    (set_option backward.isDefEq.respectTransparency false in
     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
     let q5 := Tropic.Step.one q4
     let q6 := Scale.R.val (Scale.res H (Scale.v G))
     have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q8 := Tropic.Step.cost q4 q6
     let q9 := @max (Obj.El (fixed ℝ)) _ (Scale.R.val (f i s - 0)) (@Scale.R.val H 0)
     let q10 := Scale.R.val (f i s)
     let q11 := Tropic.Step.zero q4
     let q12 := Tropic.Op.sub q4 q9 q11
     let q13 := @Tropic.Op.sub q4 q9 (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ q10 (@Scale.R.val H 0))
     let q14 := @Tropic.Basis.mk q4 (nat_lit 23) (@Tropic.fork q4 (nat_lit 8) (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.v G - q6) fun h => q5) (Tropic.fork q4 2 (fun h => q6) fun h => Scale.v G))
       (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v G)) (Tropic.fork q4 6 (fun h => q8) (Tropic.fork q4 7 (fun h => c i) fun h => q9)))) (@Tropic.fork q4 (nat_lit 12) (@Tropic.fork q4 (nat_lit 10)
       (Tropic.fork q4 9 (fun h => q10) fun h => q12) (@Tropic.fork q4 (nat_lit 11) (fun (x46 : ℕ) => @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ q10 (@Scale.R.val H 0)) (fun h => q11))) (Tropic.fork q4 14
       (Tropic.fork q4 13 (fun h => q13) fun h => Tropic.Step.cost q4 (Scale.v G)) (Tropic.fork q4 15 (fun h => Tropic.Op.sub q4 (z i s) (c i)) (Tropic.fork q4 16 (fun h => z i s) fun h => z i s - q10)))))
     have q15 := Tropic.spot_intro q4 q14 0 (Scale.v G - q6) 23 rfl rfl
     have q16 := Tropic.spot_intro q4 q14 3 (Scale.v G) 23 rfl rfl
     have q17 := Tropic.Lin.radd _ _ _ _ q15 _ _ (Tropic.spot_intro q4 q14 2 q6 23 rfl rfl) _ _ q16 (Tropic.Op.subRow q4 (Scale.v G) q6)
     have q18 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q4 q14 4 2 23 rfl rfl) _ _ (Tropic.spot_intro q4 q14 1 q5 23 rfl rfl) _ _ (Tropic.Op.castRow q4 2)
     have q19 := Tropic.spot_intro q4 q14 5 (Tropic.Op.sub q4 2 (Scale.v G)) 23 rfl rfl
     have q20 := Tropic.Lin.radd _ _ _ _ q19 _ _ q16 _ _ (Tropic.spot_intro q4 q14 4 2 23 rfl rfl) (Tropic.Op.subRow q4 2 (Scale.v G))
     have q21 := Tropic.Lin.rzPlus _ _ _ q17 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q20)
     have q23 := Tropic.spot_intro q4 q14 17 (z i s - q10) 23 rfl rfl
     have q24 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v H) q5 (z i s - q10)) (@Iff.refl _) (rz i s)
     have q26 := Tropic.spot_intro q4 q14 11 (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ q10 (@Scale.R.val H 0)) 23 rfl rfl
     have q27 := Tropic.Op.subRow q4 q9 (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ q10 (@Scale.R.val H 0))
     have q28 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q14 13 q13 23 rfl rfl) _ _ q26 _ _ (Tropic.spot_intro q4 q14 8 q9 23 rfl rfl) q27
     have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q14 _ (@Tropic.Lin.radd q4 q14 _ _ (@Tropic.spot_intro q4 q14 11 _ 23 rfl rfl) q11 _ (@Tropic.spot_intro q4 q14 12 q11 23 rfl rfl) q10 _
       (@Tropic.spot_intro q4 q14 9 q10 23 rfl rfl) (@Tropic.Op.subRow q4 q10 q11))) _ q28
     have q30 := Tropic.spot_intro q4 q14 15 (Tropic.Op.sub q4 (z i s) (c i)) 23 rfl rfl
     have q31 := Tropic.Lin.radd _ _ _ _ q30 _ _ (Tropic.spot_intro q4 q14 7 (c i) 23 rfl rfl) _ _ (Tropic.spot_intro q4 q14 16 (z i s) 23 rfl rfl) (Tropic.Op.subRow q4 (z i s) (c i))
     have q32 := Tropic.Lin.rzPlus _ _ _ q31 _ (@Tropic.Lin.rzNeg q4 q14 _ (@Tropic.Lin.radd q4 q14 _ _ q23 q10 _ (@Tropic.spot_intro q4 q14 9 q10 23 rfl rfl) _ _ (Tropic.spot_intro q4 q14 16 (z i s) 23 rfl rfl)
       (@Tropic.Op.subRow q4 _ q10)))
     have q33 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q14 _ (@Tropic.Lin.radd q4 q14 q12 _ (Tropic.spot_intro q4 q14 10 q12 23 rfl rfl) q11 _ (@Tropic.spot_intro q4 q14 12 q11 23 rfl rfl) q9 _
       (Tropic.spot_intro q4 q14 8 q9 23 rfl rfl) (@Tropic.Op.subRow q4 q9 q11))) _ q32
     have q34 := Tropic.Lin.ofZero _ _ true q12 _ (Tropic.Lin.rzPlus _ _ _ q29 _ q33)
     have q35 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q11)
     have q36 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q4 q14 12 q11 23 rfl rfl) q35
     have q37 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 12)) q36 2
     have q39 := Tropic.Lin.ofZero _ _ false q9 _ (@Tropic.Lin.rzNeg q4 q14 _ (@Tropic.Lin.radd q4 q14 q12 _ (Tropic.spot_intro q4 q14 10 q12 23 rfl rfl) q11 _ (Tropic.spot_intro q4 q14 12 q11 23 rfl rfl) q9 _
       (Tropic.spot_intro q4 q14 8 q9 23 rfl rfl) (@Tropic.Op.subRow q4 q9 q11)))
     have q40 := Tropic.Lin.ofGood _ _ false q9 false _ _ (Tropic.spot_intro q4 q14 12 q11 23 rfl rfl) rfl
     have q44 := @RTrop.grow H (Scale.res H (Scale.v G)) 1 (max (f i s - 0) 0)
     have q48 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q5 (c i)) (Iff.refl (¬Grow (Scale.v G) 1 (c i))) (And.left (And.right (cp i)))
     let q56 := Tropic.Step.two q4
     have q61 := fun (q59 : Tropic.Good q4 false false (c i)) => @Iff.mp (0 < c i) (¬Tropic.Good q4 true true (c i)) (Tropic.Op.ltNot q4 q11 (c i)) (@And.left _ _ (cp i)) (Tropic.Step.of_zero q4 (c i) true q59)
     have q63 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q14 1 q5 23 rfl rfl)
     have q64 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q63)
     have q67 := fun (q65 : Tropic.Good q4 false false q8) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q65)
     have q72 := Tropic.Lin.ofZero _ _ false q9 _ (@Tropic.Lin.rzPlus q4 q14 _ (@Tropic.Lin.radd q4 q14 _ _ q26 q11 _ (Tropic.spot_intro q4 q14 12 q11 23 rfl rfl) q10 _ (Tropic.spot_intro q4 q14 9 q10 23 rfl rfl)
       (@Tropic.Op.subRow q4 q10 q11)) _ (@Tropic.Lin.rzNeg q4 q14 _ q28))
     have q73 := Tropic.Lin.ofGood _ _ false q9 true _ _ (Tropic.spot_intro q4 q14 12 q11 23 rfl rfl) rfl
     have q74 := Tropic.Lin.plus _ _ _ _ _ q72 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))) q73
     have q85 := Tropic.Lin.rzPlus _ _ _ q28 _ (@Tropic.Lin.rzNeg q4 q14 _ (@Tropic.Lin.radd q4 q14 q12 _ (Tropic.spot_intro q4 q14 10 q12 23 rfl rfl) q11 _ (Tropic.spot_intro q4 q14 12 q11 23 rfl rfl) q9 _
       (Tropic.spot_intro q4 q14 8 q9 23 rfl rfl) (@Tropic.Op.subRow q4 q9 q11)))
     have q86 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q14 _ (@Tropic.Lin.radd q4 q14 _ _ q26 q11 _ (Tropic.spot_intro q4 q14 12 q11 23 rfl rfl) q10 _ (Tropic.spot_intro q4 q14 9 q10 23 rfl rfl)
       (@Tropic.Op.subRow q4 q10 q11))) _ q85
     have q87 := Tropic.Lin.ofGood _ _ false q10 false _ _ (Tropic.spot_intro q4 q14 12 q11 23 rfl rfl) rfl
     have q88 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 12)) q87 2
     have q89 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q10 _ q86) _ q88
     have q108 := Tropic.spot_intro q4 q14 14 (Tropic.Step.cost q4 (Scale.v G)) 23 rfl rfl
     have q109 := Tropic.Mag.marked _ _ _ _ _ q108 (Tropic.Mag.rootMark q4 (Scale.v G))
     have q111 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 2 (Scale.v G))) (Tropic.Op.leSub q4 2 (Scale.v G)) (Scale.two_le G)
     have q115 := fun (q110 : ¬Tropic.Promo q4 true q5 (Scale.v G)) => have q112 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q16 q110) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q19 q111) :); have q113 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q14 _ q5 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q20)) _ q112 :);
       (Tropic.Lin.finish q4 q14 true q5 true (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.spot_intro q4 q14 1 q5 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 4)) 1)
          (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 23 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))) q113 1 (@Tropic.checked q4 q14 _ 23 rfl rfl) (Tropic.Step.pos_one q4) :)
     have q116 := Tropic.Step.promo_cmp _ _ _ _ (byContradiction q115)
     have q117 := Tropic.Step.cmp_link _ q56 _ _ q116 (Tropic.Step.cmp_z _ _ _ _ q48)
     have q118 := Tropic.Mag.weak _ _ _ q56 _ _ q16 _ _ q108 (Tropic.Step.cost_lb q4 (Scale.v G)) q117 (Tropic.Mag.twoMark q4 (Scale.v G))
     have q132 := Tropic.Mag.ofUnit _ _ (Scale.v H) _ (Tropic.Mag.negUnit _ _ _ q63)
     have q133 := Tropic.Mag.scaleLB _ _ (Scale.v H) _ _ (Tropic.spot_intro q4 q14 6 q8 23 rfl rfl)
     have q138 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (z i s) (c i))) (Tropic.Op.leSub q4 (z i s) (c i)) h
     have q143 := Tropic.Op.maxY q4 (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ q10 (@Scale.R.val H 0)) q11
     have q175 := fun (q1 : ¬AlmostLE (Scale.res H (Scale.v G)) (f i s) 0) => have q46 := (fun (q45 : ¬Grow (Scale.res H (Scale.v G)) 1 (max (f i s - 0) 0)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q45) :); have q47 := (@Iff.mp _
       (Tropic.Cmp q4 q6 q5 q9) q44 (byContradiction q46) :); have q49 := (Tropic.Step.cmp_link _ _ _ _ q47 (Tropic.Step.cmp_z _ _ _ _ q48) :); have q51 := (fun (q38 : ¬Tropic.Good q4 false false q13) => have q41 := (Tropic.Op.maxComp q4
       (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ q10 (@Scale.R.val H 0)) q11 q38 :); have q42 := (Tropic.Lin.ofGood _ _ false q9 false _ _ (Tropic.spot_intro q4 q14 10 q12 23 rfl rfl) q41 :);
       have q43 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 12)) q40 (Tropic.Pack.spot (Nat.pow 23 10)) q42 :); (Tropic.Lin.finish q4 q14 false q9 false (Tropic.Pack.spot (Nat.pow 23 8))
       (Tropic.spot_intro q4 q14 8 q9 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 12))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 23 8))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Lin.plus _ _ _ _ _ q39 _ q43) 0 (@Tropic.checked q4 q14 _ 23 rfl rfl) q49 :) :);
       have q52 := (Tropic.Step.of_zero _ _ true (byContradiction q51) :); have q53 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q4 q14 13 q13 23 rfl rfl) q52 :); have q54 := (Tropic.Lin.plus _ _ _ _ _ q37 (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 23 13))) q53 :); have q78 := (fun (q76 : Tropic.Cmp q4 q56 q9 q13) => Tropic.Step.cmp_link _ _ _ _ q76 q49 (byContradiction q51) :); have q79 := (Tropic.Lin.ofSmall _ _ false _ false _ _
       (Tropic.spot_intro q4 q14 13 q13 23 rfl rfl) q78 :); have q82 := (fun (q71 : ¬Tropic.Cmp q4 q56 q9 q10) => have q75 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q14 9 q10 23 rfl rfl) q71 :);
       have q80 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 9)) q75 (Tropic.Pack.spot (Nat.pow 23 13)) q79 :); (Tropic.Lin.finish q4 q14 false q9 false (Tropic.Pack.spot (Nat.pow 23 8))
       (Tropic.spot_intro q4 q14 8 q9 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 12))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 23 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))))))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 13)))) (Tropic.Lin.plus _ _ _ _ _ q74 _ q80) 0 (@Tropic.checked q4 q14 _ 23 rfl rfl) q49 :) :);
       have q83 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q14 8 q9 23 rfl rfl) _ _ (Tropic.spot_intro q4 q14 9 q10 23 rfl rfl) (byContradiction q82) q49 (Tropic.Mag.twoMark q4 (Scale.v G)) :);
       have q91 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q82) q49 :); have q93 := (fun (q90 : Tropic.Cmp q4 q56 q10 q13) => Tropic.Step.cmp_link _ _ _ _ q90 q91 (byContradiction q51) :);
       have q94 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q14 13 q13 23 rfl rfl) q93 :); have q98 := (fun (q84 : ¬Tropic.Cmp q4 q56 q10 q12) => have q95 := (Tropic.Lin.ofSmall _ _ false _ false _ _
       (Tropic.spot_intro q4 q14 10 q12 23 rfl rfl) q84 :); have q96 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))) q94 (Tropic.Pack.spot (Nat.pow 23 10)) q95 :); (Tropic.Lin.finish q4 q14 false q10 false
       (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.spot_intro q4 q14 9 q10 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11))
       (Tropic.Pack.spot (Nat.pow 23 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))))))
       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 12)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))) (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Lin.plus _ _ _ _ _ q89 _ q96) 0
       (@Tropic.checked q4 q14 _ 23 rfl rfl) q91 :) :); have q99 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q14 9 q10 23 rfl rfl) _ _ (Tropic.spot_intro q4 q14 10 q12 23 rfl rfl) (byContradiction q98) q91 (Tropic.Mag.twoMark q4
       (Scale.v G)) :); have q102 := (fun (q100 : Tropic.Good q4 false false q12) => Tropic.Lin.finish q4 q14 false q9 false (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.spot_intro q4 q14 8 q9 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot
       (Nat.pow 23 10)))) (@Tropic.Lin.plus q4 q14 _ q9 _ q39 _ (@Tropic.Lin.plus q4 q14 _ q9 _ q40 _ (@Tropic.Lin.ofGood q4 q14 _ q9 _ q12 _ (Tropic.spot_intro q4 q14 10 q12 23 rfl rfl) q100))) 0
       (@Tropic.checked q4 q14 _ 23 rfl rfl) q49 :); have q147 := (fun (q142 : Tropic.Good q4 true true q12) => have q144 := (Tropic.Lin.ofGood _ _ false q9 false _ _ (Tropic.spot_intro q4 q14 10 q12 23 rfl rfl)
       (Tropic.Step.sign_zero _ q12 q143 q142) :); have q145 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 12)) q40 (Tropic.Pack.spot (Nat.pow 23 10)) q144 :); (Tropic.Lin.finish q4 q14 false q9 false (Tropic.Pack.spot
       (Nat.pow 23 8)) (Tropic.spot_intro q4 q14 8 q9 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 12))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 23 8))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Lin.plus _ _ _ _ _ q39 _ q145) 0 (@Tropic.checked q4 q14 _ 23 rfl rfl) q49 :) :);
       have q154 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q14 8 q9 23 rfl rfl) _ _ (Tropic.spot_intro q4 q14 9 q10 23 rfl rfl) (byContradiction q82) q49 (Tropic.Mag.twoMark q4 (Scale.v H)) :); have q165 := (fun
       (q22 : Tropic.Promo q4 true q5 q6) => have q119 := (Tropic.Step.cmp_link _ q56 _ _ (Tropic.Step.promo_cmp _ _ _ _ q22) (Tropic.Step.cmp_z _ _ _ _ q48) :); have q136 := (fun (q55 : Tropic.Cmp q4 q56 q12 (c i)) =>
       have q103 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q14 10 q12 23 rfl rfl) _ _ (Tropic.spot_intro q4 q14 7 (c i) 23 rfl rfl) q55 q102 (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q106 := (fun
       (q62 : Tropic.Cmp q4 q56 q8 q5) => have q68 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q14 6 q8 23 rfl rfl) _ _ (Tropic.spot_intro q4 q14 1 q5 23 rfl rfl) q62 q67 (Tropic.Mag.twoMark q4 (Scale.v G)) :);
       have q69 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q14 6 q8 23 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q64 _ q68) (@Tropic.checked q4 q14 _ 23 rfl rfl) :); have q70 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q4 q14 1 q5 23 rfl rfl) _ _ (Tropic.spot_intro q4 q14 8 q9 23 rfl rfl) q47 (Tropic.Step.cmp_z _ _ _ _ q48) q69 :); have q104 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q70 _ q83) _
       (Tropic.Mag.plus _ _ _ _ q99 _ q103) :); have q105 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q14 7 (c i) 23 rfl rfl) _ _ (Tropic.spot_intro q4 q14 1 q5 23 rfl rfl) q48 q61 _ q104
       (@Tropic.checked q4 q14 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q105 :) :); have q107 := (Tropic.Mag.weak _ _ _ q56 _ _ (Tropic.spot_intro q4 q14 6 q8 23 rfl rfl) _ _ (Tropic.spot_intro q4 q14 2 q6 23 rfl rfl)
       (Tropic.Step.cost_ub _ _ q106) q67 (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q126 := (fun (q58 : Tropic.Cmp q4 q56 q6 (Scale.v G)) => have q120 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q4 q14 2 q6 23 rfl rfl) _ _ q16 q58 q119 (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q121 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q107 _ q109) _ (Tropic.Mag.plus _ _ _ _ q118 _ q120) :);
       have q122 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q14 6 q8 23 rfl rfl) _ q121 (@Tropic.checked q4 q14 _ 23 rfl rfl) :); have q123 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q14 1 q5 23 rfl rfl) _ _
       (Tropic.spot_intro q4 q14 8 q9 23 rfl rfl) q47 (Tropic.Step.cmp_z _ _ _ _ q48) q122 :); have q124 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q123 _ q83) _ (Tropic.Mag.plus _ _ _ _ q99 _ q103) :);
       have q125 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q14 7 (c i) 23 rfl rfl) _ _ (Tropic.spot_intro q4 q14 1 q5 23 rfl rfl) q48 q61 _ q124 (@Tropic.checked q4 q14 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q125 :) :);
       have q130 := (fun (q57 : ¬Tropic.Promo q4 false q6 (Scale.v G - q6)) => have q127 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q16 q126) (Tropic.Pack.spot
       (Nat.pow 23 0)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q15 q57) :); have q128 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q14 _ q6 _ (@Tropic.Lin.rzNeg q4 q14 _ q17)) _ q127 :); (Tropic.Lin.finish q4 q14 true q6 true
       (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q4 q14 2 q6 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 2)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.spot (Nat.pow 23 0)))) q128 0 (@Tropic.checked q4 q14 _ 23 rfl rfl)
       (Tropic.Step.promo_sign _ _ _ _ q22) :) :); have q131 := (Tropic.Step.promo_cmp _ _ _ _ (byContradiction q130) :); have q134 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q132 _ q133) _ (@Tropic.Mag.plus q4 q14 _ _
       (@Tropic.Mag.weak q4 q14 _ q56 q8 _ (Tropic.spot_intro q4 q14 6 q8 23 rfl rfl) q6 _ (Tropic.spot_intro q4 q14 2 q6 23 rfl rfl) (Tropic.Step.cost_ub _ _ q106) q67 (@Tropic.Mag.twoMark q4 _)) _ (@Tropic.Mag.weak q4 q14 _ q56 q6 _
       (Tropic.spot_intro q4 q14 2 q6 23 rfl rfl) _ _ q15 q131 q119 (@Tropic.Mag.twoMark q4 _))) :); have q135 := (Tropic.Mag.forceOut _ _ _ _ _ _ q15 _ _ (Tropic.spot_intro q4 q14 1 q5 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
       (@Tropic.Op.impApp _ _ (@Scale.res_approx H _) gh)) (Tropic.Step.cmp_link _ q56 _ _ q131 q119) _ q134 (@Tropic.checked q4 q14 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q135 :) :); have q137 := (Tropic.Lin.ofSmall _ _ true _ true _ _
       (Tropic.spot_intro q4 q14 7 (c i) 23 rfl rfl) q136 :); have q149 := (fun (q25 : ¬Tropic.Promo q4 false q12 (z i s - q10)) => have q139 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15)))
       (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q30 q138) (Tropic.Pack.spot (Nat.pow 23 17)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q23 q25) :); have q140 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 23 7))) q137 _ q139 :); have q141 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q34 _ q54) _ q140 :); (Tropic.Lin.finish q4 q14 true q12 true (Tropic.Pack.spot (Nat.pow 23 10))
       (Tropic.spot_intro q4 q14 10 q12 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot
       (Nat.pow 23 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 23 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 15)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 16)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 23 17)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 16)))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 12)) 2) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 23 13))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15))) (Tropic.Pack.spot (Nat.pow 23 17))))) q141 0
       (@Tropic.checked q4 q14 _ 23 rfl rfl) q147 :) :); have q150 := (Tropic.Step.promo_cmp _ _ _ _ (byContradiction q149) :); have q157 := (fun (q151 : Tropic.Cmp q4 q56 q8 q5) => have q152 := (Tropic.Mag.forceMark _ _ _ _ _
       (Tropic.spot_intro q4 q14 6 q8 23 rfl rfl) _ (@Tropic.Mag.plus q4 q14 _ _ q132 _ (@Tropic.Mag.weak q4 q14 _ q56 q8 _ (Tropic.spot_intro q4 q14 6 q8 23 rfl rfl) q5 _ (Tropic.spot_intro q4 q14 1 q5 23 rfl rfl) q151 q67
       (@Tropic.Mag.twoMark q4 _))) (@Tropic.checked q4 q14 _ 23 rfl rfl) :); have q153 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q14 1 q5 23 rfl rfl) _ _ (Tropic.spot_intro q4 q14 8 q9 23 rfl rfl) q47
       (Tropic.Step.cmp_z _ _ _ _ q48) q152 :); have q155 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q153 _ q154) _ (@Tropic.Mag.plus q4 q14 _ _ (@Tropic.Mag.weak q4 q14 _ q56 q10 _
       (Tropic.spot_intro q4 q14 9 q10 23 rfl rfl) q12 _ (Tropic.spot_intro q4 q14 10 q12 23 rfl rfl) (byContradiction q98) q91 (Tropic.Mag.twoMark q4 (Scale.v H))) _ (@Tropic.Mag.weak q4 q14 _ q56 q12 _
       (Tropic.spot_intro q4 q14 10 q12 23 rfl rfl) _ _ q23 q150 q102 (Tropic.Mag.twoMark q4 (Scale.v H)))) :); have q156 := (Tropic.Mag.forceOut _ _ _ _ _ _ q23 _ _ (Tropic.spot_intro q4 q14 1 q5 23 rfl rfl) q24
       (Tropic.Step.cmp_link _ q56 _ _ q150 q102) _ q155 (@Tropic.checked q4 q14 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q156 :) :); have q158 := (Tropic.Mag.weak _ _ _ q56 _ _ (Tropic.spot_intro q4 q14 6 q8 23 rfl rfl) _ _
       (Tropic.spot_intro q4 q14 2 q6 23 rfl rfl) (Tropic.Step.cost_ub _ _ q157) q67 (Tropic.Mag.twoMark q4 (Scale.v H)) :); have q159 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q14 2 q6 23 rfl rfl) _ _
       (Tropic.spot_intro q4 q14 1 q5 23 rfl rfl) (@Scale.R.mod H (Scale.res H (Scale.v G))) q119 (Tropic.Mag.rootMark q4 (Scale.v H)) :); have q160 := (Tropic.Mag.plus _ _ _ _ q132 _ (Tropic.Mag.plus _ _ _ _ q158 _ q159) :);
       have q161 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q14 6 q8 23 rfl rfl) _ q160 (@Tropic.checked q4 q14 _ 23 rfl rfl) :); have q162 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q14 1 q5 23 rfl rfl) _ _
       (Tropic.spot_intro q4 q14 8 q9 23 rfl rfl) q47 (Tropic.Step.cmp_z _ _ _ _ q48) q161 :); have q163 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q162 _ q154) _ (@Tropic.Mag.plus q4 q14 _ _ (@Tropic.Mag.weak q4 q14 _ q56 q10 _
       (Tropic.spot_intro q4 q14 9 q10 23 rfl rfl) q12 _ (Tropic.spot_intro q4 q14 10 q12 23 rfl rfl) (byContradiction q98) q91 (Tropic.Mag.twoMark q4 (Scale.v H))) _ (@Tropic.Mag.weak q4 q14 _ q56 q12 _
       (Tropic.spot_intro q4 q14 10 q12 23 rfl rfl) _ _ q23 q150 q102 (Tropic.Mag.twoMark q4 (Scale.v H)))) :); have q164 := (Tropic.Mag.forceOut _ _ _ _ _ _ q23 _ _ (Tropic.spot_intro q4 q14 1 q5 23 rfl rfl) q24
       (Tropic.Step.cmp_link _ q56 _ _ q150 q102) _ q163 (@Tropic.checked q4 q14 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q164 :) :); have q166 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q14 2 q6 23 rfl rfl) q165 :);
       have q167 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q21) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) q166 :); have q170 := (fun (q2 : ¬Tropic.Promo q4 true q5 (Scale.v G - q6)) =>
       have q168 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q15 q2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))
       (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q19 q111) :); (Tropic.Lin.finish q4 q14 true q5 true (Tropic.Pack.spot (Nat.pow 23 1)) (@Tropic.spot_intro q4 _ 1 q5 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 23 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 23 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))))
       (Tropic.Lin.plus _ _ _ _ _ q167 _ q168) 1 (@Tropic.checked q4 q14 _ 23 rfl rfl) (Tropic.Step.pos_one q4) :) :); have q171 := (Tropic.Step.promo_cmp _ _ _ _ (byContradiction q170) :); have q172 := (Tropic.Step.cmp_link _ q56 _ _ q171
       (Tropic.Step.cmp_z _ _ _ _ q48) :); have q173 := (Tropic.Mag.weak _ _ _ q56 _ _ (Tropic.spot_intro q4 q14 1 q5 23 rfl rfl) _ _ q15 q171 (Tropic.Step.cmp_z _ _ _ _ q48) (Tropic.Mag.twoMark q4 (Scale.v H)) :);
       have q174 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 23 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx H _) gh)) q172 _ q173
       (@Tropic.checked q4 q14 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q174 :)
     exact byContradiction q175)
  · let pr := hexpect (HDist.unif S) (fun s => if ok i s then 0 else 1)
    have pp : 0 ≤ pr := by unfold pr; (suffices q0 : ∀ (x34 : Obj.El S), @LE.le (Obj.El (fixed ℝ)) _ 0 (if ok i x34 then 0 else 1) from (by
                                          set_option backward.isDefEq.respectTransparency false in
                                          rename_i qi1 qi2 qi3
                                          have q1 := @HMeasure.slim_of_testable _ (HDist.measure (HDist.unif S)) qi1
                                          have q2 := @Display.probability _ _ _ _ _ _ (@instDisplayElFixedRealHexpectOfNat _ _ q1) 0 rfl
                                          have q9 := fun (q3 : Probe) (q4 : Obj.El q3.obj → Obj.El S) (q5 : Plot q4) => have q6 := (Plot.app (lo q3) (@legal_auto _ _ _ (instAllLegalEl I) i q3) :); have q7 := (@legal_auto _ _ _
                                            (instAllLegalEl (fixed ℝ)) 0 q3 :); have q8 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℝ)) 1 q3 :); (plot_ite (Plot.app q6 q5) q7 q8 :)
                                          have q10 := @legal_fun (Obj.El S) (fun x => Obj.El (fixed ℝ)) (internalSpace Dyn) (internalSpace Dyn) (instLawElInternalSpaceDyn S) (fun x => instLawElInternalSpaceDyn (fixed ℝ)) (fun i_1 =>
                                            if ok i i_1 then 0 else 1) q9
                                          have q11 := @Sums.self (Obj.El (fixed ℝ)) instFieldHy (Obj.El S) (hexpect (HDist.unif S)) (instSummatorElFixedRealHeval (HDist.measure (HDist.unif S))) (fun i_1 => if ok i i_1 then 0 else 1) q10
                                          have q12 := @instSupportSupp S (HDist.measure (HDist.unif S))
                                          have q13 := @instAttainsElFixedRealHevalFalseForallForallMemHFinsetOfSupport _ _ q1 _ q12
                                          have q14 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                          exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe (hexpect (HDist.unif S)) false) _ _ _ _ q2 q11 True.intro q0)); intro; split; rfl; norm_num
    have le : c i * pr ≤ b i := by
      unfold pr b
      (suffices q0 : ∀ (x35 : Obj.El S), @LE.le (Obj.El (fixed ℝ)) _ (@HMul.hMul (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (@instHMul (Obj.El (fixed ℝ)) (@Distrib.toMul (Obj.El (fixed ℝ)) (@instDistribOfSemiring (Obj.El
         (fixed ℝ)) Field.toSemifield.toDivisionSemiring.toSemiring))) (c i) (if ok i x35 then 0 else 1)) (z i x35) from (by
          set_option backward.isDefEq.respectTransparency false in
          rename_i qi1 qi2 qi3
          have q7 := fun (q1 : Probe) (q2 : Obj.El q1.obj → Obj.El S) (q3 : Plot q2) => have q4 := (Plot.app (lo q1) (@legal_auto _ _ _ (instAllLegalEl I) i q1) :); have q5 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℝ)) 0 q1 :);
            have q6 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℝ)) 1 q1 :); (plot_ite (Plot.app q4 q3) q5 q6 :)
          have q8 := @legal_fun (Obj.El S) (fun x => Obj.El (fixed ℝ)) (internalSpace Dyn) (internalSpace Dyn) (instLawElInternalSpaceDyn S) (fun x => instLawElInternalSpaceDyn (fixed ℝ)) (fun i_1 => if ok i i_1 then 0 else 1) q7
          let q9 := HDist.measure (HDist.unif S)
          have q10 := @HMeasure.slim_of_testable _ q9 qi1
          have q11 := @Sums.self (Obj.El (fixed ℝ)) instFieldHy (Obj.El S) (hexpect (HDist.unif S)) (instSummatorElFixedRealHeval q9) (fun i_1 => if ok i i_1 then 0 else 1) q8
          have q16 := fun (q12 : Probe) (q13 : Obj.El q12.obj → Obj.El S) (q14 : Plot q13) => have q15 := (Plot.app (lz q12) (@legal_auto _ _ _ (instAllLegalEl I) i q12) :); (Plot.app q15 q14 :)
          have q17 := @legal_fun (Obj.El S) (fun x => Obj.El (fixed ℝ)) (internalSpace Dyn) (internalSpace Dyn) (instLawElInternalSpaceDyn S) (fun x => instLawElInternalSpaceDyn (fixed ℝ)) (fun i_1 => z i i_1) q16
          have q18 := @Sums.self (Obj.El (fixed ℝ)) instFieldHy (Obj.El S) (hexpect (HDist.unif S)) (instSummatorElFixedRealHeval q9) (fun i_1 => z i i_1) q17
          have q19 := @instAttainsElFixedRealHevalFalseForallForallMemHFinsetOfSupport _ _ q10 _ (@instSupportSupp S q9)
          have q20 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
          exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe (hexpect (HDist.unif S)) false) _ _ _ _ (Sums.mul_left _ (c i) q11) q18 True.intro q0))
      intro s; split
      · rw [mul_zero]; exact le_max_right ..
      · next h => rw [mul_one]; exact (not_le.mp h).le
    have e : pr =ₐ[G.v] (ravg (fun s => if ok i s then 0 else (1 : G.R))).val :=
      reval_approx _ (by exact fun I_1 => plot_fun fun J r x a => plot_ite (Plot.app (Plot.app (lo J) (legal_auto i J)) ‹Plot x›) (legal_auto 0 J) (legal_auto 1 J)) (
                                 fun s => by split <;> (first
                                                        | (set_option backward.isDefEq.respectTransparency false in
                                                           have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                           let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                           have q4 := Tropic.Op.subRow q3 (Tropic.Step.zero q3) (Tropic.Step.zero q3)
                                                           have q5 := Tropic.spot_intro q3 (@Tropic.Basis.mk q3 (nat_lit 5) (@Tropic.fork q3 (nat_lit 0) (fun (h : ℕ) => @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ 0
                                                             (@Scale.R.val G 0)) (fun h => Tropic.Step.zero q3))) 0 (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ 0 (@Scale.R.val G 0)) 5 rfl rfl
                                                           have q6 := Tropic.spot_intro q3 (@Tropic.Basis.mk q3 (nat_lit 5) (@Tropic.fork q3 (nat_lit 0) (fun (h : ℕ) => @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ 0
                                                             (@Scale.R.val G 0)) (fun h => Tropic.Step.zero q3))) 1 (Tropic.Step.zero q3) 5 rfl rfl
                                                           have q7 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q6 q4)
                                                           have q8 := Tropic.Lin.ofZero _ _ false (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ 0 (@Scale.R.val G 0)) _ q7
                                                           have q11 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v G) (Tropic.Step.one q3) ε) (Iff.refl (¬Grow (Scale.v G) 1 ε)) tiny
                                                           have q14 := fun (q1 : @Not (@AlmostEq (Obj.El (fixed ℝ)) _ _ (Scale.v G) 0 (@Scale.R.val G 0))) => have q10 := (fun (q9 : @Not (@Tropic.Cmp q3 (Scale.v G) (Tropic.Step.one q3)
                                                             (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ 0 (@Scale.R.val G 0)))) => q1 (@Iff.mpr _ _ (@Iff.refl _) q9) :); have q12 := (Tropic.Step.cmp_link _ _ _ _
                                                             (byContradiction q10) (Tropic.Step.cmp_z _ _ _ _ q11) :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 0 _ 5 rfl rfl) _ q8 0 (@Tropic.checked q3 _ _ 5 rfl rfl) q12 :)
                                                           exact byContradiction q14)
                                                        | (set_option backward.isDefEq.respectTransparency false in
                                                           have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                           let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                           have q4 := Tropic.Op.subRow q3 (Tropic.Step.one q3) (Tropic.Step.one q3)
                                                           have q5 := Tropic.spot_intro q3 (@Tropic.Basis.mk q3 (nat_lit 5) (@Tropic.fork q3 (nat_lit 0) (fun (h : ℕ) => @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ 1
                                                             (@Scale.R.val G 1)) (fun h => Tropic.Step.one q3))) 0 (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ 1 (@Scale.R.val G 1)) 5 rfl rfl
                                                           have q6 := Tropic.spot_intro q3 (@Tropic.Basis.mk q3 (nat_lit 5) (@Tropic.fork q3 (nat_lit 0) (fun (h : ℕ) => @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ 1
                                                             (@Scale.R.val G 1)) (fun h => Tropic.Step.one q3))) 1 (Tropic.Step.one q3) 5 rfl rfl
                                                           have q7 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q6 q4)
                                                           have q8 := Tropic.Lin.ofZero _ _ false (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ 1 (@Scale.R.val G 1)) _ q7
                                                           have q11 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v G) (Tropic.Step.one q3) ε) (Iff.refl (¬Grow (Scale.v G) 1 ε)) tiny
                                                           have q14 := fun (q1 : @Not (@AlmostEq (Obj.El (fixed ℝ)) _ _ (Scale.v G) 1 (@Scale.R.val G 1))) => have q10 := (fun (q9 : @Not (@Tropic.Cmp q3 (Scale.v G) (Tropic.Step.one q3)
                                                             (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ 1 (@Scale.R.val G 1)))) => q1 (@Iff.mpr _ _ (@Iff.refl _) q9) :); have q12 := (Tropic.Step.cmp_link _ _ _ _
                                                             (byContradiction q10) (Tropic.Step.cmp_z _ _ _ _ q11) :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 0 _ 5 rfl rfl) _ q8 0 (@Tropic.checked q3 _ _ 5 rfl rfl) q12 :)
                                                           exact byContradiction q14)))
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2
     have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
     let q4 := Tropic.Step.one q3
     have q5 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v G) q4 (c i)) (Iff.refl (¬Grow (Scale.v G) 1 (c i))) (And.left (And.right (cp i)))
     have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     have q8 := @PosMulStrictMono.toPosMulReflectLE _ _ _ _ (@IsStrictOrderedRing.toPosMulStrictMono _ _ _ q7)
     have q9 := @le_of_mul_le_mul_left _ _ _ _ _ _ _ q8 (LE.le.trans le (And.right (And.right (cp i)))) (@And.left _ _ (cp i))
     have q10 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 pr (c i))) (Tropic.Op.leSub q3 pr (c i)) q9
     let q11 := Scale.R.val (G := G) (ravg.{u_2} (I := S) fun (s : Obj.El S) => if ok i s then OfNat.ofNat (nat_lit 0) else OfNat.ofNat (nat_lit 1))
     let q12 := @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ q11 (@Scale.R.val G 0)
     let q13 := @Tropic.Basis.mk q3 (nat_lit 11) (@Tropic.fork q3 (nat_lit 3) (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => c i) fun h => q4) (Tropic.fork q3 2 (fun h => q12) fun h => q11)) (@Tropic.fork q3 (nat_lit 5) (Tropic.fork q3 4
       (fun h => pr) fun h => Tropic.Op.sub q3 pr (c i)) (@Tropic.fork q3 (nat_lit 6) (fun (h : ℕ) => @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ pr (@Scale.R.val G (ravg fun s => if ok i s then 0 else 1)))
       (fun h => Tropic.Step.zero q3))))
     have q14 := Tropic.spot_intro q3 q13 5 (Tropic.Op.sub q3 pr (c i)) 11 rfl rfl
     let q20 := Tropic.Step.two q3
     have q21 := Tropic.Lin.ofZero _ _ false q11 _ (@Tropic.Lin.rzNeg q3 q13 _ (@Tropic.Lin.radd q3 q13 _ _ (@Tropic.spot_intro q3 q13 6 _ 11 rfl rfl) q11 _ (Tropic.spot_intro q3 q13 3 q11 11 rfl rfl) pr _
       (@Tropic.spot_intro q3 q13 4 pr 11 rfl rfl) (@Tropic.Op.subRow q3 pr q11)))
     have q31 := Tropic.Lin.ofZero _ _ false q12 _ (@Tropic.Lin.rzNeg q3 q13 _ (@Tropic.Lin.radd q3 q13 q12 _ (Tropic.spot_intro q3 q13 2 q12 11 rfl rfl) _ _ (@Tropic.spot_intro q3 q13 7 _ 11 rfl rfl) q11 _
       (Tropic.spot_intro q3 q13 3 q11 11 rfl rfl) (@Tropic.Op.subRow q3 q11 _)))
     have q32 := Tropic.spot_intro q3 q13 7 (Tropic.Step.zero q3) 11 rfl rfl
     have q33 := Tropic.Lin.ofGood _ _ false q12 false _ _ q32 rfl
     have q54 := Tropic.checked q3 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))))) 11 rfl rfl
     have q56 := fun (q1 : @Not (@Eq (Scale.R G) (ravg fun s => if ok i s then 0 else 1) 0)) => have q25 := (fun (q24 : Tropic.Good q3 false false q11) => q1 (@Iff.mpr _ _ (@RTrop.eq G _ _) q24) :); have q28 := (fun (q26 : ¬Tropic.Cmp q3
       (Scale.v G) q4 q12) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 q12) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.R.gap G _ _) (@Iff.mpr _ _ (@Iff.refl _) q25)) (@Iff.mpr _ _ (@Iff.refl _) q26) :); have q29 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q3 q13 1 q4 11 rfl rfl) _ _ (Tropic.spot_intro q3 q13 2 q12 11 rfl rfl) (byContradiction q28) (Tropic.Step.cmp_z _ _ _ _ q5) (Tropic.Mag.rootMark q3 (Scale.v G)) :); have q36 := (Tropic.Step.cmp_link _ _ _ _
       (byContradiction q28) (Tropic.Step.cmp_z _ _ _ _ q5) :); have q38 := (fun (q30 : ¬Tropic.Cmp q3 q20 q12 q11) => have q34 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q3 q13 3 q11 11 rfl rfl) q30 :);
       have q35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 7)) q33 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q34 :); (Tropic.Lin.finish q3 q13 false q12 true (Tropic.Pack.spot (Nat.pow 11 2))
       (Tropic.spot_intro q3 q13 2 q12 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 11 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Lin.plus _ _ _ _ _ q31 _ q35) 0 (@Tropic.checked q3 q13 _ 11 rfl rfl) q36 :) :);
       have q39 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q13 2 q12 11 rfl rfl) _ _ (Tropic.spot_intro q3 q13 3 q11 11 rfl rfl) (byContradiction q38) q36 (Tropic.Mag.twoMark q3 (Scale.v G)) :); have q42 := (fun
       (q23 : Tropic.Cmp q3 q20 q11 (pr - Scale.R.val (G := G) (ravg.{u_2} (I := S) fun (s : Obj.El S) => if ok i s then OfNat.ofNat (nat_lit 0) else OfNat.ofNat (nat_lit 1)))) => have q40 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.weak q3 q13 _ q20 q11 _ (Tropic.spot_intro q3 q13 3 q11 11 rfl rfl) _ _ (@Tropic.spot_intro q3 q13 6 _ 11 rfl rfl) q23 q25 (@Tropic.Mag.twoMark q3 _)) _ q39 :); have q41 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (@Tropic.spot_intro q3 q13 6 _ 11 rfl rfl) _ _ (Tropic.spot_intro q3 q13 1 q4 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) e) (Tropic.Step.cmp_link _ _ _ _ q23 q25) _ (Tropic.Mag.plus _ _ _ _ q29 _ q40)
       (@Tropic.checked q3 q13 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q41 :) :); have q43 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (@Tropic.spot_intro q3 q13 6 _ 11 rfl rfl) q42 :); have q46 := (fun
       (q19 : ¬Tropic.Cmp q3 q20 q11 pr) => have q22 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q3 q13 4 pr 11 rfl rfl) q19 :); have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 11 4))) q22 (Tropic.Pack.spot (Nat.pow 11 6)) q43 :); (Tropic.Lin.finish q3 q13 false q11 true (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.spot_intro q3 q13 3 q11 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))
       (Tropic.Pack.spot (Nat.pow 11 6)))) (Tropic.Lin.plus _ _ _ _ _ q21 _ q44) 0 (@Tropic.checked q3 q13 _ 11 rfl rfl) q25 :) :); have q48 := (fun (q18 : Tropic.Good q3 true true pr) => Tropic.Step.cmp_link _ _ _ _
       (byContradiction q46) q25 (Tropic.Step.sign_zero q3 pr pp q18) :); have q50 := (fun (q6 : ¬Tropic.Promo q3 true pr (c i)) => have q15 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q3 q13 0 (c i) 11 rfl rfl) q6 :);
       have q16 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q15 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Lin.ofGood _ _ _ pr _ _ _ q14 q10) :); have q17 := (Tropic.Lin.plus _ _ _ _ _
       (@Tropic.Lin.ofZero q3 _ _ pr _ (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 5 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 0 _ 11 rfl rfl) pr _ (@Tropic.spot_intro q3 _ 4 pr 11 rfl rfl) (@Tropic.Op.subRow q3 pr _))) _ q16 :);
       (Tropic.Lin.finish q3 q13 true pr true (Tropic.Pack.spot (Nat.pow 11 4)) (@Tropic.spot_intro q3 _ 4 pr 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot
       (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) q17 0
       (@Tropic.checked q3 q13 _ 11 rfl rfl) q48 :) :); have q51 := (Tropic.Step.promo_cmp _ _ _ _ (byContradiction q50) :); have q52 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q46) q25 :); have q53 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.plus q3 q13 _ _ q29 _ q39) _ (@Tropic.Mag.plus q3 q13 _ _ (@Tropic.Mag.weak q3 q13 _ q20 q11 _ (Tropic.spot_intro q3 q13 3 q11 11 rfl rfl) pr _ (Tropic.spot_intro q3 q13 4 pr 11 rfl rfl) (byContradiction q46) q25
       (Tropic.Mag.twoMark q3 (Scale.v G))) _ (@Tropic.Mag.weak q3 q13 _ q20 pr _ (Tropic.spot_intro q3 q13 4 pr 11 rfl rfl) _ _ (Tropic.spot_intro q3 q13 0 (c i) 11 rfl rfl) q51 q52 (Tropic.Mag.twoMark q3 (Scale.v G)))) :);
       have q55 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q13 0 (c i) 11 rfl rfl) _ _ (Tropic.spot_intro q3 q13 1 q4 11 rfl rfl) q5 (Tropic.Step.cmp_link _ q20 _ _ q51 q52) _ q53 q54 :); (Tropic.Mag.finish _ _ q55 :)
     exact byContradiction q56)

end OAI.NumberTheory.RankCircuits.XTR
