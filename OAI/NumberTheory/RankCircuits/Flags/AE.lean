-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.RankCircuits.Tally.NSA

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA
open Tally Growth HMeasure Filter Classical
set_option synthInstance.maxSize 1024

universe u v
variable {I : Obj.{u}} [Testable I]

def Scale.ae (G : Scale) (μ : HMeasure I) [G.ModMass μ] : Filter I where
  sets := {s | ∃ q : I → Prop, Legal q ∧
    reval μ (fun i => if q i then 0 else (1 : G.R)) ≤ 0 ∧ (∀ i, q i → i ∈ s)}
  univ_sets := ⟨fun _ => True,by exact fun I_1 => plot_fun fun J r x a => legal_auto True J,by simp,by simp⟩
  sets_of_superset := fun ⟨q,l,e,h⟩ k => ⟨q,l,e,fun i b => k (h i b)⟩
  inter_sets := by
    rintro _ _ ⟨q,l,e,h⟩ ⟨q',l',e',h'⟩
    refine ⟨fun i => q i ∧ q' i,by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (legal_and J) (Plot.app (l J) ‹Plot x›)) (Plot.app (l' J) ‹Plot x›),?_,fun i b => ⟨h i b.1,h' i b.2⟩⟩
    refine le_trans ?_ (add_nonpos e e')
    (suffices qqq0 : ∀ (i : Obj.El I), @LE.le (R G) _ (@ite (R G) ((fun i => q i ∧ q' i) i) (propDecidable ((fun i => q i ∧ q' i) i)) 0 1) ((if q i then 0 else 1) + if q' i then 0 else 1) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qqi1 qqi2 _ _
        have qq6 := fun (qq1 : Probe) (qq2 : Obj.El qq1.obj → Obj.El I) (qq3 : Plot qq2) => have qq4 := (Plot.app (Plot.app (legal_and qq1) (Plot.app (l qq1) qq3)) (Plot.app (l' qq1) qq3) :);
          (@plot_ite _ _ _ _ _ (fun i => propDecidable (q (qq2 i) ∧ q' (qq2 i))) _ _ qq4 (@legal_auto _ _ _ (instAllLegalR G) 0 qq1) (@legal_auto _ _ _ (instAllLegalR G) 1 qq1) :)
        let qq7 : (Space.{1}) := Space.witness (internalSpace Dyn)
        have qq8 := @legal_fun (Obj.El I) (fun x => R G) (internalSpace Dyn) qq7 (instLawElInternalSpaceDyn I) (fun x => instLawRWitnessInternalSpaceDyn G) (fun (i : Obj.El I) => @ite (R G) (q i ∧ q' i) (propDecidable (q i ∧ q' i)) 0 1) qq6
        have qq9 := @slim_of_testable _ μ qqi1
        have qq10 := @Sums.self (R G) instFieldR (Obj.El I) (reval μ) (instSummatorRElReval μ) (fun (i : Obj.El I) => @ite (R G) (q i ∧ q' i) (propDecidable (q i ∧ q' i)) 0 1) qq8
        have qq15 := fun (qq11 : Probe) (qq12 : Obj.El qq11.obj → Obj.El I) (qq13 : Plot qq12) => plot_ite (Plot.app (l qq11) qq13) (@legal_auto _ _ _ (instAllLegalR G) 0 qq11) (@legal_auto _ _ _ (instAllLegalR G) 1 qq11)
        have qq16 := @legal_fun (Obj.El I) (fun x => R G) (internalSpace Dyn) qq7 (instLawElInternalSpaceDyn I) (fun x => instLawRWitnessInternalSpaceDyn G) (fun i => if q i then 0 else 1) qq15
        have qq17 := @Sums.self (R G) instFieldR (Obj.El I) (reval μ) (instSummatorRElReval μ) (fun i => if q i then 0 else 1) qq16
        have qq22 := fun (qq18 : Probe) (qq19 : Obj.El qq18.obj → Obj.El I) (qq20 : Plot qq19) => plot_ite (Plot.app (l' qq18) qq20) (@legal_auto _ _ _ (instAllLegalR G) 0 qq18) (@legal_auto _ _ _ (instAllLegalR G) 1 qq18)
        have qq23 := @legal_fun (Obj.El I) (fun x => R G) (internalSpace Dyn) qq7 (instLawElInternalSpaceDyn I) (fun x => instLawRWitnessInternalSpaceDyn G) (fun i => if q' i then 0 else 1) qq22
        have qq24 := @Sums.self (R G) instFieldR (Obj.El I) (reval μ) (instSummatorRElReval μ) (fun i => if q' i then 0 else 1) qq23
        have qq25 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ qq9 qqi2 _ (@instSupportSupp I μ)
        have qq26 := @instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe (reval μ) false) _ _ _ _ qq10 (Sums.add _ qq17 qq24) True.intro qqq0))
    intro i
    by_cases a : q i <;> by_cases b : q' i <;> simp [a,b]

variable {G : Scale} {μ : HMeasure I} [G.ModMass μ]

theorem ae_interval {p : I → Prop} (hp : ∀ᶠ i in G.ae μ, p i)
    {f : I → G.R} (hf : Legal f) :
    (G.res (mass μ) = 0 ∧ reval μ f = 0) ∨
    (0 < G.res (mass μ) ∧ ∃ i, p i ∧ reval μ f ≤ G.res (mass μ) * f i) := by
  obtain ⟨q,l,e,h⟩ := hp
  rcases Tally.interval μ hf with k|⟨pos,x,_,_⟩
  · exact .inl k
  have : Nonempty I := ⟨x⟩
  obtain ⟨a,b⟩ := hf.exists_max
  obtain ⟨c,d⟩ := hf.exists_min
  let n := f a - f c + 1
  let g i := f i - n * (if q i then 0 else 1)
  have fg : reval μ f ≤ reval μ g := by
    unfold g
    (suffices qqq0 : (reval μ fun i => f i) ≤ (reval μ fun i => f i) - n * reval μ fun i => if q i then 0 else 1 from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qqi1 qqi2 _ _
        have qq4 := fun (qq1 : Probe) (qq2 : Obj.El qq1.obj → Obj.El I) (qq3 : Plot qq2) => Plot.app (hf qq1) qq3
        have qq5 := @legal_fun (Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => f i) qq4
        have qq6 := @slim_of_testable _ μ qqi1
        have qq7 := @Sums.self (Scale.R G) Scale.instFieldR (Obj.El I) (reval μ) (instSummatorRElReval μ) (fun i => f i) qq5
        have qq12 := fun (qq8 : Probe) (qq9 : Obj.El qq8.obj → Obj.El I) (qq10 : Plot qq9) => plot_ite (Plot.app (l qq8) qq10) (@legal_auto _ _ _ (Scale.instAllLegalR G) 0 qq8) (@legal_auto _ _ _ (Scale.instAllLegalR G) 1 qq8)
        have qq13 := @legal_fun (Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => if q i then 0 else 1) qq12
        have qq14 := @Sums.self (Scale.R G) Scale.instFieldR (Obj.El I) (reval μ) (instSummatorRElReval μ) (fun i => if q i then 0 else 1) qq13
        have qq15 := Sums.eq (Sums.sub _ qq7 (Sums.mul_left _ n qq14))
        have qq16 := @congrArg₂ _ _ Prop LE.le _ _ _ _ (@Eq.refl (Scale.R G) (reval μ f)) qq15
        exact Eq.mpr (id qq16) qqq0))
    unfold n; (set_option backward.isDefEq.respectTransparency false in
               rename_i qqi1 _ _
               let qq2 := reval μ fun i => f i
               let qq3 := f a - f c + 1
               let qq4 := qq3 * reval μ fun i => if q i then 0 else 1
               let qq5 := qq2 - qq4
               have qq6 := @Scale.instIsStrictOrderedRingR G
               let qq7 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := qq6 }
               let qq8 := Tropic.Op.sub qq7 qq2 qq5
               let qq9 := Tropic.Step.one qq7
               let qq10 := Tropic.Op.sub qq7 (f c) (f a)
               let qq11 : (Tropic.Basis qq7) := { base := 13, env := Tropic.fork qq7 4 (Tropic.fork qq7 1 (Tropic.fork qq7 0 (fun h => qq5) fun h => qq4) (Tropic.fork qq7 2 (fun h => qq2) (Tropic.fork qq7 3 (fun h => qq8) fun h =>
                                                    f a - f c))) (Tropic.fork qq7 6 (Tropic.fork qq7 5 (fun h => f c) fun h => f a) (Tropic.fork qq7 7 (fun h => qq9) (Tropic.fork qq7 8 (fun h => qq3) fun h => qq10))) }
               have qq12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq7 qq11 0 qq5 13 rfl rfl) _ _ (Tropic.spot_intro qq7 qq11 1 qq4 13 rfl rfl) _ _ (Tropic.spot_intro qq7 qq11 2 qq2 13 rfl rfl) (Tropic.Op.subRow qq7 qq2 qq4)
               have qq13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq7 qq11 3 qq8 13 rfl rfl) _ _ (Tropic.spot_intro qq7 qq11 0 qq5 13 rfl rfl) _ _ (Tropic.spot_intro qq7 qq11 2 qq2 13 rfl rfl) (Tropic.Op.subRow qq7 qq2 qq5)
               have qq14 := Tropic.Lin.rzPlus _ _ _ qq12 _ (Tropic.Lin.rzNeg _ _ _ qq13)
               have qq17 := Tropic.spot_intro qq7 qq11 4 (f a - f c) 13 rfl rfl
               have qq18 := Tropic.Lin.radd _ _ _ _ qq17 _ _ (Tropic.spot_intro qq7 qq11 5 (f c) 13 rfl rfl) _ _ (Tropic.spot_intro qq7 qq11 6 (f a) 13 rfl rfl) (Tropic.Op.subRow qq7 (f a) (f c))
               have qq19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq7 qq11 9 qq10 13 rfl rfl) _ _ (Tropic.spot_intro qq7 qq11 6 (f a) 13 rfl rfl) _ _ (Tropic.spot_intro qq7 qq11 5 (f c) 13 rfl rfl) (Tropic.Op.subRow qq7 (f c) (f a))
               have qq20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq7 qq11 _ (@Tropic.Lin.radd qq7 qq11 _ _ qq17 qq9 _ (Tropic.spot_intro qq7 qq11 7 qq9 13 rfl rfl) qq3 _ (@Tropic.spot_intro qq7 qq11 8 qq3 13 rfl rfl) rfl)) _ qq19
               have qq21 := Tropic.Lin.ofZero _ _ true qq9 _ (Tropic.Lin.rzPlus _ _ _ qq18 _ qq20)
               have qq23 := @Iff.mp _ (Tropic.Good qq7 true true qq10) (Tropic.Op.leSub qq7 (f c) (f a)) (b c)
               have qq24 := Tropic.Lin.ofGood _ _ _ qq9 _ _ _ (Tropic.spot_intro qq7 qq11 9 qq10 13 rfl rfl) qq23
               have qq27 := fun (qq16 : ¬Tropic.Promo qq7 true qq9 qq3) => have qq22 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq7 qq11 8 qq3 13 rfl rfl) qq16 :); have qq25 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                 (Tropic.Pack.spot (Nat.pow 13 8))) qq22 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 9))) qq24 :);
                 (Tropic.Lin.finish qq7 qq11 true qq9 true (Tropic.Pack.spot (Nat.pow 13 7)) (Tropic.spot_intro qq7 qq11 7 qq9 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                    (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4))
                    (Tropic.Pack.spot (Nat.pow 13 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 9)) (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 13 5)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 9))))) (Tropic.Lin.plus _ _ _ _ _ qq21 _ qq25) 0
                    (@Tropic.checked qq7 qq11 _ 13 rfl rfl) (Tropic.Step.pos_one qq7) :)
               have qq29 := fun (qq15 : ¬Tropic.Good qq7 true false qq3) => Tropic.Step.promo_sign _ _ _ _ (byContradiction qq27) (Tropic.Step.sign_cover _ _ qq15)
               have qq30 := Tropic.Step.prod_sign qq7 qq3 (reval μ fun i => if q i then 0 else 1) qq4 rfl false true (byContradiction qq29) e
               have qq31 := Tropic.Lin.ofGood _ _ _ qq8 true _ _ (Tropic.spot_intro qq7 qq11 1 qq4 13 rfl rfl) qq30
               have qq32 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq8 _ qq14) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))) qq31
               have qq37 := fun (qq1 : ¬qq2 ≤ qq5) => have qq35 := (fun (qq33 : Tropic.Good qq7 true true qq8) => qq1 (@Iff.mpr _ _ (@Tropic.Op.leSub qq7 qq2 qq5) qq33) :);
                 (Tropic.Lin.finish qq7 qq11 true qq8 true (Tropic.Pack.spot (Nat.pow 13 3)) (@Tropic.spot_intro _ _ 3 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0))
                    (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 0)))
                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) qq32 0 (@Tropic.checked qq7 qq11 _ 13 rfl rfl) qq35 :)
               exact byContradiction qq37)
  rcases Tally.interval μ (f := g) (by unfold g; exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Scale.legal_sub J) (Plot.app (hf J) ‹Plot x›)) (Plot.app (Plot.app (Scale.legal_mul J) (legal_auto n J)) (plot_ite (Plot.app
    (l J) ‹Plot x›) (legal_auto 0 J) (legal_auto 1 J)))) with k|⟨_,i,_,k⟩
  · exact (pos.ne' k.1).elim
  have lo : G.res (mass μ) * f c ≤ reval μ f := by (suffices qqq0 : ∀ (i : Obj.El I), 1 * f c ≤ f i from (by
                                                       set_option backward.isDefEq.respectTransparency false in
                                                       rename_i qqi1 qqi2 _ _ _ _
                                                       have qq1 := Sums.mul_right _ (f c) (@Display.one _ _ _ _ _ _ (@instDisplayRElRevalModerateResMass I G μ (@slim_of_testable I μ qqi1) qqi2))
                                                       have qq5 := fun (qq2 : Probe) (qq3 : Obj.El qq2.obj → Obj.El I) (qq4 : Plot qq3) => Plot.app (hf qq2) qq4
                                                       have qq6 := @legal_fun (Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x =>
                                                         Scale.instLawRWitnessInternalSpaceDyn G) (fun i => f i) qq5
                                                       have qq7 := @slim_of_testable _ μ qqi1
                                                       have qq8 := @Sums.self (Scale.R G) Scale.instFieldR (Obj.El I) (reval μ) (instSummatorRElReval μ) (fun i => f i) qq6
                                                       have qq9 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ qq7 qqi2 _ (@instSupportSupp I μ)
                                                       have qq10 := @Scale.instIsStrictOrderedRingR G
                                                       exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe (reval μ) false) _ _ _ _ qq1 qq8 True.intro qqq0)); simpa using d
  have qi : q i := by
    by_contra z
    have : g i < f c := by unfold g; rw [if_neg z]; unfold n; (set_option backward.isDefEq.respectTransparency false in
                                                               let qq2 := f a - f c + 1
                                                               let qq3 := qq2 * 1
                                                               let qq4 := f i - qq3
                                                               have qq5 := @Scale.instIsStrictOrderedRingR G
                                                               let qq6 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := qq5 }
                                                               let qq7 := Tropic.Step.one qq6
                                                               let qq8 := Tropic.Op.sub qq6 (f c) qq4
                                                               let qq9 := Tropic.Op.sub qq6 (f i) (f a)
                                                               let qq10 : (Tropic.Basis qq6) := { base := 21, env := Tropic.fork qq6 4 (Tropic.fork qq6 1 (Tropic.fork qq6 0 (fun h => f a - f c) fun h => f c) (Tropic.fork qq6 2 (fun h =>
                                                                                                    f a) (Tropic.fork qq6 3 (fun h => qq7) fun h => qq2))) (Tropic.fork qq6 6 (Tropic.fork qq6 5 (fun h => qq3) fun h => qq4) (Tropic.fork qq6 7
                                                                 (fun h => f i) (Tropic.fork qq6 8 (fun h => qq8) fun h => qq9))) }
                                                               have qq11 := Tropic.spot_intro qq6 qq10 0 (f a - f c) 21 rfl rfl
                                                               have qq12 := Tropic.Lin.radd _ _ _ _ qq11 _ _ (Tropic.spot_intro qq6 qq10 3 qq7 21 rfl rfl) _ _ (Tropic.spot_intro qq6 qq10 4 qq2 21 rfl rfl) (@Eq.refl (Scale.R G) qq2)
                                                               have qq13 := Tropic.Op.scaleMul _ _ _ _ _ _ (Tropic.Op.flipMul qq6 qq2 qq7 qq3 rfl) (Tropic.Op.oneRow qq6)
                                                               have qq14 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro qq6 qq10 5 qq3 21 rfl rfl) _ _ (Tropic.spot_intro qq6 qq10 4 qq2 21 rfl rfl) _ _ qq13
                                                               have qq15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq12) _ qq14
                                                               have qq16 := Tropic.Lin.radd _ _ _ _ qq11 _ _ (Tropic.spot_intro qq6 qq10 1 (f c) 21 rfl rfl) _ _ (Tropic.spot_intro qq6 qq10 2 (f a) 21 rfl rfl) (Tropic.Op.subRow qq6 (f a)
                                                                 (f c))
                                                               have qq17 := Tropic.Lin.radd qq6 qq10 qq4 (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.spot_intro qq6 qq10 6 qq4 21 rfl rfl) qq3 (Tropic.Pack.spot (Nat.pow 21 5))
                                                                 (Tropic.spot_intro qq6 qq10 5 qq3 21 rfl rfl) (f i) (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.spot_intro qq6 qq10 7 (f i) 21 rfl rfl) (Tropic.Op.subRow qq6 (f i) qq3)
                                                               have qq18 := Tropic.Lin.rzNeg qq6 qq10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap
                                                                 (Tropic.Pack.spot (Nat.pow 21 7)))) qq17
                                                               have qq19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq6 qq10 8 qq8 21 rfl rfl) _ _ (Tropic.spot_intro qq6 qq10 6 qq4 21 rfl rfl) _ _ (Tropic.spot_intro qq6 qq10 1
                                                                 (f c) 21 rfl rfl) (Tropic.Op.subRow qq6 (f c) qq4)
                                                               have qq20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq6 qq10 9 qq9 21 rfl rfl) _ _ (Tropic.spot_intro qq6 qq10 2 (f a) 21 rfl rfl) _ _ (Tropic.spot_intro qq6 qq10 7
                                                                 (f i) 21 rfl rfl) (Tropic.Op.subRow qq6 (f i) (f a))
                                                               have qq21 := Tropic.Lin.rzPlus _ _ _ qq18 _ (Tropic.Lin.rzPlus _ _ _ qq19 _ qq20)
                                                               have qq22 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq16 _ qq15) _ qq21
                                                               have qq28 := @Iff.mp _ (Tropic.Good qq6 true true qq9) (Tropic.Op.leSub qq6 (f i) (f a)) (b i)
                                                               have qq29 := Tropic.Lin.ofGood qq6 qq10 true qq7 true qq9 (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.spot_intro qq6 qq10 9 qq9 21 rfl rfl) qq28
                                                               have qq33 := fun (qq1 : ¬qq4 < f c) => have qq25 := (fun (qq23 : ¬Tropic.Op.le qq6 (f c) qq4) => qq1 (@Iff.mpr _ _ (@Tropic.Op.ltNot qq6 qq4 _) qq23) :); have qq26 := (@Iff.mp _
                                                                 (Tropic.Good qq6 true true qq8) (Tropic.Op.leSub qq6 (f c) qq4) (byContradiction qq25) :); have qq27 := (Tropic.Lin.ofGood qq6 qq10 true qq7 true qq8 (Tropic.Pack.spot
                                                                 (Nat.pow 21 8)) (Tropic.spot_intro qq6 qq10 8 qq8 21 rfl rfl) qq26 :); have qq30 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))) qq27
                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))) qq29 :); have qq31 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq7 _ qq22) _ qq30 :);
                                                                 (Tropic.Lin.finish qq6 qq10 true qq7 true (Tropic.Pack.spot (Nat.pow 21 3)) (@Tropic.spot_intro _ _ 3 _ 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))
                                                                    (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap
                                                                    (Tropic.Pack.spot (Nat.pow 21 4))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                    (Nat.pow 21 4)) 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.spot (Nat.pow 21 5)))
                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot
                                                                    (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot
                                                                    (Nat.pow 21 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap
                                                                    (Tropic.Pack.spot (Nat.pow 21 9))))) qq31 0 (@Tropic.checked qq6 qq10 _ 21 rfl rfl) (Tropic.Step.pos_one qq6) :)
                                                               exact byContradiction qq33)
    exact (mul_lt_mul_of_pos_left this pos).not_ge (lo.trans (fg.trans k))
  exact .inr ⟨pos,i,h i qi, fg.trans (by simpa [g,qi] using k)⟩

instance : Attains (reval (G:=G) μ) true (fun p => ∀ᶠ i in G.ae μ, p i) where
  sure h := Eventually.of_forall h
  bound h k := ae_interval h k

theorem ae_iff_legal {p : I → Prop} (lp : Legal p) :
    (∀ᶠ i in G.ae μ, p i) ↔
      reval μ (fun i => if p i then 0 else (1 : G.R)) ≤ 0 := by
  refine ⟨fun h => ?_,fun h => ⟨p,lp,h,fun _ b => b⟩⟩
  (suffices q0 : @Filter.Eventually (Obj.El I) (fun (i : Obj.El I) => (fun (i : Obj.El I) => @LE.le (Scale.R G) (@Preorder.toLE (Scale.R G) (@PartialOrder.toPreorder (Scale.R G) (@SemilatticeInf.toPartialOrder (Scale.R G)
     (@Lattice.toSemilatticeInf (Scale.R G) (@DistribLattice.toLattice (Scale.R G) (@instDistribLatticeOfLinearOrder (Scale.R G) (@Scale.instLinearOrderR G))))))) (@ite (Scale.R G) (p i) (propDecidable (p i)) (@OfNat.ofNat (Scale.R G)
     (nat_lit 0) (@Zero.toOfNat0 (Scale.R G) (@MulZeroClass.toZero (Scale.R G) (@instMulZeroClassOfSemiring (Scale.R G) (@DivisionSemiring.toSemiring (Scale.R G) (@Semifield.toDivisionSemiring (Scale.R G) (@Field.toSemifield (Scale.R G)
     (@Scale.instFieldR G)))))))) (@OfNat.ofNat (Scale.R G) (nat_lit 1) (@One.toOfNat1 (Scale.R G) (@AddMonoidWithOne.toOne (Scale.R G) (@AddGroupWithOne.toAddMonoidWithOne (Scale.R G) (@Ring.toAddGroupWithOne (Scale.R G)
     (@DivisionRing.toRing (Scale.R G) (@Field.toDivisionRing (Scale.R G) (@Scale.instFieldR G))))))))) (@OfNat.ofNat (Scale.R G) (nat_lit 0) (@Zero.toOfNat0 (Scale.R G) (@MulZeroClass.toZero (Scale.R G) (@instMulZeroClassOfSemiring
     (Scale.R G) (@DivisionSemiring.toSemiring (Scale.R G) (@Semifield.toDivisionSemiring (Scale.R G) (@Field.toSemifield (Scale.R G) (@Scale.instFieldR G))))))))) i) (Scale.ae G μ) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2
      have q5 := fun (q1 : Probe) (q2 : Obj.El q1.obj → Obj.El I) (q3 : Plot q2) => plot_ite (Plot.app (lp q1) q3) (@legal_auto _ _ _ (Scale.instAllLegalR G) 0 q1) (@legal_auto _ _ _ (Scale.instAllLegalR G) 1 q1)
      have q6 := @legal_fun (Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => if p i then 0 else 1) q5
      have q7 := @slim_of_testable _ μ qi1
      have q8 := @Sums.self (Scale.R G) Scale.instFieldR (Obj.El I) (reval μ) (instSummatorRElReval μ) (fun i => if p i then 0 else 1) q6
      have q9 := @Sums.zero (Scale.R G) Scale.instFieldR (Obj.El I) (reval μ) (instSummatorRElReval μ)
      have q10 := @instAttainsRElRevalTrueEventuallyAe _ qi1 _ _ qi2
      have q11 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.along _ _ _ _ _ LE.le true (Attains.instAscendLe (reval μ) true) _ _ _ _ q8 q9 True.intro q0))
  exact h.mono fun i hi => (if_pos hi).le

theorem Scale.ae_supp (G : Scale) (μ : HMeasure I) [G.ModMass μ] :
    ∀ᶠ i in G.ae μ, i ∈ supp μ := by
  rw [ae_iff_legal (by exact fun I_1 => plot_fun fun J r x a => Transfer.Prog.plot_readProp ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × Finset ρ.2) × ρ.1.2) (fun ρ => ρ.2 ∈ ρ.1.2) (Transfer.Prog.plot_push
    ((ρ : (_ : PUnit.{1}) × Type u) × Finset ρ.2) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard
    (Type u)) Transfer.Prog.empty I) (supp μ)) J) ‹Plot x›))]
  (suffices q0 : ∀ (i : Obj.El I), (i ∈ supp μ) → @LE.le (R G) _ (if i ∈ supp μ then 0 else 1) 0 from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2
      have q4 := instAllLegalEl (fixed (Option ((ρ : (_ : PUnit.{1}) × Type u) × Finset ρ.2)))
      have q8 := fun (q1 : Probe) (q2 : Obj.El q1.obj → Obj.El I) (q3 : Plot q2) => have q5 := (@legal_auto _ _ _ q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) (supp μ)) q1 :); have q6 := (@Transfer.Prog.plot_readProp q1 ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × Finset ρ.2) × ρ.1.2) (fun ρ => ρ.2 ∈ ρ.1.2) (fun i =>
        Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type u) × Finset ρ.2) (fun ρ => ρ.1.2) I (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard
        (Type u)) Transfer.Prog.empty I) (supp μ)) (q2 i)) (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q5 q3) :); (plot_ite q6 (@legal_auto _ _ _ (instAllLegalR G) 0 q1) (@legal_auto _ _ _ (instAllLegalR G) 1 q1) :)
      have q9 := @legal_fun (Obj.El I) (fun x => R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x => instLawRWitnessInternalSpaceDyn G) (fun i => if i ∈ supp μ then 0 else 1) q8
      have q10 := @slim_of_testable _ μ qi1
      have q11 := @Sums.self (R G) instFieldR (Obj.El I) (reval μ) (instSummatorRElReval μ) (fun i => if i ∈ supp μ then 0 else 1) q9
      have q12 := @Sums.zero (R G) instFieldR (Obj.El I) (reval μ) (instSummatorRElReval μ)
      have q13 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q10 qi2 _ (@instSupportSupp I μ)
      have q14 := @instIsStrictOrderedRingR G
      exact @Sums.along _ _ _ _ _ LE.le false (Attains.instAscendLe (reval μ) false) _ _ _ _ q11 q12 True.intro q0)); intro i h; simp [h]

theorem ae_neBot_iff : (G.ae μ).NeBot ↔ 0 < G.res (mass μ) := by
  rw [← frequently_true_iff_neBot]
  change (¬∀ᶠ _ in G.ae μ, ¬True) ↔ _
  rw [ae_iff_legal (by exact fun I_1 => plot_fun fun J r x a => legal_auto (¬True) J)]
  simp

instance (P : HDist I) : (G.ae (HDist.measure P)).NeBot := by simp [ae_neBot_iff]

/-! ## Detecting almost equality -/

set_option maxHeartbeats 4000000 in
theorem ae_tiny_of_nonneg {f : I → ℝˢ} (lf : Legal f) (p : ∀ i, 0 ≤ f i)
    (m : G.Tiny (heval μ f)) :
    ∀ᶠ i in G.ae μ, G.Tiny (f i) := by
  obtain ⟨ε,e,t⟩ := G.exists_tiny
  let b := hsqrt (heval μ f + ε)
  have n : 0 ≤ heval μ f := by (suffices q0 : ∀ (i : Obj.El I), 0 ≤ f i from (by
                                   set_option backward.isDefEq.respectTransparency false in
                                   rename_i qi1 _
                                   have q1 := @slim_of_testable _ μ qi1
                                   have q2 := @Sums.zero (Obj.El (fixed ℝ)) instFieldHy (Obj.El I) (heval μ) (instSummatorElFixedRealHeval μ)
                                   have q6 := fun (q3 : Probe) (q4 : Obj.El q3.obj → Obj.El I) (q5 : Plot q4) => Plot.app (lf q3) q5
                                   have q7 := @legal_fun (Obj.El I) (fun x => Obj.El (fixed ℝ)) (internalSpace Dyn) (internalSpace Dyn) (instLawElInternalSpaceDyn I) (fun x => instLawElInternalSpaceDyn (fixed ℝ)) (fun i => f i) q6
                                   have q8 := @Sums.self (Obj.El (fixed ℝ)) instFieldHy (Obj.El I) (heval μ) (instSummatorElFixedRealHeval μ) (fun i => f i) q7
                                   have q9 := @instAttainsElFixedRealHevalFalseForallForallMemHFinsetOfSupport _ _ q1 _ (@instSupportSupp I μ)
                                   have q10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                   exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe (heval μ) false) _ _ _ _ q2 q8 True.intro q0)); exact p
  have B : 0 < b ∧ b*b = heval μ f + ε ∧ G.Tiny b := by unfold b; (set_option backward.isDefEq.respectTransparency false in
                                                                   let q2 := heval μ f
                                                                   let q3 := q2 + ε
                                                                   let q4 := hsqrt q3
                                                                   let q5 := q4 * q4
                                                                   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                   let q7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                                   let q8 := max q3 0
                                                                   let q9 := Tropic.Op.sub q7 q8 q3
                                                                   let q10 := Tropic.Step.zero q7
                                                                   let q11 := Tropic.Op.sub q7 q8 q10
                                                                   let q12 := Tropic.Op.sub q7 q5 q3
                                                                   let q13 := Tropic.Step.one q7
                                                                   let q14 : (Tropic.Basis q7) := { base := 19, env := Tropic.fork q7 6 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q2) (Tropic.fork q7 1 (fun h => ε) fun h => q3))
                                                                                                      (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h => q9) fun h => q8) (Tropic.fork q7 5 (fun h => q11) fun h => q10))) (Tropic.fork q7 9
                                                                     (Tropic.fork q7 7 (fun h => Tropic.Op.sub q7 (q4 ^ 2) q8) (Tropic.fork q7 8 (fun h => q4 ^ 2) fun h => q5)) (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h =>
                                                                     Tropic.Op.mul q7 q4 q4) fun h => q12) (Tropic.fork q7 12 (fun h => q13) fun h => q4))) }
                                                                   have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q14 3 q9 19 rfl rfl) _ _ (Tropic.spot_intro q7 q14 2 q3 19 rfl rfl) _ _ (Tropic.spot_intro q7 q14 4 q8 19 rfl rfl)
                                                                     (Tropic.Op.subRow q7 q8 q3)
                                                                   have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q14 5 q11 19 rfl rfl) _ _ (Tropic.spot_intro q7 q14 6 q10 19 rfl rfl) _ _
                                                                     (Tropic.spot_intro q7 q14 4 q8 19 rfl rfl) (Tropic.Op.subRow q7 q8 q10)
                                                                   have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q15) _ q16
                                                                   have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q14 0 q2 19 rfl rfl) _ _ (Tropic.spot_intro q7 q14 1 ε 19 rfl rfl) _ _
                                                                     (Tropic.spot_intro q7 q14 2 q3 19 rfl rfl) rfl
                                                                   have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q18) _ q17
                                                                   have q20 := Tropic.Step.of_zero _ _ true (@Eq.refl (Obj.El (fixed ℝ)) q10)
                                                                   have q21 := Tropic.Lin.ofGood _ _ _ ε _ _ _ (Tropic.spot_intro q7 q14 6 q10 19 rfl rfl) q20
                                                                   have q22 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true ε _ q19) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) q21
                                                                   have q23 := Tropic.Lin.ofGood _ _ true ε false _ _ (Tropic.spot_intro q7 q14 0 q2 19 rfl rfl) n
                                                                   have q24 := Tropic.Lin.ofGood _ _ true ε false _ _ (Tropic.spot_intro q7 q14 3 q9 19 rfl rfl) (Tropic.Op.maxX q7 q3 q10)
                                                                   let q26 := Tropic.Step.two q7
                                                                   have q29 := fun (q27 : Tropic.Good q7 false false ε) => @Iff.mp (0 < ε) (¬Tropic.Good q7 true true ε) (Tropic.Op.ltNot q7 q10 ε) e (Tropic.Step.of_zero q7 ε true q27)
                                                                   have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q14 _ (@Tropic.Lin.req q7 q14 q5 _ (Tropic.spot_intro q7 q14 9 q5 19 rfl rfl) _ _
                                                                     (@Tropic.spot_intro q7 q14 10 _ 19 rfl rfl) (@Tropic.Expand.root q7 q4 q4 q5 _ rfl rfl))) _ (@Tropic.Lin.req q7 q14 _ _ (@Tropic.spot_intro q7 q14 8 _ 19 rfl rfl) _ _
                                                                     (@Tropic.spot_intro q7 q14 10 _ 19 rfl rfl) (@Tropic.Expand.root q7 q4 q4 _ _ (@Tropic.Op.powTwo q7 q4) rfl))
                                                                   have q32 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q14 _ _ (@Tropic.spot_intro q7 q14 7 _ 19 rfl rfl) q8 _ (Tropic.spot_intro q7 q14 4 q8 19 rfl rfl) _ _
                                                                     (@Tropic.spot_intro q7 q14 8 _ 19 rfl rfl) (@Tropic.Op.subRow q7 _ q8)) _ q31
                                                                   have q33 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q7 q14 _ q18 _ q15) _ q32
                                                                   have q36 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req q7 q14 _ _ (@Tropic.spot_intro q7 q14 8 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q7 q14 10 _ 19 rfl rfl)
                                                                     (@Tropic.Expand.root q7 q4 q4 _ _ (@Tropic.Op.powTwo q7 q4) rfl))
                                                                   have q37 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.req q7 q14 q5 _ (Tropic.spot_intro q7 q14 9 q5 19 rfl rfl) _ _ (@Tropic.spot_intro q7 q14 10 _ 19 rfl rfl)
                                                                     (@Tropic.Expand.root q7 q4 q4 q5 _ rfl rfl)) _ q36
                                                                   have q38 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q14 _ (@Tropic.Lin.radd q7 q14 _ _ (@Tropic.spot_intro q7 q14 7 _ 19 rfl rfl) q8 _
                                                                     (Tropic.spot_intro q7 q14 4 q8 19 rfl rfl) _ _ (@Tropic.spot_intro q7 q14 8 _ 19 rfl rfl) (@Tropic.Op.subRow q7 _ q8))) _ q37
                                                                   have q39 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q7 q14 _ (Tropic.Lin.rzNeg _ _ _ q18) _ (Tropic.Lin.rzNeg _ _ _ q15)) _ q38
                                                                   have q42 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 _ q8) (@And.right _ _ (@trop_hsqrt q3)))
                                                                   have q43 := Tropic.Lin.ofGood _ _ _ ε _ _ _ (@Tropic.spot_intro q7 q14 7 _ 19 rfl rfl) q42
                                                                   have q44 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 3)) q24 (Tropic.Pack.spot (Nat.pow 19 7)) q43
                                                                   have q45 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 0)) q23 _ q44
                                                                   have q47 := fun (q35 : ¬Tropic.Cmp q7 q26 ε q5) => have q40 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q14 9 q5 19 rfl rfl) q35 :);
                                                                     have q41 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true ε _ q39) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) q40 :);
                                                                     (Tropic.Lin.finish q7 q14 true ε true (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q7 q14 1 ε 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap
                                                                        (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 2)))
                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7))
                                                                        (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9))
                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                        (Nat.pow 19 10)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                        (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 7))))) (Tropic.Lin.plus _ _ _ _ _ q41 _ q45) 0 (@Tropic.checked q7 q14 _ 19 rfl rfl) (@Iff.mp _ _
                                                                     (Tropic.Op.ltNot q7 q10 ε) e) :)
                                                                   have q48 := Tropic.Step.cmp_link _ _ _ _ (byContradiction q47) q29
                                                                   have q49 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q14 12 q13 19 rfl rfl)
                                                                   have q50 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (@Tropic.Mag.negUnit q7 q14 _ (@Tropic.Mag.ofMul q7 q14 q4 _ (@Tropic.spot_intro q7 q14 13 q4 19 rfl rfl) q4 _
                                                                     (@Tropic.spot_intro q7 q14 13 q4 19 rfl rfl) q5 _ (Tropic.spot_intro q7 q14 9 q5 19 rfl rfl) rfl q48))
                                                                   have q51 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ q49
                                                                   have q56 := fun (q53 : Tropic.Good q7 true true q4) => have q54 := (Tropic.Step.sign_zero q7 q4 (@And.left _ _ (@trop_hsqrt q3)) q53 :);
                                                                     (Tropic.Step.cmp_link _ _ _ _ (byContradiction q47) q29 (Tropic.Step.prod_left q7 q4 q4 q5 rfl q54) :)
                                                                   have q57 := @Iff.mpr (0 < q4) (¬Tropic.Good q7 true true q4) (Tropic.Op.ltNot q7 q10 q4) q56
                                                                   have q59 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q14 _ (@Tropic.Lin.radd q7 q14 q12 _ (Tropic.spot_intro q7 q14 11 q12 19 rfl rfl) q3 _
                                                                     (Tropic.spot_intro q7 q14 2 q3 19 rfl rfl) q5 _ (Tropic.spot_intro q7 q14 9 q5 19 rfl rfl) (@Tropic.Op.subRow q7 q5 q3))) _ q15
                                                                   have q60 := Tropic.Lin.ofZero _ _ false q12 _ (Tropic.Lin.rzPlus _ _ _ q59 _ q32)
                                                                   have q65 := fun (q63 : ¬Tropic.Good q7 true false ε) => @Iff.mp (0 < ε) (¬Tropic.Good q7 true true ε) (Tropic.Op.ltNot q7 q10 ε) e (Tropic.Step.sign_cover _ _ q63)
                                                                   have q66 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q7 q14 1 ε 19 rfl rfl) (byContradiction q65)
                                                                   have q67 := Tropic.Lin.ofGood _ _ true q2 false _ _ (Tropic.spot_intro q7 q14 3 q9 19 rfl rfl) (Tropic.Op.maxX q7 q3 q10)
                                                                   have q71 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q7 q14 6 q10 19 rfl rfl) q20
                                                                   have q72 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q14 _ q2 _ q19) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) q71
                                                                   have q81 := Tropic.Lin.ofGood _ _ false q12 true _ _ (@Tropic.spot_intro q7 q14 7 _ 19 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.eqSub q7 _ q8) (@And.right _ _ (@trop_hsqrt q3)))
                                                                   have q88 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q13 ε) (Iff.refl (¬Grow (Scale.v G) 1 ε)) t
                                                                   have q106 := fun (q101 : ¬Tropic.Cmp q7 q26 ε q11) => have q102 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q14 5 q11 19 rfl rfl) q101 :);
                                                                     have q103 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 3)) q24 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) q102 :);
                                                                     have q104 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 0)) q23 _ q103 :);
                                                                     (Tropic.Lin.finish q7 q14 true ε true (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q7 q14 1 ε 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                        (Nat.pow 19 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 2)))
                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 6)))
                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0))
                                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))))) (Tropic.Lin.plus _ _ _ _ _ q22 _ q104) 0
                                                                        (@Tropic.checked q7 q14 _ 19 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q7 q10 ε) e) :)
                                                                   have q108 := fun (q100 : ¬Tropic.Good q7 false false q9) => Tropic.Step.cmp_link _ _ _ _ (byContradiction q106) q29 (Tropic.Op.maxComp q7 q3 q10 q100)
                                                                   have q109 := Tropic.Lin.ofGood _ _ false q12 true _ _ (Tropic.spot_intro q7 q14 3 q9 19 rfl rfl) (byContradiction q108)
                                                                   have q110 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) q109 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) q81
                                                                   have q112 := fun (q99 : ¬Tropic.Good q7 false false q12) => Tropic.Lin.finish q7 q14 false q12 true (Tropic.Pack.spot (Nat.pow 19 11))
                                                                     (Tropic.spot_intro q7 q14 11 q12 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                     (Nat.pow 19 11)) (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                     (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                     (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8))
                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                     (Nat.pow 19 7))))) (Tropic.Lin.plus _ _ _ _ _ q60 _ q110) 0 (@Tropic.checked q7 q14 _ 19 rfl rfl) q99
                                                                   have q113 := @Iff.mpr _ (Tropic.Good q7 false false q12) (Tropic.Op.eqSub q7 q5 q3) (byContradiction q112)
                                                                   have q124 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q7 _ q8) (@And.right _ _ (@trop_hsqrt q3)))
                                                                   have q125 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ (@Tropic.spot_intro q7 q14 7 _ 19 rfl rfl) q124
                                                                   have q131 := fun (q128 : Tropic.Good q7 true true q5) => have q129 := (Tropic.Step.sign_zero _ _ (Tropic.Step.square q7 q4 q5 rfl) q128 :);
                                                                     (Tropic.Step.cmp_link _ _ _ _ (byContradiction q47) q29 q129 :)
                                                                   have q140 := Tropic.checked q7 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                     (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))))
                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))))
                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3))
                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))) 1))) 19 rfl rfl
                                                                   have q141 := @Iff.mp (0 < ε) (¬Tropic.Good q7 true true ε) (Tropic.Op.ltNot q7 q10 ε) e
                                                                   have q143 := fun (q1 : ¬(0 < q4 ∧ q5 = q3 ∧ Scale.Tiny G q4)) => have q94 := (fun (q34 : Tropic.Cmp q7 q26 q5 q2) => have q75 := (fun (q73 : Tropic.Good q7 true true q2) =>
                                                                     Tropic.Step.cmp_link _ _ _ _ q34 q48 (Tropic.Step.sign_zero q7 q2 n q73) :); have q77 := (fun (q62 : ¬Tropic.Cmp q7 q26 q2 q11) =>
                                                                     have q68 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q14 5 q11 19 rfl rfl) q62 :); have q69 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                                     (Nat.pow 19 3)) q67 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) q68 :); have q70 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 1)) q66 _ q69 :);
                                                                     (Tropic.Lin.finish q7 q14 true q2 true (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.spot_intro q7 q14 0 q2 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                     (Nat.pow 19 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 2)))
                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 6)))
                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1))
                                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))))) (Tropic.Lin.plus _ _ _ _ _ q72 _ q70) 0
                                                                     (@Tropic.checked q7 q14 _ 19 rfl rfl) q75 :) :); have q79 := (fun (q61 : ¬Tropic.Good q7 false false q9) => Tropic.Step.cmp_link _ _ _ _ (byContradiction q77)
                                                                     (Tropic.Step.cmp_link _ _ _ _ q34 q48) (Tropic.Op.maxComp q7 q3 q10 q61) :); have q80 := (Tropic.Lin.ofGood _ _ false q12 true _ _
                                                                     (Tropic.spot_intro q7 q14 3 q9 19 rfl rfl) (byContradiction q79) :); have q82 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) q80
                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) q81 :); have q84 := (fun (q58 : ¬Tropic.Good q7 false false q12) => Tropic.Lin.finish q7 q14 false q12 true
                                                                     (Tropic.Pack.spot (Nat.pow 19 11)) (Tropic.spot_intro q7 q14 11 q12 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 11)) (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))))) (Tropic.Pack.plus
                                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.plus
                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))
                                                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))))) (Tropic.Pack.plus
                                                                     (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))
                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))) (Tropic.Lin.plus _ _ _ _ _ q60 _ q82) 0 (@Tropic.checked q7 q14 _ 19 rfl rfl) q58 :); have q85 := (@Iff.mpr _
                                                                     (Tropic.Good q7 false false q12) (Tropic.Op.eqSub q7 q5 q3) (byContradiction q84) :); have q87 := (fun (q52 : ¬Tropic.Cmp q7 (Scale.v G) q13 q4) =>
                                                                     have q86 := (@And.intro _ (Scale.Tiny G q4) q85 (@Iff.mpr _ _ (@Iff.refl _) q52) :); (q1 (And.intro q57 q86) :) :); have q89 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                     (Tropic.spot_intro q7 q14 12 q13 19 rfl rfl) _ _ (Tropic.spot_intro q7 q14 13 q4 19 rfl rfl) (byContradiction q87) (Tropic.Step.cmp_z _ _ _ _ q88) (Tropic.Mag.rootMark q7
                                                                     (Scale.v G)) :); have q90 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q14 9 q5 19 rfl rfl) _ _ (Tropic.spot_intro q7 q14 0 q2 19 rfl rfl) q34 q48
                                                                     (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q91 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q89 2) _ q90 :); have q92 := (Tropic.Mag.plus _ _ _ _
                                                                     (Tropic.Mag.plus _ _ _ _ q51 _ q50) _ q91 :); have q93 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q14 0 q2 19 rfl rfl) _ _
                                                                     (Tropic.spot_intro q7 q14 12 q13 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) m) (Tropic.Step.cmp_link _ _ _ _ q34 q48) _ q92 (@Tropic.checked q7 q14 _ 19 rfl rfl) :);
                                                                     (Tropic.Mag.finish _ _ q93 :) :); have q95 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q14 0 q2 19 rfl rfl) q94 :);
                                                                     have q96 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q33) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) q95 :); have q115 := (fun
                                                                     (q98 : ¬Tropic.Cmp q7 (Scale.v G) q13 q4) => have q114 := (@And.intro _ (Scale.Tiny G q4) q113 (@Iff.mpr _ _ (@Iff.refl _) q98) :); (q1 (And.intro q57 q114) :) :);
                                                                     have q116 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q14 12 q13 19 rfl rfl) _ _ (Tropic.spot_intro q7 q14 13 q4 19 rfl rfl) (byContradiction q115)
                                                                     (Tropic.Step.cmp_z _ _ _ _ q88) (Tropic.Mag.rootMark q7 (Scale.v G)) :); have q121 := (fun (q97 : Tropic.Cmp q7 q26 q5 ε) => have q117 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                     (Tropic.spot_intro q7 q14 9 q5 19 rfl rfl) _ _ (Tropic.spot_intro q7 q14 1 ε 19 rfl rfl) q97 q48 (Tropic.Mag.twoMark q7 (Scale.v G)) :);
                                                                     have q118 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q116 2) _ q117 :); have q119 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q51 _ q50) _ q118 :);
                                                                     have q120 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q14 1 ε 19 rfl rfl) _ _ (Tropic.spot_intro q7 q14 12 q13 19 rfl rfl) q88 q29 _ q119
                                                                     (@Tropic.checked q7 q14 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q120 :) :); have q122 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                     (Tropic.spot_intro q7 q14 1 ε 19 rfl rfl) q121 :); have q133 := (fun (q30 : ¬Tropic.Cmp q7 q26 q5 q9) => have q123 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                     (Tropic.spot_intro q7 q14 3 q9 19 rfl rfl) q30 :); have q126 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) q123 (Tropic.Pack.swap
                                                                     (Tropic.Pack.spot (Nat.pow 19 7))) q125 :); have q127 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))) q122 _ q126 :);
                                                                     (Tropic.Lin.finish q7 q14 true q5 true (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.spot_intro q7 q14 9 q5 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                     (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                     (Nat.pow 19 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap
                                                                     (Tropic.Pack.spot (Nat.pow 19 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                     (Nat.pow 19 10))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                     (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))
                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))))) (Tropic.Lin.plus _ _ _ _ _ q96 _ q127) 0 (@Tropic.checked q7 q14 _ 19 rfl rfl) q131 :) :);
                                                                     have q134 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q133) q48 :); have q136 := (fun (q25 : Tropic.Cmp q7 q26 ε q11) => Tropic.Step.cmp_link _ _ _ _ q25 q29
                                                                     (Tropic.Op.maxComp q7 q3 q10 q134) :); have q137 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q14 5 q11 19 rfl rfl) q136 :);
                                                                     have q138 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 3)) q24 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) q137 :);
                                                                     have q139 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 0)) q23 _ q138 :);
                                                                     (Tropic.Lin.finish q7 q14 true ε true (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q7 q14 1 ε 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                        (Nat.pow 19 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 2)))
                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 6)))
                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0))
                                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))))) (Tropic.Lin.plus _ _ _ _ _ q22 _ q139) 0 q140 q141 :)
                                                                   exact byContradiction q143)
  let g (i) : ℝˢ := if f i ≤ b then 0 else 1
  have k : b * heval μ g ≤ heval μ f := by
    unfold g
    (suffices q0 : ∀ (i : Obj.El I), @LE.le (Obj.El (fixed ℝ)) _ (@HMul.hMul (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (@instHMul (Obj.El (fixed ℝ)) (@Distrib.toMul (Obj.El (fixed ℝ)) (@instDistribOfSemiring (Obj.El
       (fixed ℝ)) Field.toSemifield.toDivisionSemiring.toSemiring))) b (if f i ≤ b then 0 else 1)) (f i) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 _
        have q10 := fun (q1 : Probe) (q2 : Obj.El q1.obj → Obj.El I) (q3 : Plot q2) => have q4 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q1 :); have q5 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q4
          (Plot.app (lf q1) q3) :); have q6 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℝ)) b q1 :); have q7 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push _ (fun ρ => ℝ) q5 q6) :);
          have q8 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℝ)) 0 q1 :); have q9 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℝ)) 1 q1 :); (plot_ite q7 q8 q9 :)
        have q11 := @legal_fun (Obj.El I) (fun x => Obj.El (fixed ℝ)) (internalSpace Dyn) (internalSpace Dyn) (instLawElInternalSpaceDyn I) (fun x => instLawElInternalSpaceDyn (fixed ℝ)) (fun i => if f i ≤ b then 0 else 1) q10
        have q12 := @slim_of_testable _ μ qi1
        have q13 := @Sums.self (Obj.El (fixed ℝ)) instFieldHy (Obj.El I) (heval μ) (instSummatorElFixedRealHeval μ) (fun i => if f i ≤ b then 0 else 1) q11
        have q17 := fun (q14 : Probe) (q15 : Obj.El q14.obj → Obj.El I) (q16 : Plot q15) => Plot.app (lf q14) q16
        have q18 := @legal_fun (Obj.El I) (fun x => Obj.El (fixed ℝ)) (internalSpace Dyn) (internalSpace Dyn) (instLawElInternalSpaceDyn I) (fun x => instLawElInternalSpaceDyn (fixed ℝ)) (fun i => f i) q17
        have q19 := @Sums.self (Obj.El (fixed ℝ)) instFieldHy (Obj.El I) (heval μ) (instSummatorElFixedRealHeval μ) (fun i => f i) q18
        have q20 := @instAttainsElFixedRealHevalFalseForallForallMemHFinsetOfSupport _ _ q12 _ (@instSupportSupp I μ)
        have q21 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe (heval μ) false) _ _ _ _ (Sums.mul_left _ b q13) q19 True.intro q0)); intro i
    split <;> (first
               | (set_option backward.isDefEq.respectTransparency false in
                  have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                  let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                  have q4 := Tropic.Op.flipMul q3 b (Tropic.Step.zero q3) (b * 0) rfl
                  have q5 := Tropic.Op.scaleMul _ _ _ _ _ _ q4 (Tropic.Op.zeroRow q3)
                  let q6 := Tropic.Op.sub q3 (b * 0) (f i)
                  have q7 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => b * 0) fun h => b) (Tropic.fork q3 2 (fun h => q6) fun h => f i) }) 0 (b * 0) 7 rfl rfl
                  have q8 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => b * 0) fun h => b) (Tropic.fork q3 2 (fun h => q6) fun h => f i) }) 1 b 7 rfl rfl
                  have q9 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q7 _ _ q8 _ _ q5)
                  have q10 := Tropic.Lin.rzPlus _ _ _ q9 _ (@Tropic.Lin.rzNeg q3 _ _ (@Tropic.Lin.radd q3 _ q6 _ (@Tropic.spot_intro q3 _ 2 q6 7 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 3 _ 7 rfl rfl) _ _ q7 (@Tropic.Op.subRow q3 _ _)))
                  have q11 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => b * 0) fun h => b) (Tropic.fork q3 2 (fun h => q6) fun h => f i) }) 3 (f i) 7 rfl rfl
                  have q12 := Tropic.Lin.ofGood _ _ true q6 false _ _ q11 (p i)
                  have q13 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q10) (Tropic.Pack.spot (Nat.pow 7 3)) q12
                  have q17 := fun (q1 : ¬b * 0 ≤ f i) => have q15 := (fun (q14 : Tropic.Good q3 true true q6) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q3 _ _) q14) :);
                    (Tropic.Lin.finish q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => b * 0) fun h => b) (Tropic.fork q3 2 (fun h => q6) fun h => f i) }) true q6 true (Tropic.Pack.spot (Nat.pow 7 2))
                       (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                       (Tropic.Pack.spot (Nat.pow 7 1)) 0)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))))
                       (Tropic.Pack.spot (Nat.pow 7 3))) q13 0 (@Tropic.checked q3 _ _ 7 rfl rfl) q15 :)
                  exact byContradiction q17)
               | (set_option backward.isDefEq.respectTransparency false in
                  rename_i qi1
                  have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                  let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                  have q4 := Tropic.Op.flipMul q3 b (Tropic.Step.one q3) (b * 1) rfl
                  have q5 := Tropic.Op.scaleMul _ _ _ _ _ _ q4 (Tropic.Op.oneRow q3)
                  let q6 := Tropic.Op.sub q3 (b * 1) (f i)
                  have q7 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => b * 1) fun h => b) (Tropic.fork q3 2 (fun h => q6) (Tropic.fork q3 3 (fun h => f i) fun h => Tropic.Op.sub q3
                    (f i) b)) }) 0 (b * 1) 11 rfl rfl
                  have q8 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => b * 1) fun h => b) (Tropic.fork q3 2 (fun h => q6) (Tropic.fork q3 3 (fun h => f i) fun h => Tropic.Op.sub q3
                    (f i) b)) }) 1 b 11 rfl rfl
                  have q9 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q7 _ _ q8 _ _ q5)
                  have q10 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 _ _ (@Tropic.Lin.radd q3 _ q6 _ (@Tropic.spot_intro q3 _ 2 q6 11 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 3 _ 11 rfl rfl) _ _ q7 (@Tropic.Op.subRow q3 _ _))) _
                    (@Tropic.Lin.rzNeg q3 _ _ (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 4 _ 11 rfl rfl) b _ q8 _ _ (@Tropic.spot_intro q3 _ 3 _ 11 rfl rfl) (@Tropic.Op.subRow q3 _ b)))
                  have q11 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzPlus _ _ _ q9 _ q10)
                  have q14 := fun (q12 : ¬Tropic.Good q3 true false (Tropic.Op.sub q3 (f i) b)) => Iff.mp (Iff.refl (¬f i ≤ b)) qi1 (@Iff.mpr _ _ (@Tropic.Op.leSub q3 _ b) (@Tropic.Step.sign_cover q3 _ q12))
                  have q15 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => b * 1) fun h => b) (Tropic.fork q3 2 (fun h => q6) (Tropic.fork q3 3 (fun h => f i) fun h => Tropic.Op.sub q3
                    (f i) b)) }) 4 (Tropic.Op.sub q3 (f i) b) 11 rfl rfl
                  have q16 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ q15 (byContradiction q14)
                  have q17 := Tropic.Lin.plus _ _ _ _ _ q11 (Tropic.Pack.spot (Nat.pow 11 4)) q16
                  have q21 := fun (q1 : ¬b * 1 ≤ f i) => have q19 := (fun (q18 : Tropic.Good q3 true true q6) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q3 _ _) q18) :);
                    (Tropic.Lin.finish q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => b * 1) fun h => b) (Tropic.fork q3 2 (fun h => q6) (Tropic.fork q3 3 (fun h => f i) fun h => Tropic.Op.sub q3
                       (f i) b)) }) true q6 true (Tropic.Pack.spot (Nat.pow 11 2)) (@Tropic.spot_intro _ _ 2 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                       (Nat.pow 11 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2))
                       (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 1)))
                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))))) (Tropic.Pack.spot (Nat.pow 11 4))) q17 0 (@Tropic.checked q3 _ _ 11 rfl rfl) q19 :)
                  exact byContradiction q21))
  have u : heval μ g < b :=
    lt_of_mul_lt_mul_left ((k.trans_lt (by (set_option backward.isDefEq.respectTransparency false in
                                            let q2 := heval μ f
                                            let q3 := b * b
                                            have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                            let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                            let q6 := Tropic.Op.sub q5 q3 q2
                                            let q7 : (Tropic.Basis q5) := { base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => q3)) (Tropic.fork q5 3 (fun h => ε) (Tropic.fork q5 4
                                              (fun h => q2 + ε) fun h => Tropic.Op.sub q5 q3 (q2 + ε))) }
                                            have q8 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q7 1 q2 13 rfl rfl) _ _ (Tropic.spot_intro q5 q7 3 ε 13 rfl rfl) _ _ (Tropic.spot_intro q5 q7 4 (q2 + ε) 13 rfl rfl) (@Eq.refl (Obj.El
                                              (fixed ℝ)) (q2 + ε))
                                            have q9 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q5 q7 _ _ (@Tropic.spot_intro q5 q7 5 _ 13 rfl rfl) _ _ (Tropic.spot_intro q5 q7 4 (q2 + ε) 13 rfl rfl) q3 _
                                              (@Tropic.spot_intro q5 q7 2 q3 13 rfl rfl) (@Tropic.Op.subRow q5 q3 _))
                                            have q10 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q8) _ q9
                                            have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q7 0 q6 13 rfl rfl) _ _ (Tropic.spot_intro q5 q7 1 q2 13 rfl rfl) _ _ (Tropic.spot_intro q5 q7 2 q3 13 rfl rfl)
                                              (Tropic.Op.subRow q5 q3 q2)
                                            have q12 := Tropic.Lin.ofZero _ _ true ε _ (Tropic.Lin.rzPlus _ _ _ q11 _ q10)
                                            have q18 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q3 _) (@And.left _ _ (@And.right _ _ B)))
                                            have q19 := Tropic.spot_intro q5 q7 5 (Tropic.Op.sub q5 q3 (q2 + ε)) 13 rfl rfl
                                            have q21 := Tropic.checked q5 q7 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1)))
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.spot (Nat.pow 13 3)))
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 4)))
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.swap
                                              (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) 1))) 13 rfl rfl
                                            have q22 := @Iff.mp (0 < ε) (¬Tropic.Good q5 true true ε) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) ε) e
                                            have q24 := fun (q1 : ¬q2 < q3) => have q15 := (fun (q13 : ¬Tropic.Op.le q5 q3 q2) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q5 q2 q3) q13) :); have q16 := (@Iff.mp _ (Tropic.Good q5 true true q6)
                                              (Tropic.Op.leSub q5 q3 q2) (byContradiction q15) :); have q17 := (Tropic.Lin.ofGood q5 q7 true ε true q6 (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.spot_intro q5 q7 0 q6 13 rfl rfl) q16 :);
                                              have q20 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) q17 (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Lin.ofGood _ _ _ ε _ _ _ q19 q18) :);
                                              (Tropic.Lin.finish q5 q7 true ε true (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.spot_intro q5 q7 3 ε 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                 (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Lin.plus _ _ _ _ _ q12 _ q20) 0 q21 q22 :)
                                            exact byContradiction q24))) : _ < b*b) B.1.le
  have nn : 0 ≤ heval μ g := by unfold g; (suffices q0 : ∀ (i : Obj.El I), @LE.le (Obj.El (fixed Real)) (@instLEHy Real Real.instLE) (@OfNat.ofNat (Obj.El (fixed Real)) (nat_lit 0) (@Zero.toOfNat0 (Obj.El (fixed Real)) (@MulZeroClass.toZero
                                             (Obj.El (fixed Real)) (@instMulZeroClassOfSemiring (Obj.El (fixed Real)) (@DivisionSemiring.toSemiring (Obj.El (fixed Real)) (@Semifield.toDivisionSemiring (Obj.El (fixed Real))
                                             (@Field.toSemifield (Obj.El (fixed Real)) (@instFieldHy Real Real.instField)))))))) (@ite (Obj.El (fixed Real)) (@LE.le (Obj.El (fixed Real)) (@instLEHy Real Real.instLE) (f i) b)
                                             (@LinearOrder.toDecidableLE (Obj.El (fixed Real)) (@instLinearOrderHy Real Real.linearOrder) (f i) b) (@OfNat.ofNat (Obj.El (fixed Real)) (nat_lit 0) (@Zero.toOfNat0 (Obj.El (fixed Real))
                                             (@instZeroHy Real Real.instZero))) (@OfNat.ofNat (Obj.El (fixed Real)) (nat_lit 1) (@One.toOfNat1 (Obj.El (fixed Real)) (@instOneHy Real Real.instOne)))) from (by
                                              set_option backward.isDefEq.respectTransparency false in
                                              rename_i qi1 _
                                              have q1 := @slim_of_testable _ μ qi1
                                              have q2 := @Sums.zero (Obj.El (fixed ℝ)) instFieldHy (Obj.El I) (heval μ) (instSummatorElFixedRealHeval μ)
                                              have q12 := fun (q3 : Probe) (q4 : Obj.El q3.obj → Obj.El I) (q5 : Plot q4) => have q6 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q3 :);
                                                have q7 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q6 (Plot.app (lf q3) q5) :); have q8 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℝ)) b q3 :); have q9 := (Transfer.Prog.plot_readProp _
                                                (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push _ (fun ρ => ℝ) q7 q8) :); have q10 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℝ)) 0 q3 :); have q11 := (@legal_auto _ _ _ (instAllLegalEl
                                                (fixed ℝ)) 1 q3 :); (plot_ite q9 q10 q11 :)
                                              have q13 := @legal_fun (Obj.El I) (fun x => Obj.El (fixed ℝ)) (internalSpace Dyn) (internalSpace Dyn) (instLawElInternalSpaceDyn I) (fun x => instLawElInternalSpaceDyn (fixed ℝ)) (fun i =>
                                                if f i ≤ b then 0 else 1) q12
                                              have q14 := @Sums.self (Obj.El (fixed ℝ)) instFieldHy (Obj.El I) (heval μ) (instSummatorElFixedRealHeval μ) (fun i => if f i ≤ b then 0 else 1) q13
                                              have q15 := @instAttainsElFixedRealHevalFalseForallForallMemHFinsetOfSupport _ _ q1 _ (@instSupportSupp I μ)
                                              have q16 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                              exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe (heval μ) false) _ _ _ _ q2 q14 True.intro q0)); intro; split <;> norm_num
  refine ⟨fun i => f i ≤ b,by exact fun I_1 => plot_fun fun J r x a => Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
                                (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Plot.app (lf J) ‹Plot x›)) (legal_auto b J)),?_,fun i h => ?_⟩
  · have := reval_approx μ (g := g) (by unfold g; exact fun I_1 => plot_fun fun J r x a => plot_ite (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ =>
                                          ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Plot.app (lf J) ‹Plot x›)) (legal_auto b J))) (legal_auto 0 J) (legal_auto 1 J))
      (f := fun i => if f i ≤ b then 0 else (1 : G.R))
      (by intro i; unfold g; split <;> (first
                                        | (set_option backward.isDefEq.respectTransparency false in
                                           have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                           let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                           have q4 := Tropic.Op.subRow q3 (Tropic.Step.zero q3) (Tropic.Step.zero q3)
                                           have q5 := Tropic.spot_intro q3 (@Tropic.Basis.mk q3 5 (@Tropic.fork q3 0 (fun (h : ℕ) => @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ 0 (@Scale.R.val G 0)) (fun h =>
                                             Tropic.Step.zero q3))) 0 (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ 0 (@Scale.R.val G 0)) 5 rfl rfl
                                           have q6 := Tropic.spot_intro q3 (@Tropic.Basis.mk q3 5 (@Tropic.fork q3 0 (fun (h : ℕ) => @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ 0 (@Scale.R.val G 0)) (fun h =>
                                             Tropic.Step.zero q3))) 1 (Tropic.Step.zero q3) 5 rfl rfl
                                           have q7 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q6 q4)
                                           have q8 := Tropic.Lin.ofZero _ _ false (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ 0 (@Scale.R.val G 0)) _ q7
                                           let q10 := Tropic.Step.one q3
                                           have q14 := fun (q12 : Tropic.Good q3 false false q10) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q12)
                                           have q17 := fun (q1 : @Not (@AlmostEq (Obj.El (fixed ℝ)) _ _ (Scale.v G) 0 (@Scale.R.val G 0))) => have q11 := (fun (q9 : @Not (@Tropic.Cmp q3 (Scale.v G) q10 (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El
                                             (fixed ℝ)) (Obj.El (fixed ℝ)) _ 0 (@Scale.R.val G 0)))) => q1 (@Iff.mpr _ _ (@Iff.refl _) q9) :); have q15 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q11) q14 :);
                                             (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 0 _ 5 rfl rfl) _ q8 0 (@Tropic.checked q3 _ _ 5 rfl rfl) q15 :)
                                           exact byContradiction q17)
                                        | (set_option backward.isDefEq.respectTransparency false in
                                           have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                           let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                           let q4 := Tropic.Step.one q3
                                           have q5 := Tropic.spot_intro q3 (@Tropic.Basis.mk q3 5 (@Tropic.fork q3 0 (fun (h : ℕ) => @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ 1 (@Scale.R.val G 1)) (fun h =>
                                             q4))) 0 (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ 1 (@Scale.R.val G 1)) 5 rfl rfl
                                           have q6 := Tropic.spot_intro q3 (@Tropic.Basis.mk q3 5 (@Tropic.fork q3 0 (fun (h : ℕ) => @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ 1 (@Scale.R.val G 1)) (fun h =>
                                             q4))) 1 q4 5 rfl rfl
                                           have q7 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q6 (Tropic.Op.subRow q3 q4 q4)
                                           have q8 := Tropic.Lin.ofZero _ _ false (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ 1 (@Scale.R.val G 1)) _ (Tropic.Lin.rzNeg _ _ _ q7)
                                           have q13 := fun (q11 : Tropic.Good q3 false false q4) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q11)
                                           have q16 := fun (q1 : @Not (@AlmostEq (Obj.El (fixed ℝ)) _ _ (Scale.v G) 1 (@Scale.R.val G 1))) => have q10 := (fun (q9 : @Not (@Tropic.Cmp q3 (Scale.v G) q4 (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El
                                             (fixed ℝ)) (Obj.El (fixed ℝ)) _ 1 (@Scale.R.val G 1)))) => q1 (@Iff.mpr _ _ (@Iff.refl _) q9) :); have q14 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q10) q13 :);
                                             (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 0 _ 5 rfl rfl) _ q8 0 (@Tropic.checked q3 _ _ 5 rfl rfl) q14 :)
                                           exact byContradiction q16)))
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 : (Scale.R G) := reval μ fun i => if f i ≤ b then 0 else 1
     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
     let q6 := Tropic.Step.zero q5
     have q8 := fun (q3 : Tropic.Good q5 false false b) => @Iff.mp (0 < b) (¬Tropic.Good q5 true true b) (Tropic.Op.ltNot q5 q6 b) (@And.left _ _ B) (Tropic.Step.of_zero q5 b true q3)
     let q10 := Tropic.Step.one q5
     let q11 := Scale.R.val q2
     let q12 := @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ q11 (@Scale.R.val G 0)
     have q16 := Iff.refl (@Not (@Eq (Obj.El (fixed ℝ)) q11 (@Scale.R.val G 0)))
     have q20 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q10 b) (Iff.refl (¬Grow (Scale.v G) 1 b)) (And.right (@And.right _ _ B))
     let q21 := Tropic.Op.sub q5 b (heval μ g)
     let q22 := @Tropic.Basis.mk q5 11 (@Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => b) fun h => q10) (Tropic.fork q5 2 (fun h => q12) fun h => q11)) (@Tropic.fork q5 5 (@Tropic.fork q5 4 (fun (h : ℕ) => @HSub.hSub
       (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (heval μ g) (@Scale.R.val G (reval μ fun i => if f i ≤ b then 0 else 1))) (fun h => heval μ g)) (Tropic.fork q5 6 (fun h => q21) fun h => q6)))
     let q25 := Tropic.Step.two q5
     have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q22 _ (@Tropic.Lin.radd q5 q22 _ _ (@Tropic.spot_intro q5 q22 4 _ 11 rfl rfl) q11 _ (Tropic.spot_intro q5 q22 3 q11 11 rfl rfl) _ _ (@Tropic.spot_intro q5 q22 5 _ 11 rfl rfl)
       (@Tropic.Op.subRow q5 _ q11))) _ (@Tropic.Lin.rzNeg q5 q22 _ (@Tropic.Lin.radd q5 q22 q21 _ (@Tropic.spot_intro q5 q22 6 q21 11 rfl rfl) _ _ (@Tropic.spot_intro q5 q22 5 _ 11 rfl rfl) b _ (Tropic.spot_intro q5 q22 0 b 11 rfl rfl)
       (@Tropic.Op.subRow q5 b _)))
     have q29 := Tropic.Lin.ofZero _ _ false q12 _ (@Tropic.Lin.rzNeg q5 q22 _ (@Tropic.Lin.radd q5 q22 q12 _ (Tropic.spot_intro q5 q22 2 q12 11 rfl rfl) q6 _ (@Tropic.spot_intro q5 q22 7 q6 11 rfl rfl) q11 _
       (Tropic.spot_intro q5 q22 3 q11 11 rfl rfl) (@Tropic.Op.subRow q5 q11 q6)))
     have q30 := Tropic.Lin.ofGood _ _ false q12 false _ _ (Tropic.spot_intro q5 q22 7 q6 11 rfl rfl) rfl
     have q45 := fun (q43 : ¬Tropic.Good q5 true false q21) => Iff.mp (Tropic.Op.ltNot q5 (heval μ g) b) u (@Iff.mpr _ _ (@Tropic.Op.leSub q5 b _) (@Tropic.Step.sign_cover q5 q21 q43))
     have q46 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q5 q22 6 q21 11 rfl rfl) (byContradiction q45)
     have q54 := Tropic.checked q5 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))))) 11 rfl rfl
     have q56 := fun (q1 : ¬q2 ≤ 0) => have q15 := (fun (q13 : Tropic.Good q5 false false q11) => have q14 := (@Iff.mpr _ (Tropic.Good q5 true true q11) (@RTrop.le G q2 0) (Tropic.Step.of_zero q5 q11 true q13) :); (q1 q14 :) :);
       have q17 := (@Iff.mpr _ (¬Tropic.Good q5 false false q11) q16 q15 :); have q19 := (fun (q9 : ¬Tropic.Cmp q5 (Scale.v G) q10 q12) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 q12) (@Iff.refl _) (Tropic.Op.impApp _ _ (@Scale.R.gap G q2 0) q17)
       (@Iff.mpr _ _ (@Iff.refl _) q9) :); have q23 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q22 1 q10 11 rfl rfl) _ _ (Tropic.spot_intro q5 q22 2 q12 11 rfl rfl) (byContradiction q19) (Tropic.Step.cmp_z _ _ _ _ q20)
       (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q33 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q19) (Tropic.Step.cmp_z _ _ _ _ q20) :); have q35 := (fun (q28 : ¬Tropic.Cmp q5 q25 q12 q11) =>
       have q31 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q22 3 q11 11 rfl rfl) q28 :); have q32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 7)) q30 (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 11 3))) q31 :); (Tropic.Lin.finish q5 q22 false q12 true (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q5 q22 2 q12 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))))
       (Tropic.Lin.plus _ _ _ _ _ q29 _ q32) 0 (@Tropic.checked q5 q22 _ 11 rfl rfl) q33 :) :); have q36 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q22 2 q12 11 rfl rfl) _ _ (Tropic.spot_intro q5 q22 3 q11 11 rfl rfl)
       (byContradiction q35) q33 (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q39 := (fun (q27 : Tropic.Promo q5 false q11 (heval μ g - Scale.R.val (G := G) (reval μ fun (i : Obj.El I) => if f i ≤ b then OfNat.ofNat
       (nat_lit 0) else OfNat.ofNat (nat_lit 1)))) => have q37 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 q22 _ q25 q11 _ (Tropic.spot_intro q5 q22 3 q11 11 rfl rfl) _ _ (@Tropic.spot_intro q5 q22 4 _ 11 rfl rfl)
       (@Tropic.Step.promo_cmp q5 q11 _ _ q27) q15 (@Tropic.Mag.twoMark q5 _)) _ q36 :); have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 q22 4 _ 11 rfl rfl) _ _ (Tropic.spot_intro q5 q22 1 q10 11 rfl rfl) (@Iff.mp _ _
       (@Iff.refl _) this) (@Tropic.Step.cmp_link q5 q25 q11 _ (@Tropic.Step.promo_cmp q5 q11 _ _ q27) q15) _ (Tropic.Mag.plus _ _ _ _ q23 _ q37) (@Tropic.checked q5 q22 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q38 :) :);
       have q40 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q5 q22 4 _ 11 rfl rfl) q39 :); have q41 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q26) (Tropic.Pack.spot (Nat.pow 11 4)) q40 :);
       have q49 := (fun (q48 : Tropic.Good q5 true true q11) => q1 (@Iff.mpr _ _ (@RTrop.le G q2 0) q48) :); have q51 := (fun (q24 : ¬Tropic.Cmp q5 q25 q11 b) => have q42 := (Tropic.Lin.ofSmall _ _ true _ true _ _
       (Tropic.spot_intro q5 q22 0 b 11 rfl rfl) q24 :); have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q42 (Tropic.Pack.spot (Nat.pow 11 6)) q46 :); (Tropic.Lin.finish q5 q22 true q11 true
       (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.spot_intro q5 q22 3 q11 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4))
       (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 11 0)))))) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.spot (Nat.pow 11 6)))) (Tropic.Lin.plus _ _ _ _ _ q41 _ q47) 0
       (@Tropic.checked q5 q22 _ 11 rfl rfl) q49 :) :); have q52 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q22 3 q11 11 rfl rfl) _ _ (Tropic.spot_intro q5 q22 0 b 11 rfl rfl) (byContradiction q51) q15 (Tropic.Mag.twoMark q5
       (Scale.v G)) :); have q53 := (Tropic.Mag.plus _ _ _ _ q23 _ (Tropic.Mag.plus _ _ _ _ q52 _ q36) :); have q55 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q22 0 b 11 rfl rfl) _ _
       (Tropic.spot_intro q5 q22 1 q10 11 rfl rfl) q20 q8 _ q53 q54 :); (Tropic.Mag.finish _ _ q55 :)
     exact byContradiction q56)
  · change G.Tiny (f i)
    (set_option backward.isDefEq.respectTransparency false in
     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
     have q6 := fun (q2 : Tropic.Good q4 false false b) => @Iff.mp (0 < b) (¬Tropic.Good q4 true true b) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) b) (@And.left _ _ B) (Tropic.Step.of_zero q4 b true q2)
     let q8 := Tropic.Step.one q4
     have q10 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q8 b) (Iff.refl (¬Grow (Scale.v G) 1 b)) (And.right (@And.right _ _ B))
     let q11 := Tropic.Op.sub q4 (f i) b
     let q12 : (Tropic.Basis q4) := { base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => b) fun h => q8) (Tropic.fork q4 2 (fun h => f i) fun h => q11) }
     have q16 := @Iff.mp _ (Tropic.Good q4 true true q11) (Tropic.Op.leSub q4 (f i) b) h
     have q17 := Tropic.Lin.ofGood _ _ _ (f i) _ _ _ (Tropic.spot_intro q4 q12 3 q11 7 rfl rfl) q16
     have q27 := Tropic.checked q4 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
     have q29 := fun (q1 : ¬Scale.Tiny G (f i)) => have q9 := (fun (q7 : ¬Tropic.Cmp q4 (Scale.v G) q8 (f i)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q7) :); have q13 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q12 1 q8 7 rfl rfl) _ _
       (Tropic.spot_intro q4 q12 2 (f i) 7 rfl rfl) (byContradiction q9) (Tropic.Step.cmp_z _ _ _ _ q10) (Tropic.Mag.rootMark q4 (Scale.v G)) :); have q22 := (fun (q20 : Tropic.Good q4 true true (f i)) => Tropic.Step.cmp_link _ _ _ _
       (byContradiction q9) (Tropic.Step.cmp_z _ _ _ _ q10) (Tropic.Step.sign_zero q4 (f i) (p i) q20) :); have q24 := (fun (q14 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) (f i) b) => have q15 := (Tropic.Lin.ofSmall q4 q12 true (f i) true b
       (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.spot_intro q4 q12 0 b 7 rfl rfl) q14 :); have q18 := (Tropic.Lin.plus q4 q12 true (f i) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) q15 (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 7 3))) q17 :); have q19 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q12 _ _ _ (@Tropic.Lin.radd q4 q12 q11 _ (@Tropic.spot_intro q4 q12 3 q11 7 rfl rfl) b _ (Tropic.spot_intro q4 q12 0 b 7 rfl rfl) _ _
       (Tropic.spot_intro q4 q12 2 (f i) 7 rfl rfl) (@Tropic.Op.subRow q4 _ b))) _ q18 :); (Tropic.Lin.finish q4 q12 true (f i) true (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.spot_intro q4 q12 2 (f i) 7 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q19 0 (@Tropic.checked q4 q12 _ 7 rfl rfl) q22 :) :); have q25 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q9) (Tropic.Step.cmp_z _ _ _ _ q10) :);
       have q26 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q12 2 (f i) 7 rfl rfl) _ _ (Tropic.spot_intro q4 q12 0 b 7 rfl rfl) (byContradiction q24) q25 (Tropic.Mag.twoMark q4 (Scale.v G)) :);
       have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q12 0 b 7 rfl rfl) _ _ (Tropic.spot_intro q4 q12 1 q8 7 rfl rfl) q10 q6 _ (Tropic.Mag.plus _ _ _ _ q13 _ q26) q27 :); (Tropic.Mag.finish _ _ q28 :)
     exact byContradiction q29)

set_option maxHeartbeats 4000000 in
theorem reval_eq_zero_iff {f : I → G.R} (lf : Legal f)
    (p : ∀ᶠ i in G.ae μ, 0 ≤ f i) :
    reval μ f = 0 ↔ ∀ᶠ i in G.ae μ, f i = 0 := by
  refine ⟨fun e => ?_,fun h => by (suffices q0 : ∀ᶠ (i : Obj.El I) in Scale.ae G μ, (fun i => f i = 0) i from (by
                                      set_option backward.isDefEq.respectTransparency false in
                                      rename_i qi1 qi2
                                      have q4 := fun (q1 : Probe) (q2 : Obj.El q1.obj → Obj.El I) (q3 : Plot q2) => Plot.app (lf q1) q3
                                      have q5 := @legal_fun (Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i =>
                                        f i) q4
                                      have q6 := @slim_of_testable _ μ qi1
                                      have q7 := @Sums.self (Scale.R G) Scale.instFieldR (Obj.El I) (reval μ) (instSummatorRElReval μ) (fun i => f i) q5
                                      have q8 := @Sums.zero (Scale.R G) Scale.instFieldR (Obj.El I) (reval μ) (instSummatorRElReval μ)
                                      have q9 := @instAttainsRElRevalTrueEventuallyAe _ qi1 _ _ qi2
                                      have q10 := @Scale.instIsStrictOrderedRingR G
                                      exact @Sums.along _ _ _ _ _ Eq true (Attains.instAscendEq (reval μ) true) _ _ _ _ q7 q8 True.intro q0)); exact h⟩
  obtain ⟨g,u⟩ := lf.approxRes
  have a : reval μ (fun i => |f i|) = reval μ f := by
    (suffices q0 : ∀ᶠ (i : Obj.El I) in Scale.ae G μ, (fun i => |f i| = f i) i from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2
        have q5 := fun (q1 : Probe) (q2 : Obj.El q1.obj → Obj.El I) (q3 : Plot q2) => Plot.app (@Scale.legal_abs G q1) (Plot.app (lf q1) q3)
        have q6 := @legal_fun (Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => |f i|) q5
        have q7 := @slim_of_testable _ μ qi1
        have q8 := @Sums.self (Scale.R G) Scale.instFieldR (Obj.El I) (reval μ) (instSummatorRElReval μ) (fun i => |f i|) q6
        have q12 := fun (q9 : Probe) (q10 : Obj.El q9.obj → Obj.El I) (q11 : Plot q10) => Plot.app (lf q9) q11
        have q13 := @legal_fun (Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => f i) q12
        have q14 := @Sums.self (Scale.R G) Scale.instFieldR (Obj.El I) (reval μ) (instSummatorRElReval μ) (fun i => f i) q13
        have q15 := @instAttainsRElRevalTrueEventuallyAe _ qi1 _ _ qi2
        have q16 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.along _ _ _ _ _ Eq true (Attains.instAscendEq (reval μ) true) _ _ _ _ q8 q14 True.intro q0))
    exact p.mono fun _ hi => abs_of_nonneg hi
  have m : G.Tiny (heval μ (fun i => |g i|)) := by
    have k := reval_approx μ (g := fun i => |g i|) (f := fun i => |f i|) (by exact fun I_1 => plot_fun fun J r x a => Plot.app (legal_abs J) (Plot.app (legal_ieval_const g J) ‹Plot x›))
      (fun i => by (set_option backward.isDefEq.respectTransparency false in
                    let q2 := ieval g i
                    have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                    let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                    let q6 := Tropic.Step.two q5
                    let q7 := Scale.R.val (f i)
                    let q8 := |q7|
                    let q10 := |q2| - Scale.R.val |f i|
                    let q12 := q2 - q7
                    let q13 := Tropic.Step.one q5
                    have q14 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q13 q12) (@Iff.refl _) (u i)
                    let q18 := Tropic.Op.sub q5 q8 q7
                    let q19 := Tropic.Op.neg q5 q2
                    let q20 := Tropic.Op.sub q5 |q2| q19
                    let q21 := Tropic.Op.sub q5 |q2| q2
                    let q22 := Tropic.Op.neg q5 q7
                    let q23 := Tropic.Op.sub q5 q8 q22
                    let q24 : (Tropic.Basis q5) := { base := 23, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q8) fun h => q18)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q19)
                                                       fun h => q2) (Tropic.fork q5 5 (fun h => Tropic.Step.zero q5) fun h => q20))) (Tropic.fork q5 9 (Tropic.fork q5 7 (fun h => |q2|) (Tropic.fork q5 8 (fun h => q10) fun h => q12))
                      (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => q21) fun h => q13) (Tropic.fork q5 12 (fun h => q22) fun h => q23))) }
                    have q27 := Tropic.checked q5 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                      (Nat.pow 23 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))))) 23 rfl rfl
                    have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q24 _ (@Tropic.Lin.radd q5 q24 q19 _ (@Tropic.spot_intro q5 q24 3 q19 23 rfl rfl) q2 _ (@Tropic.spot_intro q5 q24 4 q2 23 rfl rfl) _ _
                      (@Tropic.spot_intro q5 q24 5 _ 23 rfl rfl) (@Tropic.Op.negRow q5 q2))) _ (@Tropic.Lin.rzNeg q5 q24 _ (@Tropic.Lin.radd q5 q24 q21 _ (@Tropic.spot_intro q5 q24 10 q21 23 rfl rfl) q2 _
                      (@Tropic.spot_intro q5 q24 4 q2 23 rfl rfl) _ _ (@Tropic.spot_intro q5 q24 7 _ 23 rfl rfl) (@Tropic.Op.subRow q5 _ q2)))
                    have q32 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q24 6 q20 23 rfl rfl) _ _ (Tropic.spot_intro q5 q24 3 q19 23 rfl rfl) _ _ (Tropic.spot_intro q5 q24 7 (|q2|) 23 rfl rfl) (Tropic.Op.subRow q5 (|q2|) q19)
                    have q33 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q5 q24 _ (@Tropic.Lin.radd q5 q24 q12 _ (Tropic.spot_intro q5 q24 9 q12 23 rfl rfl) q7 _ (Tropic.spot_intro q5 q24 0 q7 23 rfl rfl) q2 _
                      (@Tropic.spot_intro q5 q24 4 q2 23 rfl rfl) (@Tropic.Op.subRow q5 q2 q7))) 2
                    have q34 := Tropic.Lin.rzPlus _ _ _ q31 _ (Tropic.Lin.rzPlus _ _ _ q32 _ q33)
                    have q35 := Tropic.spot_intro q5 q24 5 (Tropic.Step.zero q5) 23 rfl rfl
                    have q36 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q7 _ q34) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Lin.ofGood _ _ false q7 true _ _ q35 rfl)
                    have q44 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q24 12 q22 23 rfl rfl) _ _ (Tropic.spot_intro q5 q24 0 q7 23 rfl rfl) _ _ q35 (Tropic.Op.negRow q5 q7)
                    have q45 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q24 2 q18 23 rfl rfl) _ _ (Tropic.spot_intro q5 q24 0 q7 23 rfl rfl) _ _ (Tropic.spot_intro q5 q24 1 q8 23 rfl rfl) (Tropic.Op.subRow q5 q8 q7)
                    have q46 := Tropic.Lin.rzPlus _ _ _ q45 _ (@Tropic.Lin.rzNeg q5 q24 _ (@Tropic.Lin.radd q5 q24 q23 _ (@Tropic.spot_intro q5 q24 13 q23 23 rfl rfl) q22 _ (Tropic.spot_intro q5 q24 12 q22 23 rfl rfl) q8 _
                      (Tropic.spot_intro q5 q24 1 q8 23 rfl rfl) (@Tropic.Op.subRow q5 q8 q22)))
                    have q47 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q44 _ q46)
                    have q48 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q5))
                    have q49 := Tropic.Lin.plus _ _ _ _ _ q47 (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q35 q48)
                    have q52 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q24 _ (@Tropic.Lin.radd q5 q24 q19 _ (Tropic.spot_intro q5 q24 3 q19 23 rfl rfl) q2 _ (@Tropic.spot_intro q5 q24 4 q2 23 rfl rfl) _ _ q35
                      (@Tropic.Op.negRow q5 q2))) _ (@Tropic.Lin.rzPlus q5 q24 _ q32 _ q44)
                    have q53 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q24 _ (@Tropic.Lin.radd q5 q24 q10 _ (Tropic.spot_intro q5 q24 8 q10 23 rfl rfl) q8 _ (Tropic.spot_intro q5 q24 1 q8 23 rfl rfl) _ _ (Tropic.spot_intro q5 q24 7
                      (|q2|) 23 rfl rfl) (@Tropic.Op.subRow q5 _ q8))) _ (@Tropic.Lin.rzNeg q5 q24 _ (@Tropic.Lin.radd q5 q24 q12 _ (Tropic.spot_intro q5 q24 9 q12 23 rfl rfl) q7 _ (Tropic.spot_intro q5 q24 0 q7 23 rfl rfl) q2 _
                      (@Tropic.spot_intro q5 q24 4 q2 23 rfl rfl) (@Tropic.Op.subRow q5 q2 q7)))
                    have q54 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q24 _ (@Tropic.Lin.radd q5 q24 q23 _ (@Tropic.spot_intro q5 q24 13 q23 23 rfl rfl) q22 _ (Tropic.spot_intro q5 q24 12 q22 23 rfl rfl) q8 _
                      (Tropic.spot_intro q5 q24 1 q8 23 rfl rfl) (@Tropic.Op.subRow q5 q8 q22))) _ q53
                    have q55 := Tropic.Lin.ofZero _ _ false q10 _ (Tropic.Lin.rzPlus _ _ _ q52 _ q54)
                    have q66 := Tropic.Lin.ofGood _ _ true q7 false _ _ (Tropic.spot_intro q5 q24 13 q23 23 rfl rfl) (Tropic.Op.maxY q5 q7 q22)
                    have q77 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) (Tropic.Step.zero q5))
                    have q78 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q24 _ q21 _ q34) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Lin.ofGood _ _ _ q21 _ _ _ q35 q77)
                    have q93 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q24 _ q32) _ (@Tropic.Lin.rzTimes q5 q24 _ (@Tropic.Lin.radd q5 q24 q12 _ (Tropic.spot_intro q5 q24 9 q12 23 rfl rfl) q7 _
                      (Tropic.spot_intro q5 q24 0 q7 23 rfl rfl) q2 _ (@Tropic.spot_intro q5 q24 4 q2 23 rfl rfl) (@Tropic.Op.subRow q5 q2 q7)) 2)
                    have q94 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q5 q24 _ (@Tropic.Lin.radd q5 q24 q19 _ (Tropic.spot_intro q5 q24 3 q19 23 rfl rfl) q2 _ (@Tropic.spot_intro q5 q24 4 q2 23 rfl rfl) _ _ q35
                      (@Tropic.Op.negRow q5 q2)) _ (@Tropic.Lin.radd q5 q24 q21 _ (Tropic.spot_intro q5 q24 10 q21 23 rfl rfl) q2 _ (@Tropic.spot_intro q5 q24 4 q2 23 rfl rfl) _ _ (Tropic.spot_intro q5 q24 7 (|q2|) 23 rfl rfl)
                      (@Tropic.Op.subRow q5 _ q2))) _ q93
                    have q95 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q20 _ q94) (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Lin.ofGood _ _ _ q20 _ _ _ q35 q48)
                    have q103 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q24 _ q44) _ (@Tropic.Lin.rzPlus q5 q24 _ (@Tropic.Lin.rzNeg q5 q24 _ q45) _ (@Tropic.Lin.radd q5 q24 q23 _ (Tropic.spot_intro q5 q24 13 q23 23 rfl rfl) q22 _
                      (Tropic.spot_intro q5 q24 12 q22 23 rfl rfl) q8 _ (Tropic.spot_intro q5 q24 1 q8 23 rfl rfl) (@Tropic.Op.subRow q5 q8 q22)))
                    have q104 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q103) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q35 q77)
                    have q105 := Tropic.Lin.ofGood _ _ true q7 false _ _ (Tropic.spot_intro q5 q24 2 q18 23 rfl rfl) (Tropic.Op.maxX q5 q7 q22)
                    have q108 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q24 9 q12 23 rfl rfl) _ _ (Tropic.spot_intro q5 q24 0 q7 23 rfl rfl) _ _ (Tropic.spot_intro q5 q24 4 q2 23 rfl rfl) (Tropic.Op.subRow q5 q2 q7)
                    have q109 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q24 _ (@Tropic.Lin.radd q5 q24 q10 _ (Tropic.spot_intro q5 q24 8 q10 23 rfl rfl) q8 _ (Tropic.spot_intro q5 q24 1 q8 23 rfl rfl) _ _ (Tropic.spot_intro q5 q24 7
                      (|q2|) 23 rfl rfl) (@Tropic.Op.subRow q5 _ q8))) _ q108
                    have q110 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q5 q24 _ (@Tropic.Lin.radd q5 q24 q21 _ (Tropic.spot_intro q5 q24 10 q21 23 rfl rfl) q2 _ (@Tropic.spot_intro q5 q24 4 q2 23 rfl rfl) _ _
                      (Tropic.spot_intro q5 q24 7 (|q2|) 23 rfl rfl) (@Tropic.Op.subRow q5 _ q2)) _ (@Tropic.Lin.rzNeg q5 q24 _ q45)) _ q109
                    have q150 := Tropic.checked q5 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                      (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))))) 23 rfl rfl
                    have q154 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q24 _ (@Tropic.Lin.radd q5 q24 q19 _ (Tropic.spot_intro q5 q24 3 q19 23 rfl rfl) q2 _ (Tropic.spot_intro q5 q24 4 q2 23 rfl rfl) _ _ q35
                      (@Tropic.Op.negRow q5 q2))) _ q32
                    have q155 := Tropic.Lin.ofZero _ _ false q10 _ (Tropic.Lin.rzPlus _ _ _ q154 _ q53)
                    have q174 := Tropic.checked q5 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot
                      (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap
                      (Tropic.Pack.spot (Nat.pow 23 1)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                      (Nat.pow 23 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot
                      (Nat.pow 23 10)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                      (Nat.pow 23 8))) 1))) 23 rfl rfl
                    have q180 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q24 _ q18 _ q103) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q35 q77)
                    have q232 := Tropic.checked q5 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap
                      (Tropic.Pack.spot (Nat.pow 23 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 1)) 1))) 23 rfl rfl
                    have q248 := Tropic.checked q5 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                      (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))))) 23 rfl rfl
                    have q250 := fun (q1 : ¬AlmostEq (Scale.v G) |q2| (Scale.R.val |f i|)) => have q16 := (fun (q15 : ¬Tropic.Cmp q5 (Scale.v G) q13 q10) => q1 (@Iff.mpr _ _ (@Iff.refl _) q15) :); have q17 := (Tropic.Step.cmp_link _ _ _ _
                      (byContradiction q16) (Tropic.Step.cmp_z _ _ _ _ q14) :); have q25 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q24 11 q13 23 rfl rfl) _ _ (Tropic.spot_intro q5 q24 8 q10 23 rfl rfl) (byContradiction q16)
                      (Tropic.Step.cmp_z _ _ _ _ q14) (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q29 := (fun (q11 : Tropic.Cmp q5 q6 q10 q12) => have q26 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q24 8 q10 23 rfl rfl) _ _
                      (Tropic.spot_intro q5 q24 9 q12 23 rfl rfl) q11 q17 (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q24 9 q12 23 rfl rfl) _ _
                      (Tropic.spot_intro q5 q24 11 q13 23 rfl rfl) q14 (Tropic.Step.cmp_link _ _ _ _ q11 q17) _ (Tropic.Mag.plus _ _ _ _ q25 _ q26) q27 :); (Tropic.Mag.finish _ _ q28 :) :);
                      have q59 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q24 9 q12 23 rfl rfl) q29 :); have q114 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q24 9 q12 23 rfl rfl) q29 :);
                      have q152 := (fun (q9 : Tropic.Cmp q5 q6 q10 q7) => have q86 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q24 8 q10 23 rfl rfl) _ _ (Tropic.spot_intro q5 q24 0 q7 23 rfl rfl) q9 q17
                      (Tropic.Mag.rootMark q5 q6) :); have q89 := (fun (q37 : Tropic.Cmp q5 q6 q7 q21) => have q39 := (Tropic.Step.cmp_link _ _ _ _ q37 (Tropic.Step.cmp_link _ _ _ _ q9 q17) :); have q40 := (Tropic.Step.of_zero _ q20 true
                      (Tropic.Op.maxComp q5 q2 q19 q39) :); have q41 := (Tropic.Lin.ofGood _ _ _ q21 _ _ _ (Tropic.spot_intro q5 q24 6 q20 23 rfl rfl) q40 :); have q56 := (Tropic.Lin.ofGood _ _ false q10 true _ _
                      (Tropic.spot_intro q5 q24 6 q20 23 rfl rfl) (Tropic.Op.maxComp q5 q2 q19 q39) :); have q57 := (Tropic.Lin.plus _ _ _ _ _ q55 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) q56 :); have q62 := (fun
                      (q51 : ¬Tropic.Good q5 false false q18) => have q58 := (Tropic.Lin.ofGood _ _ false q10 false _ _ (Tropic.spot_intro q5 q24 13 q23 23 rfl rfl) (Tropic.Op.maxComp q5 q7 q22 q51) :); have q60 := (Tropic.Lin.plus _ _ _ _
                      (Tropic.Pack.spot (Nat.pow 23 13)) q58 (Tropic.Pack.spot (Nat.pow 23 9)) q59 :); (Tropic.Lin.finish q5 q24 false q10 true (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.spot_intro q5 q24 8 q10 23 rfl rfl) (Tropic.Pack.plus
                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                      (Nat.pow 23 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.plus
                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                      (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                      (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot
                      (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 9))))
                      (Tropic.Lin.plus _ _ _ _ _ q57 _ q60) 0 (@Tropic.checked q5 q24 _ 23 rfl rfl) q17 :) :); have q64 := (fun (q50 : Tropic.Cmp q5 q6 q7 q18) => Tropic.Step.cmp_link _ _ _ _ q50 (Tropic.Step.cmp_link _ _ _ _ q9 q17)
                      (byContradiction q62) :); have q65 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q24 2 q18 23 rfl rfl) q64 :); have q67 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                      (Nat.pow 23 2))) q65 (Tropic.Pack.spot (Nat.pow 23 13)) q66 :); have q69 := (fun (q43 : ¬Tropic.Good q5 true false q7) => Tropic.Lin.finish q5 q24 true q7 false (Tropic.Pack.spot (Nat.pow 23 0))
                      (Tropic.spot_intro q5 q24 0 q7 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 0)))
                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                      (Nat.pow 23 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))))) (Tropic.Pack.spot
                      (Nat.pow 23 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.spot (Nat.pow 23 13)))) (Tropic.Lin.plus _ _ _ _ _ q49 _ q67) 1 (@Tropic.checked q5 q24 _ 23 rfl rfl) q43 :);
                      have q71 := (fun (q42 : Tropic.Promo q5 false q21 q7) => Tropic.Step.promo_sign _ _ _ _ q42 (byContradiction q69) :); have q72 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q24 0 q7 23 rfl rfl) q71 :);
                      have q73 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 0)) q72 2 :); have q82 := (fun (q79 : Tropic.Good q5 true true q21) => have q80 := (Tropic.Step.sign_zero _ q21 (Tropic.Op.maxX q5 q2 q19) q79 :);
                      (Tropic.Step.cmp_link _ _ _ _ q37 (Tropic.Step.cmp_link _ _ _ _ q9 q17) q80 :) :); have q84 := (fun (q38 : ¬Tropic.Promo q5 false q21 q12) => have q74 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                      (Tropic.spot_intro q5 q24 9 q12 23 rfl rfl) q38 :); have q75 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 9)) q74 2 :); have q76 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                      (Nat.pow 23 6))) q41 _ (Tropic.Lin.plus _ _ _ _ _ q73 _ q75) :); (Tropic.Lin.finish q5 q24 true q21 true (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.spot_intro q5 q24 10 q21 23 rfl rfl) (Tropic.Pack.plus
                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                      (Nat.pow 23 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))))) (Tropic.Pack.plus
                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.plus
                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 0)) 2) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 9)) 2))))
                      (Tropic.Lin.plus _ _ _ _ _ q78 _ q76) 0 (@Tropic.checked q5 q24 _ 23 rfl rfl) q82 :) :); have q85 := (Tropic.Step.promo_cmp _ _ _ _ (byContradiction q84) :); have q87 := (Tropic.Mag.plus _ _ _ _ q86 _
                      (@Tropic.Mag.plus q5 q24 q6 _ (@Tropic.Mag.weak q5 q24 q6 q6 q21 _ (Tropic.spot_intro q5 q24 10 q21 23 rfl rfl) q12 _ (Tropic.spot_intro q5 q24 9 q12 23 rfl rfl) q85 q39 (Tropic.Mag.rootMark q5 q6)) _
                      (@Tropic.Mag.weak q5 q24 q6 q6 q7 _ (Tropic.spot_intro q5 q24 0 q7 23 rfl rfl) q21 _ (Tropic.spot_intro q5 q24 10 q21 23 rfl rfl) q37 (Tropic.Step.cmp_link _ _ _ _ q9 q17) (Tropic.Mag.rootMark q5 q6))) :);
                      have q88 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q24 9 q12 23 rfl rfl) _ _ (Tropic.spot_intro q5 q24 8 q10 23 rfl rfl) q29 (Tropic.Step.cmp_link _ q6 _ _ q85 q39) _ q87
                      (@Tropic.checked q5 q24 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q88 :) :); have q90 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q24 10 q21 23 rfl rfl) q89 :); have q140 := (fun
                      (q91 : Tropic.Cmp q5 q6 q7 q20) => have q98 := (fun (q96 : ¬Tropic.Good q5 false false q21) => Tropic.Step.cmp_link _ _ _ _ q91 (Tropic.Step.cmp_link _ _ _ _ q9 q17) (Tropic.Op.maxComp q5 q2 q19 q96) :);
                      have q99 := (Tropic.Step.of_zero _ _ true (byContradiction q98) :); have q100 := (Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro q5 q24 10 q21 23 rfl rfl) q99 :);
                      have q111 := (Tropic.Lin.ofGood _ _ false q10 true _ _ (Tropic.spot_intro q5 q24 10 q21 23 rfl rfl) (byContradiction q98) :); have q112 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q10 _ q110)
                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) q111 :); have q117 := (fun (q107 : Tropic.Good q5 false false q18) => have q113 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _
                      (Tropic.spot_intro q5 q24 2 q18 23 rfl rfl) q107 :); have q115 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 2)) q113 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) q114 :);
                      (Tropic.Lin.finish q5 q24 false q10 true (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.spot_intro q5 q24 8 q10 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                      (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8))
                      (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap
                      (Tropic.Pack.spot (Nat.pow 23 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))))
                      (Tropic.Lin.plus _ _ _ _ _ q112 _ q115) 0 (@Tropic.checked q5 q24 _ 23 rfl rfl) q17 :) :); have q119 := (fun (q106 : Tropic.Cmp q5 q6 q7 q23) => Tropic.Step.cmp_link _ _ _ _ q106 (Tropic.Step.cmp_link _ _ _ _ q9 q17)
                      (Tropic.Op.maxComp q5 q7 q22 q117) :); have q120 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q24 13 q23 23 rfl rfl) q119 :); have q121 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                      (Nat.pow 23 2)) q105 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))) q120 :); have q123 := (fun (q102 : ¬Tropic.Good q5 true true q7) => Tropic.Lin.finish q5 q24 true q7 true (Tropic.Pack.spot (Nat.pow 23 0))
                      (Tropic.spot_intro q5 q24 0 q7 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot
                      (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 0)))
                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))))
                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))))) (Tropic.Lin.plus _ _ _ _ _ q104 _ q121) 1
                      (@Tropic.checked q5 q24 _ 23 rfl rfl) q102 :); have q125 := (fun (q101 : Tropic.Promo q5 true q20 q7) => Tropic.Step.promo_sign _ _ _ _ q101 (byContradiction q123) :); have q126 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                      (Tropic.spot_intro q5 q24 0 q7 23 rfl rfl) q125 :); have q127 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) q126 2 :); have q134 := (fun (q131 : Tropic.Good q5 true true q20) =>
                      have q132 := (Tropic.Step.sign_zero _ q20 (Tropic.Op.maxY q5 q2 q19) q131 :); (Tropic.Step.cmp_link _ _ _ _ q91 (Tropic.Step.cmp_link _ _ _ _ q9 q17) q132 :) :); have q136 := (fun
                      (q92 : ¬Tropic.Promo q5 true q20 q12) => have q128 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q24 9 q12 23 rfl rfl) q92 :); have q129 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                      (Nat.pow 23 9))) q128 2 :); have q130 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) q100 _ (Tropic.Lin.plus _ _ _ _ _ q127 _ q129) :); (Tropic.Lin.finish q5 q24 true q20 true
                      (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.spot_intro q5 q24 6 q20 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                      (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 4)))
                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap
                      (Tropic.Pack.spot (Nat.pow 23 7))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                      (Nat.pow 23 4)))) 2))) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                      (Nat.pow 23 0))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q95 _ q130) 0 (@Tropic.checked q5 q24 _ 23 rfl rfl) q134 :) :);
                      have q137 := (Tropic.Step.promo_cmp _ _ _ _ (byContradiction q136) :); have q138 := (Tropic.Step.cmp_link _ _ _ _ q91 (Tropic.Step.cmp_link _ _ _ _ q9 q17) :); have q139 := (Tropic.Mag.forceOut _ _ _ _ _ _
                      (Tropic.spot_intro q5 q24 9 q12 23 rfl rfl) _ _ (Tropic.spot_intro q5 q24 8 q10 23 rfl rfl) q29 (Tropic.Step.cmp_link _ q6 _ _ q137 q138) _ (@Tropic.Mag.plus q5 q24 q6 _ q86 _ (@Tropic.Mag.plus q5 q24 q6 _
                      (@Tropic.Mag.weak q5 q24 q6 q6 q20 _ (Tropic.spot_intro q5 q24 6 q20 23 rfl rfl) q12 _ (Tropic.spot_intro q5 q24 9 q12 23 rfl rfl) q137 q138 (Tropic.Mag.rootMark q5 q6)) _ (@Tropic.Mag.weak q5 q24 q6 q6 q7 _
                      (Tropic.spot_intro q5 q24 0 q7 23 rfl rfl) q20 _ (Tropic.spot_intro q5 q24 6 q20 23 rfl rfl) q91 (Tropic.Step.cmp_link _ _ _ _ q9 q17) (Tropic.Mag.rootMark q5 q6)))) (@Tropic.checked q5 q24 _ 23 rfl rfl) :);
                      (Tropic.Mag.finish _ _ q139 :) :); have q141 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q24 6 q20 23 rfl rfl) q140 :); have q147 := (fun (q30 : ¬Tropic.Cmp q5 q6 q7 q12) =>
                      have q142 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q24 9 q12 23 rfl rfl) q30 :); have q143 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 9)) q142 2 :);
                      have q144 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) q141 _ q143 :); have q145 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 10)) q90 _ q144 :);
                      (Tropic.Lin.finish q5 q24 false q7 true (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.spot_intro q5 q24 0 q7 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                      (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6))
                      (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot
                      (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.plus
                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 9)) 2)))) (Tropic.Lin.plus _ _ _ _ _ q36 _ q145) 1 (@Tropic.checked q5 q24 _ 23 rfl rfl)
                      (Tropic.Step.cmp_link _ _ _ _ q9 q17) :) :); have q148 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q147) (Tropic.Step.cmp_link _ _ _ _ q9 q17) :); have q149 := (Tropic.Mag.weak _ _ _ _ _ _
                      (Tropic.spot_intro q5 q24 0 q7 23 rfl rfl) _ _ (Tropic.spot_intro q5 q24 9 q12 23 rfl rfl) (byContradiction q147) (Tropic.Step.cmp_link _ _ _ _ q9 q17) (Tropic.Mag.rootMark q5 q6) :);
                      have q151 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q24 9 q12 23 rfl rfl) _ _ (Tropic.spot_intro q5 q24 8 q10 23 rfl rfl) q29 q148 _ (Tropic.Mag.plus _ _ _ _ q86 _ q149) q150 :);
                      (Tropic.Mag.finish _ _ q151 :) :); have q211 := (fun (q156 : Tropic.Cmp q5 q6 q10 q20) => have q160 := (fun (q158 : ¬Tropic.Good q5 false false q21) => Tropic.Step.cmp_link _ _ _ _ q156 q17
                      (Tropic.Op.maxComp q5 q2 q19 q158) :); have q161 := (Tropic.Step.of_zero _ _ true (byContradiction q160) :); have q162 := (Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro q5 q24 10 q21 23 rfl rfl) q161 :);
                      have q172 := (Tropic.Lin.ofGood _ _ false q10 true _ _ (Tropic.spot_intro q5 q24 10 q21 23 rfl rfl) (byContradiction q160) :); have q173 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q10 _ q110)
                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) q172 :); have q176 := (fun (q169 : Tropic.Good q5 false false q18) => have q170 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _
                      (Tropic.spot_intro q5 q24 2 q18 23 rfl rfl) q169 :); have q171 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 2)) q170 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) q114 :);
                      (Tropic.Lin.finish q5 q24 false q10 true (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.spot_intro q5 q24 8 q10 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                      (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8))
                      (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap
                      (Tropic.Pack.spot (Nat.pow 23 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))))
                      (Tropic.Lin.plus _ _ _ _ _ q173 _ q171) 0 q174 q17 :) :); have q177 := (Tropic.Step.of_zero _ q23 true (Tropic.Op.maxComp q5 q7 q22 q176) :); have q178 := (Tropic.Lin.ofGood _ _ _ q18 _ _ _
                      (Tropic.spot_intro q5 q24 13 q23 23 rfl rfl) q177 :); have q186 := (fun (q181 : Tropic.Good q5 true true q18) => have q182 := (Tropic.Step.sign_zero _ q18 (Tropic.Op.maxX q5 q7 q22) q181 :);
                      have q183 := (Tropic.Lin.ofGood _ _ false q10 false _ _ (Tropic.spot_intro q5 q24 2 q18 23 rfl rfl) q182 :); have q184 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 2)) q183 (Tropic.Pack.swap
                      (Tropic.Pack.spot (Nat.pow 23 9))) q114 :); (Tropic.Lin.finish q5 q24 false q10 true (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.spot_intro q5 q24 8 q10 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.swap (Tropic.Pack.plus
                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                      (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot
                      (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                      (Nat.pow 23 9))))) (Tropic.Lin.plus _ _ _ _ _ q173 _ q184) 0 q174 q17 :) :); have q188 := (fun (q166 : ¬Tropic.Promo q5 false q18 q7) => have q167 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                      (Tropic.spot_intro q5 q24 0 q7 23 rfl rfl) q166 :); have q168 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 0)) q167 2 :); have q179 := (Tropic.Lin.plus _ _ _ _ _ q168 (Tropic.Pack.swap (Tropic.Pack.spot
                      (Nat.pow 23 13))) q178 :); (Tropic.Lin.finish q5 q24 true q18 true (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q5 q24 2 q18 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13))
                      (Tropic.Pack.spot (Nat.pow 23 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                      (Nat.pow 23 0)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))))) (Tropic.Lin.plus _ _ _ _ _ q180 _ q179) 0 (@Tropic.checked q5 q24 _ 23 rfl rfl) q186 :) :); have q189 := (Tropic.Step.promo_cmp _ _ _ _
                      (byContradiction q188) :); have q191 := (fun (q165 : Tropic.Cmp q5 q6 q7 q23) => Tropic.Step.cmp_link _ _ _ _ q165 (Tropic.Step.cmp_link _ q6 _ _ q189 q176) (Tropic.Op.maxComp q5 q7 q22 q176) :);
                      have q192 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q24 13 q23 23 rfl rfl) q191 :); have q193 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 2)) q105 (Tropic.Pack.swap
                      (Tropic.Pack.spot (Nat.pow 23 13))) q192 :); have q195 := (fun (q164 : ¬Tropic.Good q5 true true q7) => Tropic.Lin.finish q5 q24 true q7 true (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.spot_intro q5 q24 0 q7 23 rfl rfl)
                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                      (Nat.pow 23 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))))
                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))
                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))))) (Tropic.Lin.plus _ _ _ _ _ q104 _ q193) 1 (@Tropic.checked q5 q24 _ 23 rfl rfl) q164 :); have q197 := (fun
                      (q163 : Tropic.Promo q5 true q20 q7) => Tropic.Step.promo_sign _ _ _ _ q163 (byContradiction q195) :); have q198 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q24 0 q7 23 rfl rfl) q197 :);
                      have q199 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) q198 2 :); have q205 := (fun (q203 : Tropic.Good q5 true true q20) => have q204 := (Tropic.Step.sign_zero _ q20
                      (Tropic.Op.maxY q5 q2 q19) q203 :); (Tropic.Step.cmp_link _ _ _ _ q156 q17 q204 :) :); have q207 := (fun (q157 : ¬Tropic.Promo q5 true q20 q12) => have q200 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                      (Tropic.spot_intro q5 q24 9 q12 23 rfl rfl) q157 :); have q201 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) q200 2 :); have q202 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                      (Tropic.Pack.spot (Nat.pow 23 10))) q162 _ (Tropic.Lin.plus _ _ _ _ _ q199 _ q201) :); (Tropic.Lin.finish q5 q24 true q20 true (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.spot_intro q5 q24 6 q20 23 rfl rfl)
                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                      (Nat.pow 23 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))) (Tropic.Pack.plus (Tropic.Pack.swap
                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
                      (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))) 2))) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                      (Nat.pow 23 10))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) 2))))
                      (Tropic.Lin.plus _ _ _ _ _ q95 _ q202) 0 (@Tropic.checked q5 q24 _ 23 rfl rfl) q205 :) :); have q208 := (Tropic.Step.promo_cmp _ _ _ _ (byContradiction q207) :); have q209 := (Tropic.Step.cmp_link _ q6 _ _ q208
                      (Tropic.Step.cmp_link _ _ _ _ q156 q17) :); have q210 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q24 9 q12 23 rfl rfl) _ _ (Tropic.spot_intro q5 q24 8 q10 23 rfl rfl) q29 q209 _
                      (@Tropic.Mag.plus q5 q24 q6 _ (@Tropic.Mag.weak q5 q24 q6 q6 q10 _ (Tropic.spot_intro q5 q24 8 q10 23 rfl rfl) q20 _ (Tropic.spot_intro q5 q24 6 q20 23 rfl rfl) q156 q17 (Tropic.Mag.rootMark q5 q6)) _
                      (@Tropic.Mag.weak q5 q24 q6 q6 q20 _ (Tropic.spot_intro q5 q24 6 q20 23 rfl rfl) q12 _ (Tropic.spot_intro q5 q24 9 q12 23 rfl rfl) q208 (Tropic.Step.cmp_link _ _ _ _ q156 q17) (Tropic.Mag.rootMark q5 q6)))
                      (@Tropic.checked q5 q24 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q210 :) :); have q212 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q24 6 q20 23 rfl rfl) q211 :);
                      have q213 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Lin.ofGood _ _ false q10 true _ _ q35 rfl) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) q212 :);
                      have q214 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q24 0 q7 23 rfl rfl) q152 :); have q220 := (fun (q153 : ¬Tropic.Cmp q5 q6 q10 q8) => have q215 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                      (Tropic.spot_intro q5 q24 1 q8 23 rfl rfl) q153 :); have q216 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 1)) q215 (Tropic.Pack.spot (Nat.pow 23 9)) q59 :); have q217 := (Tropic.Lin.plus _ _ _ _
                      (Tropic.Pack.spot (Nat.pow 23 0)) q214 _ q216 :); have q218 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q155 _ q213) _ q217 :); (Tropic.Lin.finish q5 q24 false q10 true (Tropic.Pack.spot (Nat.pow 23 8))
                      (Tropic.spot_intro q5 q24 8 q10 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3))
                      (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap
                      (Tropic.Pack.spot (Nat.pow 23 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                      (Nat.pow 23 7))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))))) (Tropic.Pack.plus
                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1))
                      (Tropic.Pack.spot (Nat.pow 23 9))))) q218 0 (@Tropic.checked q5 q24 _ 23 rfl rfl) q17 :) :); have q221 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q220) q17 :); have q223 := (fun (q3 : Tropic.Cmp q5 q6 q8 q7) =>
                      have q222 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 q7 23 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 8 _ 23 rfl rfl) q152 (Tropic.Step.cmp_link _ _ _ _ q3 q221) _ (@Tropic.Mag.plus q5 q24 q6 _
                      (@Tropic.Mag.weak q5 q24 q6 q6 q10 _ (Tropic.spot_intro q5 q24 8 q10 23 rfl rfl) q8 _ (Tropic.spot_intro q5 q24 1 q8 23 rfl rfl) (byContradiction q220) q17 (Tropic.Mag.rootMark q5 q6)) _
                      (@Tropic.Mag.weak q5 q24 q6 q6 q8 _ (Tropic.spot_intro q5 q24 1 q8 23 rfl rfl) q7 _ (Tropic.spot_intro q5 q24 0 q7 23 rfl rfl) q3 q221 (Tropic.Mag.rootMark q5 q6))) (@Tropic.checked q5 q24 _ 23 rfl rfl) :);
                      (Tropic.Mag.finish _ _ q222 :) :); have q228 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q24 0 q7 23 rfl rfl) q223 :); have q234 := (fun (q227 : ¬Tropic.Cmp q5 q6 q8 q18) =>
                      have q229 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q24 2 q18 23 rfl rfl) q227 :); have q230 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 0)) q228 (Tropic.Pack.spot
                      (Nat.pow 23 2)) q229 :); have q231 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q24 _ q8 _ (@Tropic.Lin.rzNeg q5 q24 _ q45)) _ q230 :); (Tropic.Lin.finish q5 q24 false q8 false (Tropic.Pack.spot (Nat.pow 23 1))
                      (Tropic.spot_intro q5 q24 1 q8 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap
                      (Tropic.Pack.spot (Nat.pow 23 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 2)))) q231 0 q232 q221 :) :); have q235 := (Tropic.Step.cmp_link _ _ _ _
                      (byContradiction q234) q221 :); have q236 := (Tropic.Step.of_zero _ q23 true (Tropic.Op.maxComp q5 q7 q22 q235) :); have q237 := (Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q5 q24 13 q23 23 rfl rfl) q236 :);
                      have q242 := (fun (q239 : Tropic.Good q5 true true q18) => have q240 := (Tropic.Step.sign_zero _ q18 (Tropic.Op.maxX q5 q7 q22) q239 :); (Tropic.Step.cmp_link _ _ _ _ (byContradiction q234) q221 q240 :) :);
                      have q244 := (fun (q224 : ¬Tropic.Promo q5 false q18 q7) => have q225 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q24 0 q7 23 rfl rfl) q224 :); have q226 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot
                      (Nat.pow 23 0)) q225 2 :); have q238 := (Tropic.Lin.plus _ _ _ _ _ q226 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))) q237 :); (Tropic.Lin.finish q5 q24 true q18 true (Tropic.Pack.spot (Nat.pow 23 2))
                      (Tropic.spot_intro q5 q24 2 q18 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot
                      (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 0)))
                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))))
                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 0)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13)))))
                      (Tropic.Lin.plus _ _ _ _ _ q180 _ q238) 0 (@Tropic.checked q5 q24 _ 23 rfl rfl) q242 :) :); have q245 := (Tropic.Step.promo_cmp _ _ _ _ (byContradiction q244) :); have q246 := (Tropic.Mag.weak _ _ _ q6 _ _
                      (Tropic.spot_intro q5 q24 2 q18 23 rfl rfl) _ _ (Tropic.spot_intro q5 q24 0 q7 23 rfl rfl) q245 q235 (Tropic.Mag.rootMark q5 q6) :); have q247 := (Tropic.Mag.weak _ _ _ _ _ _
                      (Tropic.spot_intro q5 q24 1 q8 23 rfl rfl) _ _ (Tropic.spot_intro q5 q24 2 q18 23 rfl rfl) (byContradiction q234) q221 (Tropic.Mag.rootMark q5 q6) :); have q249 := (Tropic.Mag.forceOut _ _ _ _ _ _
                      (Tropic.spot_intro q5 q24 0 q7 23 rfl rfl) _ _ (Tropic.spot_intro q5 q24 1 q8 23 rfl rfl) q223 (Tropic.Step.cmp_link _ q6 _ _ q245 q235) _ (Tropic.Mag.plus _ _ _ _ q246 _ q247) q248 :); (Tropic.Mag.finish _ _ q249 :)
                    exact byContradiction q250))
    rw [a,e] at k; (set_option backward.isDefEq.respectTransparency false in
                    let q2 := heval μ fun i => |ieval g i|
                    have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                    let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                    let q6 := @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ q2 (@Scale.R.val G 0)
                    let q7 := Tropic.Step.zero q5
                    let q8 := Tropic.Step.one q5
                    let q9 : (Tropic.Basis q5) := { base := nat_lit 7, env := Tropic.fork q5 (nat_lit 1) (Tropic.fork q5 (nat_lit 0) (fun (h : ℕ) => q6) fun (h : ℕ) => q8) (Tropic.fork q5 (nat_lit 2) (fun (h : ℕ) => q2) fun (h : ℕ) => q7) }
                    have q10 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q9 0 q6 7 rfl rfl) _ _ (Tropic.spot_intro q5 q9 3 q7 7 rfl rfl) _ _ (Tropic.spot_intro q5 q9 2 q2 7 rfl rfl) (Tropic.Op.subRow q5 q2 q7)
                    have q11 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzNeg _ _ _ q10)
                    have q12 := Tropic.Lin.ofGood _ _ false q2 false _ _ (Tropic.spot_intro q5 q9 3 q7 7 rfl rfl) rfl
                    have q18 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q8 q6) (@Iff.refl _) k
                    have q25 := Tropic.checked q5 q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                      (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
                    have q27 := fun (q1 : ¬Scale.Tiny G q2) => have q17 := (fun (q16 : ¬Tropic.Cmp q5 (Scale.v G) q8 q2) => q1 (@Iff.mpr _ _ (@Iff.refl _) q16) :); have q19 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q17)
                      (Tropic.Step.cmp_z _ _ _ _ q18) :); have q21 := (fun (q3 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q2 q6) => have q13 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q9 0 q6 7 rfl rfl) q3 :);
                      have q14 := (@Tropic.Lin.plus.{0} q5 q9 false q2 (Tropic.Pack.spot (Nat.pow 7 3)) q12 (Tropic.Pack.spot (Nat.pow 7 0)) q13 :); have q15 := (Tropic.Lin.plus q5 q9 false q2 (Tropic.Pack.swap (Tropic.Pack.plus
                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) q11 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot
                      (Nat.pow 7 0))) q14 :); (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro q5 _ 2 q2 7 rfl rfl) _ q15 0 (@Tropic.checked q5 q9 _ 7 rfl rfl) q19 :) :); have q22 := (Tropic.Step.cmp_link _ _ _ _
                      (byContradiction q21) q19 :); have q23 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q9 1 q8 7 rfl rfl) _ _ (Tropic.spot_intro q5 q9 2 q2 7 rfl rfl) (byContradiction q17) (Tropic.Step.cmp_z _ _ _ _ q18)
                      (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q24 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q9 2 q2 7 rfl rfl) _ _ (Tropic.spot_intro q5 q9 0 q6 7 rfl rfl) (byContradiction q21) q19 (Tropic.Mag.twoMark q5
                      (Scale.v G)) :); have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q9 0 q6 7 rfl rfl) _ _ (Tropic.spot_intro q5 q9 1 q8 7 rfl rfl) q18 q22 _ (Tropic.Mag.plus _ _ _ _ q23 _ q24) q25 :);
                      (Tropic.Mag.finish _ _ q26 :)
                    exact byContradiction q27)
  exact (ae_tiny_of_nonneg (by exact fun I_1 => plot_fun fun J r x a => Plot.app (legal_abs J) (Plot.app (legal_ieval_const g J) ‹Plot x›)) (fun _ => abs_nonneg _) m).mono
    fun i h => by (set_option backward.isDefEq.respectTransparency false in
                   have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                   let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                   let q4 := ieval g i
                   let q5 := |q4|
                   let q6 := Tropic.Op.sub q3 q5 q4
                   let q7 := Scale.R.val (f i)
                   let q8 := q4 - q7
                   let q9 := @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ q7 (@Scale.R.val G 0)
                   let q10 := Tropic.Step.one q3
                   let q11 := Tropic.Op.neg q3 q4
                   let q12 : (Tropic.Basis q3) := { base := 15, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q6) fun h => q4) (Tropic.fork q3 2 (fun h => q5) (Tropic.fork q3 3 (fun h => q8) fun h => q7)))
                                                      (Tropic.fork q3 6 (Tropic.fork q3 5 (fun h => q9) fun h => Tropic.Step.zero q3) (Tropic.fork q3 7 (fun h => q10) (Tropic.fork q3 8 (fun h => q11) fun h => Tropic.Op.sub q3 q5 q11))) }
                   have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q12 0 q6 15 rfl rfl) _ _ (Tropic.spot_intro q3 q12 1 q4 15 rfl rfl) _ _ (Tropic.spot_intro q3 q12 2 q5 15 rfl rfl) (Tropic.Op.subRow q3 q5 q4)
                   have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q12 3 q8 15 rfl rfl) _ _ (Tropic.spot_intro q3 q12 4 q7 15 rfl rfl) _ _ (Tropic.spot_intro q3 q12 1 q4 15 rfl rfl) (Tropic.Op.subRow q3 q4 q7)
                   have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ (Tropic.Lin.rzNeg _ _ _ q14)
                   let q17 := Tropic.Step.two q3
                   have q23 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v G) q10 q8) (@Iff.refl _) (u i)
                   have q27 := Tropic.Lin.ofZero _ _ false q9 _ (@Tropic.Lin.rzNeg q3 q12 _ (@Tropic.Lin.radd q3 q12 q9 _ (Tropic.spot_intro q3 q12 5 q9 15 rfl rfl) _ _ (@Tropic.spot_intro q3 q12 6 _ 15 rfl rfl) q7 _
                     (Tropic.spot_intro q3 q12 4 q7 15 rfl rfl) (@Tropic.Op.subRow q3 q7 _)))
                   have q28 := Tropic.spot_intro q3 q12 6 (Tropic.Step.zero q3) 15 rfl rfl
                   have q43 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q12 8 q11 15 rfl rfl) _ _ (Tropic.spot_intro q3 q12 1 q4 15 rfl rfl) _ _ q28 (Tropic.Op.negRow q3 q4)
                   have q44 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q12 _ (@Tropic.Lin.radd q3 q12 _ _ (@Tropic.spot_intro q3 q12 9 _ 15 rfl rfl) q11 _ (Tropic.spot_intro q3 q12 8 q11 15 rfl rfl) q5 _
                     (Tropic.spot_intro q3 q12 2 q5 15 rfl rfl) (@Tropic.Op.subRow q3 q5 q11))) _ q14
                   have q45 := Tropic.Lin.ofZero _ _ false q7 _ (Tropic.Lin.rzPlus _ _ _ q43 _ q44)
                   have q46 := Tropic.Lin.plus _ _ _ _ _ q45 (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Lin.ofGood _ _ false q7 false _ _ q28 rfl)
                   have q64 := fun (q1 : ¬f i = 0) => have q19 := (fun (q18 : Tropic.Good q3 false false q7) => q1 (@Iff.mpr _ _ (@RTrop.eq G _ _) q18) :); have q22 := (fun (q20 : ¬Tropic.Cmp q3 (Scale.v G) q10 q9) => @Iff.mp _ (¬¬Grow
                     (Scale.v G) 1 q9) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.R.gap G _ _) (@Iff.mpr _ _ (@Iff.refl _) q19)) (@Iff.mpr _ _ (@Iff.refl _) q20) :); have q24 := (Tropic.Mag.weak _ _ _ _ _ _
                     (Tropic.spot_intro q3 q12 7 q10 15 rfl rfl) _ _ (Tropic.spot_intro q3 q12 5 q9 15 rfl rfl) (byContradiction q22) (Tropic.Step.cmp_z _ _ _ _ q23) (Tropic.Mag.rootMark q3 (Scale.v G)) :);
                     have q31 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q22) (Tropic.Step.cmp_z _ _ _ _ q23) :); have q33 := (fun (q26 : ¬Tropic.Cmp q3 q17 q9 q7) => have q29 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                     (Tropic.spot_intro q3 q12 4 q7 15 rfl rfl) q26 :); have q30 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Lin.ofGood _ _ false q9 false _ _ q28 rfl) (Tropic.Pack.swap (Tropic.Pack.spot
                     (Nat.pow 15 4))) q29 :); (Tropic.Lin.finish q3 q12 false q9 true (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.spot_intro q3 q12 5 q9 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                     (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.swap (Tropic.Pack.spot
                     (Nat.pow 15 4))))) (Tropic.Lin.plus _ _ _ _ _ q27 _ q30) 0 (@Tropic.checked q3 q12 _ 15 rfl rfl) q31 :) :); have q34 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q12 5 q9 15 rfl rfl) _ _
                     (Tropic.spot_intro q3 q12 4 q7 15 rfl rfl) (byContradiction q33) q31 (Tropic.Mag.twoMark q3 (Scale.v G)) :); have q37 := (fun (q16 : Tropic.Cmp q3 q17 q7 q5) => have q25 := (Tropic.Mag.weak _ _ _ _ _ _
                     (Tropic.spot_intro q3 q12 4 q7 15 rfl rfl) _ _ (Tropic.spot_intro q3 q12 2 q5 15 rfl rfl) q16 q19 (Tropic.Mag.twoMark q3 (Scale.v G)) :); have q35 := (Tropic.Mag.plus _ _ _ _ q24 _
                     (Tropic.Mag.plus _ _ _ _ q25 _ q34) :); have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q12 2 q5 15 rfl rfl) _ _ (Tropic.spot_intro q3 q12 7 q10 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) h)
                     (Tropic.Step.cmp_link _ _ _ _ q16 q19) _ q35 (@Tropic.checked q3 q12 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q36 :) :); have q38 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                     (Tropic.spot_intro q3 q12 2 q5 15 rfl rfl) q37 :); have q39 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q7 _ q15) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) q38 :); have q49 := (fun
                     (q47 : Tropic.Cmp q3 q17 q7 q8) => have q48 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q12 3 q8 15 rfl rfl) _ _ (Tropic.spot_intro q3 q12 7 q10 15 rfl rfl) q23 (Tropic.Step.cmp_link _ _ _ _ q47 q19) _
                     (@Tropic.Mag.plus q3 q12 _ _ q24 _ (@Tropic.Mag.plus q3 q12 _ _ (@Tropic.Mag.weak q3 q12 _ q17 q7 _ (Tropic.spot_intro q3 q12 4 q7 15 rfl rfl) q8 _ (Tropic.spot_intro q3 q12 3 q8 15 rfl rfl) q47 q19
                     (Tropic.Mag.twoMark q3 (Scale.v G))) _ q34)) (@Tropic.checked q3 q12 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q48 :) :); have q50 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                     (Tropic.spot_intro q3 q12 3 q8 15 rfl rfl) q49 :); have q55 := (fun (q42 : ¬Tropic.Cmp q3 q17 q7 (Tropic.Op.sub q3 q5 q11)) => have q51 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                     (@Tropic.spot_intro q3 q12 9 _ 15 rfl rfl) q42 :); have q52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 9)) q51 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) q50 :);
                     have q53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) q38 _ q52 :); (Tropic.Lin.finish q3 q12 false q7 false (Tropic.Pack.spot (Nat.pow 15 4))
                     (Tropic.spot_intro q3 q12 4 q7 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap
                     (Tropic.Pack.spot (Nat.pow 15 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 9)) (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                     (Nat.pow 15 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))) (Tropic.Pack.spot (Nat.pow 15 6)))
                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))))) (Tropic.Lin.plus _ _ _ _ _ q46 _ q53) 0
                     (@Tropic.checked q3 q12 _ 15 rfl rfl) q19 :) :); have q57 := (fun (q41 : ¬Tropic.Good q3 false false q6) => Tropic.Step.cmp_link _ _ _ _ (byContradiction q55) q19 (Tropic.Op.maxComp q3 q4 q11 q41) :); have q59 := (fun
                     (q40 : Tropic.Cmp q3 q17 q7 q6) => Tropic.Step.cmp_link _ _ _ _ q40 q19 (byContradiction q57) :); have q60 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q3 q12 0 q6 15 rfl rfl) q59 :);
                     have q61 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q3 q12 3 q8 15 rfl rfl) q49 :); have q62 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 0)) q60 (Tropic.Pack.spot
                     (Nat.pow 15 3)) q61 :); (Tropic.Lin.finish q3 q12 false q7 true (Tropic.Pack.spot (Nat.pow 15 4)) (@Tropic.spot_intro _ _ 4 _ 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Pack.swap
                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))) (Tropic.Pack.swap
                                                (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Lin.plus _ _ _ _ _ q39 _ q62) 0
                                                (@Tropic.checked q3 q12 _ 15 rfl rfl) q19 :)
                   exact byContradiction q64)

theorem ae_eq_of_reval_ge {f g : I → G.R} (lf : Legal f) (lg : Legal g)
    (h : ∀ᶠ i in G.ae μ, f i ≤ g i) (e : reval μ g ≤ reval μ f) :
    ∀ᶠ i in G.ae μ, f i = g i := by
  have b : reval μ f ≤ reval μ g := by (suffices q0 : ∀ᶠ (i : Obj.El I) in Scale.ae G μ, (fun i => f i ≤ g i) i from (by
                                           set_option backward.isDefEq.respectTransparency false in
                                           rename_i qi1 qi2
                                           have q4 := fun (q1 : Probe) (q2 : Obj.El q1.obj → Obj.El I) (q3 : Plot q2) => Plot.app (lf q1) q3
                                           have q5 := @legal_fun (Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G)
                                             (fun i => f i) q4
                                           have q6 := @slim_of_testable _ μ qi1
                                           have q7 := @Sums.self (Scale.R G) Scale.instFieldR (Obj.El I) (reval μ) (instSummatorRElReval μ) (fun i => f i) q5
                                           have q11 := fun (q8 : Probe) (q9 : Obj.El q8.obj → Obj.El I) (q10 : Plot q9) => Plot.app (lg q8) q10
                                           have q12 := @legal_fun (Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G)
                                             (fun i => g i) q11
                                           have q13 := @Sums.self (Scale.R G) Scale.instFieldR (Obj.El I) (reval μ) (instSummatorRElReval μ) (fun i => g i) q12
                                           have q14 := @instAttainsRElRevalTrueEventuallyAe _ qi1 _ _ qi2
                                           have q15 := @Scale.instIsStrictOrderedRingR G
                                           exact @Sums.along _ _ _ _ _ LE.le true (Attains.instAscendLe (reval μ) true) _ _ _ _ q7 q13 True.intro q0)); exact h
  exact ((reval_eq_zero_iff (f := fun i => g i - f i) (by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Scale.legal_sub J) (Plot.app (lg J) ‹Plot x›)) (Plot.app (lf J) ‹Plot x›))
    (h.mono fun _ hi => sub_nonneg.mpr hi)).mp (by rw [reval_sub _ lg lf,e.antisymm b,sub_self])).mono
    fun _ hi => (sub_eq_zero.mp hi).symm

theorem ae_iff_tiny {p : I → Prop} (lp : Legal p) :
    (∀ᶠ i in G.ae μ, p i) ↔ G.Tiny (heval μ (fun i => if p i then 0 else 1)) := by
  rw [ae_iff_legal lp]
  have n : 0 ≤ reval μ (fun i => if p i then 0 else (1 : G.R)) := by
    (suffices q0 : ∀ (i : Obj.El I), @LE.le (Scale.R G) _ 0 (if p i then 0 else 1) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2
        have q1 := @slim_of_testable _ μ qi1
        have q2 := @Sums.zero (Scale.R G) Scale.instFieldR (Obj.El I) (reval μ) (instSummatorRElReval μ)
        have q7 := fun (q3 : Probe) (q4 : Obj.El q3.obj → Obj.El I) (q5 : Plot q4) => plot_ite (Plot.app (lp q3) q5) (@legal_auto _ _ _ (Scale.instAllLegalR G) 0 q3) (@legal_auto _ _ _ (Scale.instAllLegalR G) 1 q3)
        have q8 := @legal_fun (Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => if p i then 0 else 1) q7
        have q9 := @Sums.self (Scale.R G) Scale.instFieldR (Obj.El I) (reval μ) (instSummatorRElReval μ) (fun i => if p i then 0 else 1) q8
        have q10 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q1 qi2 _ (@instSupportSupp I μ)
        have q11 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe (reval μ) false) _ _ _ _ q2 q9 True.intro q0)); intro; split <;> norm_num
  have k := reval_approx μ (f := fun i => if p i then 0 else (1 : G.R))
    (g := fun i => if p i then 0 else 1) (by exact fun I_1 => plot_fun fun J r x a => plot_ite (Plot.app (lp J) ‹Plot x›) (legal_auto 0 J) (legal_auto 1 J)) (by
                                                        intro; split <;> (first
                                                                          | (set_option backward.isDefEq.respectTransparency false in
                                                                             have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                             let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                             have q4 := Tropic.Op.subRow q3 (Tropic.Step.zero q3) (Tropic.Step.zero q3)
                                                                             have q5 := Tropic.spot_intro q3 (@Tropic.Basis.mk q3 5 (@Tropic.fork q3 0 (fun (h : ℕ) => @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ 0
                                                                               (@Scale.R.val G 0)) (fun h => Tropic.Step.zero q3))) 0 (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ 0 (@Scale.R.val G 0)) 5 rfl rfl
                                                                             have q6 := Tropic.spot_intro q3 (@Tropic.Basis.mk q3 5 (@Tropic.fork q3 0 (fun (h : ℕ) => @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ 0
                                                                               (@Scale.R.val G 0)) (fun h => Tropic.Step.zero q3))) 1 (Tropic.Step.zero q3) 5 rfl rfl
                                                                             have q7 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q6 q4)
                                                                             have q8 := Tropic.Lin.ofZero _ _ false (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ 0 (@Scale.R.val G 0)) _ q7
                                                                             let q10 := Tropic.Step.one q3
                                                                             have q14 := fun (q12 : Tropic.Good q3 false false q10) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q12)
                                                                             have q17 := fun (q1 : @Not (@AlmostEq (Obj.El (fixed ℝ)) _ _ (Scale.v G) 0 (@Scale.R.val G 0))) => have q11 := (fun (q9 : @Not (@Tropic.Cmp q3 (Scale.v G) q10
                                                                               (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ 0 (@Scale.R.val G 0)))) => q1 (@Iff.mpr _ _ (@Iff.refl _) q9) :);
                                                                               have q15 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q11) q14 :);
                                                                               (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 0 _ 5 rfl rfl) _ q8 0 (@Tropic.checked q3 _ _ 5 rfl rfl) q15 :)
                                                                             exact byContradiction q17)
                                                                          | (set_option backward.isDefEq.respectTransparency false in
                                                                             have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                             let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                             let q4 := Tropic.Step.one q3
                                                                             have q5 := Tropic.spot_intro q3 (@Tropic.Basis.mk q3 5 (@Tropic.fork q3 0 (fun (h : ℕ) => @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ 1
                                                                               (@Scale.R.val G 1)) (fun h => q4))) 0 (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ 1 (@Scale.R.val G 1)) 5 rfl rfl
                                                                             have q6 := Tropic.spot_intro q3 (@Tropic.Basis.mk q3 5 (@Tropic.fork q3 0 (fun (h : ℕ) => @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ 1
                                                                               (@Scale.R.val G 1)) (fun h => q4))) 1 q4 5 rfl rfl
                                                                             have q7 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q6 (Tropic.Op.subRow q3 q4 q4)
                                                                             have q8 := Tropic.Lin.ofZero _ _ false (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ 1 (@Scale.R.val G 1)) _ (Tropic.Lin.rzNeg _ _ _ q7)
                                                                             have q13 := fun (q11 : Tropic.Good q3 false false q4) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q11)
                                                                             have q16 := fun (q1 : @Not (@AlmostEq (Obj.El (fixed ℝ)) _ _ (Scale.v G) 1 (@Scale.R.val G 1))) => have q10 := (fun (q9 : @Not (@Tropic.Cmp q3 (Scale.v G) q4
                                                                               (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ 1 (@Scale.R.val G 1)))) => q1 (@Iff.mpr _ _ (@Iff.refl _) q9) :);
                                                                               have q14 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q10) q13 :);
                                                                               (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 0 _ 5 rfl rfl) _ q8 0 (@Tropic.checked q3 _ _ 5 rfl rfl) q14 :)
                                                                             exact byContradiction q16)))
  constructor <;> intro h <;> (first
                               | (set_option backward.isDefEq.respectTransparency false in
                                  rename_i qi1
                                  let q2 := heval μ fun i => if p i then 0 else 1
                                  have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                  let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                  let q6 := Scale.R.val (G := G) (reval μ fun (i : Obj.El I) => if p i then OfNat.ofNat (nat_lit 0) else OfNat.ofNat (nat_lit 1))
                                  let q7 := q2 - q6
                                  let q8 := Tropic.Step.one q5
                                  let q9 : (Tropic.Basis q5) := { base := nat_lit 7, env := Tropic.fork q5 (nat_lit 1) (Tropic.fork q5 (nat_lit 0) (fun (h : ℕ) => q7) fun (h : ℕ) => q8) (Tropic.fork q5 (nat_lit 2) (fun (h : ℕ) => q2) fun
                                    (h : ℕ) => q6) }
                                  have q10 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q9 0 q7 7 rfl rfl) _ _ (Tropic.spot_intro q5 q9 3 q6 7 rfl rfl) _ _ (Tropic.spot_intro q5 q9 2 q2 7 rfl rfl) (Tropic.Op.subRow q5 q2 q6)
                                  have q11 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzNeg _ _ _ q10)
                                  have q12 := @Iff.mp _ (Tropic.Good q5 true false q6) (@RTrop.le G _ _) n
                                  have q13 := @Iff.mp _ (Tropic.Good q5 true true q6) (@RTrop.le G _ _) h
                                  have q14 := Tropic.Lin.ofGood _ _ false q2 false _ _ (Tropic.spot_intro q5 q9 3 q6 7 rfl rfl) (Tropic.Step.sign_zero _ _ q12 q13)
                                  have q19 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q8 q7) (@Iff.refl _) k
                                  have q26 := Tropic.checked q5 q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
                                  have q28 := fun (q1 : ¬Scale.Tiny G q2) => have q18 := (fun (q17 : ¬Tropic.Cmp q5 (Scale.v G) q8 q2) => q1 (@Iff.mpr _ _ (@Iff.refl _) q17) :); have q20 := (Tropic.Step.cmp_link _ _ _ _
                                    (byContradiction q18) (Tropic.Step.cmp_z _ _ _ _ q19) :); have q22 := (fun (q3 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q2 q7) => have q15 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                    (Tropic.spot_intro q5 q9 0 q7 7 rfl rfl) q3 :); have q16 := (Tropic.Lin.plus q5 q9 false q2 (Tropic.Pack.spot (Nat.pow 7 3)) q14 (Tropic.Pack.spot (Nat.pow 7 0)) q15 :); (Tropic.Lin.finish _ _ _ _ false _
                                    (@Tropic.spot_intro q5 _ 2 q2 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q11 _ q16) 0 (@Tropic.checked q5 q9 _ 7 rfl rfl) q20 :) :); have q23 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q22) q20 :);
                                    have q24 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q9 1 q8 7 rfl rfl) _ _ (Tropic.spot_intro q5 q9 2 q2 7 rfl rfl) (byContradiction q18) (Tropic.Step.cmp_z _ _ _ _ q19) (Tropic.Mag.rootMark q5
                                    (Scale.v G)) :); have q25 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q9 2 q2 7 rfl rfl) _ _ (Tropic.spot_intro q5 q9 0 q7 7 rfl rfl) (byContradiction q22) q20 (Tropic.Mag.twoMark q5
                                    (Scale.v G)) :); have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q9 0 q7 7 rfl rfl) _ _ (Tropic.spot_intro q5 q9 1 q8 7 rfl rfl) q19 q23 _ (Tropic.Mag.plus _ _ _ _ q24 _ q25) q26 :);
                                    (Tropic.Mag.finish _ _ q27 :)
                                  exact byContradiction q28)
                               | (set_option backward.isDefEq.respectTransparency false in
                                  rename_i qi1
                                  let q2 : (Scale.R G) := reval μ fun i => if p i then 0 else 1
                                  have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                  let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                  let q6 := Scale.R.val q2
                                  let q7 := heval μ fun i => if p i then 0 else 1
                                  let q8 := q7 - q6
                                  let q9 := Tropic.Step.one q5
                                  let q10 := @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ q6 (@Scale.R.val G 0)
                                  let q11 : (Tropic.Basis q5) := { base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q8) (Tropic.fork q5 1 (fun h => q9) fun h => q10)) (Tropic.fork q5 3 (fun h => q6) (Tropic.fork q5 4 (fun h =>
                                    q7) fun h => Tropic.Step.zero q5)) }
                                  have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q11 0 q8 9 rfl rfl) _ _ (Tropic.spot_intro q5 q11 3 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q11 4 q7 9 rfl rfl) (Tropic.Op.subRow q5 q7 q6)
                                  have q13 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzNeg _ _ _ q12)
                                  let q18 := Tropic.Step.two q5
                                  have q23 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q9 q7) (@Iff.refl _) h
                                  have q27 := Tropic.Lin.ofZero _ _ false q10 _ (@Tropic.Lin.rzNeg q5 q11 _ (@Tropic.Lin.radd q5 q11 q10 _ (Tropic.spot_intro q5 q11 2 q10 9 rfl rfl) _ _ (@Tropic.spot_intro q5 q11 5 _ 9 rfl rfl) q6 _
                                    (Tropic.spot_intro q5 q11 3 q6 9 rfl rfl) (@Tropic.Op.subRow q5 q6 _)))
                                  have q28 := Tropic.spot_intro q5 q11 5 (Tropic.Step.zero q5) 9 rfl rfl
                                  have q29 := Tropic.Lin.ofGood _ _ false q10 false _ _ q28 rfl
                                  have q47 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q9 q8) (@Iff.refl _) k
                                  have q49 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))))) 9 rfl rfl
                                  have q51 := fun (q1 : ¬q2 ≤ 0) => have q17 := (fun (q15 : Tropic.Good q5 false false q6) => have q16 := (@Iff.mpr (q2 ≤ 0) (Tropic.Good q5 true true q6) (@RTrop.le G q2 0)
                                    (Tropic.Step.of_zero q5 q6 true q15) :); (q1 q16 :) :); have q22 := (fun (q20 : ¬Tropic.Cmp q5 (Scale.v G) q9 q10) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 q10) (@Iff.refl _) (@Tropic.Op.impApp _ _
                                    (@Scale.R.gap G q2 _) (@Iff.mpr _ _ (@Iff.refl _) q17)) (@Iff.mpr _ _ (@Iff.refl _) q20) :); have q24 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q11 1 q9 9 rfl rfl) _ _
                                    (Tropic.spot_intro q5 q11 2 q10 9 rfl rfl) (byContradiction q22) (Tropic.Step.cmp_z _ _ _ _ q23) (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q32 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q22)
                                    (Tropic.Step.cmp_z _ _ _ _ q23) :); have q34 := (fun (q26 : ¬Tropic.Cmp q5 q18 q10 q6) => have q30 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q11 3 q6 9 rfl rfl) q26 :);
                                    have q31 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 9 5)) q29 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) q30 :); (Tropic.Lin.finish q5 q11 false q10 true (Tropic.Pack.spot
                                    (Nat.pow 9 2)) (Tropic.spot_intro q5 q11 2 q10 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 5)))
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))))) (Tropic.Lin.plus _ _ _ _ _ q27 _ q31) 0
                                    (@Tropic.checked q5 q11 _ 9 rfl rfl) q32 :) :); have q35 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q11 2 q10 9 rfl rfl) _ _ (Tropic.spot_intro q5 q11 3 q6 9 rfl rfl) (byContradiction q34) q32
                                    (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q38 := (fun (q14 : Tropic.Promo q5 true q6 q7) => have q19 := (Tropic.Step.cmp_link _ q18 _ _ (Tropic.Step.promo_cmp _ _ _ _ q14) q17 :);
                                    have q25 := (Tropic.Mag.weak _ _ _ q18 _ _ (Tropic.spot_intro q5 q11 3 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q11 4 q7 9 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q14) q17 (Tropic.Mag.twoMark q5
                                    (Scale.v G)) :); have q36 := (Tropic.Mag.plus _ _ _ _ q24 _ (Tropic.Mag.plus _ _ _ _ q25 _ q35) :); have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q11 4 q7 9 rfl rfl) _ _
                                    (Tropic.spot_intro q5 q11 1 q9 9 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) h) q19 _ q36 (@Tropic.checked q5 q11 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ q37 :) :); have q39 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                    (Tropic.spot_intro q5 q11 4 q7 9 rfl rfl) q38 :); have q43 := (fun (q42 : Tropic.Good q5 true true q6) => q1 (@Iff.mpr _ _ (@RTrop.le G q2 0) q42) :); have q45 := (fun
                                    (q3 : ¬Tropic.Promo q5 false q6 q8) => have q40 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q11 0 q8 9 rfl rfl) q3 :); have q41 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 9 4))) q39 (Tropic.Pack.spot (Nat.pow 9 0)) q40 :); (Tropic.Lin.finish q5 q11 true q6 true (Tropic.Pack.spot (Nat.pow 9 3)) (@Tropic.spot_intro q5 _ 3 q6 9 rfl rfl)
                                    (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4)))))
                                    (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))) (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Lin.plus _ _ _ _ _ q13 _ q41) 0 (@Tropic.checked q5 q11 _ 9 rfl rfl) q43 :) :);
                                    have q46 := (Tropic.Step.promo_cmp _ _ _ _ (byContradiction q45) :); have q48 := (Tropic.Mag.plus _ _ _ _ q24 _ (@Tropic.Mag.plus q5 q11 _ _ (@Tropic.Mag.weak q5 q11 _ q18 q6 _
                                    (Tropic.spot_intro q5 q11 3 q6 9 rfl rfl) q8 _ (Tropic.spot_intro q5 q11 0 q8 9 rfl rfl) q46 q17 (Tropic.Mag.twoMark q5 (Scale.v G))) _ q35) :); have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                    (Tropic.spot_intro q5 q11 0 q8 9 rfl rfl) _ _ (Tropic.spot_intro q5 q11 1 q9 9 rfl rfl) q47 (Tropic.Step.cmp_link _ q18 _ _ q46 q17) _ q48 q49 :); (Tropic.Mag.finish _ _ q50 :)
                                  exact byContradiction q51))

theorem ae_mono {g : Scale} [g.ModMass μ] (h : g ≤ G) :
    g.ae μ ≤ G.ae μ := by
  rintro s ⟨q,l,e,r⟩
  have m := (ae_iff_tiny l).mp ((ae_iff_legal l).mpr e)
  exact ((ae_iff_tiny (G := g) (μ := μ) l).mpr (by (set_option backward.isDefEq.respectTransparency false in
                                                    let qq2 := heval μ fun i => if q i then 0 else 1
                                                    have qq4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                    let qq5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq4 }
                                                    let qq6 := Tropic.Step.one qq5
                                                    have qq8 := @Iff.mp _ (¬Tropic.Cmp qq5 (Scale.v G) qq6 qq2) (@Iff.refl _) m
                                                    let qq10 := Tropic.Step.cost qq5 (Scale.v g)
                                                    have qq11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                    let qq12 := Tropic.Op.sub qq5 2 (Scale.v g)
                                                    let qq13 : (Tropic.Basis qq5) := { base := 11, env := Tropic.fork qq5 2 (Tropic.fork qq5 0 (fun h => qq10) (Tropic.fork qq5 1 (fun h => qq6) fun h => Scale.v g)) (Tropic.fork qq5 3
                                                      (fun h => qq2) (Tropic.fork qq5 4 (fun h => 2) fun h => qq12)) }
                                                    have qq14 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq5 qq13 1 qq6 11 rfl rfl)
                                                    have qq15 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ qq14)
                                                    have qq16 := Tropic.spot_intro qq5 qq13 2 (Scale.v g) 11 rfl rfl
                                                    let qq18 := Tropic.Step.two qq5
                                                    have qq21 := fun (qq19 : Tropic.Good qq5 false false qq10) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true qq19)
                                                    have qq29 := Tropic.Lin.ofZero _ _ true qq6 _ (@Tropic.Lin.rzPlus qq5 qq13 _ (@Tropic.Lin.rscale qq5 qq13 _ _ (@Tropic.spot_intro qq5 qq13 4 _ 11 rfl rfl) qq6 _
                                                      (Tropic.spot_intro qq5 qq13 1 qq6 11 rfl rfl) 1 2 (@Tropic.Op.castRow qq5 2)) _ (@Tropic.Lin.radd qq5 qq13 qq12 _ (@Tropic.spot_intro qq5 qq13 5 qq12 11 rfl rfl) _ _ qq16 _ _
                                                      (@Tropic.spot_intro qq5 qq13 4 _ 11 rfl rfl) (@Tropic.Op.subRow qq5 _ _)))
                                                    have qq30 := @Iff.mp _ (Tropic.Good qq5 true true qq12) (Tropic.Op.leSub qq5 2 (Scale.v g)) (Scale.two_le g)
                                                    have qq31 := Tropic.Lin.ofGood _ _ _ qq6 _ _ _ (Tropic.spot_intro qq5 qq13 5 qq12 11 rfl rfl) qq30
                                                    have qq34 := fun (qq28 : ¬Tropic.Promo qq5 true qq6 (Scale.v g)) => have qq32 := (Tropic.Lin.plus qq5 qq13 true qq6 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))
                                                      (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq16 qq28) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) qq31 :);
                                                      (Tropic.Lin.finish qq5 qq13 true qq6 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro qq5 qq13 1 qq6 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                         (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                         (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Lin.plus _ _ _ _ _ qq29 _ qq32) 1 (@Tropic.checked qq5 qq13 _ 11 rfl rfl) (Tropic.Step.pos_one qq5) :)
                                                    have qq35 := Tropic.Step.promo_cmp _ _ _ _ (byContradiction qq34)
                                                    have qq36 := Tropic.Step.cmp_link _ qq18 _ _ qq35 (Tropic.Step.cmp_z _ _ _ _ qq8)
                                                    have qq37 := Tropic.Mag.weak _ _ _ _ _ _ qq16 _ _ (Tropic.spot_intro qq5 qq13 1 qq6 11 rfl rfl) h qq36 (Tropic.Mag.rootMark qq5 (Scale.v G))
                                                    have qq41 := Tropic.checked qq5 qq13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus
                                                      (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) 11 rfl rfl
                                                    have qq43 := fun (qq1 : ¬Scale.Tiny g qq2) => have qq7 := (fun (qq3 : ¬Tropic.Cmp qq5 (Scale.v g) qq6 qq2) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq3) :);
                                                      have qq9 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction qq7) (Tropic.Step.cmp_z _ _ _ _ qq8) :); have qq26 := (fun (qq17 : Tropic.Cmp qq5 qq18 qq10 qq6) =>
                                                      have qq22 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq5 qq13 0 qq10 11 rfl rfl) _ _ (Tropic.spot_intro qq5 qq13 1 qq6 11 rfl rfl) qq17 qq21 (Tropic.Mag.twoMark qq5
                                                      (Scale.v G)) :); have qq23 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq5 qq13 0 qq10 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ qq15 _ qq22)
                                                      (@Tropic.checked qq5 qq13 _ 11 rfl rfl) :); have qq24 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq5 qq13 1 qq6 11 rfl rfl) _ _ (Tropic.spot_intro qq5 qq13 3 qq2 11 rfl rfl)
                                                      (byContradiction qq7) (Tropic.Step.cmp_z _ _ _ _ qq8) qq23 :); have qq25 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq5 qq13 3 qq2 11 rfl rfl) _ _
                                                      (Tropic.spot_intro qq5 qq13 1 qq6 11 rfl rfl) qq8 qq9 _ qq24 (@Tropic.checked qq5 qq13 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ qq25 :) :); have qq27 := (Tropic.Mag.weak qq5 qq13
                                                      (Scale.v G) qq18 qq10 (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.spot_intro qq5 qq13 0 qq10 11 rfl rfl) (Scale.v g) (Tropic.Pack.spot (Nat.pow 11 2)) qq16
                                                      (Tropic.Step.cost_ub _ _ qq26) qq21 (Tropic.Mag.twoMark qq5 (Scale.v G)) :); have qq38 := (Tropic.Mag.plus _ _ _ _ qq15 _ (Tropic.Mag.plus _ _ _ _ qq27 _ qq37) :);
                                                      have qq39 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq5 _ 0 _ 11 rfl rfl) _ qq38 (@Tropic.checked qq5 qq13 _ 11 rfl rfl) :); have qq40 := (Tropic.Mag.weak _ _ _ _ _ _
                                                      (Tropic.spot_intro qq5 qq13 1 qq6 11 rfl rfl) _ _ (Tropic.spot_intro qq5 qq13 3 qq2 11 rfl rfl) (byContradiction qq7) (Tropic.Step.cmp_z _ _ _ _ qq8) qq39 :);
                                                      have qq42 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq5 qq13 3 qq2 11 rfl rfl) _ _ (Tropic.spot_intro qq5 qq13 1 qq6 11 rfl rfl) qq8 qq9 _ qq40 qq41 :);
                                                      (Tropic.Mag.finish _ _ qq42 :)
                                                    exact byContradiction qq43))).mono r

end OAI.NumberTheory.RankCircuits.NSA
