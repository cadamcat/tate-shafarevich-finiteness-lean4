-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Input

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Current
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM

variable {I J : NSA.Obj.{0}} [Testable I] [Testable J] [Nonempty I] [Nonempty J]

set_option maxHeartbeats 4000000 in
private theorem avg_lift (p : J ⟶ᵢ I) (hp : ∀ i, ∃ j, p j = i)
    (r : hcard J ≤ 2 * hcard I)
    {f : I → G.R} (lf : Legal f) (nn : ∀ i, 0 ≤ f i) :
    ravg f ≤ 2 * ravg (fun j => f (p j)) := by
  obtain ⟨a,h⟩ := lf.approxRes
  have k i : max (a i) 0 =ₐ[G.v] (f i).val := by (set_option backward.isDefEq.respectTransparency false in
                                                  let q2 := max (ieval a i) 0
                                                  have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                  let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                  let q5 := Tropic.Step.one q4
                                                  let q6 := ieval a i - Scale.R.val (f i)
                                                  have q7 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q5 q6) (@Iff.refl _) (h i)
                                                  let q9 := Tropic.Op.sub q4 q2 (ieval a i)
                                                  let q10 := q2 - Scale.R.val (f i)
                                                  let q11 := Tropic.Step.zero q4
                                                  let q12 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val (f i))
                                                  let q13 : (Tropic.Basis q4) := { base := 17, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q5) (Tropic.fork q4 2 (fun h => q10) (Tropic.fork q4 3
                                                                                     (fun h => q9) fun h => ieval a i))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => q2) fun h => Tropic.Op.sub q4 q2 q11) (Tropic.fork q4 7 (fun h => q11)
                                                    (Tropic.fork q4 8 (fun h => Scale.R.val (f i)) fun h => q12))) }
                                                  have q14 := Tropic.spot_intro q4 q13 4 (ieval a i) 17 rfl rfl
                                                  have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q13 3 q9 17 rfl rfl) _ _ q14 _ _ (Tropic.spot_intro q4 q13 5 q2 17 rfl rfl) (Tropic.Op.subRow q4 q2 (ieval a i))
                                                  have q16 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q4 q13 6 _ 17 rfl rfl) _ _ (Tropic.spot_intro q4 q13 7 q11 17 rfl rfl) _ _ (Tropic.spot_intro q4 q13 5 q2 17 rfl rfl)
                                                    (Tropic.Op.subRow q4 q2 q11)
                                                  have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q15) _ q16
                                                  have q18 := Tropic.spot_intro q4 q13 8 (Scale.R.val (f i)) 17 rfl rfl
                                                  have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q13 9 q12 17 rfl rfl) _ _ q18 _ _ (Tropic.spot_intro q4 q13 7 q11 17 rfl rfl) (Tropic.Op.subRow q4 q11 (Scale.R.val (f i)))
                                                  have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q13 _ (@Tropic.Lin.radd q4 q13 q6 _ (@Tropic.spot_intro q4 q13 0 q6 17 rfl rfl) _ _
                                                    (@Tropic.spot_intro q4 q13 8 _ 17 rfl rfl) _ _ q14 (@Tropic.Op.subRow q4 _ _))) _ q19
                                                  have q21 := Tropic.Lin.ofZero _ _ true q9 _ (Tropic.Lin.rzPlus _ _ _ q17 _ q20)
                                                  let q23 := Tropic.Step.two q4
                                                  have q24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q13 2 q10 17 rfl rfl) _ _ q18 _ _ (Tropic.spot_intro q4 q13 5 q2 17 rfl rfl) (Tropic.Op.subRow q4 q2 (Scale.R.val (f i)))
                                                  have q25 := Tropic.Lin.rzPlus _ _ _ q24 _ (@Tropic.Lin.rzNeg q4 q13 _ (@Tropic.Lin.radd q4 q13 q6 _ (@Tropic.spot_intro q4 q13 0 q6 17 rfl rfl) _ _ q18 _ _ q14 (@Tropic.Op.subRow q4 _ _)))
                                                  have q26 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q15) _ q25
                                                  have q46 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) q11)
                                                  have q47 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q4 q13 7 q11 17 rfl rfl) q46
                                                  have q48 := @Iff.mp _ (Tropic.Good q4 true false (Scale.R.val (f i))) (@RTrop.le G 0 (f i)) (nn i)
                                                  have q49 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))) q47 (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q18 q48)
                                                  have q50 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q13 _ q12 _ (@Tropic.Lin.rzNeg q4 q13 _ q19)) _ q49
                                                  have q52 := fun (q45 : ¬Tropic.Good q4 true true q12) => Tropic.Lin.finish q4 q13 true q12 true (Tropic.Pack.spot (Nat.pow 17 9)) (Tropic.spot_intro q4 q13 9 q12 17 rfl rfl)
                                                    (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 9)) (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 17 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.spot (Nat.pow 17 8)))) q50 0 (@Tropic.checked q4 q13 _ 17 rfl rfl) q45
                                                  have q54 := fun (q44 : Tropic.Promo q4 true q9 q12) => Tropic.Step.promo_sign _ _ _ _ q44 (Classical.byContradiction q52)
                                                  have q55 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q13 9 q12 17 rfl rfl) q54
                                                  have q66 := Tropic.checked q4 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3))
                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))))))) 17 rfl rfl
                                                  have q68 := fun (q1 : ¬AlmostEq (Scale.v G) q2 (Scale.R.val (f i))) => have q30 := (fun (q29 : ¬Tropic.Cmp q4 (Scale.v G) q5 q10) => q1 (@Iff.mpr _ _ (@Iff.refl _) q29) :);
                                                    have q31 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30) (Tropic.Step.cmp_z _ _ _ _ q7) :); have q33 := (fun (q28 : Tropic.Cmp q4 q23 q10 q6) =>
                                                    have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q13 0 q6 17 rfl rfl) _ _ (Tropic.spot_intro q4 q13 1 q5 17 rfl rfl) q7 (Tropic.Step.cmp_link _ _ _ _ q28 q31) _
                                                    (@Tropic.Mag.plus q4 q13 _ _ (@Tropic.Mag.weak q4 q13 _ _ q5 _ (Tropic.spot_intro q4 q13 1 q5 17 rfl rfl) q10 _ (Tropic.spot_intro q4 q13 2 q10 17 rfl rfl) (Classical.byContradiction q30)
                                                    (Tropic.Step.cmp_z _ _ _ _ q7) (@Tropic.Mag.rootMark q4 _)) _ (@Tropic.Mag.weak q4 q13 _ q23 q10 _ (Tropic.spot_intro q4 q13 2 q10 17 rfl rfl) q6 _
                                                    (Tropic.spot_intro q4 q13 0 q6 17 rfl rfl) q28 q31 (@Tropic.Mag.twoMark q4 _))) (@Tropic.checked q4 q13 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q32 :) :);
                                                    have q34 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q13 0 q6 17 rfl rfl) q33 :); have q38 := (fun (q22 : ¬Tropic.Cmp q4 q23 q10 q9) =>
                                                    have q27 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q13 3 q9 17 rfl rfl) q22 :); have q35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 3)) q27
                                                    (Tropic.Pack.spot (Nat.pow 17 0)) q34 :); have q36 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q10 _ q26) _ q35 :); (Tropic.Lin.finish q4 q13 false q10 false
                                                    (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.spot_intro q4 q13 2 q10 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                    (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                    (Nat.pow 17 2)) (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                    (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot
                                                    (Nat.pow 17 0)))) q36 0 (@Tropic.checked q4 q13 _ 17 rfl rfl) q31 :) :); have q39 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38) q31 :);
                                                    have q40 := (Tropic.Step.of_zero _ (Tropic.Op.sub q4 q2 q11) true (Tropic.Op.maxComp q4 (ieval a i) q11 q39) :); have q41 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _
                                                    (@Tropic.spot_intro q4 q13 6 _ 17 rfl rfl) q40 :); have q42 := (Tropic.Lin.plus _ _ _ _ _ q21 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))) q41 :); have q60 := (fun
                                                    (q57 : Tropic.Good q4 true true q9) => have q58 := (Tropic.Step.sign_zero _ q9 (Tropic.Op.maxX q4 (ieval a i) q11) q57 :); (Tropic.Step.cmp_link _ _ _ _
                                                    (Classical.byContradiction q38) q31 q58 :) :); have q62 := (fun (q8 : ¬Tropic.Promo q4 false q9 q6) => have q43 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                    (Tropic.spot_intro q4 q13 0 q6 17 rfl rfl) q8 :); have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 0)) q43 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 9))) q55 :);
                                                    (Tropic.Lin.finish q4 q13 true q9 true (Tropic.Pack.spot (Nat.pow 17 3)) (@Tropic.spot_intro q4 _ 3 q9 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))))
                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))) (Tropic.Pack.plus
                                                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))))
                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 9)) (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7)))))) (Tropic.Pack.swap
                                                    (Tropic.Pack.spot (Nat.pow 17 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 9))))) (Tropic.Lin.plus _ _ _ _ _ q42 _ q56) 0
                                                    (@Tropic.checked q4 q13 _ 17 rfl rfl) q60 :) :); have q63 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q62) :); have q64 := (Tropic.Mag.weak _ _ _ _ _ _
                                                    (Tropic.spot_intro q4 q13 1 q5 17 rfl rfl) _ _ (Tropic.spot_intro q4 q13 2 q10 17 rfl rfl) (Classical.byContradiction q30) (Tropic.Step.cmp_z _ _ _ _ q7) (Tropic.Mag.rootMark q4
                                                    (Scale.v G)) :); have q65 := (Tropic.Mag.plus _ _ _ _ q64 _ (@Tropic.Mag.plus q4 q13 _ _ (@Tropic.Mag.weak q4 q13 _ q23 q10 _ (Tropic.spot_intro q4 q13 2 q10 17 rfl rfl) q9 _
                                                    (Tropic.spot_intro q4 q13 3 q9 17 rfl rfl) (Classical.byContradiction q38) q31 (@Tropic.Mag.twoMark q4 _)) _ (@Tropic.Mag.weak q4 q13 _ q23 q9 _
                                                    (Tropic.spot_intro q4 q13 3 q9 17 rfl rfl) q6 _ (Tropic.spot_intro q4 q13 0 q6 17 rfl rfl) q63 q39 (@Tropic.Mag.twoMark q4 _))) :); have q67 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                    (Tropic.spot_intro q4 q13 0 q6 17 rfl rfl) _ _ (Tropic.spot_intro q4 q13 1 q5 17 rfl rfl) q7 (Tropic.Step.cmp_link _ q23 _ _ q63 q39) _ q65 q66 :); (Tropic.Mag.finish _ _ q67 :)
                                                  exact Classical.byContradiction q68)
  have l : hexpect (HDist.unif I) (fun i => max (a i) 0) =ₐ[G.v] (ravg f).val :=
    reval_approx _ (by exact fun I_1 => plot_fun fun J r x a_1 => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => max ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
      (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Plot.app (legal_ieval_const a J) ‹Plot x›)) (legal_auto 0 J))) k
  have l' : hexpect (HDist.unif J) (fun j => max (a (p j)) 0) =ₐ[G.v]
      (ravg fun j => f (p j)).val :=
    reval_approx _ (by exact fun I_1 => plot_fun fun J_1 r x a_1 => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => max ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
      (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_1) (Plot.app (legal_ieval_const a J_1) (Plot.app (legal_ieval_const p J_1) ‹Plot x›))) (legal_auto 0 J_1))) (fun j => k _)
  have : hexpect (HDist.unif I) (fun i => max (a i) 0) ≤
      2 * hexpect (HDist.unif J) (fun j => max (a (p j)) 0) := by
    have ni : Nonempty I := inferInstance
    have nj : Nonempty J := inferInstance
    (suffices q0 : ∀ {x21 : Type}, ∀ {x22 : Type}, ∀ (x23 : x22 → x21), (∀ (i : x21), ∃ j, x23 j = i) → (Nat.card x22 ≤ Nat.cast (nat_lit 2) * Nat.card x21) → (Nonempty x21) → (Nonempty x22) → ∀ (capture : Finite x21), ∀ (x29 : @Exists x21
       (fun (i : x21) => @Membership.mem x21 (Finset x21) _ (@Finset.univ x21 (@Fintype.ofFinite x21 (HFinset.univ._proof_1 ⟨⟨PUnit.unit, x21⟩, capture⟩))) i)), ∀ (x30 : x21 → ℝ), ∀ (x31 : Finite x22), ∀ (x32 : @Exists x22 (fun (i : x22) =>
       @Membership.mem x22 (Finset x22) _ (@Finset.univ x22 (@Fintype.ofFinite x22 (HFinset.univ._proof_1 ⟨⟨PUnit.unit, x22⟩, x31⟩))) i)), @LE.le ℝ _ (@FMeasure.eval x21 (@FProb.toFMeasure x21 (@FProb.uniform x21 (@Finset.univ x21
       (@Fintype.ofFinite x21 (HFinset.univ._proof_1 ⟨⟨PUnit.unit, x21⟩, capture⟩))) (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ =>
       Finset ρ.2) (⟨PUnit.unit, x21⟩) (@Finset.univ x21 (@Fintype.ofFinite x21 (HFinset.univ._proof_1 ⟨⟨PUnit.unit, x21⟩, capture⟩)))) x29)))) (fun i => max (x30 i) 0)) (@HMul.hMul ℝ ℝ ℝ _ (Nat.cast (nat_lit 2)) (@FMeasure.eval x22
       (@FProb.toFMeasure x22 (@FProb.uniform x22 (@Finset.univ x22 (@Fintype.ofFinite x22 (HFinset.univ._proof_1 ⟨⟨PUnit.unit, x22⟩, x31⟩))) (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ =>
       ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, x22⟩) (@Finset.univ x22 (@Fintype.ofFinite x22 (HFinset.univ._proof_1 ⟨⟨PUnit.unit, x22⟩, x31⟩)))) x32)))) (fun j => max (x30 (x23 j)) 0))) from
       (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2 qi3 qi4
        let q4 := GermKit.U.standard Type
        have q36 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        have q55 := @HDist.unif._proof_1 _ (@instHFiniteOfTestable _ qi1) qi3
        have q62 := @HFinset.univ._proof_2 _ (@instHFiniteOfTestable _ qi1)
        let q65 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I
        have q67 := @instHFiniteOfTestable _ qi1
        let q77 := fixed ℝ
        let q83 := Arr I q77
        have q89 := @HDist.unif._proof_1 _ (@instHFiniteOfTestable _ qi2) qi4
        have q94 := @HFinset.univ._proof_2 _ (@instHFiniteOfTestable _ qi2)
        let q97 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty J
        have q99 := @instHFiniteOfTestable _ qi2
        let q109 := HDist.measure (HDist.unif I)
        let q110 := opackOn (HFinset.pred (HMeasure.supp q109)) fun i => max (ieval a i) 0
        let q142 := hexpect (HDist.unif J) fun j => max (ieval a (ieval p j)) 0
        let q144 := HDist.measure (HDist.unif J)
        let q145 := opackOn (HFinset.pred (HMeasure.supp q144)) fun j => max (ieval a (ieval p j)) 0
        have q212 := fun (q1 : ShelfModel.Stage) => have q210 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q208 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 J q5) => have q7 := (Transfer.Prog.models_push _
          (fun ρ => Type) q4 _ J _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q2 q7 q3 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :);
          have q207 := (fun (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → q5 (q10.run i) → q2 (q10.run i)) (q12 : Rep q10.stage p q11) => have q29 := (fun (q13 : NSA.Obj.El I) (q14 : Reidx q10.stage) (q15 : (i : ShelfModel.Sample) → q2
          (q10.run (q14.run i))) (q16 : Rep q14.stage q13 q15) => have q27 := (fun (q17 : NSA.Obj.El J) (q18 : Reidx q14.stage) (q19 : (i : ShelfModel.Sample) → q5 (q10.run (q14.run (q18.run i)))) (q20 : Rep q18.stage q17 q19) =>
          have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q5 (q10.run (q14.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx (Rep.reidx q6 q10) q14) q18) :);
          have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q10.run (q14.run (q18.run i)))) q21 (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q14) q18) :); have q23 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.2 → ρ.2) (Arr J I) _ p _ (fun i => q11 (q14.run (q18.run i))) q22 (Rep.reidx (Rep.reidx q12 q14) q18) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ q17 _ q19 q23 q20 :);
          have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J I p q17) _ q24 :); (Transfer.tr_eq _ _ (ieval p q17) _ _ _ q25 (Rep.reidx q16 q18) :) :); (Transfer.tr_ex _ _ (fun j => ieval p j = q13) (fun i j => q11
          (q14.run i) j = q15 i) (Rep.reidx (Rep.reidx q6 q10) q14) q27 :) :); have q30 := (Transfer.tr_all _ _ (fun i => ∃ j, ieval p j = i) (fun i i_1 => ∃ j, q11 i j = i_1) (Rep.reidx q3 q10) q29 :); have q206 := (fun
          (q31 : Reidx q10.stage) (q32 : ∀ (i : ShelfModel.Sample) (i_1 : q2 (q10.run (q31.run i))), ∃ j, q11 (q31.run i) j = i_1) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q5 (q10.run (q31.run i)))
          (@Transfer.Prog.models_empty q31.stage) (Rep.reidx (Rep.reidx q6 q10) q31) :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 J) _ q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
          (hcard J) _ (fun i => Nat.card (q5 (q10.run (q31.run i)))) (@Transfer.Prog.models_empty q31.stage) q34 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2)
          (@Transfer.Prog.models_empty q31.stage) (@Transfer.tr_std q31.stage ℕ (Nat.cast 2)) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q10.run (q31.run i))) (@Transfer.Prog.models_empty q31.stage)
          (Rep.reidx (Rep.reidx q3 q10) q31) :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 I) _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard I) _ (fun i => Nat.card (q2 (q10.run
          (q31.run i)))) q37 q39 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 (hcard I)) _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (2 * hcard I) _ (fun i =>
          Nat.cast 2 * Nat.card (q2 (q10.run (q31.run i)))) q35 q41 :); have q43 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q42 :); have q205 := (fun (q44 : Reidx q31.stage) (q45 : ∀ (i : ShelfModel.Sample), Nat.card (q5
          (q10.run (q31.run (q44.run i)))) ≤ Nat.cast 2 * Nat.card (q2 (q10.run (q31.run (q44.run i))))) => have q46 := (Transfer.tr_nonempty _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q31) q44) :); have q204 := (fun
          (q47 : Reidx q44.stage) (q48 : ∀ (i : ShelfModel.Sample), Nonempty (q2 (q10.run (q31.run (q44.run (q47.run i)))))) => have q202 := (fun (q49 : Reidx q47.stage) (q50 : ∀ (i : ShelfModel.Sample), Nonempty (q5 (q10.run (q31.run
          (q44.run (q47.run (q49.run i))))))) => have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q10.run (q31.run (q44.run (q47.run (q49.run i)))))) (@Transfer.Prog.models_empty q49.stage)
          (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q31) q44) q47) q49) :); have q52 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q51 :); have q167 := (Rep.reidx
          (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p q11 q12 q31) q44) q47) q49 :); have q200 := (fun (q53 : Reidx q49.stage) (q54 : ∀ (i : ShelfModel.Sample), Finite (q2 (q10.run (q31.run (q44.run (q47.run (q49.run
          (q53.run i)))))))) => have q71 := (fun (q56 : NSA.Obj.El I) (q57 : Reidx q53.stage) (q58 : (i : ShelfModel.Sample) → q2 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q57.run i)))))))) (q59 : Rep q57.stage q56 q58) =>
          have q60 := (Rep.reidx (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q31) q44) q47) q49) q53) q57 :); have q61 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q4 _ I _ (fun i => q2 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q57.run i)))))))) (@Transfer.Prog.models_empty q57.stage) q60 :); have q64 := (fun (q63 : ShelfModel.Sample) => q54 (q57.run q63) :);
          have q66 := (@Transfer.Prog.models_assumeProof q57.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _ q65 (@instHFiniteOfTestable _ qi1) (fun i => ⟨PUnit.unit, q2 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run
          (q57.run i)))))))⟩) q64 q61 :); have q68 := (@Transfer.Prog.models_push q57.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset I) q65 (HFinset.univ I) (fun i => ⟨PUnit.unit, q2 (q10.run (q31.run (q44.run (q47.run
          (q49.run (q53.run (q57.run i)))))))⟩) (fun (i : ShelfModel.Sample) => @Finset.univ (q2 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q57.run i)))))))) (Fintype.ofFinite (q2 (q10.run (q31.run (q44.run (q47.run (q49.run
          (q53.run (q57.run i)))))))))) q61 (Transfer.Prog.rep_read _ _ _ _ _ q62 _ q66) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ q56 _ q58 q68 q59 :); (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.2 ∈ ρ.1.2) _ _ q69 :) :); have q72 := (@Transfer.tr_ex q53.stage I (fun i => q2 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run i))))))) (fun i => i ∈ HFinset.univ I) (fun (i : ShelfModel.Sample) => fun (x66 : q2 (q10.run
          (q31.run (q44.run (q47.run (q49.run (q53.run i))))))) => @Membership.mem (q2 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run i))))))) (Finset (q2 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run i)))))))) _
          (@Finset.univ (q2 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run i))))))) (Fintype.ofFinite (q2 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run i))))))))) x66) (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _
          (@Rep.reidx _ q4 _ I _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q31) q44) q47) q49) q53) q71 :); have q84 := (Rep.reidx (@Rep.reidx _ q4 _ J _ (@Rep.reidx _ q4 _ J _ (@Rep.reidx _ q4 _ J _ (Rep.reidx
          (Rep.reidx q6 q10) q31) q44) q47) q49) q53 :); have q198 := (fun (q73 : Reidx q53.stage) (q74 : ∀ (i : ShelfModel.Sample), @Exists (q2 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run i)))))))) (fun (x68 : q2
          (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run i)))))))) => @Membership.mem (q2 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run i)))))))) (Finset (q2 (q10.run (q31.run (q44.run (q47.run (q49.run
          (q53.run (q73.run i))))))))) _ (@Finset.univ (q2 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run i)))))))) (Fintype.ofFinite (q2 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run i)))))))))) x68)) =>
          have q75 := (Rep.reidx (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q31) q44) q47) q49) q53) q73 :); have q76 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q4 _ I _ (fun i => q2 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run i)))))))) (@Transfer.Prog.models_empty q73.stage) q75 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q77 _ (fun i =>
          ℝ) q76 (@Transfer.tr_std q73.stage Type ℝ) :); have q79 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q78 :); have q197 := (fun (q80 : Reidx q73.stage) (q81 : (i : ShelfModel.Sample) → q2 (q10.run (q31.run (q44.run
          (q47.run (q49.run (q53.run (q73.run (q80.run i)))))))) → ℝ) (q82 : Rep q80.stage a q81) => have q85 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q5 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run
          (q73.run (q80.run i))))))))) (@Transfer.Prog.models_empty q80.stage) (Rep.reidx (Rep.reidx q84 q73) q80) :); have q86 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q85 :); have q168 := (Rep.reidx (Rep.reidx
          (Rep.reidx q167 q53) q73) q80 :); have q195 := (fun (q87 : Reidx q80.stage) (q88 : ∀ (i : ShelfModel.Sample), Finite (q5 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run i))))))))))) =>
          have q104 := (fun (q90 : NSA.Obj.El J) (q91 : Reidx q87.stage) (q92 : (i : ShelfModel.Sample) → q5 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q91.run i)))))))))))
          (q93 : Rep q91.stage q90 q92) => have q96 := (fun (q95 : ShelfModel.Sample) => q88 (q91.run q95) :); have q98 := (@Transfer.Prog.models_assumeProof q91.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _ q97
          (@instHFiniteOfTestable _ qi2) (fun i => ⟨PUnit.unit, q5 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q91.run i))))))))))⟩) q96 (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ J _ _
          (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ J _ (@Rep.reidx _ q4 _ J _ (Rep.reidx (Rep.reidx q84 q73) q80) q87) q91)) :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q5 (q10.run (q31.run
          (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q91.run i))))))))))) (@Transfer.Prog.models_empty q91.stage) (@Rep.reidx _ q4 _ J _ (@Rep.reidx _ q4 _ J _ (Rep.reidx (Rep.reidx q84 q73) q80) q87) q91) :);
          have q101 := (@Transfer.Prog.models_push q91.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset J) q97 (HFinset.univ J) (fun i => ⟨PUnit.unit, q5 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run
          (q87.run (q91.run i))))))))))⟩) (fun (i : ShelfModel.Sample) => @Finset.univ (q5 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q91.run i))))))))))) (Fintype.ofFinite (q5 (q10.run (q31.run
          (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q91.run i))))))))))))) q100 (Transfer.Prog.rep_read _ _ _ _ _ q94 _ q98) :); have q102 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) J _ q90 _ q92 q101 q93 :);
          (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q102 :) :); have q105 := (@Transfer.tr_ex q87.stage J (fun i => q5 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run i)))))))))) (fun i =>
          i ∈ HFinset.univ J) (fun (i : ShelfModel.Sample) => fun (x88 : q5 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run i)))))))))) => @Membership.mem (q5 (q10.run (q31.run (q44.run (q47.run (q49.run
          (q53.run (q73.run (q80.run (q87.run i)))))))))) (Finset (q5 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run i))))))))))) _ (@Finset.univ (q5 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run
          (q73.run (q80.run (q87.run i)))))))))) (Fintype.ofFinite (q5 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run i)))))))))))) x88) (@Rep.reidx _ q4 _ J _ (Rep.reidx
          (Rep.reidx q84 q73) q80) q87) q104 :); have q193 : (∀ (q106 : Reidx q87.stage), (∀ (i : ShelfModel.Sample), @Exists (q5 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run i))))))))))) (fun
                                                   (x90 : q5 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run i))))))))))) => @Membership.mem (q5 (q10.run (q31.run (q44.run (q47.run (q49.run
                                                   (q53.run (q73.run (q80.run (q87.run (q106.run i))))))))))) (Finset (q5 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run i)))))))))))) _
                                                   (@Finset.univ (q5 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run i))))))))))) (Fintype.ofFinite (q5 (q10.run (q31.run (q44.run (q47.run (q49.run
                                                   (q53.run (q73.run (q80.run (q87.run (q106.run i))))))))))))) x90)) → Transfer.Need q106.stage ShelfModel.Stage.first (Transfer.Prog.readProp ((_ : (_ : Unit) × ℝ) × ℝ) (fun ρ =>
                                                   ρ.fst.snd ≤ ρ.snd) (Transfer.Prog.push ((_ : Unit) × ℝ) (fun ρ => ℝ) q77 (Transfer.Prog.push Unit (fun ρ => ℝ) q77 Transfer.Prog.empty (hexpect (HDist.unif I) fun i => max (ieval a i) 0))
                                                   (2 * q142)))) := (fun (q106 : Reidx q87.stage) (q107 : ∀ (i : ShelfModel.Sample), @Exists (q5 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run
          (q106.run i))))))))))) (fun (x90 : q5 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run i))))))))))) => @Membership.mem (q5 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run
          (q80.run (q87.run (q106.run i))))))))))) (Finset (q5 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run i)))))))))))) _ (@Finset.univ (q5 (q10.run (q31.run (q44.run (q47.run (q49.run
          (q53.run (q73.run (q80.run (q87.run (q106.run i))))))))))) (Fintype.ofFinite (q5 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run i))))))))))))) x90)) => let q108 := (q106.stage :);
          have q111 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run i))))))))))) (@Transfer.Prog.models_empty q108)
          (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ q75 q80) q87) q106) :); have q113 := (fun (q112 : ShelfModel.Sample) => q74 (q80.run (q87.run (q106.run q112))) :); have q116 := (fun
          (q114 : ShelfModel.Sample) => q54 (q73.run (q80.run (q87.run (q106.run q114)))) :); have q117 := (@Transfer.Prog.models_assumeProof q108 ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _ q65 q67 (fun i => ⟨PUnit.unit, q2 (q10.run
          (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run i))))))))))⟩) q116 q111 :); have q118 := (@Transfer.Prog.models_push q108 ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset I) q65
          (HFinset.univ I) (fun i => ⟨PUnit.unit, q2 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run i))))))))))⟩) (fun (i : ShelfModel.Sample) => @Finset.univ (q2 (q10.run (q31.run (q44.run
          (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run i))))))))))) (Fintype.ofFinite (q2 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run i))))))))))))) q111
          (Transfer.Prog.rep_read _ _ _ _ _ q62 _ q117) :); have q119 := (@Transfer.Prog.models_assumeProof q108 ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (∃ i, i ∈ HFinset.univ I) (Transfer.Prog.push
          ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset I) q65 (HFinset.univ I)) q55 (fun (i : ShelfModel.Sample) => @Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, q2 (q10.run (q31.run (q44.run (q47.run
          (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run i))))))))))⟩) (@Finset.univ (q2 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run i))))))))))) (Fintype.ofFinite (q2 (q10.run (q31.run
          (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run i)))))))))))))) q113 q118 :); have q120 := (Transfer.Prog.rep_read _ _ _ _ _ (HDist.uniform._proof_2 _ q55) _ q119 :);
          have q121 := (@Transfer.Prog.models_push q108 ((_ : PUnit.{1}) × Type) (fun ρ => FProb ρ.2) (HDist I) q65 (HDist.unif I) (fun i => ⟨PUnit.unit, q2 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run
          (q106.run i))))))))))⟩) (fun (i : ShelfModel.Sample) => @FProb.uniform (q2 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run i))))))))))) (@Finset.univ (q2 (q10.run (q31.run (q44.run
          (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run i))))))))))) (Fintype.ofFinite (q2 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run i))))))))))))) (@HDist.uniform._proof_1
          (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, q2 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run
          (q87.run (q106.run i))))))))))⟩) (@Finset.univ (q2 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run i))))))))))) (Fintype.ofFinite (q2 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run
          (q73.run (q80.run (q87.run (q106.run i)))))))))))))) (q74 (q80.run (q87.run (q106.run i))))))) q111 q120 :); have q122 := (Transfer.Prog.rep_read _ _ _ _ _ (@HDist.measure._proof_1 I (HDist.unif I)) _ q121 :);
          have q123 := (@Transfer.Prog.models_push q108 ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2) (HMeasure I) q65 q109 (fun i => ⟨PUnit.unit, q2 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run
          (q106.run i))))))))))⟩) (fun (i : ShelfModel.Sample) => @FProb.toFMeasure (q2 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run i))))))))))) (@FProb.uniform (q2 (q10.run (q31.run (q44.run
          (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run i))))))))))) (@Finset.univ (q2 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run i))))))))))) (Fintype.ofFinite (q2 (q10.run
          (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run i))))))))))))) (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk
          ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, q2 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run i))))))))))⟩) (@Finset.univ (q2 (q10.run (q31.run (q44.run (q47.run
          (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run i))))))))))) (Fintype.ofFinite (q2 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run i)))))))))))))) (q74 (q80.run (q87.run
          (q106.run i)))))))) q111 q122 :); have q137 := (fun (q124 : NSA.Obj.El I) (q125 : Reidx q108) (q126 : (i : ShelfModel.Sample) → q2 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run
          (q125.run i)))))))))))) (q127 : Rep q125.stage q124 q126) => have q128 := (@instMaxHy._proof_1 ℝ Real.instMax (ieval a q124) 0 :); have q129 := (Rep.reidx (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _
          (@Rep.reidx _ q4 _ I _ q75 q80) q87) q106) q125 :); have q130 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run
          (q125.run i)))))))))))) (@Transfer.Prog.models_empty q125.stage) q129 :); have q131 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q77 _ (fun i => ℝ) q130 (@Transfer.tr_std q125.stage Type ℝ) :);
          have q132 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q83 _ a _ (fun i => q81 (q87.run (q106.run (q125.run i)))) q131 (@Rep.reidx q108 q83 _ a _ (@Rep.reidx _ q83 _ a _ (@Rep.reidx _ q83 _ a q81 q82 q87) q106) q125) :);
          have q133 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q124 _ q126 q132 q127 :); have q134 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q77 a q124) _ q133 :); have q135 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) q77 _ (ieval a q124) _ (fun i => q81 (q87.run (q106.run (q125.run i))) (q126 i)) (@Transfer.Prog.models_empty q125.stage) q134 :); have q136 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q77 _ 0 _ (fun i => 0) q135
          (@Transfer.tr_std q125.stage ℝ 0) :); (Transfer.Prog.rep_read _ _ _ _ _ q128 _ q136 :) :); have q138 := (opackOn_rep _ _ (fun i => max (ieval a i) 0) _ _ (fun i i_1 => max (q81 (q87.run (q106.run i)) i_1) 0) (@Rep.reidx _ q4 _ I _
          (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ q75 q80) q87) q106) (@Transfer.tr_std q108 Type ℝ) q137 (HFinset.pred (HMeasure.supp q109)) :); have q139 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q83 _ q110 _
          (fun i i_1 => max (q81 (q87.run (q106.run i)) i_1) 0) q123 q138 :); have q140 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.eval._proof_1 I q109 q110) _ q139 :); have q141 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q77 _
          (hexpect (HDist.unif I) fun i => max (ieval a i) 0) _ (fun (i : ShelfModel.Sample) => @FMeasure.eval (q2 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run i))))))))))) (@FProb.toFMeasure
          (q2 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run i))))))))))) (@FProb.uniform (q2 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run
          (q106.run i))))))))))) (@Finset.univ (q2 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run i))))))))))) (Fintype.ofFinite (q2 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run
          (q80.run (q87.run (q106.run i))))))))))))) (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, q2
          (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run i))))))))))⟩) (@Finset.univ (q2 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run i)))))))))))
          (Fintype.ofFinite (q2 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run i)))))))))))))) (q74 (q80.run (q87.run (q106.run i)))))))) (fun i_1 => max (q81 (q87.run (q106.run i)) i_1) 0))
          (@Transfer.Prog.models_empty q108) q140 :); have q143 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q77 _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q108) (@Transfer.tr_std q108 ℝ (Nat.cast 2)) :); have q147 := (fun
          (q146 : ShelfModel.Sample) => q88 (q106.run q146) :); have q148 := (@Transfer.Prog.models_assumeProof q108 ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _ q97 q99 (fun i => ⟨PUnit.unit, q5 (q10.run (q31.run (q44.run (q47.run
          (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run i))))))))))⟩) q147 (@Transfer.Prog.models_push q108 (PUnit.{1}) _ q4 _ J _ _ (@Transfer.Prog.models_empty q108) (@Rep.reidx _ q4 _ J _ (@Rep.reidx _ q4 _ J _ (Rep.reidx
          (Rep.reidx q84 q73) q80) q87) q106)) :); have q149 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q5 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run i)))))))))))
          (@Transfer.Prog.models_empty q108) (@Rep.reidx _ q4 _ J _ (@Rep.reidx _ q4 _ J _ (Rep.reidx (Rep.reidx q84 q73) q80) q87) q106) :); have q150 := (@Transfer.Prog.models_push q108 ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2)
          (HFinset J) q97 (HFinset.univ J) (fun i => ⟨PUnit.unit, q5 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run i))))))))))⟩) (fun (i : ShelfModel.Sample) => @Finset.univ (q5 (q10.run (q31.run
          (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run i))))))))))) (Fintype.ofFinite (q5 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run i))))))))))))) q149
          (Transfer.Prog.rep_read _ _ _ _ _ q94 _ q148) :); have q151 := (@Transfer.Prog.models_assumeProof q108 ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (∃ i, i ∈ HFinset.univ J) (Transfer.Prog.push
          ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset J) q97 (HFinset.univ J)) q89 (fun (i : ShelfModel.Sample) => @Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, q5 (q10.run (q31.run (q44.run (q47.run
          (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run i))))))))))⟩) (@Finset.univ (q5 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run i))))))))))) (Fintype.ofFinite (q5 (q10.run (q31.run
          (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run i)))))))))))))) q107 q150 :); have q152 := (Transfer.Prog.rep_read _ _ _ _ _ (HDist.uniform._proof_2 _ q89) _ q151 :);
          have q153 := (@Transfer.Prog.models_push q108 ((_ : PUnit.{1}) × Type) (fun ρ => FProb ρ.2) (HDist J) q97 (HDist.unif J) (fun i => ⟨PUnit.unit, q5 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run
          (q106.run i))))))))))⟩) (fun (i : ShelfModel.Sample) => @FProb.uniform (q5 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run i))))))))))) (@Finset.univ (q5 (q10.run (q31.run (q44.run
          (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run i))))))))))) (Fintype.ofFinite (q5 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run i))))))))))))) (@HDist.uniform._proof_1
          (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, q5 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run
          (q87.run (q106.run i))))))))))⟩) (@Finset.univ (q5 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run i))))))))))) (Fintype.ofFinite (q5 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run
          (q73.run (q80.run (q87.run (q106.run i)))))))))))))) (q107 i)))) q149 q152 :); have q154 := (Transfer.Prog.rep_read _ _ _ _ _ (@HDist.measure._proof_1 J (HDist.unif J)) _ q153 :); have q155 := (@Transfer.Prog.models_push q108
          ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2) (HMeasure J) q97 q144 (fun i => ⟨PUnit.unit, q5 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run i))))))))))⟩) (fun
          (i : ShelfModel.Sample) => @FProb.toFMeasure (q5 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run i))))))))))) (@FProb.uniform (q5 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run
          (q73.run (q80.run (q87.run (q106.run i))))))))))) (@Finset.univ (q5 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run i))))))))))) (Fintype.ofFinite (q5 (q10.run (q31.run (q44.run (q47.run
          (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run i))))))))))))) (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ =>
          Finset ρ.2) (⟨PUnit.unit, q5 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run i))))))))))⟩) (@Finset.univ (q5 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run
          (q87.run (q106.run i))))))))))) (Fintype.ofFinite (q5 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run i)))))))))))))) (q107 i))))) q149 q154 :); have q177 := (fun (q156 : NSA.Obj.El J)
          (q157 : Reidx q108) (q158 : (i : ShelfModel.Sample) → q5 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run (q157.run i)))))))))))) (q159 : Rep q157.stage q156 q158) =>
          have q160 := (@instMaxHy._proof_1 ℝ Real.instMax (ieval a (ieval p q156)) 0 :); have q161 := (Rep.reidx (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ q75 q80) q87) q106) q157 :);
          have q162 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run (q157.run i))))))))))))
          (@Transfer.Prog.models_empty q157.stage) q161 :); have q163 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q77 _ (fun i => ℝ) q162 (@Transfer.tr_std q157.stage Type ℝ) :); have q164 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.2 → ρ.2) q83 _ a _ (fun i => q81 (q87.run (q106.run (q157.run i)))) q163 (@Rep.reidx q108 q83 _ a _ (@Rep.reidx _ q83 _ a _ (@Rep.reidx _ q83 _ a q81 q82 q87) q106) q157) :); have q165 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q4 _ J _ (fun i => q5 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run (q157.run i)))))))))))) (@Transfer.Prog.models_empty q157.stage) (@Rep.reidx q108 q4 _ J _
          (@Rep.reidx _ q4 _ J _ (@Rep.reidx _ q4 _ J _ (Rep.reidx (Rep.reidx q84 q73) q80) q87) q106) q157) :); have q166 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q10.run (q31.run (q44.run (q47.run (q49.run
          (q53.run (q73.run (q80.run (q87.run (q106.run (q157.run i)))))))))))) q165 q161 :); have q169 := (Rep.reidx (Rep.reidx (Rep.reidx q168 q87) q106) q157 :); have q170 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2)
          (Arr J I) _ p _ (fun i => q11 (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run (q157.run i))))))))))) q166 q169 :); have q171 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.1.2) J _ q156 _ q158 q170 q159 :); have q172 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J I p q156) _ q171 :); have q173 := (@Transfer.Prog.models_push q157.stage
          ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) I (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q83 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
          Type) q4 q65 q77) a) (ieval p q156) (fun i => ⟨⟨⟨PUnit.unit, q2 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run (q157.run i)))))))))))⟩, ℝ⟩, q81 (q87.run (q106.run (q157.run i)))⟩)
          (fun i => q11 (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run (q157.run i)))))))))) (q158 i)) q164 q172 :); have q174 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q77 a
          (ieval p q156)) _ q173 :); have q175 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q77 _ (ieval a (ieval p q156)) _ (fun i => q81 (q87.run (q106.run (q157.run i))) (q11 (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run
          (q87.run (q106.run (q157.run i)))))))))) (q158 i))) (@Transfer.Prog.models_empty q157.stage) q174 :); have q176 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q77 _ 0 _ (fun i => 0) q175 (@Transfer.tr_std q157.stage ℝ 0) :);
          (Transfer.Prog.rep_read _ _ _ _ _ q160 _ q176 :) :); have q178 := (opackOn_rep _ _ (fun j => max (ieval a (ieval p j)) 0) _ _ (fun i j => max (q81 (q87.run (q106.run i)) (q11 (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run
          (q80.run (q87.run (q106.run i))))))))) j)) 0) (@Rep.reidx _ q4 _ J _ (@Rep.reidx _ q4 _ J _ (Rep.reidx (Rep.reidx q84 q73) q80) q87) q106) (@Transfer.tr_std q108 Type ℝ) q177 (HFinset.pred (HMeasure.supp q144)) :);
          have q179 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr J q77) _ q145 _ (fun i j => max (q81 (q87.run (q106.run i)) (q11 (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run
          (q106.run i))))))))) j)) 0) q155 q178 :); have q180 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.eval._proof_1 J q144 q145) _ q179 :); have q181 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q77 _ q142 _ (fun
          (i : ShelfModel.Sample) => @FMeasure.eval (q5 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run i))))))))))) (@FProb.toFMeasure (q5 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run
          (q73.run (q80.run (q87.run (q106.run i))))))))))) (@FProb.uniform (q5 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run i))))))))))) (@Finset.univ (q5 (q10.run (q31.run (q44.run (q47.run
          (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run i))))))))))) (Fintype.ofFinite (q5 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run i))))))))))))) (@HDist.uniform._proof_1
          (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, q5 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run
          (q87.run (q106.run i))))))))))⟩) (@Finset.univ (q5 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run i))))))))))) (Fintype.ofFinite (q5 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run
          (q73.run (q80.run (q87.run (q106.run i)))))))))))))) (q107 i))))) (fun j => max (q81 (q87.run (q106.run i)) (q11 (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run i))))))))) j)) 0)) q143 q180 :);
          have q182 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul 2 q142) _ q181 :); have q183 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q77 _ (2 * q142) _ (fun (i : ShelfModel.Sample) => @HMul.hMul ℝ ℝ ℝ _
          (Nat.cast 2) (@FMeasure.eval (q5 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run i))))))))))) (@FProb.toFMeasure (q5 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run
          (q80.run (q87.run (q106.run i))))))))))) (@FProb.uniform (q5 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run i))))))))))) (@Finset.univ (q5 (q10.run (q31.run (q44.run (q47.run (q49.run
          (q53.run (q73.run (q80.run (q87.run (q106.run i))))))))))) (Fintype.ofFinite (q5 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run i))))))))))))) (@HDist.uniform._proof_1 (@Subtype.mk
          ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, q5 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run
          (q106.run i))))))))))⟩) (@Finset.univ (q5 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run i))))))))))) (Fintype.ofFinite (q5 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run
          (q80.run (q87.run (q106.run i)))))))))))))) (q107 i))))) (fun j => max (q81 (q87.run (q106.run i)) (q11 (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run i))))))))) j)) 0))) q141 q182 :);
          have q184 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q183 :); have q191 : (∀ (q185 : ShelfModel.Sample), @LE.le ℝ _ (@FMeasure.eval (q2 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run
                                                                                          (q87.run (q106.run q185))))))))))) (@FProb.toFMeasure (q2 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run
                                                                                          (q106.run q185))))))))))) (@FProb.uniform (q2 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run
                                                                                          (q106.run q185))))))))))) (@Finset.univ (q2 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run q185)))))))))))
                                                                                          (Fintype.ofFinite (q2 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run q185)))))))))))))
                                                                                          (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type)
                                                                                          (fun ρ => Finset ρ.2) (⟨PUnit.unit, q2 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run q185))))))))))⟩)
                                                                                          (@Finset.univ (q2 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run q185))))))))))) (Fintype.ofFinite (q2
                                                                                          (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run q185)))))))))))))) (q74 (q80.run (q87.run
                                                                                          (q106.run q185)))))))) (fun i => max (q81 (q87.run (q106.run q185)) i) 0)) (@HMul.hMul ℝ ℝ ℝ _ (Nat.cast 2) (@FMeasure.eval (q5 (q10.run (q31.run
                                                                                          (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run q185))))))))))) (@FProb.toFMeasure (q5 (q10.run (q31.run (q44.run (q47.run
                                                                                          (q49.run (q53.run (q73.run (q80.run (q87.run (q106.run q185))))))))))) (@FProb.uniform (q5 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run
                                                                                          (q73.run (q80.run (q87.run (q106.run q185))))))))))) (@Finset.univ (q5 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run
                                                                                          (q87.run (q106.run q185))))))))))) (Fintype.ofFinite (q5 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run
                                                                                          (q106.run q185))))))))))))) (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk
                                                                                          ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, q5 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run
                                                                                          (q106.run q185))))))))))⟩) (@Finset.univ (q5 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run
                                                                                          (q106.run q185))))))))))) (Fintype.ofFinite (q5 (q10.run (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run (q80.run (q87.run
                                                                                          (q106.run q185)))))))))))))) (q107 q185))))) (fun j => max (q81 (q87.run (q106.run q185)) (q11 (q31.run (q44.run (q47.run (q49.run (q53.run (q73.run
                                                                                          (q80.run (q87.run (q106.run q185))))))))) j)) 0)))) := (fun (q185 : ShelfModel.Sample) => let q186 := (q80.run (q87.run (q106.run q185)) :);
          let q187 := (q53.run (q73.run q186) :); let q188 := (q49.run q187 :); let q189 := (q47.run q188 :); (q0 _ (q32 (q44.run q189)) (q45 q189) (q48 q188) (q50 q187) (q54 (q73.run q186)) (q74 q186) (q81 (q87.run (q106.run q185))) (q88
          (q106.run q185)) (q107 q185) :) :); (Transfer.doneBase q108 _ (Transfer.finish _ _ q184 q191) :) :); (Transfer.dischargeProof _ _ _ (id q89) _ q105 q193 :) :); (Transfer.dischargeProof _ _ _ (id (@instHFiniteOfTestable _ qi2)) _
          (Transfer.tr_fact (IsHFinite J) _ q86) q195 :) :); (Transfer.discharge _ _ q83 _ _ q79 q197 :) :); (Transfer.dischargeProof _ _ _ (id q55) _ q72 q198 :) :); (Transfer.dischargeProof _ _ _ (id (@instHFiniteOfTestable _ qi1)) _
          (Transfer.tr_fact (IsHFinite I) _ q52) q200 :) :); (Transfer.dischargeProof _ _ _ nj _ (@Transfer.tr_nonempty _ J _ (@Rep.reidx _ q4 _ J _ (@Rep.reidx _ q4 _ J _ (Rep.reidx (Rep.reidx q6 q10) q31) q44) q47)) q202 :) :);
          (Transfer.dischargeProof _ _ _ ni _ q46 q204 :) :); (Transfer.dischargeProof _ _ _ r _ q43 q205 :) :); (Transfer.dischargeProof _ _ _ hp _ q30 q206 :) :); (Transfer.discharge _ _ (Arr J I) _ _ q9 q207 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q208 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q210 :)
        exact Transfer.doneClose _ _ q212); rename_i qc3 qc2 qc1 qc0; clear I J qc3 qc2 qc1 qc0 avg_lift p hp r f lf nn a h k l l' ni nj; intro I J p hp r ni nj capture capture a capture capture)
    let := Fintype.ofFinite I
    let := Fintype.ofFinite J
    rw [FProb.eval_uniform,FProb.eval_uniform]
    simp only [Finset.card_univ]
    simp only [Nat.card_eq_fintype_card] at r
    norm_num at r ⊢
    choose q g using hp
    let e : I ↪ J := ⟨q,(show Function.LeftInverse p q from g).injective⟩
    have u := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (Finset.univ.map e))
      (f := fun j => max (a (p j)) 0) (fun _ _ _ => le_max_right ..)
    simp [e,g] at u
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), mul_right_comm,
      mul_comm _ (∑ j, max (a (p j)) 0)]
    exact mul_le_mul u (by exact_mod_cast r) (by positivity) (by positivity)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4
   have q2 := @instHFiniteOfTestable _ qi1
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q4 := @instHFiniteOfTestable _ qi2
   let q5 := ravg fun j => f (ieval p j)
   let q6 := 2 * q5
   have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q9 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
   let q10 := Scale.R.val (ravg f)
   let q11 := @Tropic.Op.sub q9 q10 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) (Scale.R.val q5))
   let q12 := hexpect (HDist.unif J) fun j => max (ieval a (ieval p j)) 0
   let q13 := q12 - Scale.R.val q5
   let q14 := Tropic.Step.one q9
   let q15 := 2 * q12
   let q16 := hexpect (HDist.unif I) fun i => max (ieval a i) 0
   let q17 := Tropic.Op.sub q9 q16 q15
   let q18 := q16 - q10
   let q19 := @Tropic.Basis.mk q9 (nat_lit 27) (@Tropic.fork q9 (nat_lit 4) (@Tropic.fork q9 (nat_lit 1) (Tropic.fork q9 0 (fun h => q13) fun h => q14) (@Tropic.fork q9 (nat_lit 2) (fun h => q11) (@Tropic.fork q9 (nat_lit 3) (fun
     (x36 : ℕ) => @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) (Scale.R.val q5)) (fun h => Scale.R.val q5)))) (Tropic.fork q9 7 (Tropic.fork q9 5 (fun h => q10) (Tropic.fork q9 6
     (fun h => q15) fun h => q12)) (Tropic.fork q9 8 (fun h => q17) (Tropic.fork q9 9 (fun h => q16) fun h => q18))))
   have q20 := Tropic.Op.scaleMul q9 2 q12 q15 1 2 rfl (Tropic.Op.castRow q9 2)
   have q21 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q9 q19 6 q15 27 rfl rfl) _ _ (Tropic.spot_intro q9 q19 7 q12 27 rfl rfl) _ _ q20
   have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 _ _ (@Tropic.Lin.radd q9 _ q11 _ (@Tropic.spot_intro q9 _ 2 q11 27 rfl rfl) _ _ (@Tropic.spot_intro q9 _ 3 _ 27 rfl rfl) q10 _ (@Tropic.spot_intro q9 _ 5 q10 27 rfl rfl)
     (@Tropic.Op.subRow q9 q10 _))) _ (Tropic.Lin.rzNeg _ _ _ q21)
   have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale q9 _ _ _ (@Tropic.spot_intro q9 _ 3 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q9 _ 4 _ 27 rfl rfl) 1 2 (@Tropic.Op.scaleMul q9 _ _ _ 1 2 rfl (@Tropic.Op.castRow q9 2))) _ q22
   have q24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q19 8 q17 27 rfl rfl) _ _ (Tropic.spot_intro q9 q19 6 q15 27 rfl rfl) _ _ (Tropic.spot_intro q9 q19 9 q16 27 rfl rfl) (Tropic.Op.subRow q9 q16 q15)
   have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q19 _ (@Tropic.Lin.radd q9 q19 q18 _ (@Tropic.spot_intro q9 q19 10 q18 27 rfl rfl) q10 _ (@Tropic.spot_intro q9 q19 5 q10 27 rfl rfl) q16 _
     (Tropic.spot_intro q9 q19 9 q16 27 rfl rfl) (@Tropic.Op.subRow q9 q16 q10))) _ (@Tropic.Lin.rzTimes q9 q19 _ (@Tropic.Lin.radd q9 q19 q13 _ (@Tropic.spot_intro q9 q19 0 q13 27 rfl rfl) _ _
     (@Tropic.spot_intro q9 q19 4 _ 27 rfl rfl) q12 _ (Tropic.spot_intro q9 q19 7 q12 27 rfl rfl) (@Tropic.Op.subRow q9 q12 _)) 2)
   have q26 := Tropic.Lin.rzPlus _ _ _ q23 _ (Tropic.Lin.rzPlus _ _ _ q24 _ q25)
   have q27 := @Iff.mp _ (Tropic.Good q9 true true q17) (Tropic.Op.leSub q9 q16 q15) this
   have q28 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q9 q19 8 q17 27 rfl rfl) q27
   have q29 := Tropic.Lin.plus q9 q19 true q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 4)) 2)))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 7)) 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8))
     (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot (Nat.pow 27 5)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 7)))) 2)))) (Tropic.Lin.ofZero _ _ true q11 _ q26) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))) q28
   let q32 := Scale.R.val q6
   let q35 := Tropic.Step.two q9
   have q45 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v G) q14 q13) (@Iff.refl _) l'
   have q48 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v G) q14 q18) (@Iff.refl _) l
   have q49 := Tropic.checked q9 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))))) 27 rfl rfl
   have q63 := Tropic.checked q9 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))))) 27 rfl rfl
   have q65 := fun (q1 : ¬ravg f ≤ q6) => have q34 := (fun (q31 : Tropic.Good q9 false false q11) => have q33 := (@Iff.mpr (q10 ≤ q32) (Tropic.Good q9 true true q11) (@Tropic.Op.leSub q9 q10 _) (Tropic.Step.of_zero _ _ true q31) :); (q1
     (Iff.mpr (@RTrop.le G (ravg f) q6) q33) :) :); have q41 := (fun (q38 : q10 = q32) => have q39 := (@Iff.mp (q10 = q32) (Tropic.Good q9 false false q11) (@Tropic.Op.eqSub q9 q10 _) q38 :); have q40 := (@Iff.mpr (q10 ≤ q32)
     (Tropic.Good q9 true true q11) (@Tropic.Op.leSub q9 q10 _) (Tropic.Step.of_zero _ _ true q39) :); (q1 (Iff.mpr (@RTrop.le G (ravg f) q6) q40) :) :); have q42 := (Tropic.Op.impApp _ _ (@Scale.R.gap G (ravg f) q6) (Iff.mpr
     (@Iff.refl _) q41) :); have q44 := (fun (q37 : ¬Tropic.Cmp q9 (Scale.v G) q14 q11) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 (q10 - q32)) (@Iff.refl _) q42 (@Iff.mpr _ _ (@Iff.refl _) q37) :); have q46 := (Tropic.Mag.weak q9 q19 (Scale.v G)
     (Scale.v G) q14 (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.spot_intro q9 q19 1 q14 27 rfl rfl) q11 (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.spot_intro q9 q19 2 q11 27 rfl rfl) (Classical.byContradiction q44)
     (Tropic.Step.cmp_z _ _ _ _ q45) (Tropic.Mag.rootMark q9 (Scale.v G)) :); have q51 := (fun (q30 : Tropic.Promo q9 false q11 q18) => have q36 := (Tropic.Step.cmp_link _ q35 _ _ (Tropic.Step.promo_cmp _ _ _ _ q30) q34 :);
     have q47 := (Tropic.Mag.weak _ _ _ q35 _ _ (Tropic.spot_intro q9 q19 2 q11 27 rfl rfl) _ _ (Tropic.spot_intro q9 q19 10 q18 27 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q30) q34 (Tropic.Mag.twoMark q9 (Scale.v G)) :);
     have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q19 10 q18 27 rfl rfl) _ _ (Tropic.spot_intro q9 q19 1 q14 27 rfl rfl) q48 q36 _ (Tropic.Mag.plus _ _ _ _ q46 _ q47) q49 :); (Tropic.Mag.finish _ _ q50 :) :);
     have q52 := (Tropic.Lin.ofNotPromo q9 q19 q11 false q18 (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.spot_intro q9 q19 10 q18 27 rfl rfl) q51 :); have q58 := (fun (q56 : Tropic.Good q9 true true q11) => q1 (@Iff.mpr _ _ (@RTrop.le G
     (ravg f) q6) (@Iff.mpr _ _ (@Tropic.Op.leSub q9 q10 _) q56)) :); have q60 := (fun (q7 : ¬Tropic.Promo q9 true q11 q13) => have q53 := (Tropic.Lin.ofNotPromo q9 q19 q11 true q13 (Tropic.Pack.spot (Nat.pow 27 0))
     (Tropic.spot_intro q9 q19 0 q13 27 rfl rfl) q7 :); have q54 := (Tropic.Lin.times q9 q19 true q11 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) q53 2 :); have q55 := (Tropic.Lin.plus q9 q19 true q11 (Tropic.Pack.spot
     (Nat.pow 27 10)) q52 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) 2) q54 :); (Tropic.Lin.finish q9 q19 true q11 true (Tropic.Pack.spot (Nat.pow 27 2)) (@Tropic.spot_intro q9 _ 2 q11 27 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 4)) 2)))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 7)) 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8))
     (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot (Nat.pow 27 5)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 7)))) 2)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) 2)))
     (Tropic.Lin.plus _ _ _ _ _ q29 _ q55) 0 (@Tropic.checked q9 q19 _ 27 rfl rfl) q58 :) :); have q61 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q60) :); have q62 := (Tropic.Mag.weak _ _ _ q35 _ _
     (Tropic.spot_intro q9 q19 2 q11 27 rfl rfl) _ _ (Tropic.spot_intro q9 q19 0 q13 27 rfl rfl) q61 q34 (Tropic.Mag.twoMark q9 (Scale.v G)) :); have q64 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q19 0 q13 27 rfl rfl) _ _
     (Tropic.spot_intro q9 q19 1 q14 27 rfl rfl) q45 (Tropic.Step.cmp_link _ q35 _ _ q61 q34) _ (Tropic.Mag.plus _ _ _ _ q46 _ q62) q63 :); (Tropic.Mag.finish _ _ q64 :)
   exact Classical.byContradiction q65)

/-- Vertex count and seed-room constraints. -/
def Room (c : Clock G) (I J : NSA.Obj.{0}) : Prop :=
  ∃ h s : ℕˢ, 2^50 ≤ h ∧ h ≤ c.q ∧ 2^40 * s ≤ h ∧
    hcard I = 2^h ∧ hcard J ≤ 2^s

private theorem dyad {m s : ℕˢ} (p : 0 < m) (b : m ≤ 2^s) :
    ∃ t : ℕˢ, t ≤ s ∧ m ≤ 2^t ∧ 2^t ≤ 2*m := by
  (suffices q0 : ∀ {x5 : ℕ}, (@LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) x5) → ∀ {s : ℕ}, x5 ≤ Nat.cast (nat_lit 2) ^ s → ∃ t ≤ s, x5 ≤ Nat.cast (nat_lit 2) ^ t ∧ Nat.cast (nat_lit 2) ^ t ≤ Nat.cast (nat_lit 2) * x5 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q45 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :); have q43 := (fun (q2 : ShelfModel.Sample → ℕ)
        (q3 : Rep q1 m q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q5 :); have q42 := (fun (q7 : Reidx q1)
        (q8 : ∀ (i : ShelfModel.Sample), 0 < q2 (q7.run i)) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q40 := (fun
        (q9 : ShelfModel.Sample → ℕ) (q10 : Rep q7.stage s q9) => have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 s) _ (@Transfer.Prog.models_push _ _ _ _ _ s _ q9 (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q7.stage) (@Transfer.tr_std _ ℕ _)) q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ ((2 ^ s : (NSA.Obj.El (fixed ℕ))) :) _ ((fun i =>
        Nat.cast 2 ^ q9 i : (ShelfModel.Sample → ℕ)) :) q11 q13 :); have q15 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q14 :); have q39 := (fun (q16 : Reidx q7.stage) (q17 : (∀ (i : ShelfModel.Sample), q2 (q7.run
        (q16.run i)) ≤ Nat.cast 2 ^ q9 (q16.run i) :)) => have q34 := (fun (q18 : NSA.Obj.El (fixed ℕ)) (q19 : Reidx q16.stage) (q20 : ShelfModel.Sample → ℕ) (q21 : Rep q19.stage q18 q20) => have q22 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ q18 _ q20 (@Transfer.Prog.models_empty q19.stage) q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ s _ (fun i => q9 (q16.run (q19.run i))) q22 (Rep.reidx (Rep.reidx q10 q16) q19) :);
        have q24 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q2 (q7.run (q16.run (q19.run i)))) (@Transfer.Prog.models_empty q19.stage)
        (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q16) q19) :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q18) _ (@Transfer.Prog.models_push _ _ _ _ _ q18 _ q20 (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q19.stage) (@Transfer.tr_std _ ℕ _)) q21) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ ((2 ^ q18 : (NSA.Obj.El (fixed ℕ))) :) _ ((fun i =>
        Nat.cast 2 ^ q20 i : (ShelfModel.Sample → ℕ)) :) q25 q26 :); have q28 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ ((2 ^ q18 : (NSA.Obj.El
        (fixed ℕ))) :) _ ((fun i => Nat.cast 2 ^ q20 i : (ShelfModel.Sample → ℕ)) :) (@Transfer.Prog.models_empty q19.stage) q26 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 m) _
        (@Transfer.Prog.models_push _ _ _ _ _ m _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q19.stage) (@Transfer.tr_std _ ℕ _)) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q16) q19)) :);
        have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (2 * m) _ (fun i => Nat.cast 2 * q2 (q7.run (q16.run (q19.run i)))) q29 q30 :); have q32 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q31 :);
        (Transfer.tr_and _ _ _ _ q24 (Transfer.tr_and _ _ _ _ q28 q32) :) :); have q35 := (Transfer.tr_ex _ _ (fun t => t ≤ s ∧ m ≤ 2 ^ t ∧ 2 ^ t ≤ 2 * m :) (fun i t => t ≤ q9 (q16.run i) ∧ q2 (q7.run
        (q16.run i)) ≤ Nat.cast 2 ^ t ∧ Nat.cast 2 ^ t ≤ Nat.cast 2 * q2 (q7.run (q16.run i)) :) (@Transfer.tr_std q16.stage Type ℕ) q34 :); have q37 := (fun (q36 : ShelfModel.Sample) => q0 (q8 (q16.run q36)) (q17 q36) :);
        (Transfer.doneBase q16.stage _ (Transfer.finish _ _ q35 q37) :) :); (Transfer.dischargeProof _ _ _ b _ q15 q39 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage Type ℕ) q40 :) :);
        (Transfer.dischargeProof _ _ _ p _ q6 q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q43 :)
      exact Transfer.doneClose _ _ q45); clear m s p b; intro m p s b); norm_num at *
  refine ⟨min s ((Nat.log 2 m)+1), min_le_left .., ?_, ?_⟩
  · cases min_choice s ((Nat.log 2 m)+1) <;>
      simp [*, (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m).le]
  · refine (Nat.pow_le_pow_right (by decide) (min_le_right ..)).trans ?_
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 p.ne')

private theorem surj {K : NSA.Obj.{0}} [k : HFinite K] (r : hcard J ≤ hcard K) :
    ∃ p : K ⟶ᵢ J, ∀ j, ∃ b, p b = j := by
  have f : HFinite J := inferInstance
  have n : Nonempty J := inferInstance
  (suffices q0 : ∀ {K : Type} [k : Finite K] {J : Type}, Nat.card J ≤ Nat.card K → Finite J → Nonempty J → ∃ (p : K → J), ∀ (j : J), ∃ (b : K), p b = j from (by
      set_option backward.isDefEq.respectTransparency false in
      have q65 := fun (q1 : ShelfModel.Stage) => have q63 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 K q2) => have q4 := (Transfer.tr_fact (IsHFinite K) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ K _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q62 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ K _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 K) _ q12 :); have q60 := (fun
        (q7 : ShelfModel.Sample → Type) (q8 : Rep q5.stage J q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ q7 (@Transfer.Prog.models_empty q5.stage) q8 :);
        have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 J) _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard J) _ (fun i => Nat.card (q7 i)) (@Transfer.Prog.models_empty q5.stage) q10 :);
        have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard K) _ (fun i => Nat.card (q2 (q5.run i))) q11 q13 :); have q15 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q14 :); have q59 := (fun
        (q16 : Reidx q5.stage) (q17 : ∀ (i : ShelfModel.Sample), Nat.card (q7 (q16.run i)) ≤ Nat.card (q2 (q5.run (q16.run i)))) => have q18 := (Transfer.tr_fact (IsHFinite J) _ (@Transfer.Prog.tr_readProp _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ J q7 q8 q16))) :); have q58 := (fun (q19 : Reidx q16.stage) (q20 : ∀ (i : ShelfModel.Sample), Finite (q7 (q16.run
        (q19.run i)))) => have q21 := (Transfer.tr_nonempty _ _ (Rep.reidx (Rep.reidx q8 q16) q19) :); have q57 := (fun (q22 : Reidx q19.stage) (q23 : ∀ (i : ShelfModel.Sample), Nonempty (q7 (q16.run (q19.run (q22.run i))))) =>
        have q24 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q16) q19) q22 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ K _ (fun i => q2 (q5.run (q16.run (q19.run (q22.run i)))))
        (@Transfer.Prog.models_empty q22.stage) q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q7 (q16.run (q19.run (q22.run i)))) q25 (Rep.reidx (Rep.reidx
        (Rep.reidx q8 q16) q19) q22) :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q26 :); have q51 := (fun (q28 : NSA.Obj.El (Arr K J)) (q29 : Reidx q22.stage) (q30 : (i : ShelfModel.Sample) → q2 (q5.run (q16.run
        (q19.run (q22.run (q29.run i))))) → q7 (q16.run (q19.run (q22.run (q29.run i))))) (q31 : Rep q29.stage q28 q30) => have q32 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q8 q16) q19) q22) q29 :); have q49 := (fun
        (q33 : NSA.Obj.El J) (q34 : Reidx q29.stage) (q35 : (i : ShelfModel.Sample) → q7 (q16.run (q19.run (q22.run (q29.run (q34.run i)))))) (q36 : Rep q34.stage q33 q35) => have q47 := (fun (q37 : NSA.Obj.El K) (q38 : Reidx q34.stage)
        (q39 : (i : ShelfModel.Sample) → q2 (q5.run (q16.run (q19.run (q22.run (q29.run (q34.run (q38.run i)))))))) (q40 : Rep q38.stage q37 q39) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ K _
        (fun i => q2 (q5.run (q16.run (q19.run (q22.run (q29.run (q34.run (q38.run i)))))))) (@Transfer.Prog.models_empty q38.stage) (@Rep.reidx _ _ _ K _ (@Rep.reidx _ _ _ K _ (@Rep.reidx _ _ _ K _ q24 q29) q34) q38) :);
        have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q7 (q16.run (q19.run (q22.run (q29.run (q34.run (q38.run i))))))) q41 (@Rep.reidx _ _ _ J _ (@Rep.reidx _ _ _ J _ q32 q34) q38) :);
        have q43 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr K J) _ q28 _ (fun i => q30 (q34.run (q38.run i))) q42 (@Rep.reidx _ _ _ q28 _ (@Rep.reidx _ _ _ q28 q30 q31 q34) q38) :); have q44 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.1.2) K _ q37 _ q39 q43 q40 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 K J q28 q37) _ q44 :); (Transfer.tr_eq _ _ (ieval q28 q37) _ _ _ q45 (@Rep.reidx _ J _ q33 q35 q36 q38) :) :);
        (Transfer.tr_ex _ _ (fun b => ieval q28 b = q33) (fun i b => q30 (q34.run i) b = q35 i) (@Rep.reidx _ _ _ K _ (@Rep.reidx _ _ _ K _ q24 q29) q34) q47 :) :); (Transfer.tr_all _ _ (fun j => ∃ b, ieval q28 b = j) (fun i j =>
        ∃ b, q30 i b = j) q32 q49 :) :); have q52 := (@Transfer.tr_ex q22.stage (Arr K J) (fun i => q2 (q5.run (q16.run (q19.run (q22.run i)))) → q7 (q16.run (q19.run (q22.run i)))) (fun p => ∀ (j : NSA.Obj.El J), ∃ b, ieval p b = j)
        (fun i p => ∀ (j : q7 (q16.run (q19.run (q22.run i)))), ∃ b, p b = j) q27 q51 :); have q55 := (fun (q53 : ShelfModel.Sample) => @q0 _ (q6 (q16.run (q19.run (q22.run q53)))) _ (q17 (q19.run (q22.run q53))) (q20 (q22.run q53))
        (q23 q53) :); (Transfer.doneBase q22.stage _ (Transfer.finish _ _ q52 q55) :) :); (Transfer.dischargeProof _ _ _ n _ q21 q57 :) :); (Transfer.dischargeProof _ _ _ f _ q18 q58 :) :); (Transfer.dischargeProof _ _ _ r _ q15 q59 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5.stage (Type 1) Type) q60 :) :); (Transfer.dischargeProof _ _ _ k _ q4 q62 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q63 :)
      exact Transfer.doneClose _ _ q65); rename_i qc1 qc0; clear J qc1 qc0 surj K k r f n; intro K k J r f n)
  let := Fintype.ofFinite J
  let := Fintype.ofFinite K
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card J ≤ Fintype.card K by simpa using r)
  exact ⟨_,fun j => ⟨_,Function.leftInverse_invFun e.injective j⟩⟩

theorem Room.witness {c : Clock G} (r : Room c I J) (fail : ¬ Port c V)
    (g : Net I J) :
    ∃ F : I → V.Flag, Legal F ∧ (∀ i, (F i).Within 0 1) ∧
      ¬ variance F ≤ₐ[c.d] 50 * edge g F := by
  obtain ⟨h,s,a,b,z,w,m⟩ := r
  have jp : 0 < hcard J := by
    have n : Nonempty J := inferInstance
    have f : HFinite J := inferInstance
    (suffices q0 : ∀ {x24 : Type}, (Nonempty x24) → (Finite x24) → @LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) (Nat.card x24) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q22 := fun (q1 : ShelfModel.Stage) => have q20 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 J q2) => have q18 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), Nonempty (q2 (q4.run i))) =>
          have q6 := (Transfer.tr_fact (IsHFinite J) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ J q2 q3 q4))) :); have q17 := (fun
          (q7 : Reidx q4.stage) (q8 : ∀ (i : ShelfModel.Sample), Finite (q2 (q4.run (q7.run i)))) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q7.stage)
          (@Transfer.tr_std q7.stage ℕ 0) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx
          (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 J) _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard J) _ (fun i => Nat.card (q2 (q4.run
          (q7.run i)))) q9 q11 :); have q13 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q12 :); have q15 := (fun (q14 : ShelfModel.Sample) => q0 (q5 (q7.run q14)) (q8 q14) :); (Transfer.doneBase q7.stage _
          (Transfer.finish _ _ q13 q15) :) :); (Transfer.dischargeProof _ _ _ f _ q6 q17 :) :); (Transfer.dischargeProof _ _ _ n _ (Transfer.tr_nonempty _ _ q3) q18 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q20 :)
        exact Transfer.doneClose _ _ q22); rename_i qc2 _ qc0; clear J qc2 qc0 witness g m n f; intro J n f); exact Nat.card_pos
  obtain ⟨t,l,lo,hi⟩ := dyad jp m
  let K := HFin (2^t)
  have ek : hcard K = 2^t := hcard_hFin _
  rw [← ek] at lo hi
  have : Testable K := by
    rw [testable_iff_card]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _ _
     let q2 : (Hy ℝ) := hnatCast (hcard K)
     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
     let q6 := Tropic.Step.two q5
     have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q8 : (Hy ℝ) := hnatCast 2
     let q9 := Tropic.Step.one q5
     let q11 : (Hy ℝ) := hnatCast (hcard J)
     let q12 : (Hy ℝ) := hnatCast 0
     let q13 := Tropic.Op.sub q5 q11 q12
     have q14 := Tropic.X.Map.strict q5 (NSA.Obj.El (fixed ℕ)) Cash.NSARules.instEmbeddingElFixedNatReal (hcard J) 0
     let q15 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
     let q16 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q15
     let q18 := Tropic.Step.zero q5
     have q19 := Tropic.Op.aliasEq q5 q12 q18 Cash.NSARules.nat_zero
     have q20 := @Cash.Proof.mzr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
     have q21 := Tropic.X.NF.scale q5 q18 q12 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) 0 1 0 0 rfl q19 rfl q20
     have q22 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) q16
     have q23 := Tropic.X.NF.sub q5 q11 q12 q13 q16 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q16 (Tropic.Op.subRow q5 q11 q12) (Tropic.X.NF.atom q5 q11) q21 q22
     have q26 := fun (q10 : ¬Tropic.Cmp q5 q6 q13 q11) => have q17 := (Tropic.X.D.small q5 false q13 false q11 q16 (Tropic.X.NF.atom q5 q11) q10 :); have q24 := (Tropic.Step.of_zero _ _ true (Tropic.X.D.donePos _ _ _ _ q17 q23) :);
       (@Iff.mp _ (¬Tropic.Good q5 true true q13) q14 jp q24 :)
     have q29 := fun (q27 : Tropic.Good q5 false false q13) => @Iff.mp _ (¬Tropic.Good q5 true true q13) q14 jp (Tropic.Step.of_zero _ _ true q27)
     have q30 := Tropic.Op.aliasEq q5 q8 2 (@Cash.NSARules.nat_num _ q7)
     have q31 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
     have q32 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q31 rfl
     let q33 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
     have q34 := Tropic.X.NF.scale q5 q9 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) q33 0 2 1 0 rfl (Tropic.Op.castRow q5 2) (Tropic.X.NF.one q5) q32
     have q35 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q31 rfl
     have q36 := Tropic.X.NF.scale q5 2 q8 q33 q33 0 1 0 0 rfl q30 q34 q35
     have q37 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) q15
     have q38 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q37 rfl
     let q39 := q8 * q11
     let q40 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨2, 0, 0⟩) q15
     have q41 := Tropic.X.NF.mul q5 q8 q11 q39 q33 q16 q40 rfl q36 (Tropic.X.NF.atom q5 q11) q38
     have q42 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q37 rfl
     let q43 := 2 * hcard J
     let q44 : (Hy ℝ) := hnatCast q43
     have q45 := Tropic.X.NF.scale q5 q39 q44 q40 q40 0 1 0 0 rfl (@Tropic.Op.aliasEq q5 _ _ (@Cash.NSARules.nat_mul _ _)) q41 q42
     have q46 := Tropic.X.D.good q5 true q11 false q44 q40 q45 (trop_hnatCast q43)
     have q47 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q37 rfl
     have q48 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q46 q47) (Tropic.X.NF.atom q5 q11)
     have q52 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) q37 rfl
     have q54 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q57 := fun (q3 : ¬Tropic.Cmp q5 q6 q8 q9) => have q49 := (Tropic.X.D.small _ false _ false q9 _ (Tropic.X.NF.one q5) q3 :); have q50 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q49 q32) q36 :);
       have q51 := (Tropic.Step.prod_sign q5 q8 q11 q39 rfl true false (Tropic.Step.of_zero q5 q8 true q50) q48 :); have q53 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good q5 true q11 true q39 q40 q41 q51) q52 :);
       have q55 := (Tropic.X.D.doneNeg _ _ _ _ _ q53 (Tropic.X.NF.atom q5 q11) q54 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q26) q29 (Tropic.Step.sign_zero _ _ q48 q55) :)
     have q63 := fun (q58 : Tropic.Good q5 false false q8) => have q59 := (Tropic.Step.prod_sign q5 q8 q11 q39 rfl true false (Tropic.Step.of_zero q5 q8 true q58) q48 :); have q60 := (Tropic.X.D.scale _ _ _ _ _ _ _ _
       (Tropic.X.D.good q5 true q11 true q39 q40 q41 q59) q52 :); have q61 := (Tropic.X.D.doneNeg _ _ _ _ _ q60 (Tropic.X.NF.atom q5 q11) q54 :);
       (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q26) q29 (Tropic.Step.sign_zero _ _ q48 q61) :)
     have q64 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q57) q63
     have q67 := fun (q65 : Tropic.Good q5 false false horizonH) => @Iff.mp (0 < horizonH) (¬Tropic.Good q5 true true horizonH) (Tropic.Op.ltNot q5 q18 horizonH) (And.left horizon_inf) (Tropic.Step.of_zero q5 horizonH true q65)
     let q68 : (Tropic.Basis q5) := { base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => horizonH) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 horizonH) (Tropic.fork q5 3 (fun h => q2) fun h => q11)) }
     have q69 := Tropic.spot_intro q5 q68 2 (Tropic.Step.cost q5 horizonH) 7 rfl rfl
     let q70 := Tropic.Mag.join q5 q6 horizonH
     have q71 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q70)
     have q72 := Tropic.Mag.weak _ _ _ q6 _ _ (Tropic.spot_intro q5 q68 1 horizonH 7 rfl rfl) _ _ q69 (Tropic.Step.cost_lb q5 horizonH) q67 q71
     have q73 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) (@Tropic.Mag.rightMark q5 _ q6 _ (@Tropic.Mag.rootMark q5 _))) _ q72
     have q74 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q9 7 rfl rfl))) _ q73
     have q75 := @Iff.mp _ (¬Tropic.Cmp q5 q6 horizonH q9) (Iff.refl (¬Grow 2 horizonH 1)) (And.right horizon_inf)
     have q76 := Tropic.checked q5 q68 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))))) 7 rfl rfl
     have q77 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q68 0 q9 7 rfl rfl) _ _ (Tropic.spot_intro q5 q68 1 horizonH 7 rfl rfl) q75 q64 _ q74 q76
     have q78 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q26) q29
     have q79 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q5 q70)
     have q80 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q68 4 q11 7 rfl rfl) _ _ (Tropic.spot_intro q5 q68 0 q9 7 rfl rfl) (@testable_card _ qi1) q78 q79
     have q82 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q15 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q83 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
     have q84 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q83)
     have q85 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q82 q84
     have q86 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q2 q44) (Tropic.X.NF.atom q5 q2) q45 q85
     have q87 := Tropic.X.Map.weak q5 (NSA.Obj.El (fixed ℕ)) Cash.NSARules.instEmbeddingElFixedNatReal (hcard K) q43
     have q88 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 q44)) q87 hi
     have q89 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q83 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q90 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5))
     have q91 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q89 q82 q90
     have q92 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q2 _ _ _ q86 q88) q91
     have q94 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q37 rfl
     have q96 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q83)
     have q97 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q82 q96
     have q98 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q83 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q105 := fun (q1 : ¬Grow horizonH q2 1) => have q101 := (fun (q81 : ¬Tropic.Cmp q5 q6 q2 q11) => have q93 := (Tropic.X.D.small q5 true q2 true q11 q16 (Tropic.X.NF.atom q5 q11) q81 :);
       have q95 := (Tropic.X.D.scale q5 true q2 true 2 0 q16 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 2, 0⟩) q15) q93 q94 :); have q99 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q95 q92 q97)
       (Tropic.X.NF.atom q5 q2) q98 :); have q100 := (Tropic.Step.sign_zero q5 q2 (Cash.NSARules.nat_nonneg (hcard K)) q99 :); (Tropic.Step.cmp_z q5 horizonH q2 q9 q1 q100 :) :); have q102 := (Tropic.Mag.weak q5 q68 q70 q6 q2
       (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.spot_intro q5 q68 3 q2 7 rfl rfl) q11 (Tropic.Pack.spot (Nat.pow 7 4)) (Tropic.spot_intro q5 q68 4 q11 7 rfl rfl) (Classical.byContradiction q101)
       (Tropic.Step.cmp_z q5 horizonH q2 q9 q1) q71 :); have q103 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q68 0 q9 7 rfl rfl) _ _ (Tropic.spot_intro q5 q68 3 q2 7 rfl rfl) q1 q64 _ (Tropic.Mag.plus _ _ _ _ q80 _ q102)
       (@Tropic.checked q5 q68 _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q77 q103) :)
     exact Classical.byContradiction q105)
  have : Nonempty K := by unfold K; (suffices q0 : ∀ (t : ℕ), Nonempty (Fin (Nat.cast (nat_lit 2) ^ t)) from (by
                                        set_option backward.isDefEq.respectTransparency false in
                                        have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                        have q12 := fun (q1 : ShelfModel.Stage) => have q10 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 t q2) => have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 t) _
                                          (@Transfer.Prog.models_push q1 _ _ _ _ t _ q2 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ _)) q3) :);
                                          have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ ((2 ^ t : (NSA.Obj.El (fixed ℕ))) :) _ ((fun i => Nat.cast 2 ^ q2 i : (ShelfModel.Sample → ℕ)) :)
                                          (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q6 :); have q9 := (Transfer.finish _ _ (Transfer.tr_nonempty (HFin (2 ^ t) :) _ q7) (fun
                                          (q8 : ShelfModel.Sample) => q0 (q2 q8)) :); (Transfer.doneBase q1 _ q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q10 :)
                                        exact Transfer.doneClose _ _ q12); clear t l K hi lo ek this; intro t); exact ⟨⟨0,by positivity⟩⟩
  obtain ⟨p,hp⟩ := surj lo
  have nf : ¬ Expands c.d V (icomp g p) :=
    fun e => fail ⟨I,K,inferInstance,inferInstance,inferInstance,inferInstance,h,t,a,b,
      le_trans (by gcongr) z,w,ek,_,e⟩
  unfold Expands at nf
  push Not at nf
  obtain ⟨F,lf,wf,d⟩ := nf
  refine ⟨F,lf,wf,?_⟩
  have : edge g F ≤ 2 * edge (icomp g p) F := by
    unfold edge
    simp only [icomp_apply]
    refine avg_lift p hp hi (by exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J_1) (legal_auto I J_1)) (plot_proof fun i => ‹Testable I›)) (plot_proof fun i =>
                                  instHFiniteOfTestable)) (plot_proof fun i => ‹Nonempty (NSA.Obj.El I)›)) (plot_fun fun J_2 r x_1 a => Plot.app (Scale.legal_pow 2 J_2) (Plot.app (Plot.app (Plot.app (Flag.legal_d J_2) (legal_auto V J_2))
      (Plot.app (lf J_2) ‹Plot x_1›)) (Plot.app (lf J_2) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push
      ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
      Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I) J_2) (Plot.app (legal_ieval_const g J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app
      (legal_ieval_const r J_2) (plot_id J_2))))) ‹Plot x_1›)))))) ?_
    intro; (suffices q0 : (by rename_i qi1 _ qi2 _ _ qi3; exact (∀ (i : NSA.Obj.El I), 0 ≤ Flag.d (F i) (F (HEquiv.eval (ieval g qi3) i)) ^ 2) : Prop) from (by
               rename_i qi1 _ qi2 _ _ qi3
               set_option backward.isDefEq.respectTransparency false in
               have q1 := @instHFiniteOfTestable _ qi1
               have q2 := @HMeasure.slim_of_testable _ (HDist.measure (HDist.unif I)) qi1
               have q3 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q2) 0 rfl
               have q10 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2))))
               have q15 := fun (q4 : Probe) (q5 : NSA.Obj.El q4.obj → NSA.Obj.El I) (q6 : Plot q5) => have q7 := (Plot.app (@Flag.legal_d G κ C q4) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q4) :); have q9 := (fun
                 (q8 : NSA.Obj.El q4.obj) => @HEquiv.eval._proof_1 I I (ieval g qi3) (q5 q8) :); have q11 := (@legal_auto _ _ _ q10 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv I I)
                 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I) (ieval g qi3)) q4 :);
                 have q12 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q11 q6 :); have q13 := (@Plot.app _ _ _ _ _ _ _ _ (lf q4) (fun i => HEquiv.eval (ieval g qi3) (q5 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q9 q12) :);
                 (Plot.app (@Scale.legal_pow G 2 q4) (Plot.app (Plot.app q7 (Plot.app (lf q4) q6)) q13) :)
               have q16 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Flag.d (F i) (F
                 (HEquiv.eval (ieval g qi3) i)) ^ 2 :) q15
               have q17 := @instModMassMeasure I G (HDist.unif I)
               have q18 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval (HDist.measure (HDist.unif I))) (fun i => Flag.d (F i) (F (HEquiv.eval (ieval g qi3) i)) ^ 2 :) q16
               have q19 := @instSupportSupp I (HDist.measure (HDist.unif I))
               have q20 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q2 q17 _ q19
               have q21 := @Scale.instIsStrictOrderedRingR G
               exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q3 q18 True.intro q0)); intro; exact sq_nonneg _
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4 qi5 qi6
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 48)
   let q3 := 50 * edge g F
   let q5 := max (variance F - q3) 0
   have q7 := @Scale.instIsStrictOrderedRingR G
   let q8 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q7 }
   let q9 := Scale.res G (hnatCast (Clock.q c))
   let q10 := Tropic.Step.one q8
   let q13 := edge (icomp g p) F
   let q14 := 100 * q13
   let q15 := variance F - q14
   let q16 := max q15 0
   let q17 := Tropic.Step.zero q8
   let q18 := Tropic.Op.sub q8 q16 q17
   have q19 := Tropic.Op.scaleMul q8 50 (edge g F) q3 1 50 rfl (Tropic.Op.castRow q8 50)
   have q20 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q21 := 2 * q13
   let q22 := Tropic.Op.sub q8 (edge g F) q21
   let q23 : (Tropic.Basis q8) := { base := 523, env := Tropic.fork q8 7 (Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q5) fun h => q10) (Tropic.fork q8 2 (fun h => q16) fun h => q18)) (Tropic.fork q8 5 (Tropic.fork q8 4
                                      (fun h => q3) fun h => edge g F) (Tropic.fork q8 6 (fun h => variance F - q3) fun h => variance F))) (Tropic.fork q8 11 (Tropic.fork q8 9 (Tropic.fork q8 8 (fun h => Tropic.Op.sub q8 q5
     (variance F - q3)) fun h => q21) (Tropic.fork q8 10 (fun h => q13) fun h => q22)) (Tropic.fork q8 13 (Tropic.fork q8 12 (fun h => q14) fun h => q15) (Tropic.fork q8 14 (fun h => Tropic.Op.sub q8 q16 q15) fun h => q17))) }
   have q24 := Tropic.spot_intro q8 q23 5 (edge g F) 523 rfl rfl
   have q25 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q8 q23 4 q3 523 rfl rfl) _ _ q24 _ _ q19
   have q26 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q25) _ (@Tropic.Lin.radd q8 q23 _ _ (@Tropic.spot_intro q8 q23 6 _ 523 rfl rfl) q3 _ (Tropic.spot_intro q8 q23 4 q3 523 rfl rfl) _ _ (@Tropic.spot_intro q8 q23 7 _ 523 rfl rfl)
     (@Tropic.Op.subRow q8 _ q3))
   have q27 := Tropic.Op.scaleMul q8 2 q13 q21 1 2 rfl (Tropic.Op.castRow q8 2)
   have q28 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q8 q23 9 q21 523 rfl rfl) _ _ (Tropic.spot_intro q8 q23 10 q13 523 rfl rfl) _ _ q27
   have q29 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q28) 50
   have q30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q23 _ (@Tropic.Lin.radd q8 q23 _ _ (@Tropic.spot_intro q8 q23 8 _ 523 rfl rfl) _ _ (@Tropic.spot_intro q8 q23 6 _ 523 rfl rfl) q5 _ (@Tropic.spot_intro q8 q23 0 q5 523 rfl rfl)
     (@Tropic.Op.subRow q8 q5 _))) _ q29
   have q31 := Tropic.Op.scaleMul q8 100 q13 q14 1 100 rfl (Tropic.Op.castRow q8 100)
   have q32 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q8 q23 12 q14 523 rfl rfl) _ _ (Tropic.spot_intro q8 q23 10 q13 523 rfl rfl) _ _ q31
   have q33 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q8 q23 _ (@Tropic.Lin.radd q8 q23 q22 _ (@Tropic.spot_intro q8 q23 11 q22 523 rfl rfl) q21 _ (Tropic.spot_intro q8 q23 9 q21 523 rfl rfl) _ _ q24
     (@Tropic.Op.subRow q8 _ q21)) 50) _ q32
   have q34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q23 _ _ (@Tropic.spot_intro q8 q23 14 _ 523 rfl rfl) q15 _ (@Tropic.spot_intro q8 q23 13 q15 523 rfl rfl) q16 _ (@Tropic.spot_intro q8 q23 2 q16 523 rfl rfl)
     (@Tropic.Op.subRow q8 q16 q15)) _ (@Tropic.Lin.rzNeg q8 q23 _ (@Tropic.Lin.radd q8 q23 q18 _ (@Tropic.spot_intro q8 q23 3 q18 523 rfl rfl) q17 _ (@Tropic.spot_intro q8 q23 15 q17 523 rfl rfl) q16 _
     (@Tropic.spot_intro q8 q23 2 q16 523 rfl rfl) (@Tropic.Op.subRow q8 q16 q17)))
   have q35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q23 _ (@Tropic.Lin.radd q8 q23 q15 _ (@Tropic.spot_intro q8 q23 13 q15 523 rfl rfl) q14 _ (Tropic.spot_intro q8 q23 12 q14 523 rfl rfl) _ _
     (@Tropic.spot_intro q8 q23 7 _ 523 rfl rfl) (@Tropic.Op.subRow q8 _ q14))) _ q34
   have q36 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q26 _ q30) _ (Tropic.Lin.rzPlus _ _ _ q33 _ q35)
   have q37 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R G) q17)
   have q38 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q8 q23 15 q17 523 rfl rfl) q37
   have q42 := @Iff.mp _ (Tropic.Good q8 true true q22) (Tropic.Op.leSub q8 (edge g F) q21) this
   have q43 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q8 q23 11 q22 523 rfl rfl) q42
   have q44 := Tropic.Lin.times q8 q23 true q18 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 523 11))) q43 50
   let q47 := Tropic.Step.two q8
   have q48 := Tropic.Lin.ofZero _ _ false q16 _ (@Tropic.Lin.rzNeg q8 q23 _ (@Tropic.Lin.radd q8 q23 q18 _ (@Tropic.spot_intro q8 q23 3 q18 523 rfl rfl) q17 _ (Tropic.spot_intro q8 q23 15 q17 523 rfl rfl) q16 _
     (Tropic.spot_intro q8 q23 2 q16 523 rfl rfl) (@Tropic.Op.subRow q8 q16 q17)))
   have q49 := Tropic.Lin.ofGood _ _ false q16 false _ _ (Tropic.spot_intro q8 q23 15 q17 523 rfl rfl) rfl
   have q54 := fun (q52 : ¬Tropic.Cmp q8 q9 q10 q16) => @Iff.mp _ (¬¬Grow (Clock.d c) 1 q16) (@Iff.refl _) d (@Iff.mpr _ _ (@Iff.refl _) q52)
   have q63 := Tropic.Lin.ofGood _ _ true q18 false _ _ (@Tropic.spot_intro q8 q23 8 _ 523 rfl rfl) (@Tropic.Op.maxX q8 _ q17)
   have q75 := Tropic.checked q8 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 523 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 523 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 523 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 523 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 523 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 523 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 523 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 523 3))))))) 523 rfl rfl
   have q77 := fun (q1 : ¬¬AlmostLE (Clock.d c) (variance F) q3) => have q6 := (fun (q4 : ¬¬Grow (Clock.d c) 1 q5) => q1 (@Iff.mpr _ _ (@Iff.refl _) q4) :); have q11 := (@Iff.mp _ (¬Tropic.Cmp q8 q9 q10 q5) (@Iff.refl _)
     (Classical.byContradiction q6) :); have q55 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q54) (Tropic.Step.cmp_z _ _ _ _ q11) :); have q57 := (fun (q46 : ¬Tropic.Cmp q8 q47 q16 q18) =>
     have q50 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q23 3 q18 523 rfl rfl) q46 :); have q51 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 523 15)) q49 (Tropic.Pack.spot (Nat.pow 523 3)) q50 :);
     (Tropic.Lin.finish q8 q23 false q16 false (Tropic.Pack.spot (Nat.pow 523 2)) (Tropic.spot_intro q8 q23 2 q16 523 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 523 3))
     (Tropic.Pack.spot (Nat.pow 523 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 523 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 523 15)) (Tropic.Pack.spot (Nat.pow 523 3)))) (Tropic.Lin.plus _ _ _ _ _ q48 _ q51) 0
     (@Tropic.checked q8 q23 _ 523 rfl rfl) q55 :) :); have q59 := (fun (q45 : ¬Tropic.Good q8 false false (Tropic.Op.sub q8 q16 q15)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q57) q55
     (Tropic.Op.maxComp q8 q15 q17 q45) :); have q60 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q59) :); have q61 := (Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@Tropic.spot_intro q8 q23 14 _ 523 rfl rfl) q60 :);
     have q62 := (Tropic.Lin.plus _ _ _ _ _ q44 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 523 14))) q61 :); have q64 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 523 8)) q63 _ q62 :); have q68 := (fun
     (q65 : Tropic.Good q8 true true q18) => have q66 := (Tropic.Step.sign_zero _ q18 (Tropic.Op.maxY q8 q15 q17) q65 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q57) q55 q66 :) :); have q70 := (fun
     (q12 : ¬Tropic.Promo q8 true q18 q5) => have q39 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q23 0 q5 523 rfl rfl) q12 :); have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 523 15)) q38 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 523 0))) q39 :); have q41 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q18 _ q36) _ q40 :); (Tropic.Lin.finish q8 q23 true q18 true (Tropic.Pack.spot (Nat.pow 523 3))
     (@Tropic.spot_intro q8 _ 3 q18 523 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 523 4)) 1)
     (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 523 5)) 50)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 523 6)) (Tropic.Pack.spot (Nat.pow 523 4))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 523 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 523 8)) (Tropic.Pack.spot (Nat.pow 523 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 523 0)))))
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 523 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 523 10)) 2)))) 50))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 523 11)) (Tropic.Pack.spot (Nat.pow 523 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 523 5)))) 50) (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 523 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 523 10)) 100)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 523 13))
     (Tropic.Pack.spot (Nat.pow 523 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 523 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 523 14)) (Tropic.Pack.spot (Nat.pow 523 13)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 523 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 523 3)) (Tropic.Pack.spot (Nat.pow 523 15))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 523 2))))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 523 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 523 0))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 523 8)) (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 523 11))) 50) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 523 14)))))) (Tropic.Lin.plus _ _ _ _ _ q41 _ q64) 0 (@Tropic.checked q8 q23 _ 523 rfl rfl) q68 :) :);
     have q71 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q70) :); have q72 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q57) q55 :); have q73 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q8 q23 1 q10 523 rfl rfl) _ _ (Tropic.spot_intro q8 q23 2 q16 523 rfl rfl) (Classical.byContradiction q54) (Tropic.Step.cmp_z _ _ _ _ q11) (Tropic.Mag.rootMark q8 q9) :); have q74 := (Tropic.Mag.plus _ _ _ _ q73 _
     (@Tropic.Mag.plus q8 q23 q9 _ (@Tropic.Mag.weak q8 q23 q9 q47 q16 _ (Tropic.spot_intro q8 q23 2 q16 523 rfl rfl) q18 _ (Tropic.spot_intro q8 q23 3 q18 523 rfl rfl) (Classical.byContradiction q57) q55 (@Tropic.Mag.twoMark q8 q9)) _
     (@Tropic.Mag.weak q8 q23 q9 q47 q18 _ (Tropic.spot_intro q8 q23 3 q18 523 rfl rfl) q5 _ (Tropic.spot_intro q8 q23 0 q5 523 rfl rfl) q71 q72 (@Tropic.Mag.twoMark q8 q9))) :); have q76 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q8 q23 0 q5 523 rfl rfl) _ _ (Tropic.spot_intro q8 q23 1 q10 523 rfl rfl) q11 (Tropic.Step.cmp_link _ q47 _ _ q71 q72) _ q74 q75 :); (Tropic.Mag.finish _ _ q76 :)
   exact Classical.byContradiction q77)
