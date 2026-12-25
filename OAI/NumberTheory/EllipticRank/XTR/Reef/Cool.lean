-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Roll
public import OAI.NumberTheory.EllipticRank.XTR.Empirical

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Reef
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current
open Kayak

variable {A : NSA.Obj.{0}} [locTier.Small A] {X : Board A V}
variable {f : Menu A} {m : G.R} {T : Scale}

theorem observer_mod (h : Surf T f X m) (i : A) (t : V.Sector) :
    ledgerD.Mod (wt t).val ∧ ledgerD.Mod (tick X i t).val ∧
      ∀ a b c d, ledgerD.Mod (rock X a b c d t).val := by
  have l : Legal X := h.legal
  have wtmod : ledgerD.Mod t.obj.dim.val := by
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 := Scale.R.val (dim (Sector.obj t))
     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
     let q6 := Q 510000000
     have q8 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q6 true q3)
     let q9 := Tropic.Step.one q5
     have q10 := Tropic.Step.cmp_link q5 (Scale.v ledgerD) q6 q9 (@And.right _ _ (@QS_cmp _)) q8
     have q12 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q2) (Tropic.fork q5 2 (fun h => Scale.R.val (dim V)) fun h => Tropic.Op.sub q5 q2 (Scale.R.val (dim V))) }) 3
       (Tropic.Op.sub q5 q2 (Scale.R.val (dim V))) 7 rfl rfl
     have q13 := Iff.mp (@RTrop.le G (dim (Sector.obj t)) (dim V)) (@sector_dim G κ C V t)
     have q14 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 (Scale.R.val (dim V)))) (Tropic.Op.leSub q5 q2 (Scale.R.val (dim V))) q13
     have q15 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q2) (Tropic.fork q5 2 (fun h => Scale.R.val (dim V)) fun h => Tropic.Op.sub q5 q2 (Scale.R.val (dim V))) }) 2 (Scale.R.val
       (dim V)) 7 rfl rfl
     have q19 := @Iff.mp _ (Tropic.Good q5 true false q2) (@RTrop.le G 0 (dim (Sector.obj t))) (@dim_nonneg G κ C (Sector.obj t))
     have q26 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q2) (Tropic.fork q5 2 (fun h => Scale.R.val (dim V)) fun h => Tropic.Op.sub q5 q2 (Scale.R.val (dim V))) }) 0 q9 7 rfl rfl
     have q29 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q2) (Tropic.fork q5 2 (fun h => Scale.R.val (dim V)) fun h => Tropic.Op.sub q5 q2 (Scale.R.val (dim V))) }) 1 q2 7 rfl rfl
     have q30 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q2) (Tropic.fork q5 2 (fun h => Scale.R.val (dim V)) fun h => Tropic.Op.sub q5 q2 (Scale.R.val (dim V))) }) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
     have q32 := fun (q1 : ¬Scale.Mod ledgerD q2) => have q21 := (fun (q18 : Tropic.Good q5 true true q2) => Tropic.Step.cmp_z q5 (Scale.v ledgerD) q2 q9 q1 (Tropic.Step.sign_zero _ _ q19 q18) :); have q23 := (fun
       (q11 : ¬Tropic.Promo q5 true q2 (Scale.R.val (dim V))) => have q16 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q15 q11) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 7 3))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q12 q14) :); have q17 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q2 _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl) _ _
       (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (@Tropic.Op.subRow q5 q2 _))) _ q16 :); (Tropic.Lin.finish q5
       ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q2) (Tropic.fork q5 2 (fun h => Scale.R.val (dim V)) fun h => Tropic.Op.sub q5 q2 (Scale.R.val (dim V))) }) true q2 true (Tropic.Pack.spot (Nat.pow 7 1))
       (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q17 0 (@Tropic.checked q5 _ _ 7 rfl rfl) q21 :) :); have q24 := (Tropic.Step.promo_cmp _ _ _ _
       (Classical.byContradiction q23) :); have q25 := (Tropic.Step.cmp_link _ (Tropic.Step.two q5) _ _ q24 (Tropic.Step.cmp_z q5 (Scale.v ledgerD) q2 q9 q1) :); have q27 := (Tropic.Mag.weak _ _ _ _ _ _ q15 _ _ q26
       (@Surf.mass _ _ _ _ _ qi1 _ _ _ _ h) q25 (Tropic.Mag.rootMark q5 (Scale.v ledgerD)) :); have q28 := (Tropic.Mag.plus _ _ _ _ q27 _ (@Tropic.Mag.weak q5 _ _ _ q2 _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) _ _ q15 q24
       (Tropic.Step.cmp_z q5 (Scale.v ledgerD) q2 q9 q1) (@Tropic.Mag.twoMark q5 _)) :); have q31 := (Tropic.Mag.forceOut _ _ _ _ _ _ q26 _ _ q29 q1 q10 _ q28 q30 :); (Tropic.Mag.finish _ _ q31 :)
     exact Classical.byContradiction q32)
  obtain ⟨u,mu,_,wu⟩ := h.bounded
  let p a b := d2 (fun x => t.see (X a x)) (fun x => t.see (X b x))
  have m₁ a b : ledgerD.Mod (p a b).val := by
    have n : 0 ≤ p a b := d2_nn (lx := by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Plot.app (Sector.legal_see J) (legal_auto V J)) (legal_auto t J)) (Plot.app (Plot.app (l J) (legal_auto a J)) ‹Plot x›))
      (ly := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Sector.legal_see J) (legal_auto V J)) (legal_auto t J)) (Plot.app (Plot.app (l J) (legal_auto b J)) ‹Plot x›))
    have d : p a b ≤ (2*G.res' u (mu.mono h.coarse))^2 * t.obj.dim := by
      unfold p d2; (suffices q0 : ∀ (i : NSA.Obj.El (Sea A)), e ((fun x => Sector.see t (X a x)) i) ((fun x => Sector.see t (X b x)) i) ≤ (2 * Scale.res' G u (Scale.Mod.mono mu h.coarse)) ^ 2 * dim (Sector.obj t) from (by
                       rename_i qi1 _
                       set_option backward.isDefEq.respectTransparency false in
                       have q12 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El (Sea A)) (q3 : Plot q2) => have q4 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) (Sector.obj t) q1 :); have q5 := (Plot.app
                         (@Sector.legal_see G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :); have q6 := (@legal_auto _ _ _ (@Sector.instAllLegal G κ C V) t q1 :); have q7 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                         (HFinset A)) a q1 :); have q8 := (Plot.app (Plot.app q5 q6) (Plot.app (Plot.app (l q1) q7) q3) :); have q9 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) b q1 :); have q10 := (Plot.app (Plot.app q5 q6)
                         (Plot.app (Plot.app (l q1) q9) q3) :); (Plot.app (Plot.app (Plot.app (@legal_e G κ C q1) q4) q8) q10 :)
                       have q13 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i =>
                         e (Sector.see t (X a i)) (Sector.see t (X b i))) q12
                       have q14 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
                       have q15 := @Scale.instSmallProdObj _ _ _ q14 instSmallRootSheet
                       have q16 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
                       have q17 := @instAirArrOfSmallRoot _ _ (@instSmallRootOfLocTier _ qi1) (@instAirOfSmallRoot _ q16)
                       have q18 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q15 q17)
                       have q19 := @instHFiniteOfTestable _ q18
                       have q20 := @tape_nonempty A Reed
                       let q21 := HDist.measure (HDist.unif (Sea A))
                       have q22 := @HMeasure.slim_of_testable _ q21 q18
                       have q23 := @instModMassMeasure (Sea A) G (HDist.unif (Sea A))
                       have q24 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval q21) (fun i => e (Sector.see t (X a i)) (Sector.see t (X b i))) q13
                       have q25 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q22 q23 _ (@instSupportSupp (Sea A) q21)
                       have q26 := @Scale.instIsStrictOrderedRingR G
                       exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q24 (@Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q22) _ rfl) True.intro q0)); intro x
      have w v : (t.see (X v x)).Within (-u) u := (wu _ _).map _
      unfold e
      (suffices q0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → -u ≤ x ∧ x ≤ u → -u ≤ y ∧ y ≤ u → (x - y) ^ 2 ≤ (2 * u) ^ 2 * 1 from (by
          set_option backward.isDefEq.respectTransparency false in
          rename_i qi1 _
          have q1 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
          have q2 := Scale.Mod.mono mu (@Surf.coarse _ _ _ _ _ qi1 _ _ _ _ h)
          have q3 := Stage.Scalar.mul (@Stage.scalar_default G 2) (Stage.scalar_rep _ q2)
          have q4 := @Stage.dim G κ C (Sector.obj t) (Sector.see t (X a x)) (Sector.see t (X b x)) (stageOf (Sector.see t (X a x)) (Sector.see t (X b x)))
          have q5 := Stage.le (@Stage.Eval.d G κ C _ _ _ _ _ _ _ _ (@Stage.Eval.x G κ C _ _ _ _) (@Stage.Eval.y G κ C _ _ _ _)) (Stage.Val.mul_l q4 (Stage.Scalar.pow q3 2))
          have q6 := Stage.usingHyp _ q5 (@Stage.Two.hyp G κ C _ _ _ _ _ _ (@Stage.Eval.within_iff G κ C _ _ _ _ _ _ (@Stage.Eval.y G κ C _ _ _ _) _ u)) (w b)
          have q7 := Stage.usingHyp _ q6 (@Stage.Two.hyp G κ C _ _ _ _ _ _ (@Stage.Eval.within_iff G κ C _ _ _ _ _ _ (@Stage.Eval.x G κ C _ _ _ _) _ u)) (w a)
          have q8 := @id (∀ (x34 : NSA.Obj.El (fixed ℝ)), ∀ (y : NSA.Obj.El (fixed ℝ)), (Scale.Mod G x34) → (Scale.Mod G y) → (-u ≤ x34 ∧ x34 ≤ u) → (-u ≤ y ∧ y ≤ u) → @LE.le (NSA.Obj.El (fixed ℝ)) _ ((x34 - y) ^ 2) (@HMul.hMul (NSA.Obj.El
            (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HPow.hPow (NSA.Obj.El (fixed ℝ)) ℕ (NSA.Obj.El (fixed ℝ)) _ (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _
            (@Scale.R.val G 2) u) 2) 1) :) q0
          exact Stage.finish _ q7 q8))
      intros; (set_option backward.isDefEq.respectTransparency false in
               rename_i qi1 qi2 _ _ qi3 qi4
               have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
               have q13 := fun (q1 : (¬(qi1 - qi2) ^ 2 ≤ (2 * u) ^ 2 * 1 :)) => have q3 : (qi1 : (NSA.Obj.El (fixed ℝ))) ≤ u := ((And.right qi3) :); have q4 : ((-u) : (NSA.Obj.El (fixed ℝ))) ≤ qi1 := ((And.left qi3) :);
                 have q5 : (qi2 : (NSA.Obj.El (fixed ℝ))) ≤ u := ((And.right qi4) :); have q6 : ((-u) : (NSA.Obj.El (fixed ℝ))) ≤ qi2 := ((And.left qi4) :);
                 have q7 : (((2 * u) ^ 2 * 1 :) : (NSA.Obj.El (fixed ℝ))) < ((qi1 - qi2) ^ 2 :) := ((not_le.mp q1) :); have q8 : ((-u) : (NSA.Obj.El (fixed ℝ))) ≤ qi1 := ((And.left qi3) :);
                 have q9 : ((-u) : (NSA.Obj.El (fixed ℝ))) ≤ qi2 := ((And.left qi4) :); have q10 : (qi1 : (NSA.Obj.El (fixed ℝ))) ≤ u := ((And.right qi3) :); have q11 : (qi2 : (NSA.Obj.El (fixed ℝ))) ≤ u := ((And.right qi4) :);
                 (lt_irrefl _ (by linear_combination (mul_nonneg (sub_nonneg.mpr q3) (sub_nonneg.mpr q4)) + (mul_nonneg (sub_nonneg.mpr q5) (sub_nonneg.mpr q6)) + q7 + (mul_nonneg (sub_nonneg.mpr q8) (sub_nonneg.mpr q9)) + (mul_nonneg
                                    (sub_nonneg.mpr q10) (sub_nonneg.mpr q11)) : (0 : (NSA.Obj.El (fixed ℝ))) < 0) :)
               exact Classical.byContradiction q13)
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _
     let q2 := Scale.R.val (p a b)
     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
     let q6 := Tropic.Step.one q5
     let q8 := Q 510000000
     have q10 := fun (q7 : Tropic.Good q5 false false q8) => @Iff.mp (0 < q8) (¬Tropic.Good q5 true true q8) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q8) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q8 true q7)
     let q11 := Scale.v ledgerD
     have q12 := Tropic.Step.cmp_link q5 q11 q8 q6 (@And.right _ _ (@QS_cmp _)) q10
     have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q14 := Scale.Mod.mono mu (@Surf.coarse _ _ _ _ _ qi1 _ _ _ _ h)
     let q15 := @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) (Scale.R.val (Scale.res' G u q14))
     let q16 : (Tropic.Basis q5) := { base := 23, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => u - Scale.R.val (Scale.res G u)) fun h => q6) (Tropic.fork q5 2 (fun h => q2) (Tropic.fork q5 3 (fun h => q15) fun h =>
                                        Scale.R.val (2 * Scale.res' G u q14) ^ 2))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Scale.R.val (dim (Sector.obj t))) fun h => Scale.R.val ((2 * Scale.res' G u q14) ^ 2) * Scale.R.val (dim
       (Sector.obj t))) (Tropic.fork q5 7 (fun h => u) (Tropic.fork q5 8 (fun h => Scale.R.val (Scale.res G u)) fun h => Tropic.Op.sub q5 q2 (Scale.R.val ((2 * Scale.res' G u q14) ^ 2) * Scale.R.val (dim (Sector.obj t)))))) }
     have q17 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Scale.v G) q11)
     have q19 := Tropic.checked q5 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 23 7))))) 23 rfl rfl
     let q26 := Tropic.Step.two q5
     have q27 := Tropic.spot_intro q5 q16 8 (Scale.R.val (Scale.res G u)) 23 rfl rfl
     have q28 := Tropic.Op.scaleMul q5 2 (Scale.R.val (Scale.res G u)) q15 1 2 rfl (Tropic.Op.castRow q5 2)
     have q29 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q16 3 q15 23 rfl rfl) _ _ q27 _ _ q28
     have q30 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q5 q16 _ (@Tropic.Lin.radd q5 q16 _ _ (@Tropic.spot_intro q5 q16 0 _ 23 rfl rfl) _ _ q27 u _ (Tropic.spot_intro q5 q16 7 u 23 rfl rfl) (@Tropic.Op.subRow q5 u _))) 2
     have q31 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q29) _ q30
     have q33 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q16 1 q6 23 rfl rfl)
     have q34 := Tropic.Mag.ofUnit _ _ q11 _ (Tropic.Mag.negUnit _ _ _ q33)
     have q37 := Tropic.spot_intro q5 q16 9 (Tropic.Op.sub q5 q2 (Scale.R.val ((2 * Scale.res' G u q14) ^ 2) * Scale.R.val (dim (Sector.obj t))) :) 23 rfl rfl
     have q38 := @Iff.mp (q2 ≤ Scale.R.val ((2 * Scale.res' G u q14) ^ 2 * dim (Sector.obj t)) :) (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 (Scale.R.val ((2 * Scale.res' G u q14) ^ 2) * Scale.R.val (dim (Sector.obj t)))) :)
       (@Tropic.Op.leSub q5 q2 _) (@Iff.mp _ _ (@RTrop.le G _ _) d)
     have q42 := @Iff.mp _ (Tropic.Good q5 true false q2) (@RTrop.le G 0 (p a b)) n
     have q54 := Tropic.spot_intro q5 q16 5 (Scale.R.val (dim (Sector.obj t))) 23 rfl rfl
     have q66 := Tropic.spot_intro q5 q16 0 (u - Scale.R.val (Scale.res G u)) 23 rfl rfl
     have q75 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Scale.v G) q11)
     have q82 := fun (q1 : ¬Scale.Mod ledgerD q2) => have q22 := (fun (q3 : ¬Tropic.Cmp q5 (Scale.v G) u q6) => have q18 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 7 u 23 rfl rfl) _ _
       (Tropic.spot_intro q5 q16 1 q6 23 rfl rfl) mu (Tropic.Step.cmp_z _ _ _ _ q3) (Tropic.Mag.rightMark _ _ _ _ q17) :); have q20 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 1 q6 23 rfl rfl) _ _
       (Tropic.spot_intro q5 q16 7 u 23 rfl rfl) q3 q12 _ q18 q19 :); have q21 := (Tropic.Mag.joinOut _ _ _ _ q20 (@Tropic.Mag.forceOut q5 q16 _ q11 q6 _ (Tropic.spot_intro q5 q16 1 q6 23 rfl rfl) q2 _
       (@Tropic.spot_intro q5 q16 2 q2 23 rfl rfl) q1 q12 _ (@Tropic.Mag.weak q5 q16 _ _ q2 _ (@Tropic.spot_intro q5 q16 2 q2 23 rfl rfl) q6 _ (Tropic.spot_intro q5 q16 1 q6 23 rfl rfl) (@Scale.R.mod G _)
       (@Tropic.Step.cmp_z q5 q11 q2 q6 q1) (@Tropic.Mag.leftMark q5 _ _ q11 q17)) (@Tropic.checked q5 q16 _ 23 rfl rfl)) :); (Tropic.Mag.finish _ _ q21 :) :); have q23 := (Tropic.Op.impApp _ _ (@Scale.res_approx G u)
       (Classical.byContradiction q22) :); have q24 := (@Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 (u - Scale.R.val (Scale.res G u))) (@Iff.refl _) q23 :); have q44 := (fun (q41 : Tropic.Good q5 true true q2) =>
       Tropic.Step.cmp_z q5 q11 q2 q6 q1 (Tropic.Step.sign_zero _ _ q42 q41) :); have q46 := (fun (q36 : (¬Tropic.Promo q5 true q2 (Scale.R.val ((2 * Scale.res' G u q14) ^ 2) * Scale.R.val (dim (Sector.obj t))) :)) =>
       have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) (@Tropic.Lin.ofNotPromo q5 q16 q2 _ _ _ (@Tropic.spot_intro q5 q16 6 _ 23 rfl rfl) q36) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))
       (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q37 q38) :); have q40 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q16 _ q2 _ (@Tropic.Lin.radd q5 q16 _ _ (@Tropic.spot_intro q5 q16 9 _ 23 rfl rfl) _ _
       (@Tropic.spot_intro q5 q16 6 _ 23 rfl rfl) q2 _ (Tropic.spot_intro q5 q16 2 q2 23 rfl rfl) (@Tropic.Op.subRow q5 q2 _))) _ q39 :); (Tropic.Lin.finish q5 q16 true q2 true (Tropic.Pack.spot (Nat.pow 23 2))
       (Tropic.spot_intro q5 q16 2 q2 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))))) q40 0 (@Tropic.checked q5 q16 _ 23 rfl rfl) q44 :) :); have q47 := (Tropic.Step.promo_cmp _ _ _ _
       (Classical.byContradiction q46) :); have q49 := (fun (q35 : Tropic.Good q5 false false q15) => Tropic.Step.cmp_link _ q26 _ _ q47 (Tropic.Step.cmp_z q5 q11 q2 q6 q1) (@Tropic.Step.prod_left q5 _ _ _ rfl (@Iff.mpr _ _
       (@Tropic.Step.pow_zero_link q5 q15 _ 1 rfl) q35)) :); have q50 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q5 q16 3 q15 23 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 4 _ 23 rfl rfl) _ rfl q49 :);
       have q51 := (Tropic.Mag.ofUnit _ _ q11 _ (@Tropic.Mag.ofMul q5 q16 _ _ (@Tropic.spot_intro q5 q16 4 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 5 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 6 _ 23 rfl rfl) rfl
       (@Tropic.Step.cmp_link q5 q26 q2 _ q47 (Tropic.Step.cmp_z q5 q11 q2 q6 q1))) :); have q52 := (Tropic.Mag.ofUnit _ _ q11 _ q50 :); have q53 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q34 2) _
       (Tropic.Mag.plus _ _ _ _ q52 _ q51) :); have q57 := (fun (q55 : Tropic.Good q5 false false (Scale.R.val (dim (Sector.obj t)))) => Tropic.Step.cmp_link _ q26 _ _ q47 (Tropic.Step.cmp_z q5 q11 q2 q6 q1)
       (@Tropic.Step.prod_right q5 _ _ _ rfl q55) :); have q58 := (Tropic.Mag.weak _ _ _ _ _ _ q54 _ _ (Tropic.spot_intro q5 q16 1 q6 23 rfl rfl) wtmod q57 (Tropic.Mag.rootMark q5 q11) :); have q63 := (fun (q32 : Tropic.Cmp q5 q26 q15 u) =>
       have q59 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 q16 q11 _ (@Tropic.Mag.weak q5 q16 q11 q11 u _ (Tropic.spot_intro q5 q16 7 u 23 rfl rfl) q6 _ (Tropic.spot_intro q5 q16 1 q6 23 rfl rfl) mu
       (@Tropic.Step.cmp_link q5 q26 q15 u q32 q49) (@Tropic.Mag.rootMark q5 q11)) 2) _ q58 :); have q60 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 q16 q11 q26 q2 _ (Tropic.spot_intro q5 q16 2 q2 23 rfl rfl) _ _
       (@Tropic.spot_intro q5 q16 6 _ 23 rfl rfl) q47 (Tropic.Step.cmp_z q5 q11 q2 q6 q1) (@Tropic.Mag.twoMark q5 q11)) _ (@Tropic.Mag.times q5 q16 q11 _ (@Tropic.Mag.weak q5 q16 q11 q26 q15 _ (Tropic.spot_intro q5 q16 3 q15 23 rfl rfl) u _
       (Tropic.spot_intro q5 q16 7 u 23 rfl rfl) q32 q49 (@Tropic.Mag.twoMark q5 q11)) 2) :); have q61 := (Tropic.Mag.plus _ _ _ _ q53 _ (Tropic.Mag.plus _ _ _ _ q59 _ q60) :); have q62 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q5 q16 1 q6 23 rfl rfl) _ _ (Tropic.spot_intro q5 q16 2 q2 23 rfl rfl) q1 q12 _ q61 (@Tropic.checked q5 q16 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q62 :) :); have q64 := (Tropic.Lin.ofSmall _ _ false _ true _ _
       (Tropic.spot_intro q5 q16 7 u 23 rfl rfl) q63 :); have q65 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) q64 2 :); have q70 := (fun (q25 : ¬Tropic.Cmp q5 q26 q15 (u - Scale.R.val
       (Scale.res G u))) => have q67 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q66 q25) 2 :); have q68 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q15 _ q31) _
       (Tropic.Lin.plus _ _ _ _ _ q65 _ q67) :); (Tropic.Lin.finish q5 q16 false q15 true (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.spot_intro q5 q16 3 q15 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 8)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) 2) (Tropic.Pack.times
       (Tropic.Pack.spot (Nat.pow 23 0)) 2))) q68 0 (@Tropic.checked q5 q16 _ 23 rfl rfl) q49 :) :); have q71 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q70) q49 :); have q72 := (Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q5
       (Scale.v G) q11) _ q50 :); have q73 := (Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q5 (Scale.v G) q11) _ (@Tropic.Mag.ofMul q5 q16 _ _ (@Tropic.spot_intro q5 q16 4 _ 23 rfl rfl) _ _ q54 _ _ (@Tropic.spot_intro q5 q16 6 _ 23 rfl rfl) rfl
       (@Tropic.Step.cmp_link q5 q26 q2 _ q47 (Tropic.Step.cmp_z q5 q11 q2 q6 q1))) :); have q74 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q16 _ _ (@Tropic.Mag.times q5 q16 _ _ (@Tropic.Mag.ofUnit q5 q16 _ _
       (Tropic.Mag.negUnit _ _ _ q33)) 2) _ (@Tropic.Mag.strong q5 q16 _ q11 q6 _ (Tropic.spot_intro q5 q16 1 q6 23 rfl rfl) q2 _ (Tropic.spot_intro q5 q16 2 q2 23 rfl rfl) q1 q12)) _ (Tropic.Mag.plus _ _ _ _ q72 _ q73) :);
       have q76 := (Tropic.Mag.weak _ _ _ q26 _ _ (Tropic.spot_intro q5 q16 2 q2 23 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 6 _ 23 rfl rfl) q47 (Tropic.Step.cmp_z q5 q11 q2 q6 q1) q75 :); have q77 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q5 q16 3 q15 23 rfl rfl) _ _ q66 (Classical.byContradiction q70) q49 q75 :); have q78 := (Tropic.Mag.plus _ _ _ _ q76 _ (Tropic.Mag.times _ _ _ _ q77 2) :); have q79 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.plus q5 q16 _ _ (@Tropic.Mag.weak q5 q16 _ q11 _ _ q54 q6 _ (Tropic.spot_intro q5 q16 1 q6 23 rfl rfl) wtmod q57 (Tropic.Mag.rightMark _ _ _ _ q17)) _ (@Tropic.Mag.strong q5 q16 _ _ _ _ q66 q6 _
       (Tropic.spot_intro q5 q16 1 q6 23 rfl rfl) q24 q71)) _ q78 :); have q80 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 23 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 23 rfl rfl) q24 q71 _
       (Tropic.Mag.plus _ _ _ _ q74 _ q79) (@Tropic.checked q5 q16 _ 23 rfl rfl) :); have q81 := (Tropic.Mag.joinOut _ _ _ _ q80 (@Tropic.Mag.forceOut q5 q16 _ q11 q6 _ (Tropic.spot_intro q5 q16 1 q6 23 rfl rfl) q2 _
       (Tropic.spot_intro q5 q16 2 q2 23 rfl rfl) q1 q12 _ (@Tropic.Mag.weak q5 q16 _ _ q2 _ (Tropic.spot_intro q5 q16 2 q2 23 rfl rfl) q6 _ (Tropic.spot_intro q5 q16 1 q6 23 rfl rfl) (@Scale.R.mod G _) (Tropic.Step.cmp_z q5 q11 q2 q6 q1)
       (@Tropic.Mag.leftMark q5 _ _ q11 q17)) (@Tropic.checked q5 q16 _ 23 rfl rfl)) :); (Tropic.Mag.finish _ _ q81 :)
     exact Classical.byContradiction q82)
  refine ⟨wtmod,m₁ _ _,fun a b c d => ?_⟩
  have e : rock X a b c d t = p a b+p b c+p c d+p d a-p a c-p b d := by
    unfold rock p d2; (suffices q0 : ∀ (i : NSA.Obj.El (Sea A)), Flag.quadGap (Sector.see t (X a i)) (Sector.see t (X b i)) (Sector.see t (X c i)) (Sector.see t (X d i)) = e ((fun x => Sector.see t (X a x)) i) ((fun x => Sector.see t
                         (X b x)) i) + e ((fun x => Sector.see t (X b x)) i) ((fun x => Sector.see t (X c x)) i) + e ((fun x => Sector.see t (X c x)) i) ((fun x => Sector.see t (X d x)) i) + e ((fun x => Sector.see t (X d x)) i) ((fun x =>
                         Sector.see t (X a x)) i) - e ((fun x => Sector.see t (X a x)) i) ((fun x => Sector.see t (X c x)) i) - e ((fun x => Sector.see t (X b x)) i) ((fun x => Sector.see t (X d x)) i) from (by
                          set_option backward.isDefEq.respectTransparency false in
                          rename_i qi1 _
                          let q4 := internalSpace Dyn
                          have q17 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El (Sea A)) (q3 : Plot q2) => have q5 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) (Sector.obj t) q1 :); have q6 := (Plot.app
                            (@Sector.legal_see G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :); have q7 := (@legal_auto _ _ _ (@Sector.instAllLegal G κ C V) t q1 :); have q8 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                            (HFinset A)) a q1 :); have q9 := (Plot.app (Plot.app q6 q7) (Plot.app (Plot.app (l q1) q8) q3) :); have q10 := (Plot.app (Plot.app (@Flag.legal_quadGap G κ C q1) q5) q9 :); have q11 := (@legal_auto _ _ _
                            (NSA.instAllLegalEl (HFinset A)) b q1 :); have q12 := (Plot.app (Plot.app q6 q7) (Plot.app (Plot.app (l q1) q11) q3) :); have q13 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) c q1 :);
                            have q14 := (Plot.app (Plot.app q6 q7) (Plot.app (Plot.app (l q1) q13) q3) :); have q15 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) d q1 :); have q16 := (Plot.app (Plot.app q6 q7) (Plot.app (Plot.app
                            (l q1) q15) q3) :); (Plot.app (Plot.app (Plot.app q10 q12) q14) q16 :)
                          let q18 := Space.witness q4
                          have q19 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) q4 q18 (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Flag.quadGap (Sector.see t (X a i))
                            (Sector.see t (X b i)) (Sector.see t (X c i)) (Sector.see t (X d i))) q17
                          have q20 := @tick._proof_1 _ qi1
                          have q21 := @tape_nonempty A Reed
                          let q22 := HDist.measure (HDist.unif (Sea A))
                          have q23 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
                          have q24 := @Scale.instSmallProdObj _ _ _ q23 instSmallRootSheet
                          have q25 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
                          have q26 := @instAirArrOfSmallRoot _ _ (@instSmallRootOfLocTier _ qi1) (@instAirOfSmallRoot _ q25)
                          have q27 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q24 q26)
                          have q28 := @HMeasure.slim_of_testable _ q22 q27
                          have q29 := @instModMassMeasure (Sea A) G (HDist.unif (Sea A))
                          have q30 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval q22) (fun i => Flag.quadGap (Sector.see t (X a i)) (Sector.see t (X b i)) (Sector.see t (X c i)) (Sector.see t
                            (X d i))) q19
                          have q43 := fun (q31 : Probe) (q32 : NSA.Obj.El q31.obj → NSA.Obj.El (Sea A)) (q33 : Plot q32) => have q34 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) (Sector.obj t) q31 :); have q35 := (@legal_auto _ _ _
                            (@Obj.instAllLegal G κ C) V q31 :); have q36 := (@legal_auto _ _ _ (@Sector.instAllLegal G κ C V) t q31 :); have q37 := (Plot.app (Plot.app (@Sector.legal_see G κ C q31) q35) q36 :);
                            have q38 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) a q31 :); have q39 := (Plot.app q37 (Plot.app (Plot.app (l q31) q38) q33) :); have q40 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                            (HFinset A)) b q31 :); have q41 := (Plot.app q37 (Plot.app (Plot.app (l q31) q40) q33) :); (Plot.app (Plot.app (Plot.app (@legal_e G κ C q31) q34) q39) q41 :)
                          have q44 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) q4 q18 (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (Sector.see t (X a i)) (Sector.see t
                            (X b i))) q43
                          have q45 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval q22) (fun i => e (Sector.see t (X a i)) (Sector.see t (X b i))) q44
                          have q58 := fun (q46 : Probe) (q47 : NSA.Obj.El q46.obj → NSA.Obj.El (Sea A)) (q48 : Plot q47) => have q49 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) (Sector.obj t) q46 :); have q50 := (@legal_auto _ _ _
                            (@Obj.instAllLegal G κ C) V q46 :); have q51 := (@legal_auto _ _ _ (@Sector.instAllLegal G κ C V) t q46 :); have q52 := (Plot.app (Plot.app (@Sector.legal_see G κ C q46) q50) q51 :);
                            have q53 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) b q46 :); have q54 := (Plot.app q52 (Plot.app (Plot.app (l q46) q53) q48) :); have q55 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                            (HFinset A)) c q46 :); have q56 := (Plot.app q52 (Plot.app (Plot.app (l q46) q55) q48) :); (Plot.app (Plot.app (Plot.app (@legal_e G κ C q46) q49) q54) q56 :)
                          have q59 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) q4 q18 (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (Sector.see t (X b i)) (Sector.see t
                            (X c i))) q58
                          have q60 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval q22) (fun i => e (Sector.see t (X b i)) (Sector.see t (X c i))) q59
                          have q73 := fun (q61 : Probe) (q62 : NSA.Obj.El q61.obj → NSA.Obj.El (Sea A)) (q63 : Plot q62) => have q64 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) (Sector.obj t) q61 :); have q65 := (@legal_auto _ _ _
                            (@Obj.instAllLegal G κ C) V q61 :); have q66 := (@legal_auto _ _ _ (@Sector.instAllLegal G κ C V) t q61 :); have q67 := (Plot.app (Plot.app (@Sector.legal_see G κ C q61) q65) q66 :);
                            have q68 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) c q61 :); have q69 := (Plot.app q67 (Plot.app (Plot.app (l q61) q68) q63) :); have q70 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                            (HFinset A)) d q61 :); have q71 := (Plot.app q67 (Plot.app (Plot.app (l q61) q70) q63) :); (Plot.app (Plot.app (Plot.app (@legal_e G κ C q61) q64) q69) q71 :)
                          have q74 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) q4 q18 (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (Sector.see t (X c i)) (Sector.see t
                            (X d i))) q73
                          have q75 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval q22) (fun i => e (Sector.see t (X c i)) (Sector.see t (X d i))) q74
                          have q88 := fun (q76 : Probe) (q77 : NSA.Obj.El q76.obj → NSA.Obj.El (Sea A)) (q78 : Plot q77) => have q79 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) (Sector.obj t) q76 :); have q80 := (@legal_auto _ _ _
                            (@Obj.instAllLegal G κ C) V q76 :); have q81 := (@legal_auto _ _ _ (@Sector.instAllLegal G κ C V) t q76 :); have q82 := (Plot.app (Plot.app (@Sector.legal_see G κ C q76) q80) q81 :);
                            have q83 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) d q76 :); have q84 := (Plot.app q82 (Plot.app (Plot.app (l q76) q83) q78) :); have q85 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                            (HFinset A)) a q76 :); have q86 := (Plot.app q82 (Plot.app (Plot.app (l q76) q85) q78) :); (Plot.app (Plot.app (Plot.app (@legal_e G κ C q76) q79) q84) q86 :)
                          have q89 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) q4 q18 (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (Sector.see t (X d i)) (Sector.see t
                            (X a i))) q88
                          have q90 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval q22) (fun i => e (Sector.see t (X d i)) (Sector.see t (X a i))) q89
                          have q91 := Sums.add _ (Sums.add _ (Sums.add _ q45 q60) q75) q90
                          have q104 := fun (q92 : Probe) (q93 : NSA.Obj.El q92.obj → NSA.Obj.El (Sea A)) (q94 : Plot q93) => have q95 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) (Sector.obj t) q92 :); have q96 := (@legal_auto _ _ _
                            (@Obj.instAllLegal G κ C) V q92 :); have q97 := (@legal_auto _ _ _ (@Sector.instAllLegal G κ C V) t q92 :); have q98 := (Plot.app (Plot.app (@Sector.legal_see G κ C q92) q96) q97 :);
                            have q99 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) a q92 :); have q100 := (Plot.app q98 (Plot.app (Plot.app (l q92) q99) q94) :); have q101 := (Plot.app (Plot.app (@legal_e G κ C q92) q95) q100 :);
                            have q102 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) c q92 :); have q103 := (Plot.app q98 (Plot.app (Plot.app (l q92) q102) q94) :); (Plot.app q101 q103 :)
                          have q105 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) q4 q18 (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (Sector.see t (X a i)) (Sector.see t
                            (X c i))) q104
                          have q106 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval q22) (fun i => e (Sector.see t (X a i)) (Sector.see t (X c i))) q105
                          have q119 := fun (q107 : Probe) (q108 : NSA.Obj.El q107.obj → NSA.Obj.El (Sea A)) (q109 : Plot q108) => have q110 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) (Sector.obj t) q107 :);
                            have q111 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q107 :); have q112 := (@legal_auto _ _ _ (@Sector.instAllLegal G κ C V) t q107 :); have q113 := (Plot.app (Plot.app
                            (@Sector.legal_see G κ C q107) q111) q112 :); have q114 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) b q107 :); have q115 := (Plot.app q113 (Plot.app (Plot.app (l q107) q114) q109) :);
                            have q116 := (Plot.app (Plot.app (@legal_e G κ C q107) q110) q115 :); have q117 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) d q107 :); have q118 := (Plot.app q113 (Plot.app (Plot.app
                            (l q107) q117) q109) :); (Plot.app q116 q118 :)
                          have q120 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) q4 q18 (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (Sector.see t (X b i)) (Sector.see t
                            (X d i))) q119
                          have q121 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval q22) (fun i => e (Sector.see t (X b i)) (Sector.see t (X d i))) q120
                          have q122 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q28 q29 _ (@instSupportSupp (Sea A) q22)
                          have q123 := @Scale.instIsStrictOrderedRingR G
                          exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq ravg false) _ _ _ _ q30 (Sums.sub _ (Sums.sub _ q91 q106) q121) True.intro q0)); intro; rfl
  rw [e]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := p a b + p b c + p c d + p d a - p a c
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Q 510000000
   have q8 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q6 true q3)
   have q9 := Tropic.Step.cmp_link q5 (Scale.v ledgerD) q6 (Tropic.Step.one q5) (@And.right _ _ (@QS_cmp _)) q8
   let q11 := Tropic.Step.two q5
   let q12 := Scale.R.val q2 - Scale.R.val (p b d)
   have q13 := Tropic.spot_intro q5 ({ base := 23, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => q12) fun h => Scale.R.val (p b d))) (Tropic.fork q5 3 (fun h =>
                                         Scale.R.val (p a b)) (Tropic.fork q5 4 (fun h => Scale.R.val (p b c)) fun h => Scale.R.val (p a b) + Scale.R.val (p b c)))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => Scale.R.val (p c d))
     (Tropic.fork q5 7 (fun h => Scale.R.val (p a b + p b c) + Scale.R.val (p c d)) fun h => Scale.R.val (p d a))) (Tropic.fork q5 9 (fun h => Scale.R.val (p a b + p b c + p c d) + Scale.R.val (p d a)) (Tropic.fork q5 10 (fun h =>
     Scale.R.val (p a b + p b c + p c d + p d a) - Scale.R.val (p a c)) fun h => Scale.R.val (p a c)))) }) 3 (Scale.R.val (p a b)) 23 rfl rfl
   have q14 := Tropic.spot_intro q5 ({ base := 23, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => q12) fun h => Scale.R.val (p b d))) (Tropic.fork q5 3 (fun h =>
                                         Scale.R.val (p a b)) (Tropic.fork q5 4 (fun h => Scale.R.val (p b c)) fun h => Scale.R.val (p a b) + Scale.R.val (p b c)))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => Scale.R.val (p c d))
     (Tropic.fork q5 7 (fun h => Scale.R.val (p a b + p b c) + Scale.R.val (p c d)) fun h => Scale.R.val (p d a))) (Tropic.fork q5 9 (fun h => Scale.R.val (p a b + p b c + p c d) + Scale.R.val (p d a)) (Tropic.fork q5 10 (fun h =>
     Scale.R.val (p a b + p b c + p c d + p d a) - Scale.R.val (p a c)) fun h => Scale.R.val (p a c)))) }) 4 (Scale.R.val (p b c)) 23 rfl rfl
   have q15 := Tropic.spot_intro q5 ({ base := 23, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => q12) fun h => Scale.R.val (p b d))) (Tropic.fork q5 3 (fun h =>
                                         Scale.R.val (p a b)) (Tropic.fork q5 4 (fun h => Scale.R.val (p b c)) fun h => Scale.R.val (p a b) + Scale.R.val (p b c)))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => Scale.R.val (p c d))
     (Tropic.fork q5 7 (fun h => Scale.R.val (p a b + p b c) + Scale.R.val (p c d)) fun h => Scale.R.val (p d a))) (Tropic.fork q5 9 (fun h => Scale.R.val (p a b + p b c + p c d) + Scale.R.val (p d a)) (Tropic.fork q5 10 (fun h =>
     Scale.R.val (p a b + p b c + p c d + p d a) - Scale.R.val (p a c)) fun h => Scale.R.val (p a c)))) }) 5 (Scale.R.val (p a b) + Scale.R.val (p b c)) 23 rfl rfl
   have q16 := @Eq.refl (Hy ℝ) (Scale.R.val (p a b) + Scale.R.val (p b c))
   have q17 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q13 _ _ q14 _ _ q15 q16)
   have q18 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q5 _ _ _ q15 _ _ (@Tropic.spot_intro q5 _ 6 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 7 _ 23 rfl rfl) rfl)
   have q19 := Tropic.spot_intro q5 ({ base := 23, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => q12) fun h => Scale.R.val (p b d))) (Tropic.fork q5 3 (fun h =>
                                         Scale.R.val (p a b)) (Tropic.fork q5 4 (fun h => Scale.R.val (p b c)) fun h => Scale.R.val (p a b) + Scale.R.val (p b c)))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => Scale.R.val (p c d))
     (Tropic.fork q5 7 (fun h => Scale.R.val (p a b + p b c) + Scale.R.val (p c d)) fun h => Scale.R.val (p d a))) (Tropic.fork q5 9 (fun h => Scale.R.val (p a b + p b c + p c d) + Scale.R.val (p d a)) (Tropic.fork q5 10 (fun h =>
     Scale.R.val (p a b + p b c + p c d + p d a) - Scale.R.val (p a c)) fun h => Scale.R.val (p a c)))) }) 7 (Scale.R.val (p a b + p b c) + Scale.R.val (p c d)) 23 rfl rfl
   have q20 := Tropic.spot_intro q5 ({ base := 23, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => q12) fun h => Scale.R.val (p b d))) (Tropic.fork q5 3 (fun h =>
                                         Scale.R.val (p a b)) (Tropic.fork q5 4 (fun h => Scale.R.val (p b c)) fun h => Scale.R.val (p a b) + Scale.R.val (p b c)))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => Scale.R.val (p c d))
     (Tropic.fork q5 7 (fun h => Scale.R.val (p a b + p b c) + Scale.R.val (p c d)) fun h => Scale.R.val (p d a))) (Tropic.fork q5 9 (fun h => Scale.R.val (p a b + p b c + p c d) + Scale.R.val (p d a)) (Tropic.fork q5 10 (fun h =>
     Scale.R.val (p a b + p b c + p c d + p d a) - Scale.R.val (p a c)) fun h => Scale.R.val (p a c)))) }) 8 (Scale.R.val (p d a)) 23 rfl rfl
   have q21 := Tropic.spot_intro q5 ({ base := 23, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => q12) fun h => Scale.R.val (p b d))) (Tropic.fork q5 3 (fun h =>
                                         Scale.R.val (p a b)) (Tropic.fork q5 4 (fun h => Scale.R.val (p b c)) fun h => Scale.R.val (p a b) + Scale.R.val (p b c)))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => Scale.R.val (p c d))
     (Tropic.fork q5 7 (fun h => Scale.R.val (p a b + p b c) + Scale.R.val (p c d)) fun h => Scale.R.val (p d a))) (Tropic.fork q5 9 (fun h => Scale.R.val (p a b + p b c + p c d) + Scale.R.val (p d a)) (Tropic.fork q5 10 (fun h =>
     Scale.R.val (p a b + p b c + p c d + p d a) - Scale.R.val (p a c)) fun h => Scale.R.val (p a c)))) }) 9 (Scale.R.val (p a b + p b c + p c d) + Scale.R.val (p d a)) 23 rfl rfl
   have q22 := @Eq.refl (Hy ℝ) (Scale.R.val (p a b + p b c + p c d) + Scale.R.val (p d a))
   have q23 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q19 _ _ q20 _ _ q21 q22)
   have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 10 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 11 _ 23 rfl rfl) _ _ q21 (@Tropic.Op.subRow q5 _ _)) _ (@Tropic.Lin.radd q5 _ q12 _
     (@Tropic.spot_intro q5 _ 1 q12 23 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 2 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 10 _ 23 rfl rfl) (@Tropic.Op.subRow q5 _ _))
   have q25 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q17 _ q18) _ (Tropic.Lin.rzPlus _ _ _ q23 _ q24)
   have q30 := Tropic.spot_intro q5 ({ base := 23, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => q12) fun h => Scale.R.val (p b d))) (Tropic.fork q5 3 (fun h =>
                                         Scale.R.val (p a b)) (Tropic.fork q5 4 (fun h => Scale.R.val (p b c)) fun h => Scale.R.val (p a b) + Scale.R.val (p b c)))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => Scale.R.val (p c d))
     (Tropic.fork q5 7 (fun h => Scale.R.val (p a b + p b c) + Scale.R.val (p c d)) fun h => Scale.R.val (p d a))) (Tropic.fork q5 9 (fun h => Scale.R.val (p a b + p b c + p c d) + Scale.R.val (p d a)) (Tropic.fork q5 10 (fun h =>
     Scale.R.val (p a b + p b c + p c d + p d a) - Scale.R.val (p a c)) fun h => Scale.R.val (p a c)))) }) 0 (Tropic.Step.one q5) 23 rfl rfl
   have q31 := Tropic.spot_intro q5 ({ base := 23, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => q12) fun h => Scale.R.val (p b d))) (Tropic.fork q5 3 (fun h =>
                                         Scale.R.val (p a b)) (Tropic.fork q5 4 (fun h => Scale.R.val (p b c)) fun h => Scale.R.val (p a b) + Scale.R.val (p b c)))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => Scale.R.val (p c d))
     (Tropic.fork q5 7 (fun h => Scale.R.val (p a b + p b c) + Scale.R.val (p c d)) fun h => Scale.R.val (p d a))) (Tropic.fork q5 9 (fun h => Scale.R.val (p a b + p b c + p c d) + Scale.R.val (p d a)) (Tropic.fork q5 10 (fun h =>
     Scale.R.val (p a b + p b c + p c d + p d a) - Scale.R.val (p a c)) fun h => Scale.R.val (p a c)))) }) 1 q12 23 rfl rfl
   have q32 := Tropic.checked q5 ({ base := 23, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => q12) fun h => Scale.R.val (p b d))) (Tropic.fork q5 3 (fun h =>
                                      Scale.R.val (p a b)) (Tropic.fork q5 4 (fun h => Scale.R.val (p b c)) fun h => Scale.R.val (p a b) + Scale.R.val (p b c)))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => Scale.R.val (p c d))
     (Tropic.fork q5 7 (fun h => Scale.R.val (p a b + p b c) + Scale.R.val (p c d)) fun h => Scale.R.val (p d a))) (Tropic.fork q5 9 (fun h => Scale.R.val (p a b + p b c + p c d) + Scale.R.val (p d a)) (Tropic.fork q5 10 (fun h =>
     Scale.R.val (p a b + p b c + p c d + p d a) - Scale.R.val (p a c)) fun h => Scale.R.val (p a c)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 1)))))) 23 rfl rfl
   have q47 := Tropic.spot_intro q5 ({ base := 23, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => q12) fun h => Scale.R.val (p b d))) (Tropic.fork q5 3 (fun h =>
                                         Scale.R.val (p a b)) (Tropic.fork q5 4 (fun h => Scale.R.val (p b c)) fun h => Scale.R.val (p a b) + Scale.R.val (p b c)))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => Scale.R.val (p c d))
     (Tropic.fork q5 7 (fun h => Scale.R.val (p a b + p b c) + Scale.R.val (p c d)) fun h => Scale.R.val (p d a))) (Tropic.fork q5 9 (fun h => Scale.R.val (p a b + p b c + p c d) + Scale.R.val (p d a)) (Tropic.fork q5 10 (fun h =>
     Scale.R.val (p a b + p b c + p c d + p d a) - Scale.R.val (p a c)) fun h => Scale.R.val (p a c)))) }) 6 (Scale.R.val (p c d)) 23 rfl rfl
   have q59 := Tropic.spot_intro q5 ({ base := 23, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => q12) fun h => Scale.R.val (p b d))) (Tropic.fork q5 3 (fun h =>
                                         Scale.R.val (p a b)) (Tropic.fork q5 4 (fun h => Scale.R.val (p b c)) fun h => Scale.R.val (p a b) + Scale.R.val (p b c)))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => Scale.R.val (p c d))
     (Tropic.fork q5 7 (fun h => Scale.R.val (p a b + p b c) + Scale.R.val (p c d)) fun h => Scale.R.val (p d a))) (Tropic.fork q5 9 (fun h => Scale.R.val (p a b + p b c + p c d) + Scale.R.val (p d a)) (Tropic.fork q5 10 (fun h =>
     Scale.R.val (p a b + p b c + p c d + p d a) - Scale.R.val (p a c)) fun h => Scale.R.val (p a c)))) }) 11 (Scale.R.val (p a c)) 23 rfl rfl
   have q60 := Tropic.spot_intro q5 ({ base := 23, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => q12) fun h => Scale.R.val (p b d))) (Tropic.fork q5 3 (fun h =>
                                         Scale.R.val (p a b)) (Tropic.fork q5 4 (fun h => Scale.R.val (p b c)) fun h => Scale.R.val (p a b) + Scale.R.val (p b c)))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => Scale.R.val (p c d))
     (Tropic.fork q5 7 (fun h => Scale.R.val (p a b + p b c) + Scale.R.val (p c d)) fun h => Scale.R.val (p d a))) (Tropic.fork q5 9 (fun h => Scale.R.val (p a b + p b c + p c d) + Scale.R.val (p d a)) (Tropic.fork q5 10 (fun h =>
     Scale.R.val (p a b + p b c + p c d + p d a) - Scale.R.val (p a c)) fun h => Scale.R.val (p a c)))) }) 2 (Scale.R.val (p b d)) 23 rfl rfl
   have q68 := Tropic.checked q5 ({ base := 23, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => q12) fun h => Scale.R.val (p b d))) (Tropic.fork q5 3 (fun h =>
                                      Scale.R.val (p a b)) (Tropic.fork q5 4 (fun h => Scale.R.val (p b c)) fun h => Scale.R.val (p a b) + Scale.R.val (p b c)))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => Scale.R.val (p c d))
     (Tropic.fork q5 7 (fun h => Scale.R.val (p a b + p b c) + Scale.R.val (p c d)) fun h => Scale.R.val (p d a))) (Tropic.fork q5 9 (fun h => Scale.R.val (p a b + p b c + p c d) + Scale.R.val (p d a)) (Tropic.fork q5 10 (fun h =>
     Scale.R.val (p a b + p b c + p c d + p d a) - Scale.R.val (p a c)) fun h => Scale.R.val (p a c)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 1)))))) 23 rfl rfl
   have q70 := fun (q1 : ¬Scale.Mod ledgerD (Scale.R.val (q2 - p b d))) => have q27 := (Tropic.Step.cmp_z q5 (Scale.v ledgerD) q12 (Tropic.Step.one q5) q1 :); have q34 := (fun (q26 : Tropic.Cmp q5 q11 q12 (Scale.R.val (p a b))) =>
     have q28 := (Tropic.Mag.weak _ _ _ _ _ _ q13 _ _ (@Tropic.spot_intro q5 _ 0 _ 23 rfl rfl) (m₁ a b) (Tropic.Step.cmp_link _ _ _ _ q26 q27) (Tropic.Mag.rootMark q5 (Scale.v ledgerD)) :); have q29 := (Tropic.Mag.plus _ _ _ _ q28 _
     (@Tropic.Mag.weak q5 _ _ q11 q12 _ (@Tropic.spot_intro q5 _ 1 q12 23 rfl rfl) _ _ q13 q26 q27 (@Tropic.Mag.twoMark q5 _)) :); have q33 := (Tropic.Mag.forceOut _ _ _ _ _ _ q30 _ _ q31 q1 q9 _ q29 q32 :);
     (Tropic.Mag.finish _ _ q33 :) :); have q39 := (fun (q35 : Tropic.Cmp q5 q11 q12 (Scale.R.val (p b c))) => have q36 := (Tropic.Mag.weak _ _ _ _ _ _ q14 _ _ q30 (m₁ b c) (Tropic.Step.cmp_link _ _ _ _ q35 q27) (Tropic.Mag.rootMark q5
     (Scale.v ledgerD)) :); have q37 := (Tropic.Mag.plus _ _ _ _ q36 _ (@Tropic.Mag.weak q5 _ _ q11 q12 _ q31 _ _ q14 q35 q27 (@Tropic.Mag.twoMark q5 _)) :); have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _ q30 _ _ q31 q1 q9 _ q37
     (@Tropic.checked q5 _ _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q38 :) :); have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q13 q34) (Tropic.Pack.spot (Nat.pow 23 4))
     (Tropic.Lin.ofSmall _ _ false _ false _ _ q14 q39) :); have q41 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q12 _ q25) _ q40 :); have q46 := (fun (q42 : Tropic.Cmp q5 q11 q12 (Scale.R.val (p c d))) =>
     have q43 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 6 _ 23 rfl rfl) _ _ q30 (m₁ c d) (Tropic.Step.cmp_link _ _ _ _ q42 q27) (Tropic.Mag.rootMark q5 (Scale.v ledgerD)) :); have q44 := (Tropic.Mag.plus _ _ _ _ q43 _
     (@Tropic.Mag.weak q5 _ _ q11 q12 _ q31 _ _ (@Tropic.spot_intro q5 _ 6 _ 23 rfl rfl) q42 q27 (@Tropic.Mag.twoMark q5 _)) :); have q45 := (Tropic.Mag.forceOut _ _ _ _ _ _ q30 _ _ q31 q1 q9 _ q44 (@Tropic.checked q5 _ _ 23 rfl rfl) :);
     (Tropic.Mag.finish _ _ q45 :) :); have q52 := (fun (q48 : Tropic.Cmp q5 q11 q12 (Scale.R.val (p d a))) => have q49 := (Tropic.Mag.weak _ _ _ _ _ _ q20 _ _ q30 (m₁ d a) (Tropic.Step.cmp_link _ _ _ _ q48 q27) (Tropic.Mag.rootMark q5
     (Scale.v ledgerD)) :); have q50 := (Tropic.Mag.plus _ _ _ _ q49 _ (@Tropic.Mag.weak q5 _ _ q11 q12 _ q31 _ _ q20 q48 q27 (@Tropic.Mag.twoMark q5 _)) :); have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _ q30 _ _ q31 q1 q9 _ q50
     (@Tropic.checked q5 _ _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q51 :) :); have q53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q47 q46) (Tropic.Pack.spot (Nat.pow 23 8))
     (Tropic.Lin.ofSmall _ _ false _ false _ _ q20 q52) :); have q58 := (fun (q54 : Tropic.Cmp q5 q11 q12 (Scale.R.val (p a c))) => have q55 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 11 _ 23 rfl rfl) _ _ q30 (m₁ a c)
     (Tropic.Step.cmp_link _ _ _ _ q54 q27) (Tropic.Mag.rootMark q5 (Scale.v ledgerD)) :); have q56 := (Tropic.Mag.plus _ _ _ _ q55 _ (@Tropic.Mag.weak q5 _ _ q11 q12 _ q31 _ _ (@Tropic.spot_intro q5 _ 11 _ 23 rfl rfl) q54 q27
     (@Tropic.Mag.twoMark q5 _)) :); have q57 := (Tropic.Mag.forceOut _ _ _ _ _ _ q30 _ _ q31 q1 q9 _ q56 (@Tropic.checked q5 _ _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q57 :) :); have q64 := (fun (q10 : ¬Tropic.Cmp q5 q11 q12 (Scale.R.val
     (p b d))) => have q61 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q59 q58) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))
     (Tropic.Lin.ofSmall _ _ false _ true _ _ q60 q10) :); have q62 := (Tropic.Lin.plus _ _ _ _ _ q41 _ (Tropic.Lin.plus _ _ _ _ _ q53 _ q61) :); (Tropic.Lin.finish q5
     ({ base := 23, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => q12) fun h => Scale.R.val (p b d))) (Tropic.fork q5 3 (fun h => Scale.R.val (p a b)) (Tropic.fork q5 4
          (fun h => Scale.R.val (p b c)) fun h => Scale.R.val (p a b) + Scale.R.val (p b c)))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => Scale.R.val (p c d)) (Tropic.fork q5 7 (fun h => Scale.R.val (p a b + p b c) + Scale.R.val (p c d))
     fun h => Scale.R.val (p d a))) (Tropic.fork q5 9 (fun h => Scale.R.val (p a b + p b c + p c d) + Scale.R.val (p d a)) (Tropic.fork q5 10 (fun h => Scale.R.val (p a b + p b c + p c d + p d a) - Scale.R.val (p a c)) fun h => Scale.R.val
     (p a c)))) }) false q12 false (Tropic.Pack.spot (Nat.pow 23 1)) (@Tropic.spot_intro q5 _ 1 q12 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot
     (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 4))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 2)))))) q62 0 (@Tropic.checked q5 _ _ 23 rfl rfl) q27 :) :); have q65 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q64) q27 :); have q66 := (Tropic.Mag.weak _ _ _ _ _ _ q60 _ _ q30 (m₁ b d) q65
     (Tropic.Mag.rootMark q5 (Scale.v ledgerD)) :); have q67 := (Tropic.Mag.plus _ _ _ _ q66 _ (@Tropic.Mag.weak q5 _ _ q11 q12 _ q31 _ _ q60 (Classical.byContradiction q64) q27 (@Tropic.Mag.twoMark q5 _)) :);
     have q69 := (Tropic.Mag.forceOut _ _ _ _ _ _ q30 _ _ q31 q1 q9 _ q67 q68 :); (Tropic.Mag.finish _ _ q69 :)
   exact Classical.byContradiction q70)

variable {s : HFinset A} {i : A} {J : NSA.Obj.{0}} [Testable J] [Nonempty J] {t : J → V.Sector}

theorem Roll.cool (h : Surf T f X m) (r : Roll X m s i t) :
    ∃ (K : NSA.Obj.{0}) (_ : ledgerD.Small K) (_ : G.Small K) (_ : Nonempty K)
      (v : K → V.Sector), Roll X m s i v := by
  have l : Legal X := h.legal
  have lt : Legal t := r.legal
  classical
  let H := HFinset A
  let F (p : (H ×ᵢ H) ×ᵢ (H ×ᵢ H) ×ᵢ (H ×ᵢ H)) (j : J) :=
    if ifst (ifst p) = ∅ then wt (t j)
    else if isnd (ifst p) = ∅ then tick X i (t j)
    else rock X (ifst (ifst (isnd p))) (isnd (ifst (isnd p)))
      (ifst (isnd (isnd p))) (isnd (isnd (isnd p))) (t j)
  have mf p j : ledgerD.Mod (F p j).val := by
    obtain ⟨a,b,c⟩ := observer_mod h i (t j); unfold F
    split; exact a
    split; exact b
    exact c ..
  let δ := m/G.res ledgerD.v
  obtain ⟨K,sm,g,_,n,x,w⟩ := Scale.empirical h.coarse ((Air.log _).mono root_le_ledger)
    (HDist.unif J) F (by exact fun I => plot_fun fun J_1 r x a => plot_fun fun J_2 r x_1 a => plot_ite (Plot.app (Plot.app (Plot.app (legal_internal_eq J_2) (legal_auto H J_2)) (Transfer.Prog.plot_read
                           ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push
                           ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty H) H) J_2) (Transfer.Prog.plot_read
                           ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push
                           ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (H ×ᵢ H)) ((H ×ᵢ H) ×ᵢ H ×ᵢ H)) J_2) (Plot.app
                           (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (plot_id J_2)))))))) (legal_auto ∅ J_2)) (Plot.app (Plot.app (legal_wt J_2) (legal_auto V J_2)) (Plot.app (lt J_2) ‹Plot x_1›)) (plot_ite (Plot.app
      (Plot.app (Plot.app (legal_internal_eq J_2) (legal_auto H J_2)) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push
      ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
      (GermKit.U.standard Type) Transfer.Prog.empty H) H) J_2) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push
      ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
      (GermKit.U.standard Type) Transfer.Prog.empty (H ×ᵢ H)) ((H ×ᵢ H) ×ᵢ H ×ᵢ H)) J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (plot_id J_2)))))))) (legal_auto ∅ J_2)) (Plot.app (Plot.app (Plot.app
      (legal_tick J_2) (l J_2)) (legal_auto i J_2)) (Plot.app (lt J_2) ‹Plot x_1›)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_rock J_2) (l J_2)) (Transfer.Prog.plot_read
      ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push
      ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (HFinset A)) H) J_2) (Transfer.Prog.plot_read
      ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1)
      (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
         (GermKit.U.standard Type) Transfer.Prog.empty (HFinset A ×ᵢ H)) (H ×ᵢ H)) J_2) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty (H ×ᵢ H)) ((HFinset A ×ᵢ H) ×ᵢ H ×ᵢ H)) J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2)
        (plot_id J_2)))))))))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty H) (HFinset A)) J_2) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (H ×ᵢ HFinset A)) (H ×ᵢ H)) J_2) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (H ×ᵢ H)) ((H ×ᵢ HFinset A) ×ᵢ H ×ᵢ H)) J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (plot_id J_2)))))))))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (HFinset A)) H) J_2) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
      (GermKit.U.standard Type) Transfer.Prog.empty
        (H ×ᵢ H)) (HFinset A ×ᵢ H)) J_2) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (H ×ᵢ H)) ((H ×ᵢ H) ×ᵢ HFinset A ×ᵢ H)) J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (plot_id J_2)))))))))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty H) (HFinset A)) J_2) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (H ×ᵢ H)) (H ×ᵢ HFinset A)) J_2) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (H ×ᵢ H)) ((H ×ᵢ H) ×ᵢ H ×ᵢ HFinset A)) J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (plot_id J_2)))))))))) (Plot.app (lt J_2) ‹Plot x_1›)))) mf δ
    (by unfold δ; (set_option backward.isDefEq.respectTransparency false in
                   rename_i qi1 _ _
                   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                   let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                   let q5 := Tropic.Step.one q4
                   let q6 := Scale.R.val (Scale.res G (Scale.v ledgerD))
                   have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                   have q8 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Scale.v ledgerD - q6) (Tropic.fork q4 1 (fun h => q5) fun h => q6)) (Tropic.fork q4 3 (fun h => Scale.v ledgerD)
                     (Tropic.fork q4 4 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v ledgerD))) }) 0 (Scale.v ledgerD - q6) 15 rfl rfl
                   have q9 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Scale.v ledgerD - q6) (Tropic.fork q4 1 (fun h => q5) fun h => q6)) (Tropic.fork q4 3 (fun h => Scale.v ledgerD)
                     (Tropic.fork q4 4 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v ledgerD))) }) 2 q6 15 rfl rfl
                   have q10 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Scale.v ledgerD - q6) (Tropic.fork q4 1 (fun h => q5) fun h => q6)) (Tropic.fork q4 3 (fun h => Scale.v ledgerD)
                     (Tropic.fork q4 4 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v ledgerD))) }) 3 (Scale.v ledgerD) 15 rfl rfl
                   have q11 := Tropic.Lin.radd _ _ _ _ q8 _ _ q9 _ _ q10 (Tropic.Op.subRow q4 (Scale.v ledgerD) q6)
                   have q12 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale q4 _ _ _ (@Tropic.spot_intro q4 _ 4 _ 15 rfl rfl) q5 _ (@Tropic.spot_intro q4 _ 1 q5 15 rfl rfl) 1 2 (@Tropic.Op.castRow q4 2)) _ (@Tropic.Lin.radd q4 _ _ _
                     (@Tropic.spot_intro q4 _ 5 _ 15 rfl rfl) _ _ q10 _ _ (@Tropic.spot_intro q4 _ 4 _ 15 rfl rfl) (@Tropic.Op.subRow q4 _ _))
                   have q13 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzPlus _ _ _ q11 _ q12)
                   let q17 := Tropic.Step.zero q4
                   have q18 := Iff.mp (@RTrop.lt G 0 m) (@Surf.pos _ _ _ _ _ qi1 _ _ _ _ h)
                   have q20 := fun (q16 : Tropic.Good q4 false false (Scale.R.val m)) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val m)) (¬Tropic.Good q4 true true (Scale.R.val m)) (Tropic.Op.ltNot q4 q17
                     (Scale.R.val m)) q18 (Tropic.Step.of_zero q4 (Scale.R.val m) true q16)
                   let q22 := Tropic.Op.inv q4 q6
                   let q24 := Q 510000000
                   have q26 := fun (q23 : Tropic.Good q4 false false q24) => @Iff.mp (0 < q24) (¬Tropic.Good q4 true true q24) (Tropic.Op.ltNot q4 q17 q24) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q4 q24 true q23)
                   have q27 := Tropic.Step.cmp_link q4 (Scale.v ledgerD) q24 q5 (@And.right _ _ (@QS_cmp _)) q26
                   let q28 := Tropic.Step.two q4
                   have q33 := fun (q31 : ¬Tropic.Good q4 true false (Scale.R.val m)) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val m)) (¬Tropic.Good q4 true true (Scale.R.val m)) (Tropic.Op.ltNot q4 q17
                     (Scale.R.val m)) q18 (Tropic.Step.sign_cover _ _ q31)
                   have q44 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Scale.v ledgerD - q6) (Tropic.fork q4 1 (fun h => q5) fun h => q6)) (Tropic.fork q4 3 (fun h => Scale.v ledgerD)
                     (Tropic.fork q4 4 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v ledgerD))) }) 5 (Tropic.Op.sub q4 2 (Scale.v ledgerD)) 15 rfl rfl
                   have q45 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 2 (Scale.v ledgerD))) (Tropic.Op.leSub q4 2 (Scale.v ledgerD)) (Scale.two_le (QS 510000000))
                   have q50 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Scale.v ledgerD - q6) (Tropic.fork q4 1 (fun h => q5) fun h => q6)) (Tropic.fork q4 3 (fun h => Scale.v ledgerD)
                     (Tropic.fork q4 4 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v ledgerD))) }) 1 q5 15 rfl rfl
                   have q51 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q5 (Scale.v ledgerD - q6)) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) (@Surf.coarse G κ C V A qi1 T f X m h))
                   have q53 := Tropic.checked q4 ({ base := 15, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Scale.v ledgerD - q6) (Tropic.fork q4 1 (fun h => q5) fun h => q6)) (Tropic.fork q4 3 (fun h => Scale.v ledgerD)
                     (Tropic.fork q4 4 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v ledgerD))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))
                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) 15 rfl rfl
                   have q55 := fun (q1 : ¬0 < m / Scale.res G (Scale.v ledgerD)) => have q37 := (fun (q35 : ¬Tropic.Good q4 true true (Scale.R.val m / q6)) => q1 (@Iff.mpr _ _ (@RTrop.lt G _ _) (@Iff.mpr _ _
                     (@Tropic.Op.ltNot q4 q17 _) q35)) :); have q42 := (fun (q14 : Tropic.Promo q4 true q5 q6) => have q30 := (fun (q21 : Tropic.Good q4 false false q22) => Tropic.Step.cmp_link _ q28 _ _
                     (Tropic.Step.promo_cmp _ _ _ _ q14) q27 (@Iff.mp _ _ (@Tropic.Step.inv_good q4 q6 q22 rfl _ _) q21) :); have q40 := (fun (q15 : Tropic.Good q4 true false q6) => have q34 := (Tropic.Step.prod_sign q4 (Scale.R.val m) q22
                     (Scale.R.val m / q6) (Tropic.Op.divRow q4 (Scale.R.val m) q6) false false (Classical.byContradiction q33) (@Iff.mpr _ _ (@Tropic.Step.inv_good q4 q6 q22 rfl _ _) q15) :); have q38 := (Tropic.Step.sign_zero _ _ q34
                     (Classical.byContradiction q37) :); (Tropic.Step.prod_nz q4 (Scale.R.val m) q22 (Scale.R.val m / q6) (Tropic.Op.divRow q4 (Scale.R.val m) q6) q20 q30 q38 :) :); (Tropic.Step.promo_sign _ _ _ _ q14
                     (Tropic.Step.sign_cover _ _ q40) :) :); have q43 := (Tropic.Lin.plus _ _ _ _ _ q13 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q9 q42) :); have q48 := (fun
                     (q2 : ¬Tropic.Promo q4 true q5 (Scale.v ledgerD - q6)) => have q46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q8 q2) (Tropic.Pack.swap
                     (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q44 q45) :); (Tropic.Lin.finish q4
                     ({ base := 15, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Scale.v ledgerD - q6) (Tropic.fork q4 1 (fun h => q5) fun h => q6)) (Tropic.fork q4 3 (fun h => Scale.v ledgerD) (Tropic.fork q4 4 (fun h => 2) fun h =>
                     Tropic.Op.sub q4 2 (Scale.v ledgerD))) }) true q5 true (Tropic.Pack.spot (Nat.pow 15 1)) (@Tropic.spot_intro q4 _ 1 q5 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                     (Nat.pow 15 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap
                     (Tropic.Pack.spot (Nat.pow 15 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))))
                     (Tropic.Lin.plus _ _ _ _ _ q43 _ q46) 1 (@Tropic.checked q4 _ _ 15 rfl rfl) (Tropic.Step.pos_one q4) :) :); have q49 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q48) :);
                     have q52 := (Tropic.Mag.weak _ _ _ q28 _ _ q50 _ _ q8 q49 q27 (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q54 := (Tropic.Mag.forceOut _ _ _ _ _ _ q8 _ _ q50 q51 (Tropic.Step.cmp_link _ q28 _ _ q49 q27) _ q52 q53 :);
                     (Tropic.Mag.finish _ _ q54 :)
                   exact Classical.byContradiction q55)) (by unfold δ; (set_option backward.isDefEq.respectTransparency false in
                                                                        rename_i qi1 _ _
                                                                        let q2 := Scale.v ledgerD
                                                                        let q3 := (Scale.R.val (m / Scale.res G q2))⁻¹
                                                                        have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                        let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                        let q7 := Tropic.Step.two q6
                                                                        let q8 := Scale.R.val (Scale.res G q2)
                                                                        let q9 := Tropic.Step.one q6
                                                                        have q10 := Tropic.spot_intro q6 ({ base := 19, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q2 - q8) fun h => q9) (Tropic.fork q6 2 (fun h =>
                                                                                                              q8) fun h => Tropic.Op.inv q6 q8)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Scale.R.val m) fun h => Scale.R.val m / q8)
                                                                          (Tropic.fork q6 6 (fun h => q3) (Tropic.fork q6 7 (fun h => q2) fun h => Tropic.Step.cost q6 q2))) }) 0 (q2 - q8) 19 rfl rfl
                                                                        have q11 := Tropic.spot_intro q6 ({ base := 19, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q2 - q8) fun h => q9) (Tropic.fork q6 2 (fun h =>
                                                                                                              q8) fun h => Tropic.Op.inv q6 q8)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Scale.R.val m) fun h => Scale.R.val m / q8)
                                                                          (Tropic.fork q6 6 (fun h => q3) (Tropic.fork q6 7 (fun h => q2) fun h => Tropic.Step.cost q6 q2))) }) 2 q8 19 rfl rfl
                                                                        have q12 := Tropic.spot_intro q6 ({ base := 19, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q2 - q8) fun h => q9) (Tropic.fork q6 2 (fun h =>
                                                                                                              q8) fun h => Tropic.Op.inv q6 q8)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Scale.R.val m) fun h => Scale.R.val m / q8)
                                                                          (Tropic.fork q6 6 (fun h => q3) (Tropic.fork q6 7 (fun h => q2) fun h => Tropic.Step.cost q6 q2))) }) 7 q2 19 rfl rfl
                                                                        have q13 := Tropic.Lin.radd _ _ _ _ q10 _ _ q11 _ _ q12 (Tropic.Op.subRow q6 q2 q8)
                                                                        have q14 := Tropic.Lin.ofZero _ _ false q8 _ (Tropic.Lin.rzNeg _ _ _ q13)
                                                                        let q17 := Q 510000000
                                                                        have q19 := fun (q16 : Tropic.Good q6 false false q17) => @Iff.mp (0 < q17) (¬Tropic.Good q6 true true q17) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q17)
                                                                          (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q6 q17 true q16)
                                                                        have q20 := Tropic.Step.cmp_link q6 q2 q17 q9 (@And.right _ _ (@QS_cmp _)) q19
                                                                        have q21 := Tropic.spot_intro q6 ({ base := 19, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q2 - q8) fun h => q9) (Tropic.fork q6 2 (fun h =>
                                                                                                              q8) fun h => Tropic.Op.inv q6 q8)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Scale.R.val m) fun h => Scale.R.val m / q8)
                                                                          (Tropic.fork q6 6 (fun h => q3) (Tropic.fork q6 7 (fun h => q2) fun h => Tropic.Step.cost q6 q2))) }) 1 q9 19 rfl rfl
                                                                        have q22 := Tropic.Mag.ofUnit _ _ q2 _ (Tropic.Mag.ofOne _ _ _ q21)
                                                                        have q23 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q22 2) _ (@Tropic.Mag.marked q6 _ q2 q2 _ (@Tropic.spot_intro q6 _ 8 _ 19 rfl rfl)
                                                                          (@Tropic.Mag.rootMark q6 q2))
                                                                        have q25 := Tropic.Step.inv_good q6 (Scale.R.val m / q8) q3 rfl false false
                                                                        have q35 := Tropic.spot_intro q6 ({ base := 19, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q2 - q8) fun h => q9) (Tropic.fork q6 2 (fun h =>
                                                                                                              q8) fun h => Tropic.Op.inv q6 q8)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Scale.R.val m) fun h => Scale.R.val m / q8)
                                                                          (Tropic.fork q6 6 (fun h => q3) (Tropic.fork q6 7 (fun h => q2) fun h => Tropic.Step.cost q6 q2))) }) 4 (Scale.R.val m) 19 rfl rfl
                                                                        have q36 := Tropic.spot_intro q6 ({ base := 19, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q2 - q8) fun h => q9) (Tropic.fork q6 2 (fun h =>
                                                                                                              q8) fun h => Tropic.Op.inv q6 q8)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Scale.R.val m) fun h => Scale.R.val m / q8)
                                                                          (Tropic.fork q6 6 (fun h => q3) (Tropic.fork q6 7 (fun h => q2) fun h => Tropic.Step.cost q6 q2))) }) 3 (Tropic.Op.inv q6 q8) 19 rfl rfl
                                                                        have q37 := Tropic.spot_intro q6 ({ base := 19, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q2 - q8) fun h => q9) (Tropic.fork q6 2 (fun h =>
                                                                                                              q8) fun h => Tropic.Op.inv q6 q8)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Scale.R.val m) fun h => Scale.R.val m / q8)
                                                                          (Tropic.fork q6 6 (fun h => q3) (Tropic.fork q6 7 (fun h => q2) fun h => Tropic.Step.cost q6 q2))) }) 5 (Scale.R.val m / q8) 19 rfl rfl
                                                                        have q43 := fun (q41 : ¬Tropic.Cmp q6 q2 q9 (Scale.R.val m)) => @Iff.mp _ (¬¬Grow q2 1 (Scale.R.val m)) (Iff.refl (¬Scale.Tiny ledgerD (Scale.R.val m)))
                                                                          (@Surf.big _ _ _ _ _ qi1 _ _ _ _ h) (@Iff.mpr _ _ (@Iff.refl _) q41)
                                                                        have q44 := Tropic.Mag.weak _ _ _ _ _ _ q21 _ _ q35 (Classical.byContradiction q43) q20 (Tropic.Mag.rootMark q6 q2)
                                                                        have q54 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q6 (Scale.v G) q2) _ (Tropic.Mag.ofOne _ _ _ q21)
                                                                        have q60 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Scale.v G) q2)
                                                                        have q61 := Tropic.Mag.weak _ _ _ _ _ _ q21 _ _ q35 (Classical.byContradiction q43) q20 (Tropic.Mag.rightMark _ _ _ _ q60)
                                                                        have q62 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Scale.v G) q2)
                                                                        have q69 := fun (q1 : ¬Scale.Mod ledgerD q3) => have q29 := (fun (q24 : Tropic.Good q6 false false q8) => have q26 := (Iff.mpr
                                                                          (@Tropic.Step.inv_good q6 q8 _ rfl _ _) q24 :); have q27 := (Tropic.Step.prod_right _ (Scale.R.val m) _ (Scale.R.val m / q8) (Tropic.Op.divRow q6
                                                                          (Scale.R.val m) q8) q26 :); (Tropic.Step.cmp_z q6 q2 q3 q9 q1 (Iff.mpr q25 q27) :) :); have q34 := (fun (q32 : Tropic.Good q6 false false (Scale.R.val m / q8)) =>
                                                                          Tropic.Step.cmp_z q6 q2 q3 q9 q1 (@Iff.mpr _ _ q25 q32) :); have q38 := (Tropic.Mag.ofMul _ _ _ _ q35 _ _ q36 _ _ q37 (Tropic.Op.divRow q6 (Scale.R.val m) q8) q34 :);
                                                                          have q39 := (Tropic.Mag.ofUnit _ _ q2 _ (Tropic.Mag.negUnit _ _ _ q38) :); have q40 := (Tropic.Mag.ofUnit _ _ q2 _ (@Tropic.Mag.negUnit q6 _ _
                                                                          (@Tropic.Mag.ofInv q6 _ _ _ q37 q3 _ (@Tropic.spot_intro q6 _ 6 q3 19 rfl rfl) rfl q34)) :); have q49 := (fun (q15 : Tropic.Cmp q6 q7 q8 q2) =>
                                                                          have q30 := (Tropic.Mag.weak _ _ _ q7 _ _ q12 _ _ (@Tropic.spot_intro q6 _ 8 _ 19 rfl rfl) (Tropic.Step.cost_lb q6 q2) (Tropic.Step.cmp_link _ _ _ _ q15 q29)
                                                                          (Tropic.Mag.twoMark q6 q2) :); have q31 := (Tropic.Mag.plus _ _ _ _ q30 _ (@Tropic.Mag.ofUnit q6 _ q2 _ (@Tropic.Mag.ofInv q6 _ q8 _ q11 _ _
                                                                          (@Tropic.spot_intro q6 _ 3 _ 19 rfl rfl) rfl q29)) :); have q45 := (Tropic.Mag.plus _ _ _ _ q44 _ (@Tropic.Mag.weak q6 _ q2 q7 q8 _ q11 q2 _ q12 q15 q29
                                                                          (Tropic.Mag.twoMark q6 q2)) :); have q46 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q39 _ q40) _ q45 :); have q47 := (Tropic.Mag.plus _ _ _ _
                                                                          (Tropic.Mag.plus _ _ _ _ q23 _ q31) _ q46 :); have q48 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 1 q9 19 rfl rfl) _ _
                                                                          (@Tropic.spot_intro q6 _ 6 q3 19 rfl rfl) q1 q20 _ q47 (@Tropic.checked q6 _ _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q48 :) :); have q52 := (fun
                                                                          (q4 : ¬Tropic.Cmp q6 q7 q8 (q2 - q8)) => have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))
                                                                          (Tropic.Lin.ofSmall _ _ false _ true _ _ q12 q49) (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q10 q4) :); (Tropic.Lin.finish q6
                                                                          ({ base := 19, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q2 - q8) fun h => q9) (Tropic.fork q6 2 (fun h => q8) fun h =>
                                                                               Tropic.Op.inv q6 q8)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Scale.R.val m) fun h => Scale.R.val m / q8) (Tropic.fork q6 6 (fun h => q3) (Tropic.fork q6 7
                                                                          (fun h => q2) fun h => Tropic.Step.cost q6 q2))) }) false q8 true (Tropic.Pack.spot (Nat.pow 19 2)) (@Tropic.spot_intro q6 _ 2 q8 19 rfl rfl) (Tropic.Pack.plus
                                                                          (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                          (Nat.pow 19 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Lin.plus _ _ _ _ _ q14 _ q50) 0
                                                                          (@Tropic.checked q6 _ _ 19 rfl rfl) q29 :) :); have q53 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q52) q29 :); have q55 := (Tropic.Mag.ofUnit _ _
                                                                          (Tropic.Mag.join q6 (Scale.v G) q2) _ (@Tropic.Mag.ofInv q6 _ q8 _ q11 _ _ q36 rfl q29) :); have q56 := (Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q6 (Scale.v G) q2) _
                                                                          (Tropic.Mag.negUnit _ _ _ q38) :); have q57 := (Tropic.Mag.plus _ _ _ _ q54 _ (Tropic.Mag.plus _ _ _ _ q55 _ q56) :); have q58 := (Tropic.Mag.ofUnit _ _
                                                                          (Tropic.Mag.join q6 (Scale.v G) q2) _ (@Tropic.Mag.negUnit q6 _ _ (@Tropic.Mag.ofInv q6 _ _ _ q37 q3 _ (@Tropic.spot_intro q6 _ 6 q3 19 rfl rfl) rfl q34)) :);
                                                                          have q59 := (Tropic.Mag.plus _ _ _ _ q58 _ (@Tropic.Mag.strong q6 _ _ q2 q9 _ q21 q3 _ (@Tropic.spot_intro q6 _ 6 q3 19 rfl rfl) q1 q20) :);
                                                                          have q63 := (Tropic.Mag.weak _ _ _ _ _ _ q11 _ _ q10 (Classical.byContradiction q52) q29 q62 :); have q64 := (Tropic.Mag.plus _ _ _ _ q59 _
                                                                          (Tropic.Mag.plus _ _ _ _ q61 _ q63) :); have q65 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 19 rfl rfl) _ _
                                                                          (@Tropic.spot_intro _ _ 1 _ 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (@Surf.coarse G κ C V A qi1 T f X m h))) q53 _
                                                                          (Tropic.Mag.plus _ _ _ _ q57 _ q64) (@Tropic.checked q6 _ _ 19 rfl rfl) :); have q66 := (Tropic.Mag.plus _ _ _ _ q58 _ (@Tropic.Mag.plus q6 _ _ _ q61 _
                                                                          (@Tropic.Mag.weak q6 _ _ _ q8 _ q11 q9 _ q21 (@Scale.R.mod G _) q29 (@Tropic.Mag.leftMark q6 _ _ q2 q60))) :); have q67 := (Tropic.Mag.forceOut _ _ _ _ _ _ q21 _ _
                                                                          (@Tropic.spot_intro q6 _ 6 q3 19 rfl rfl) q1 q20 _ (Tropic.Mag.plus _ _ _ _ q57 _ q66) (@Tropic.checked q6 _ _ 19 rfl rfl) :);
                                                                          (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q65 q67) :)
                                                                        exact Classical.byContradiction q69))
  change ∀ p, |ravg (fun k => F p (x k)) - ravg (fun j => F p j)| ≤ δ at w

  have ne : ({i} : HFinset A) ≠ ∅ := by (suffices q0 : ∀ {A : Type} {i : A}, ¬Eq (α := Finset A) {i} ∅ from (by
                                            set_option backward.isDefEq.respectTransparency false in
                                            have q18 := fun (q1 : ShelfModel.Stage) => have q16 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q15 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → q2 (q4.run i))
                                              (q6 : Rep q4.stage i q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                              (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) A _ i _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instSingletonEl._proof_1 A i) _ q8 :);
                                              have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instEmptyCollectionEl._proof_1 A) _ q7 :); have q11 := (Transfer.tr_not _ _ (Transfer.tr_eq _ _ _ _ _ _ q9 q10) :); have q13 := (fun
                                              (q12 : ShelfModel.Sample) => @q0 (q2 (q4.run q12)) (q5 q12) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q11 q13) :) :); (Transfer.discharge _ _ _ _ _ q3 q15 :) :);
                                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q16 :)
                                            exact Transfer.doneClose _ _ q18); rename_i qc3 _ _ _; clear A qc3 X f s i cool h r l H F mf w; intro A i); simp
  have u := w (ipair (ipair ∅ ∅) (ipair (ipair ∅ ∅) (ipair ∅ ∅)))
  have v := w (ipair (ipair {i} ∅) (ipair (ipair ∅ ∅) (ipair ∅ ∅)))
  simp [δ,F,H,ne] at u v
  refine ⟨K,sm,g,n,fun k => t (x k),by exact fun I => plot_fun fun J_1 r x_1 a => Plot.app (lt J_1) (Plot.app (legal_ieval_const x J_1) ‹Plot x_1›),fun k => r.tight _,?_,?_,?_,?_⟩
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3 qi4
     have q2 := @instHFiniteOfTestable _ (@Scale.Small.testable _ _ g)
     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
     let q6 := Tropic.Step.one q5
     let q7 := Scale.R.val (Scale.res G (Scale.v ledgerD))
     have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q9 := @instHFiniteOfTestable _ qi2
     let q10 := Scale.R.val (ravg fun j => wt (t j))
     let q11 := |Scale.R.val ((ravg fun k => wt (t (ieval x k))) - ravg fun j => wt (t j))|
     let q12 := Tropic.Op.sub q5 q11 (Scale.R.val (ravg fun k => wt (t (ieval x k))) - q10)
     let q13 := Scale.R.val m / q7
     let q14 := Tropic.Op.sub q5 q11 q13
     let q15 := Scale.R.val (ravg fun j => wt (t (ieval x j)))
     let q16 := Tropic.Op.inv q5 (Scale.R.val m)
     let q17 : (Tropic.Basis q5) := { base := 23, env := Tropic.fork q5 9 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Scale.v ledgerD - q7) fun h => q6) (Tropic.fork q5 2 (fun h => 2) (Tropic.fork q5 3 (fun h => q7)
                                        fun h => Scale.v ledgerD))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Tropic.Op.sub q5 2 (Scale.v ledgerD)) fun h => Tropic.Op.neg q5 (Scale.R.val (ravg fun k => wt (t (ieval x k))) - q10))
                                        (Tropic.fork q5 7 (fun h => Scale.R.val (ravg fun k => wt (t (ieval x k))) - q10) (Tropic.fork q5 8 (fun h => Tropic.Step.zero q5) fun h => q12)))) (Tropic.fork q5 14 (Tropic.fork q5 11
       (Tropic.fork q5 10 (fun h => q11) fun h => Tropic.Op.sub q5 q11 (Tropic.Op.neg q5 (Scale.R.val (ravg fun k => wt (t (ieval x k))) - q10))) (Tropic.fork q5 12 (fun h => q14) (Tropic.fork q5 13 (fun h => q13) fun h =>
       q15 / Scale.R.val m))) (Tropic.fork q5 17 (Tropic.fork q5 15 (fun h => Scale.R.val m) (Tropic.fork q5 16 (fun h => q16) fun h => q15)) (Tropic.fork q5 18 (fun h => Tropic.Op.inv q5 q7) (Tropic.fork q5 19 (fun h => q10) fun h =>
       q10 / Scale.R.val m)))) }
     have q18 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q17 2 2 23 rfl rfl) _ _ (Tropic.spot_intro q5 q17 1 q6 23 rfl rfl) _ _ (Tropic.Op.castRow q5 2)
     have q19 := Tropic.spot_intro q5 q17 5 (Tropic.Op.sub q5 2 (Scale.v ledgerD)) 23 rfl rfl
     have q20 := Tropic.spot_intro q5 q17 4 (Scale.v ledgerD) 23 rfl rfl
     have q21 := Tropic.Lin.radd _ _ _ _ q19 _ _ q20 _ _ (Tropic.spot_intro q5 q17 2 2 23 rfl rfl) (Tropic.Op.subRow q5 2 (Scale.v ledgerD))
     have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q17 _ _ (@Tropic.spot_intro q5 q17 0 _ 23 rfl rfl) q7 _ (@Tropic.spot_intro q5 q17 3 q7 23 rfl rfl) _ _ (@Tropic.spot_intro q5 q17 4 _ 23 rfl rfl)
       (@Tropic.Op.subRow q5 _ q7)) _ q21
     have q23 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q22)
     have q25 := @Nat.le_of_ble_eq_true (Nat.succ 5) 510000000 rfl
     have q26 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 5) (Q 510000000) q6) (@Iff.refl _) (Q_gap q25)
     have q27 := Tropic.Step.cmp_link q5 (Scale.v ledgerD) (Q 510000000) q6 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q26)
     have q28 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q17 1 q6 23 rfl rfl)
     let q29 := Scale.v pebble
     have q30 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q29 _ q28) 2
     have q31 := Tropic.spot_intro q5 q17 15 (Scale.R.val m) 23 rfl rfl
     have q33 := Tropic.Op.ltNot q5 (Tropic.Step.zero q5) (Scale.R.val m)
     have q34 := Iff.mp (@RTrop.lt G 0 m) (@Surf.pos _ _ _ _ _ qi1 _ _ _ _ h)
     have q35 := Tropic.Step.inv_good q5 (Scale.R.val m) q16 rfl true true
     have q36 := Tropic.Step.inv_good q5 (Scale.R.val m) q16 rfl false false
     have q39 := fun (q32 : Tropic.Good q5 false false (Scale.R.val m)) => have q37 := (Iff.mp q35 (Tropic.Step.of_zero _ _ true (Iff.mpr q36 q32)) :);
       (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val m)) (¬Tropic.Good q5 true true (Scale.R.val m)) q33 q34 q37 :)
     have q40 := Tropic.Mag.ofInv _ _ _ _ q31 _ _ (Tropic.spot_intro q5 q17 16 q16 23 rfl rfl) rfl q39
     have q41 := Tropic.Mag.ofUnit _ _ q29 _ (Tropic.Mag.negUnit _ _ _ q40)
     let q47 := Tropic.Step.two q5
     have q55 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q17 q12 _ (@Tropic.spot_intro q5 q17 9 q12 23 rfl rfl) _ _ (@Tropic.spot_intro q5 q17 7 _ 23 rfl rfl) q11 _ (@Tropic.spot_intro q5 q17 10 q11 23 rfl rfl)
       (@Tropic.Op.subRow q5 q11 _)) _ (@Tropic.Lin.rzNeg q5 q17 _ (@Tropic.Lin.radd q5 q17 q14 _ (Tropic.spot_intro q5 q17 12 q14 23 rfl rfl) q13 _ (Tropic.spot_intro q5 q17 13 q13 23 rfl rfl) q11 _
       (@Tropic.spot_intro q5 q17 10 q11 23 rfl rfl) (@Tropic.Op.subRow q5 q11 q13)))
     have q56 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q17 _ (@Tropic.Lin.radd q5 q17 _ _ (@Tropic.spot_intro q5 q17 7 _ 23 rfl rfl) q10 _ (@Tropic.spot_intro q5 q17 19 q10 23 rfl rfl) q15 _
       (Tropic.spot_intro q5 q17 17 q15 23 rfl rfl) (@Tropic.Op.subRow q5 q15 q10))) _ q55
     have q58 := Tropic.spot_intro q5 q17 20 (q10 / Scale.R.val m) 23 rfl rfl
     have q64 := fun (q62 : Tropic.Good q5 false false q16) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val m)) (¬Tropic.Good q5 true true (Scale.R.val m)) q33 q34 (@Iff.mp _ _ q35
       (@Tropic.Step.of_zero q5 q16 _ q62))
     have q76 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q17 _ _ (@Tropic.spot_intro q5 q17 6 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q5 q17 7 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q5 q17 8 _ 23 rfl rfl) (@Tropic.Op.negRow q5 _)) _
       (@Tropic.Lin.rzNeg q5 q17 _ (@Tropic.Lin.radd q5 q17 q12 _ (Tropic.spot_intro q5 q17 9 q12 23 rfl rfl) _ _ (@Tropic.spot_intro q5 q17 7 _ 23 rfl rfl) q11 _ (@Tropic.spot_intro q5 q17 10 q11 23 rfl rfl) (@Tropic.Op.subRow q5 q11 _)))
     have q77 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q17 _ (@Tropic.Lin.radd q5 q17 _ _ (@Tropic.spot_intro q5 q17 11 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q5 q17 6 _ 23 rfl rfl) q11 _ (@Tropic.spot_intro q5 q17 10 q11 23 rfl rfl)
       (@Tropic.Op.subRow q5 q11 _))) _ (@Tropic.Lin.rzTimes q5 q17 _ (@Tropic.Lin.radd q5 q17 q14 _ (Tropic.spot_intro q5 q17 12 q14 23 rfl rfl) q13 _ (Tropic.spot_intro q5 q17 13 q13 23 rfl rfl) q11 _
       (@Tropic.spot_intro q5 q17 10 q11 23 rfl rfl) (@Tropic.Op.subRow q5 q11 q13)) 2)
     have q78 := Tropic.Lin.ofZero _ _ true q12 _ (Tropic.Lin.rzPlus _ _ _ q76 _ q77)
     have q79 := Tropic.spot_intro q5 q17 8 (Tropic.Step.zero q5) 23 rfl rfl
     have q80 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q5))
     have q81 := Tropic.Lin.plus _ _ _ _ _ q78 (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q79 q80)
     have q84 := @Iff.mp (Scale.R.val |(ravg fun k => wt (t (ieval x k))) - ravg fun j => wt (t j)| ≤ Scale.R.val (m / Scale.res G (Scale.v ledgerD))) (Tropic.Good q5 true true q14) (Tropic.Op.leSub q5 q11 q13) (@Iff.mp _ _
       (@RTrop.le G _ _) u)
     have q85 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q5 q17 12 q14 23 rfl rfl) q84
     have q86 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))) q85 2
     have q87 := Tropic.Lin.ofGood _ _ true q12 false _ _ (@Tropic.spot_intro q5 q17 11 _ 23 rfl rfl) (@Tropic.Op.maxY q5 _ _)
     have q113 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q17 _ (@Tropic.Lin.radd q5 q17 q12 _ (Tropic.spot_intro q5 q17 9 q12 23 rfl rfl) _ _ (@Tropic.spot_intro q5 q17 7 _ 23 rfl rfl) q11 _
       (Tropic.spot_intro q5 q17 10 q11 23 rfl rfl) (@Tropic.Op.subRow q5 q11 _))) _ (@Tropic.Lin.rzNeg q5 q17 _ (@Tropic.Lin.radd q5 q17 _ _ (@Tropic.spot_intro q5 q17 11 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q5 q17 6 _ 23 rfl rfl) q11 _
       (Tropic.spot_intro q5 q17 10 q11 23 rfl rfl) (@Tropic.Op.subRow q5 q11 _)))
     have q114 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q17 _ _ (@Tropic.spot_intro q5 q17 6 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q5 q17 7 _ 23 rfl rfl) _ _ q79 (@Tropic.Op.negRow q5 _)) _ q113
     have q115 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q114) (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q79 q80)
     have q116 := Tropic.Lin.ofGood _ _ true q11 false _ _ (Tropic.spot_intro q5 q17 9 q12 23 rfl rfl) (@Tropic.Op.maxX q5 _ _)
     have q117 := Tropic.Lin.ofGood _ _ true q11 false _ _ (@Tropic.spot_intro q5 q17 11 _ 23 rfl rfl) (@Tropic.Op.maxY q5 _ _)
     have q118 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 9)) q116 (Tropic.Pack.spot (Nat.pow 23 11)) q117
     have q120 := fun (q112 : ¬Tropic.Good q5 true false q11) => Tropic.Lin.finish q5 q17 true q11 false (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.spot_intro q5 q17 10 q11 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot
       (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))))) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 11))))
       (Tropic.Lin.plus _ _ _ _ _ q115 _ q118) 1 (@Tropic.checked q5 q17 _ 23 rfl rfl) q112
     have q122 := fun (q111 : Tropic.Promo q5 false q14 q11) => Tropic.Step.promo_sign _ _ _ _ q111 (Classical.byContradiction q120)
     have q123 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q17 10 q11 23 rfl rfl) q122
     have q139 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 2 (Scale.v ledgerD))) (Tropic.Op.leSub q5 2 (Scale.v ledgerD)) (Scale.two_le (QS 510000000))
     have q144 := Tropic.spot_intro q5 q17 0 (Scale.v ledgerD - q7) 23 rfl rfl
     have q145 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 (Scale.v ledgerD - q7)) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) (@Surf.coarse G κ C V A qi1 T f X m h))
     have q147 := Tropic.checked q5 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 23 1))))) 23 rfl rfl
     have q149 := fun (q1 : ¬Mild pebble m (ravg fun j => wt (t (ieval x j)))) => have q43 := (Tropic.Mag.ofUnit _ _ q29 _ (@Tropic.Mag.ofMul q5 q17 q15 _ (@Tropic.spot_intro q5 q17 17 q15 23 rfl rfl) q16 _
       (Tropic.spot_intro q5 q17 16 q16 23 rfl rfl) _ _ (@Tropic.spot_intro q5 q17 14 _ 23 rfl rfl) (@Tropic.Op.divRow q5 q15 _) (@Tropic.Step.cmp_z q5 q29 _ q6 q1)) :); have q61 := (fun (q59 : Tropic.Good q5 false false q15) =>
       Tropic.Step.cmp_z q5 q29 (q15 / Scale.R.val m) q6 q1 (@Tropic.Step.prod_left q5 q15 q16 _ (@Tropic.Op.divRow q5 q15 _) q59) :); have q70 := (fun (q57 : Tropic.Cmp q5 q47 q15 q10) => have q65 := (Tropic.Step.prod_nz q5 q10 q16
       (q10 / Scale.R.val m) (Tropic.Op.divRow q5 q10 (Scale.R.val m)) (Tropic.Step.cmp_link _ _ _ _ q57 q61) q64 :); have q66 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q5 q17 19 q10 23 rfl rfl) _ _
       (Tropic.spot_intro q5 q17 16 q16 23 rfl rfl) _ _ q58 (Tropic.Op.divRow q5 q10 (Scale.R.val m)) q65 :); have q67 := (Tropic.Mag.ofUnit _ _ q29 _ (Tropic.Mag.negUnit _ _ _ q66) :); have q68 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.plus _ _ _ _ q43 _ q67) _ (@Tropic.Mag.plus q5 q17 q29 _ (@Tropic.Mag.weak q5 q17 q29 q29 _ _ q58 q6 _ (Tropic.spot_intro q5 q17 1 q6 23 rfl rfl) (@weight G κ C V A qi1 X m s i J qi2 qi3 t r) q65
       (@Tropic.Mag.rootMark q5 q29)) _ (@Tropic.Mag.weak q5 q17 q29 q47 q15 _ (Tropic.spot_intro q5 q17 17 q15 23 rfl rfl) q10 _ (Tropic.spot_intro q5 q17 19 q10 23 rfl rfl) q57 q61 (Tropic.Mag.twoMark q5 q29))) :);
       have q69 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q17 1 q6 23 rfl rfl) _ _ (@Tropic.spot_intro q5 q17 14 _ 23 rfl rfl) q1 q27 _ q68 (@Tropic.checked q5 q17 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q69 :) :);
       have q71 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q17 19 q10 23 rfl rfl) q70 :); have q72 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q15 _ q56) (Tropic.Pack.spot (Nat.pow 23 19)) q71 :);
       have q136 := (fun (q24 : Tropic.Promo q5 true q6 q7) => have q42 := (Tropic.Mag.negUnit _ _ _ (@Tropic.Mag.ofInv q5 q17 q7 _ (Tropic.spot_intro q5 q17 3 q7 23 rfl rfl) _ _ (@Tropic.spot_intro q5 q17 18 _ 23 rfl rfl) rfl
       (@Tropic.Step.cmp_link q5 _ q6 q7 (@Tropic.Step.promo_cmp q5 q6 q7 _ q24) q27)) :); have q44 := (Tropic.Mag.ofUnit _ _ q29 _ q42 :); have q45 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q30 _ q41) _
       (Tropic.Mag.plus _ _ _ _ q43 _ q44) :); have q49 := (fun (q46 : Tropic.Good q5 false false (Tropic.Op.inv q5 q7)) => Tropic.Step.cmp_link _ q47 _ _ (Tropic.Step.promo_cmp _ _ _ _ q24) q27 (@Iff.mp _ _
       (@Tropic.Step.inv_good q5 q7 _ rfl _ _) q46) :); have q50 := (Tropic.Step.prod_nz q5 (Scale.R.val m) (Tropic.Op.inv q5 q7) q13 (Tropic.Op.divRow q5 (Scale.R.val m) q7) q39 q49 :); have q51 := (Tropic.Mag.ofMul _ _ _ _ q31 _ _
       (@Tropic.spot_intro q5 q17 18 _ 23 rfl rfl) _ _ (Tropic.spot_intro q5 q17 13 q13 23 rfl rfl) (Tropic.Op.divRow q5 (Scale.R.val m) q7) q50 :); have q52 := (Tropic.Mag.weak _ _ _ q47 _ _ (Tropic.spot_intro q5 q17 1 q6 23 rfl rfl) _ _
       (Tropic.spot_intro q5 q17 3 q7 23 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q24) q27 (Tropic.Mag.twoMark q5 q29) :); have q53 := (Tropic.Mag.ofUnit _ _ q29 _ q51 :); have q97 := (fun (q73 : Tropic.Cmp q5 q47 q15 q12) =>
       have q74 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q17 17 q15 23 rfl rfl) _ _ (Tropic.spot_intro q5 q17 9 q12 23 rfl rfl) q73 q61 (Tropic.Mag.twoMark q5 q29) :); have q91 := (fun (q89 : Tropic.Good q5 true true q12) =>
       have q90 := (Tropic.Step.sign_zero _ q12 (@Tropic.Op.maxX q5 _ _) q89 :); (Tropic.Step.cmp_link _ _ _ _ q73 q61 q90 :) :); have q93 := (fun (q75 : ¬Tropic.Cmp q5 q47 q12 q13) => have q82 := (Tropic.Lin.ofSmall _ _ true _ true _ _
       (Tropic.spot_intro q5 q17 13 q13 23 rfl rfl) q75 :); have q83 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))) q82 2 :); have q88 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 11)) q87 _
       (Tropic.Lin.plus _ _ _ _ _ q83 _ q86) :); (Tropic.Lin.finish q5 q17 true q12 true (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.spot_intro q5 q17 9 q12 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot
       (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 13))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 23 10)))) 2))) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))) 2)
       (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q81 _ q88) 0 (@Tropic.checked q5 q17 _ 23 rfl rfl) q91 :) :); have q94 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q5 q17 9 q12 23 rfl rfl) _ _ (Tropic.spot_intro q5 q17 13 q13 23 rfl rfl) (Classical.byContradiction q93) (Tropic.Step.cmp_link _ _ _ _ q73 q61) (Tropic.Mag.twoMark q5 q29) :); have q95 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.plus _ _ _ _ q53 _ q52) _ (Tropic.Mag.plus _ _ _ _ q74 _ q94) :); have q96 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q17 1 q6 23 rfl rfl) _ _ (@Tropic.spot_intro q5 q17 14 _ 23 rfl rfl) q1 q27 _
       (Tropic.Mag.plus _ _ _ _ q45 _ q95) (@Tropic.checked q5 q17 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q96 :) :); have q98 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q17 9 q12 23 rfl rfl) q97 :);
       have q102 := (fun (q99 : Tropic.Cmp q5 q47 q15 q13) => have q100 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q17 q29 _ q30 _ (@Tropic.Mag.plus q5 q17 q29 _ q41 _ q43)) _ (@Tropic.Mag.plus q5 q17 q29 _
       (@Tropic.Mag.plus q5 q17 q29 _ q44 _ q53) _ (@Tropic.Mag.plus q5 q17 q29 _ q52 _ (@Tropic.Mag.weak q5 q17 q29 q47 q15 _ (Tropic.spot_intro q5 q17 17 q15 23 rfl rfl) q13 _ (Tropic.spot_intro q5 q17 13 q13 23 rfl rfl) q99 q61
       (Tropic.Mag.twoMark q5 q29)))) :); have q101 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q17 1 q6 23 rfl rfl) _ _ (@Tropic.spot_intro q5 q17 14 _ 23 rfl rfl) q1 q27 _ q100 (@Tropic.checked q5 q17 _ 23 rfl rfl) :);
       (Tropic.Mag.finish _ _ q101 :) :); have q103 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q17 13 q13 23 rfl rfl) q102 :); have q108 := (fun (q54 : ¬Tropic.Cmp q5 q47 q15 q14) =>
       have q104 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q17 12 q14 23 rfl rfl) q54 :); have q105 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 13)) q103 (Tropic.Pack.spot (Nat.pow 23 12)) q104 :);
       have q106 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) q98 _ q105 :); (Tropic.Lin.finish q5 q17 false q15 false (Tropic.Pack.spot (Nat.pow 23 17)) (Tropic.spot_intro q5 q17 17 q15 23 rfl rfl)
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 17)))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))))) (Tropic.Pack.spot (Nat.pow 23 19))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 23 9))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 12))))) (Tropic.Lin.plus _ _ _ _ _ q72 _ q106) 0 (@Tropic.checked q5 q17 _ 23 rfl rfl) q61 :) :);
       have q109 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q17 17 q15 23 rfl rfl) _ _ (Tropic.spot_intro q5 q17 12 q14 23 rfl rfl) (Classical.byContradiction q108) q61 (Tropic.Mag.twoMark q5 q29) :); have q129 := (fun
       (q127 : Tropic.Good q5 true false q14) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q108) q61 (Tropic.Step.sign_zero _ _ q127 q84) :); have q131 := (fun (q110 : ¬Tropic.Cmp q5 q47 q14 q13) =>
       have q124 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q17 13 q13 23 rfl rfl) q110 :); have q125 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 10)) q123 (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 23 13))) q124 :); have q126 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q17 _ q14 _ (@Tropic.Lin.radd q5 q17 q14 _ (Tropic.spot_intro q5 q17 12 q14 23 rfl rfl) q13 _
       (Tropic.spot_intro q5 q17 13 q13 23 rfl rfl) q11 _ (@Tropic.spot_intro q5 q17 10 q11 23 rfl rfl) (@Tropic.Op.subRow q5 q11 q13))) _ q125 :); (Tropic.Lin.finish q5 q17 true q14 false (Tropic.Pack.spot (Nat.pow 23 12))
       (Tropic.spot_intro q5 q17 12 q14 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))))) q126 0 (@Tropic.checked q5 q17 _ 23 rfl rfl) q129 :) :); have q132 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q108) q61 :); have q133 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q17 12 q14 23 rfl rfl) _ _ (Tropic.spot_intro q5 q17 13 q13 23 rfl rfl) (Classical.byContradiction q131) q132
       (Tropic.Mag.twoMark q5 q29) :); have q134 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q53 _ q52) _ (Tropic.Mag.plus _ _ _ _ q109 _ q133) :); have q135 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q5 q17 1 q6 23 rfl rfl) _ _ (@Tropic.spot_intro q5 q17 14 _ 23 rfl rfl) q1 q27 _ (Tropic.Mag.plus _ _ _ _ q45 _ q134) (@Tropic.checked q5 q17 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q135 :) :);
       have q137 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q17 3 q7 23 rfl rfl) q136 :); have q138 := (Tropic.Lin.plus _ _ _ _ _ q23 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) q137 :); have q142 := (fun
       (q3 : ¬Tropic.Promo q5 true q6 (Scale.v ledgerD - q7)) => have q140 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) (@Tropic.Lin.ofNotPromo q5 q17 q6 _ _ _
       (@Tropic.spot_intro q5 q17 0 _ 23 rfl rfl) q3) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q19 q139) :); (Tropic.Lin.finish q5 q17 true q6 true (Tropic.Pack.spot (Nat.pow 23 1))
       (@Tropic.spot_intro q5 _ 1 q6 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 23 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))) (Tropic.Lin.plus _ _ _ _ _ q138 _ q140) 1 (@Tropic.checked q5 q17 _ 23 rfl rfl) (Tropic.Step.pos_one q5) :) :); have q143 := (Tropic.Step.promo_cmp _ _ _ _
       (Classical.byContradiction q142) :); have q146 := (Tropic.Mag.weak _ _ _ q47 _ _ (Tropic.spot_intro q5 q17 1 q6 23 rfl rfl) _ _ q144 q143 q27 (Tropic.Mag.twoMark q5 (Scale.v G)) :);
       have q148 := (Tropic.Mag.forceOut _ _ _ _ _ _ q144 _ _ (Tropic.spot_intro q5 q17 1 q6 23 rfl rfl) q145 (Tropic.Step.cmp_link _ q47 _ _ q143 q27) _ q146 q147 :); (Tropic.Mag.finish _ _ q148 :)
     exact Classical.byContradiction q149)
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3 qi4
     have q2 := @instHFiniteOfTestable _ (@Scale.Small.testable _ _ g)
     let q3 := ravg fun j => wt (t (ieval x j))
     have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
     let q7 := Scale.v ledgerD
     let q8 := Scale.R.val (Scale.res G q7)
     have q10 := @Nat.le_of_ble_eq_true (Nat.succ 5) 510000000 rfl
     let q11 := Q 5
     let q12 := Tropic.Step.one q6
     have q13 := @Iff.mp _ (¬Tropic.Cmp q6 q11 (Q 510000000) q12) (@Iff.refl _) (Q_gap q10)
     have q14 := Tropic.Step.cmp_link q6 q7 (Q 510000000) q12 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q13)
     let q16 := Tropic.Step.zero q6
     have q17 := Iff.mp (@RTrop.lt G 0 m) (@Surf.pos _ _ _ _ _ qi1 _ _ _ _ h)
     let q18 := Tropic.Op.inv q6 (Scale.R.val m)
     have q19 := Tropic.Step.inv_good q6 (Scale.R.val m) q18 rfl true true
     have q20 := Tropic.Step.inv_good q6 (Scale.R.val m) q18 rfl false false
     have q23 := fun (q15 : Tropic.Good q6 false false (Scale.R.val m)) => have q21 := (Iff.mp q19 (Tropic.Step.of_zero _ _ true (Iff.mpr q20 q15)) :);
       (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val m)) (¬Tropic.Good q6 true true (Scale.R.val m)) (Tropic.Op.ltNot q6 q16 (Scale.R.val m)) q17 q21 :)
     let q24 := Tropic.Step.cost q6 q7
     have q25 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q26 := @instHFiniteOfTestable _ qi2
     let q27 := Scale.R.val (ravg fun j => wt (t j))
     let q28 := |Scale.R.val ((ravg fun k => wt (t (ieval x k))) - ravg fun j => wt (t j))|
     let q29 := Tropic.Op.sub q6 q28 (Tropic.Op.neg q6 (Scale.R.val (ravg fun k => wt (t (ieval x k))) - q27))
     let q30 := Scale.R.val m / q8
     let q31 := Tropic.Op.sub q6 q28 q30
     let q32 := Scale.v pebble
     let q33 := Tropic.Step.cost q6 q32
     let q34 := Scale.R.val q3
     let q35 := q34 / Scale.R.val m
     let q36 : (Tropic.Basis q6) := { base := 23, env := Tropic.fork q6 12 (Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7 - q8) (Tropic.fork q6 1 (fun h => q12) fun h => q24)) (Tropic.fork q6 3 (fun h => q7)
                                        (Tropic.fork q6 4 (fun h => q8) fun h => 2))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => Tropic.Op.sub q6 2 q7) (Tropic.fork q6 7 (fun h => Tropic.Op.neg q6 (Scale.R.val (ravg fun k => wt (t
                                        (ieval x k))) - q27)) fun h => Scale.R.val (ravg fun k => wt (t (ieval x k))) - q27)) (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h => q16) fun h => Tropic.Op.sub q6 q28 (Scale.R.val (ravg fun k => wt
                                        (t (ieval x k))) - q27)) (Tropic.fork q6 11 (fun h => q28) fun h => q29)))) (Tropic.fork q6 19 (Tropic.fork q6 15 (Tropic.fork q6 13 (fun h => q31) (Tropic.fork q6 14 (fun h => q30) fun h => q33))
       (Tropic.fork q6 17 (Tropic.fork q6 16 (fun h => q32) fun h => Scale.R.val m) (Tropic.fork q6 18 (fun h => q18) fun h => Tropic.Op.inv q6 q8))) (Tropic.fork q6 22 (Tropic.fork q6 20 (fun h => q27) (Tropic.fork q6 21 (fun h =>
       q27 / Scale.R.val m) fun h => Q 510000000)) (Tropic.fork q6 24 (Tropic.fork q6 23 (fun h => q11) fun h => Tropic.Op.sub q6 2 q32) (Tropic.fork q6 25 (fun h => q34) fun h => q35)))) }
     have q37 := Tropic.spot_intro q6 q36 17 (Scale.R.val m) 23 rfl rfl
     have q38 := Tropic.Mag.ofInv _ _ _ _ q37 _ _ (Tropic.spot_intro q6 q36 18 q18 23 rfl rfl) (@Eq.refl (Hy ℝ) q18) q23
     have q39 := Tropic.Mag.ofUnit _ _ q11 _ (Tropic.Mag.negUnit _ _ _ q38)
     have q40 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q11 _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 1 q12 23 rfl rfl))) _ q39
     have q42 := Tropic.Lin.ofZero _ _ true q12 _ (@Tropic.Lin.rzPlus q6 q36 _ (@Tropic.Lin.rscale q6 q36 _ _ (@Tropic.spot_intro q6 q36 5 _ 23 rfl rfl) q12 _ (Tropic.spot_intro q6 q36 1 q12 23 rfl rfl) 1 2 (@Tropic.Op.castRow q6 2)) _
       (@Tropic.Lin.radd q6 q36 _ _ (@Tropic.spot_intro q6 q36 6 _ 23 rfl rfl) q7 _ (@Tropic.spot_intro q6 q36 3 q7 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q36 5 _ 23 rfl rfl) (@Tropic.Op.subRow q6 _ q7)))
     have q44 := Tropic.spot_intro q6 q36 6 (Tropic.Op.sub q6 2 q7) 23 rfl rfl
     have q45 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 2 q7)) (Tropic.Op.leSub q6 2 q7) (Scale.two_le (QS 510000000))
     have q48 := fun (q41 : ¬Tropic.Promo q6 true q12 q7) => have q43 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q36 3 q7 23 rfl rfl) q41 :); have q46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 23 3))) q43 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q44 q45) :);
       (Tropic.Lin.finish q6 q36 true q12 true (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.spot_intro q6 q36 1 q12 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 5)) 1)
          (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 23 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))) (Tropic.Lin.plus _ _ _ _ _ q42 _ q46) 1 (@Tropic.checked q6 q36 _ 23 rfl rfl)
          (Tropic.Step.pos_one q6) :)
     have q49 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q48)
     let q50 := Tropic.Step.two q6
     have q59 := Tropic.spot_intro q6 q36 21 (q27 / Scale.R.val m) 23 rfl rfl
     have q62 := fun (q60 : ¬Tropic.Cmp q6 q32 q12 (q27 / Scale.R.val m)) => @Iff.mp _ (¬¬Grow q32 1 (Scale.R.val ((ravg fun j => wt (t j)) / m))) (@Iff.refl _) (@heavy _ _ _ _ _ qi1 _ _ _ _ _ qi2 qi3 _ r) (@Iff.mpr _ _ (@Iff.refl _) q60)
     have q63 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q62) q14
     have q64 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q36 20 q27 23 rfl rfl) _ _ (Tropic.spot_intro q6 q36 18 q18 23 rfl rfl) _ _ q59 (Tropic.Op.divRow q6 q27 (Scale.R.val m)) q63
     have q66 := Tropic.Mag.ofUnit _ _ q11 _ q64
     have q68 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q36 1 q12 23 rfl rfl)
     have q69 := Tropic.Mag.ofUnit _ _ q11 _ (Tropic.Mag.negUnit _ _ _ q68)
     have q73 := fun (q71 : Tropic.Good q6 false false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q6 true true q11) (Tropic.Op.ltNot q6 q16 q11) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q6 q11 true q71)
     have q74 := Tropic.Mag.ofUnit _ _ q50 _ (Tropic.Mag.negUnit _ _ _ q68)
     have q77 := fun (q75 : Tropic.Good q6 false false q33) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q75)
     have q81 := @Iff.mp _ (¬Tropic.Cmp q6 q50 q11 q12) (@Iff.refl _) (@And.right _ _ (@Q_large _))
     have q82 := Tropic.checked q6 q36 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 23)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 23 23))))) 23 rfl rfl
     have q84 := fun (q70 : Tropic.Cmp q6 q50 q33 q12) => have q78 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q36 15 q33 23 rfl rfl) _ _ (Tropic.spot_intro q6 q36 1 q12 23 rfl rfl) q70 q77 (Tropic.Mag.rootMark q6 q50) :);
       have q79 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q36 15 q33 23 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q74 _ q78) (@Tropic.checked q6 q36 _ 23 rfl rfl) :); have q80 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q6 q36 23 q11 23 rfl rfl) _ _ (Tropic.spot_intro q6 q36 1 q12 23 rfl rfl) (@And.right _ _ (@QS_cmp _)) q73 q79 :); have q83 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q36 1 q12 23 rfl rfl) _ _
       (Tropic.spot_intro q6 q36 23 q11 23 rfl rfl) q81 q14 _ q80 q82 :); (Tropic.Mag.finish _ _ q83 :)
     have q85 := Tropic.Mag.weak _ _ _ q50 _ _ (Tropic.spot_intro q6 q36 15 q33 23 rfl rfl) _ _ (Tropic.spot_intro q6 q36 16 q32 23 rfl rfl) (Tropic.Step.cost_ub _ _ q84) q77 (Tropic.Mag.twoMark q6 q11)
     have q87 := Tropic.Lin.ofZero _ _ true q12 _ (@Tropic.Lin.rzPlus q6 q36 _ (@Tropic.Lin.rscale q6 q36 _ _ (@Tropic.spot_intro q6 q36 5 _ 23 rfl rfl) q12 _ (Tropic.spot_intro q6 q36 1 q12 23 rfl rfl) 1 2 (@Tropic.Op.castRow q6 2)) _
       (@Tropic.Lin.radd q6 q36 _ _ (@Tropic.spot_intro q6 q36 24 _ 23 rfl rfl) q32 _ (Tropic.spot_intro q6 q36 16 q32 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q36 5 _ 23 rfl rfl) (@Tropic.Op.subRow q6 _ q32)))
     have q89 := Tropic.spot_intro q6 q36 24 (Tropic.Op.sub q6 2 q32) 23 rfl rfl
     have q90 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 2 q32)) (Tropic.Op.leSub q6 2 q32) (Scale.two_le (QS 5))
     have q93 := fun (q86 : ¬Tropic.Promo q6 true q12 q32) => have q88 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q36 16 q32 23 rfl rfl) q86 :); have q91 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 23 16))) q88 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 24))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q89 q90) :);
       (Tropic.Lin.finish q6 q36 true q12 true (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.spot_intro q6 q36 1 q12 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 5)) 1)
          (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 24)) (Tropic.Pack.spot (Nat.pow 23 16))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 23 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 24))))) (Tropic.Lin.plus _ _ _ _ _ q87 _ q91) 1 (@Tropic.checked q6 q36 _ 23 rfl rfl)
          (Tropic.Step.pos_one q6) :)
     have q94 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q93)
     have q95 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q36 16 q32 23 rfl rfl) _ _ (Tropic.spot_intro q6 q36 1 q12 23 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q50 _ _ q94 q14) (Tropic.Mag.rootMark q6 q11)
     have q96 := Tropic.Mag.plus _ _ _ _ q69 _ (Tropic.Mag.plus _ _ _ _ q85 _ q95)
     have q97 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q36 15 q33 23 rfl rfl) _ q96 (@Tropic.checked q6 q36 _ 23 rfl rfl)
     have q98 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q36 1 q12 23 rfl rfl) _ _ q59 (Classical.byContradiction q62) q14 q97
     have q100 := Tropic.spot_intro q6 q36 22 (Q 510000000) 23 rfl rfl
     have q103 := fun (q101 : Tropic.Good q6 false false q24) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q101)
     have q108 := fun (q99 : Tropic.Cmp q6 q50 q24 q12) => have q104 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q36 2 q24 23 rfl rfl) _ _ (Tropic.spot_intro q6 q36 1 q12 23 rfl rfl) q99 q103 (Tropic.Mag.twoMark q6 q11) :);
       have q105 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q36 2 q24 23 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q69 _ q104) (@Tropic.checked q6 q36 _ 23 rfl rfl) :); have q106 := (Tropic.Mag.weak _ _ _ _ _ _ q100 _ _
       (Tropic.spot_intro q6 q36 1 q12 23 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q13) q105 :); have q107 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q36 1 q12 23 rfl rfl) _ _ q100 q13 q14 _ q106
       (@Tropic.checked q6 q36 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q107 :)
     have q109 := Tropic.Mag.weak _ _ _ q50 _ _ (Tropic.spot_intro q6 q36 2 q24 23 rfl rfl) _ _ (Tropic.spot_intro q6 q36 3 q7 23 rfl rfl) (Tropic.Step.cost_ub _ _ q108) q103 (Tropic.Mag.twoMark q6 q11)
     have q112 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q36 _ (@Tropic.Lin.radd q6 q36 _ _ (@Tropic.spot_intro q6 q36 8 _ 23 rfl rfl) q27 _ (Tropic.spot_intro q6 q36 20 q27 23 rfl rfl) q34 _
       (@Tropic.spot_intro q6 q36 25 q34 23 rfl rfl) (@Tropic.Op.subRow q6 q34 q27))) _ (@Tropic.Lin.radd q6 q36 _ _ (@Tropic.spot_intro q6 q36 7 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q36 8 _ 23 rfl rfl) q16 _
       (@Tropic.spot_intro q6 q36 9 q16 23 rfl rfl) (@Tropic.Op.negRow q6 _))
     have q113 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q36 13 q31 23 rfl rfl) _ _ (Tropic.spot_intro q6 q36 14 q30 23 rfl rfl) _ _ (Tropic.spot_intro q6 q36 11 q28 23 rfl rfl) (Tropic.Op.subRow q6 q28 q30)
     have q114 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q36 _ (@Tropic.Lin.radd q6 q36 q29 _ (@Tropic.spot_intro q6 q36 12 q29 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q36 7 _ 23 rfl rfl) q28 _
       (@Tropic.spot_intro q6 q36 11 q28 23 rfl rfl) (@Tropic.Op.subRow q6 q28 _))) _ q113
     have q115 := Tropic.Lin.ofZero _ _ false q27 _ (Tropic.Lin.rzPlus _ _ _ q112 _ q114)
     have q116 := Tropic.Lin.ofGood _ _ false q27 false _ _ (Tropic.spot_intro q6 q36 9 q16 23 rfl rfl) rfl
     have q124 := fun (q121 : Tropic.Good q6 false false q27) => have q122 := (Tropic.Step.prod_left q6 q27 q18 (q27 / Scale.R.val m) (Tropic.Op.divRow q6 q27 (Scale.R.val m)) q121 :);
       (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q62) q14 q122 :)
     have q127 := fun (q125 : Tropic.Good q6 false false q18) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val m)) (¬Tropic.Good q6 true true (Scale.R.val m)) (Tropic.Op.ltNot q6 q16 (Scale.R.val m)) q17
       (@Iff.mp _ _ q19 (@Tropic.Step.of_zero q6 q18 _ q125))
     have q138 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q36 _ _ (@Tropic.spot_intro q6 q36 7 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q36 8 _ 23 rfl rfl) q16 _ (Tropic.spot_intro q6 q36 9 q16 23 rfl rfl) (@Tropic.Op.negRow q6 _)) _
       (@Tropic.Lin.rzNeg q6 q36 _ (@Tropic.Lin.radd q6 q36 _ _ (@Tropic.spot_intro q6 q36 10 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q36 8 _ 23 rfl rfl) q28 _ (Tropic.spot_intro q6 q36 11 q28 23 rfl rfl) (@Tropic.Op.subRow q6 q28 _)))
     have q139 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q36 _ (@Tropic.Lin.radd q6 q36 q29 _ (Tropic.spot_intro q6 q36 12 q29 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q36 7 _ 23 rfl rfl) q28 _
       (Tropic.spot_intro q6 q36 11 q28 23 rfl rfl) (@Tropic.Op.subRow q6 q28 _))) _ (@Tropic.Lin.rzTimes q6 q36 _ q113 2)
     have q140 := Tropic.Lin.ofZero _ _ true q29 _ (Tropic.Lin.rzPlus _ _ _ q138 _ q139)
     have q141 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q16)
     have q142 := Tropic.Lin.ofGood _ _ _ q29 _ _ _ (Tropic.spot_intro q6 q36 9 q16 23 rfl rfl) q141
     have q143 := Tropic.Lin.plus _ _ _ _ _ q140 (Tropic.Pack.spot (Nat.pow 23 9)) q142
     have q146 := @Iff.mp (Scale.R.val |(ravg fun k => wt (t (ieval x k))) - ravg fun j => wt (t j)| ≤ Scale.R.val (m / Scale.res G q7)) (Tropic.Good q6 true true q31) (Tropic.Op.leSub q6 q28 q30) (@Iff.mp _ _ (@RTrop.le G _ _) u)
     have q147 := Tropic.Lin.ofGood _ _ _ q29 _ _ _ (Tropic.spot_intro q6 q36 13 q31 23 rfl rfl) q146
     have q148 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))) q147 2
     have q149 := Tropic.Lin.ofGood _ _ true q29 false _ _ (@Tropic.spot_intro q6 q36 10 _ 23 rfl rfl) (@Tropic.Op.maxX q6 _ _)
     have q183 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q36 _ (@Tropic.Lin.radd q6 q36 _ _ (@Tropic.spot_intro q6 q36 10 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q36 8 _ 23 rfl rfl) q28 _ (Tropic.spot_intro q6 q36 11 q28 23 rfl rfl)
       (@Tropic.Op.subRow q6 q28 _))) _ (@Tropic.Lin.rzNeg q6 q36 _ (@Tropic.Lin.radd q6 q36 q29 _ (Tropic.spot_intro q6 q36 12 q29 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q36 7 _ 23 rfl rfl) q28 _
       (Tropic.spot_intro q6 q36 11 q28 23 rfl rfl) (@Tropic.Op.subRow q6 q28 _)))
     have q184 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q36 _ _ (@Tropic.spot_intro q6 q36 7 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q36 8 _ 23 rfl rfl) q16 _ (Tropic.spot_intro q6 q36 9 q16 23 rfl rfl)
       (@Tropic.Op.negRow q6 _)) _ q183
     have q185 := Tropic.Lin.ofGood _ _ _ q28 _ _ _ (Tropic.spot_intro q6 q36 9 q16 23 rfl rfl) q141
     have q186 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q28 _ q184) (Tropic.Pack.spot (Nat.pow 23 9)) q185
     have q187 := Tropic.Lin.ofGood _ _ true q28 false _ _ (Tropic.spot_intro q6 q36 12 q29 23 rfl rfl) (@Tropic.Op.maxY q6 _ _)
     have q188 := Tropic.Lin.ofGood _ _ true q28 false _ _ (@Tropic.spot_intro q6 q36 10 _ 23 rfl rfl) (@Tropic.Op.maxX q6 _ _)
     have q189 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 10)) q188 (Tropic.Pack.spot (Nat.pow 23 12)) q187
     have q191 := fun (q182 : ¬Tropic.Good q6 true false q28) => Tropic.Lin.finish q6 q36 true q28 false (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.spot_intro q6 q36 11 q28 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot
       (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))))))) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 12))))
       (Tropic.Lin.plus _ _ _ _ _ q186 _ q189) 1 (@Tropic.checked q6 q36 _ 23 rfl rfl) q182
     have q193 := fun (q181 : Tropic.Promo q6 false q31 q28) => Tropic.Step.promo_sign _ _ _ _ q181 (Classical.byContradiction q191)
     have q194 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q36 11 q28 23 rfl rfl) q193
     have q210 := Tropic.checked q6 q36 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 22)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 23 22))))) 23 rfl rfl
     have q216 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q48)
     have q221 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q68)
     have q222 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q6 q36 2 q24 23 rfl rfl)
     have q225 := fun (q1 : ¬¬Small pebble m q3) => have q119 := (fun (q118 : ¬¬Grow q32 1 (Scale.R.val (q3 / m))) => q1 (@Iff.mpr _ _ (@Iff.refl _) q118) :); have q120 := (@Iff.mp _ (¬Tropic.Cmp q6 q32 q12 q35) (@Iff.refl _)
       (Classical.byContradiction q119) :); have q132 := (fun (q117 : Tropic.Cmp q6 q50 q27 q34) => have q128 := (Tropic.Step.prod_nz q6 q34 q18 q35 (Tropic.Op.divRow q6 q34 (Scale.R.val m)) (Tropic.Step.cmp_link _ _ _ _ q117 q124) q127 :);
       have q129 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q36 q32 _ (@Tropic.Mag.negUnit q6 q36 _ (@Tropic.Mag.ofMul q6 q36 q34 _ (Tropic.spot_intro q6 q36 25 q34 23 rfl rfl) q18 _
       (Tropic.spot_intro q6 q36 18 q18 23 rfl rfl) q35 _ (Tropic.spot_intro q6 q36 26 q35 23 rfl rfl) (Tropic.Op.divRow q6 q34 (Scale.R.val m)) q128))) _ (@Tropic.Mag.ofUnit q6 q36 q32 _ q64) :);
       have q130 := (Tropic.Mag.plus _ _ _ _ q129 _ (@Tropic.Mag.plus q6 q36 q32 _ (@Tropic.Mag.weak q6 q36 q32 q32 q12 _ (Tropic.spot_intro q6 q36 1 q12 23 rfl rfl) _ _ q59 (Classical.byContradiction q62) q14
       (@Tropic.Mag.rootMark q6 q32)) _ (@Tropic.Mag.weak q6 q36 q32 q50 q27 _ (Tropic.spot_intro q6 q36 20 q27 23 rfl rfl) q34 _ (Tropic.spot_intro q6 q36 25 q34 23 rfl rfl) q117 q124 (@Tropic.Mag.twoMark q6 q32))) :);
       have q131 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q36 26 q35 23 rfl rfl) _ _ (Tropic.spot_intro q6 q36 1 q12 23 rfl rfl) q120 q128 _ q130 (@Tropic.checked q6 q36 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q131 :) :);
       have q133 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q36 25 q34 23 rfl rfl) q132 :); have q134 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 9)) q116 (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 23 25))) q133 :); have q212 := (fun (q9 : Tropic.Promo q6 true q7 q8) => have q51 := (Tropic.Step.cmp_link _ q50 _ _ (Tropic.Step.promo_cmp _ _ _ _ q9) (Tropic.Step.cmp_link _ q50 _ _ q49 q14) :);
       have q52 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q6 q36 4 q8 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q36 19 _ 23 rfl rfl) rfl q51 :); have q53 := (Tropic.Mag.ofUnit _ _ q11 _ (Tropic.Mag.negUnit _ _ _ q52) :); have q56 := (fun
       (q54 : Tropic.Good q6 false false (Tropic.Op.inv q6 q8)) => Tropic.Step.cmp_link _ q50 _ _ (Tropic.Step.promo_cmp _ _ _ _ q9) (Tropic.Step.cmp_link _ q50 _ _ q49 q14) (@Iff.mp _ _ (@Tropic.Step.inv_good q6 q8 _ rfl _ _) q54) :);
       have q57 := (Tropic.Step.prod_nz q6 (Scale.R.val m) (Tropic.Op.inv q6 q8) q30 (Tropic.Op.divRow q6 (Scale.R.val m) q8) q23 q56 :); have q58 := (Tropic.Mag.ofMul _ _ _ _ q37 _ _ (@Tropic.spot_intro q6 q36 19 _ 23 rfl rfl) _ _
       (Tropic.spot_intro q6 q36 14 q30 23 rfl rfl) (Tropic.Op.divRow q6 (Scale.R.val m) q8) q57 :); have q65 := (Tropic.Mag.ofUnit _ _ q11 _ q58 :); have q67 := (Tropic.Mag.plus _ _ _ _ q53 _ (Tropic.Mag.plus _ _ _ _ q65 _ q66) :);
       have q110 := (Tropic.Mag.weak _ _ _ q50 _ _ (Tropic.spot_intro q6 q36 3 q7 23 rfl rfl) _ _ (Tropic.spot_intro q6 q36 4 q8 23 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q9) (Tropic.Step.cmp_link _ q50 _ _ q49 q14)
       (Tropic.Mag.twoMark q6 q11) :); have q163 := (fun (q135 : Tropic.Cmp q6 q50 q27 q29) => have q136 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q36 20 q27 23 rfl rfl) _ _ (Tropic.spot_intro q6 q36 12 q29 23 rfl rfl) q135 q124
       (Tropic.Mag.twoMark q6 q11) :); have q153 := (fun (q151 : Tropic.Good q6 true true q29) => have q152 := (Tropic.Step.sign_zero _ q29 (@Tropic.Op.maxY q6 _ _) q151 :); (Tropic.Step.cmp_link _ _ _ _ q135 q124 q152 :) :);
       have q155 := (fun (q137 : ¬Tropic.Cmp q6 q50 q29 q30) => have q144 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q36 14 q30 23 rfl rfl) q137 :); have q145 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 23 14))) q144 2 :); have q150 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 10)) q149 _ (Tropic.Lin.plus _ _ _ _ _ q145 _ q148) :); (Tropic.Lin.finish q6 q36 true q29 true (Tropic.Pack.spot
       (Nat.pow 23 12)) (Tropic.spot_intro q6 q36 12 q29 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot
       (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 23 11)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11)))))
       (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11)))) 2))) (Tropic.Pack.spot (Nat.pow 23 9)))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))) 2))))
       (Tropic.Lin.plus _ _ _ _ _ q143 _ q150) 0 (@Tropic.checked q6 q36 _ 23 rfl rfl) q153 :) :); have q156 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q36 12 q29 23 rfl rfl) _ _ (Tropic.spot_intro q6 q36 14 q30 23 rfl rfl)
       (Classical.byContradiction q155) (Tropic.Step.cmp_link _ _ _ _ q135 q124) (Tropic.Mag.twoMark q6 q11) :); have q157 := (Tropic.Mag.plus _ _ _ _ q110 _ (Tropic.Mag.plus _ _ _ _ q136 _ q156) :); have q158 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.plus _ _ _ _ q98 _ q109) _ q157 :); have q159 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q40 _ q67) _ q158 :); have q160 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q36 2 q24 23 rfl rfl) _ q159
       (@Tropic.checked q6 q36 _ 23 rfl rfl) :); have q161 := (Tropic.Mag.weak _ _ _ _ _ _ q100 _ _ (Tropic.spot_intro q6 q36 1 q12 23 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q13) q160 :);
       have q162 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q36 1 q12 23 rfl rfl) _ _ q100 q13 q14 _ q161 (@Tropic.checked q6 q36 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q162 :) :);
       have q164 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q36 12 q29 23 rfl rfl) q163 :); have q171 := (fun (q165 : Tropic.Cmp q6 q50 q27 q30) => have q166 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.plus q6 q36 q11 _ q66 _ q98) _ (@Tropic.Mag.plus q6 q36 q11 _ q109 _ (@Tropic.Mag.plus q6 q36 q11 _ q110 _ (@Tropic.Mag.weak q6 q36 q11 q50 q27 _ (Tropic.spot_intro q6 q36 20 q27 23 rfl rfl) q30 _
       (Tropic.spot_intro q6 q36 14 q30 23 rfl rfl) q165 q124 (Tropic.Mag.twoMark q6 q11)))) :); have q167 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q36 q11 _ q40 _ (@Tropic.Mag.plus q6 q36 q11 _ q53 _ q65)) _ q166 :);
       have q168 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q36 2 q24 23 rfl rfl) _ q167 (@Tropic.checked q6 q36 _ 23 rfl rfl) :); have q169 := (Tropic.Mag.weak _ _ _ _ _ _ q100 _ _ (Tropic.spot_intro q6 q36 1 q12 23 rfl rfl)
       (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q13) q168 :); have q170 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q36 1 q12 23 rfl rfl) _ _ q100 q13 q14 _ q169 (@Tropic.checked q6 q36 _ 23 rfl rfl) :);
       (Tropic.Mag.finish _ _ q170 :) :); have q172 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q36 14 q30 23 rfl rfl) q171 :); have q178 := (fun (q111 : ¬Tropic.Cmp q6 q50 q27 q31) =>
       have q173 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q36 13 q31 23 rfl rfl) q111 :); have q174 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))) q172 (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 23 13))) q173 :); have q175 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 12)) q164 _ q174 :); have q176 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q115 _ q134) _ q175 :);
       (Tropic.Lin.finish q6 q36 false q27 true (Tropic.Pack.spot (Nat.pow 23 20)) (Tropic.spot_intro q6 q36 20 q27 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 25))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot
       (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 23 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11)))))) (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 25))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 23 13)))))) q176 0 (@Tropic.checked q6 q36 _ 23 rfl rfl) q124 :) :); have q179 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q36 20 q27 23 rfl rfl) _ _ (Tropic.spot_intro q6 q36 13 q31 23 rfl rfl)
       (Classical.byContradiction q178) q124 (Tropic.Mag.twoMark q6 q11) :); have q200 := (fun (q198 : Tropic.Good q6 true false q31) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q178) q124
       (Tropic.Step.sign_zero _ _ q198 q146) :); have q202 := (fun (q180 : ¬Tropic.Cmp q6 q50 q31 q30) => have q195 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q36 14 q30 23 rfl rfl) q180 :);
       have q196 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 11)) q194 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))) q195 :); have q197 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q36 _ q31 _ q113) _ q196 :);
       (Tropic.Lin.finish q6 q36 true q31 false (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.spot_intro q6 q36 13 q31 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot
       (Nat.pow 23 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))))) q197 0
       (@Tropic.checked q6 q36 _ 23 rfl rfl) q200 :) :); have q203 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q178) q124 :); have q204 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q36 13 q31 23 rfl rfl) _ _
       (Tropic.spot_intro q6 q36 14 q30 23 rfl rfl) (Classical.byContradiction q202) q203 (Tropic.Mag.twoMark q6 q11) :); have q205 := (Tropic.Mag.plus _ _ _ _ q110 _ (Tropic.Mag.plus _ _ _ _ q179 _ q204) :);
       have q206 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q98 _ q109) _ q205 :); have q207 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q40 _ q67) _ q206 :); have q208 := (Tropic.Mag.forceMark _ _ _ _ _
       (@Tropic.spot_intro q6 _ 2 _ 23 rfl rfl) _ q207 (@Tropic.checked q6 q36 _ 23 rfl rfl) :); have q209 := (Tropic.Mag.weak _ _ _ _ _ _ q100 _ _ (Tropic.spot_intro q6 q36 1 q12 23 rfl rfl) (And.right (QS_cmp 510000000))
       (Tropic.Step.cmp_z _ _ _ _ q13) q208 :); have q211 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q36 1 q12 23 rfl rfl) _ _ q100 q13 q14 _ q209 q210 :); (Tropic.Mag.finish _ _ q211 :) :);
       have q213 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q36 4 q8 23 rfl rfl) q212 :); have q218 := (fun (q4 : ¬Tropic.Promo q6 true q7 (q7 - q8)) => have q214 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 23 4))) q213 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) (@Tropic.Lin.ofNotPromo q6 q36 q7 _ _ _ (@Tropic.spot_intro q6 q36 0 _ 23 rfl rfl) q4) :); have q215 := (Tropic.Lin.plus _ _ _ _ _
       (@Tropic.Lin.ofZero q6 _ _ q7 _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 0 _ 23 rfl rfl) q8 _ (@Tropic.spot_intro q6 _ 4 q8 23 rfl rfl) q7 _ (@Tropic.spot_intro q6 _ 3 q7 23 rfl rfl)
       (@Tropic.Op.subRow q6 q7 q8))) _ q214 :); (Tropic.Lin.finish q6 q36 true q7 true (Tropic.Pack.spot (Nat.pow 23 3)) (@Tropic.spot_intro q6 _ 3 q7 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 23 0))))) q215 0 (@Tropic.checked q6 q36 _ 23 rfl rfl) q216 :) :); have q219 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q218) :); have q220 := (Tropic.Step.cmp_link _ q50 _ _ q219
       (Tropic.Step.cmp_link _ q50 _ _ q49 q14) :); have q223 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q221 _ q222) _ (@Tropic.Mag.plus q6 q36 _ _ (@Tropic.Mag.weak q6 q36 _ q50 q24 _
       (Tropic.spot_intro q6 q36 2 q24 23 rfl rfl) q7 _ (Tropic.spot_intro q6 q36 3 q7 23 rfl rfl) (Tropic.Step.cost_ub _ _ q108) q103 (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.weak q6 q36 _ q50 q7 _
       (Tropic.spot_intro q6 q36 3 q7 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q36 0 _ 23 rfl rfl) q219 (Tropic.Step.cmp_link _ q50 _ _ q49 q14) (@Tropic.Mag.twoMark q6 _))) :); have q224 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (@Tropic.spot_intro _ _ 0 _ 23 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) (@Surf.coarse G κ C V A qi1 T f X m h))) q220 _ q223
       (@Tropic.checked q6 q36 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q224 :)
     exact Classical.byContradiction q225)
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3 qi4
     have q2 := @instHFiniteOfTestable _ (@Scale.Small.testable _ _ g)
     let q3 := ravg fun j => tick X i (t (ieval x j))
     have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
     let q7 := Scale.v ledgerD
     let q8 := Scale.R.val (Scale.res G q7)
     have q10 := @Nat.le_of_ble_eq_true (Nat.succ 5) 510000000 rfl
     let q11 := Q 5
     let q12 := Tropic.Step.one q6
     have q13 := @Iff.mp _ (¬Tropic.Cmp q6 q11 (Q 510000000) q12) (@Iff.refl _) (Q_gap q10)
     have q14 := Tropic.Step.cmp_link q6 q7 (Q 510000000) q12 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q13)
     let q16 := Tropic.Step.zero q6
     have q17 := Iff.mp (@RTrop.lt G 0 m) (@Surf.pos _ _ _ _ _ qi1 _ _ _ _ h)
     let q18 := Tropic.Op.inv q6 (Scale.R.val m)
     have q19 := Tropic.Step.inv_good q6 (Scale.R.val m) q18 rfl true true
     have q20 := Tropic.Step.inv_good q6 (Scale.R.val m) q18 rfl false false
     have q23 := fun (q15 : Tropic.Good q6 false false (Scale.R.val m)) => have q21 := (Iff.mp q19 (Tropic.Step.of_zero _ _ true (Iff.mpr q20 q15)) :);
       (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val m)) (¬Tropic.Good q6 true true (Scale.R.val m)) (Tropic.Op.ltNot q6 q16 (Scale.R.val m)) q17 q21 :)
     let q24 := Tropic.Step.cost q6 q7
     have q25 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q26 := @instHFiniteOfTestable _ qi2
     let q27 := ravg fun j => tick X i (t j)
     let q28 := Scale.R.val q27
     let q29 := |Scale.R.val ((ravg fun k => tick X i (t (ieval x k))) - q27)|
     let q30 := Tropic.Op.sub q6 q29 (Tropic.Op.neg q6 (Scale.R.val (ravg fun k => tick X i (t (ieval x k))) - q28))
     let q31 := Scale.R.val m / q8
     let q32 := Tropic.Op.sub q6 q29 q31
     let q33 := Scale.v pebble
     let q34 := Tropic.Step.cost q6 q33
     let q35 := Scale.R.val q3
     let q36 := q35 / Scale.R.val m
     let q37 : (Tropic.Basis q6) := { base := 23, env := Tropic.fork q6 12 (Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7 - q8) (Tropic.fork q6 1 (fun h => q12) fun h => q24)) (Tropic.fork q6 3 (fun h => q7)
                                        (Tropic.fork q6 4 (fun h => q8) fun h => 2))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => Tropic.Op.sub q6 2 q7) (Tropic.fork q6 7 (fun h => Tropic.Op.neg q6 (Scale.R.val (ravg fun k => tick X i (t
                                        (ieval x k))) - q28)) fun h => Scale.R.val (ravg fun k => tick X i (t (ieval x k))) - q28)) (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h => q16) fun h => Tropic.Op.sub q6 q29 (Scale.R.val (ravg
                                        fun k => tick X i (t (ieval x k))) - q28)) (Tropic.fork q6 11 (fun h => q29) fun h => q30)))) (Tropic.fork q6 19 (Tropic.fork q6 15 (Tropic.fork q6 13 (fun h => q32) (Tropic.fork q6 14 (fun h => q31)
       fun h => q34)) (Tropic.fork q6 17 (Tropic.fork q6 16 (fun h => q33) fun h => Scale.R.val m) (Tropic.fork q6 18 (fun h => q18) fun h => Tropic.Op.inv q6 q8))) (Tropic.fork q6 22 (Tropic.fork q6 20 (fun h => q28) (Tropic.fork q6 21
       (fun h => q28 / Scale.R.val m) fun h => Q 510000000)) (Tropic.fork q6 24 (Tropic.fork q6 23 (fun h => q11) fun h => Tropic.Op.sub q6 2 q33) (Tropic.fork q6 25 (fun h => q35) fun h => q36)))) }
     have q38 := Tropic.spot_intro q6 q37 17 (Scale.R.val m) 23 rfl rfl
     have q39 := Tropic.Mag.ofInv _ _ _ _ q38 _ _ (Tropic.spot_intro q6 q37 18 q18 23 rfl rfl) (@Eq.refl (Hy ℝ) q18) q23
     have q40 := Tropic.Mag.ofUnit _ _ q11 _ (Tropic.Mag.negUnit _ _ _ q39)
     have q41 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q11 _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 1 q12 23 rfl rfl))) _ q40
     have q43 := Tropic.Lin.ofZero _ _ true q12 _ (@Tropic.Lin.rzPlus q6 q37 _ (@Tropic.Lin.rscale q6 q37 _ _ (@Tropic.spot_intro q6 q37 5 _ 23 rfl rfl) q12 _ (Tropic.spot_intro q6 q37 1 q12 23 rfl rfl) 1 2 (@Tropic.Op.castRow q6 2)) _
       (@Tropic.Lin.radd q6 q37 _ _ (@Tropic.spot_intro q6 q37 6 _ 23 rfl rfl) q7 _ (@Tropic.spot_intro q6 q37 3 q7 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q37 5 _ 23 rfl rfl) (@Tropic.Op.subRow q6 _ q7)))
     have q45 := Tropic.spot_intro q6 q37 6 (Tropic.Op.sub q6 2 q7) 23 rfl rfl
     have q46 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 2 q7)) (Tropic.Op.leSub q6 2 q7) (Scale.two_le (QS 510000000))
     have q49 := fun (q42 : ¬Tropic.Promo q6 true q12 q7) => have q44 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q37 3 q7 23 rfl rfl) q42 :); have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 23 3))) q44 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q45 q46) :);
       (Tropic.Lin.finish q6 q37 true q12 true (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.spot_intro q6 q37 1 q12 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 5)) 1)
          (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 23 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))) (Tropic.Lin.plus _ _ _ _ _ q43 _ q47) 1 (@Tropic.checked q6 q37 _ 23 rfl rfl)
          (Tropic.Step.pos_one q6) :)
     have q50 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q49)
     let q51 := Tropic.Step.two q6
     have q62 := fun (q60 : ¬Tropic.Cmp q6 q33 q12 (q28 / Scale.R.val m)) => @Iff.mp _ (¬¬Grow q33 1 (Scale.R.val (q27 / m))) (@Iff.refl _) (@signal _ _ _ _ _ qi1 _ _ _ _ _ qi2 qi3 _ r) (@Iff.mpr _ _ (@Iff.refl _) q60)
     have q63 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q62) q14
     have q64 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q37 20 q28 23 rfl rfl) _ _ (Tropic.spot_intro q6 q37 18 q18 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q37 21 _ 23 rfl rfl) (Tropic.Op.divRow q6 q28 (Scale.R.val m)) q63
     have q66 := Tropic.Mag.ofUnit _ _ q11 _ q64
     have q68 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q37 1 q12 23 rfl rfl)
     have q69 := Tropic.Mag.ofUnit _ _ q11 _ (Tropic.Mag.negUnit _ _ _ q68)
     have q73 := fun (q71 : Tropic.Good q6 false false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q6 true true q11) (Tropic.Op.ltNot q6 q16 q11) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q6 q11 true q71)
     have q74 := Tropic.Mag.ofUnit _ _ q51 _ (Tropic.Mag.negUnit _ _ _ q68)
     have q77 := fun (q75 : Tropic.Good q6 false false q34) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q75)
     have q81 := @Iff.mp _ (¬Tropic.Cmp q6 q51 q11 q12) (@Iff.refl _) (@And.right _ _ (@Q_large _))
     have q82 := Tropic.checked q6 q37 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 23)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 23 23))))) 23 rfl rfl
     have q84 := fun (q70 : Tropic.Cmp q6 q51 q34 q12) => have q78 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q37 15 q34 23 rfl rfl) _ _ (Tropic.spot_intro q6 q37 1 q12 23 rfl rfl) q70 q77 (Tropic.Mag.rootMark q6 q51) :);
       have q79 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q37 15 q34 23 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q74 _ q78) (@Tropic.checked q6 q37 _ 23 rfl rfl) :); have q80 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q6 q37 23 q11 23 rfl rfl) _ _ (Tropic.spot_intro q6 q37 1 q12 23 rfl rfl) (@And.right _ _ (@QS_cmp _)) q73 q79 :); have q83 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q37 1 q12 23 rfl rfl) _ _
       (Tropic.spot_intro q6 q37 23 q11 23 rfl rfl) q81 q14 _ q80 q82 :); (Tropic.Mag.finish _ _ q83 :)
     have q85 := Tropic.Mag.weak _ _ _ q51 _ _ (Tropic.spot_intro q6 q37 15 q34 23 rfl rfl) _ _ (Tropic.spot_intro q6 q37 16 q33 23 rfl rfl) (Tropic.Step.cost_ub _ _ q84) q77 (Tropic.Mag.twoMark q6 q11)
     have q87 := Tropic.Lin.ofZero _ _ true q12 _ (@Tropic.Lin.rzPlus q6 q37 _ (@Tropic.Lin.rscale q6 q37 _ _ (@Tropic.spot_intro q6 q37 5 _ 23 rfl rfl) q12 _ (Tropic.spot_intro q6 q37 1 q12 23 rfl rfl) 1 2 (@Tropic.Op.castRow q6 2)) _
       (@Tropic.Lin.radd q6 q37 _ _ (@Tropic.spot_intro q6 q37 24 _ 23 rfl rfl) q33 _ (Tropic.spot_intro q6 q37 16 q33 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q37 5 _ 23 rfl rfl) (@Tropic.Op.subRow q6 _ q33)))
     have q89 := Tropic.spot_intro q6 q37 24 (Tropic.Op.sub q6 2 q33) 23 rfl rfl
     have q90 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 2 q33)) (Tropic.Op.leSub q6 2 q33) (Scale.two_le (QS 5))
     have q93 := fun (q86 : ¬Tropic.Promo q6 true q12 q33) => have q88 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q37 16 q33 23 rfl rfl) q86 :); have q91 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 23 16))) q88 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 24))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q89 q90) :);
       (Tropic.Lin.finish q6 q37 true q12 true (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.spot_intro q6 q37 1 q12 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 5)) 1)
          (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 24)) (Tropic.Pack.spot (Nat.pow 23 16))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 23 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 24))))) (Tropic.Lin.plus _ _ _ _ _ q87 _ q91) 1 (@Tropic.checked q6 q37 _ 23 rfl rfl)
          (Tropic.Step.pos_one q6) :)
     have q94 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q93)
     have q95 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q37 16 q33 23 rfl rfl) _ _ (Tropic.spot_intro q6 q37 1 q12 23 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q51 _ _ q94 q14) (Tropic.Mag.rootMark q6 q11)
     have q96 := Tropic.Mag.plus _ _ _ _ q69 _ (Tropic.Mag.plus _ _ _ _ q85 _ q95)
     have q97 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q37 15 q34 23 rfl rfl) _ q96 (@Tropic.checked q6 q37 _ 23 rfl rfl)
     have q98 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q37 1 q12 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q37 21 _ 23 rfl rfl) (Classical.byContradiction q62) q14 q97
     have q100 := Tropic.spot_intro q6 q37 22 (Q 510000000) 23 rfl rfl
     have q103 := fun (q101 : Tropic.Good q6 false false q24) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q101)
     have q108 := fun (q99 : Tropic.Cmp q6 q51 q24 q12) => have q104 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q37 2 q24 23 rfl rfl) _ _ (Tropic.spot_intro q6 q37 1 q12 23 rfl rfl) q99 q103 (Tropic.Mag.twoMark q6 q11) :);
       have q105 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q37 2 q24 23 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q69 _ q104) (@Tropic.checked q6 q37 _ 23 rfl rfl) :); have q106 := (Tropic.Mag.weak _ _ _ _ _ _ q100 _ _
       (Tropic.spot_intro q6 q37 1 q12 23 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q13) q105 :); have q107 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q37 1 q12 23 rfl rfl) _ _ q100 q13 q14 _ q106
       (@Tropic.checked q6 q37 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q107 :)
     have q109 := Tropic.Mag.weak _ _ _ q51 _ _ (Tropic.spot_intro q6 q37 2 q24 23 rfl rfl) _ _ (Tropic.spot_intro q6 q37 3 q7 23 rfl rfl) (Tropic.Step.cost_ub _ _ q108) q103 (Tropic.Mag.twoMark q6 q11)
     have q112 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q37 _ (@Tropic.Lin.radd q6 q37 _ _ (@Tropic.spot_intro q6 q37 8 _ 23 rfl rfl) q28 _ (Tropic.spot_intro q6 q37 20 q28 23 rfl rfl) q35 _
       (@Tropic.spot_intro q6 q37 25 q35 23 rfl rfl) (@Tropic.Op.subRow q6 q35 q28))) _ (@Tropic.Lin.radd q6 q37 _ _ (@Tropic.spot_intro q6 q37 7 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q37 8 _ 23 rfl rfl) q16 _
       (@Tropic.spot_intro q6 q37 9 q16 23 rfl rfl) (@Tropic.Op.negRow q6 _))
     have q113 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q37 13 q32 23 rfl rfl) _ _ (Tropic.spot_intro q6 q37 14 q31 23 rfl rfl) _ _ (Tropic.spot_intro q6 q37 11 q29 23 rfl rfl) (Tropic.Op.subRow q6 q29 q31)
     have q114 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q37 _ (@Tropic.Lin.radd q6 q37 q30 _ (@Tropic.spot_intro q6 q37 12 q30 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q37 7 _ 23 rfl rfl) q29 _
       (@Tropic.spot_intro q6 q37 11 q29 23 rfl rfl) (@Tropic.Op.subRow q6 q29 _))) _ q113
     have q115 := Tropic.Lin.ofZero _ _ false q28 _ (Tropic.Lin.rzPlus _ _ _ q112 _ q114)
     have q116 := Tropic.Lin.ofGood _ _ false q28 false _ _ (Tropic.spot_intro q6 q37 9 q16 23 rfl rfl) rfl
     have q123 := fun (q121 : Tropic.Good q6 false false q28) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q62) q14 (@Tropic.Step.prod_left q6 q28 q18 _ (Tropic.Op.divRow q6 q28 (Scale.R.val m)) q121)
     have q126 := fun (q124 : Tropic.Good q6 false false q18) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val m)) (¬Tropic.Good q6 true true (Scale.R.val m)) (Tropic.Op.ltNot q6 q16 (Scale.R.val m)) q17
       (@Iff.mp _ _ q19 (@Tropic.Step.of_zero q6 q18 _ q124))
     have q137 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q37 _ _ (@Tropic.spot_intro q6 q37 7 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q37 8 _ 23 rfl rfl) q16 _ (Tropic.spot_intro q6 q37 9 q16 23 rfl rfl) (@Tropic.Op.negRow q6 _)) _
       (@Tropic.Lin.rzNeg q6 q37 _ (@Tropic.Lin.radd q6 q37 _ _ (@Tropic.spot_intro q6 q37 10 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q37 8 _ 23 rfl rfl) q29 _ (Tropic.spot_intro q6 q37 11 q29 23 rfl rfl) (@Tropic.Op.subRow q6 q29 _)))
     have q138 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q37 _ (@Tropic.Lin.radd q6 q37 q30 _ (Tropic.spot_intro q6 q37 12 q30 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q37 7 _ 23 rfl rfl) q29 _
       (Tropic.spot_intro q6 q37 11 q29 23 rfl rfl) (@Tropic.Op.subRow q6 q29 _))) _ (@Tropic.Lin.rzTimes q6 q37 _ q113 2)
     have q139 := Tropic.Lin.ofZero _ _ true q30 _ (Tropic.Lin.rzPlus _ _ _ q137 _ q138)
     have q140 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q16)
     have q141 := Tropic.Lin.ofGood _ _ _ q30 _ _ _ (Tropic.spot_intro q6 q37 9 q16 23 rfl rfl) q140
     have q142 := Tropic.Lin.plus _ _ _ _ _ q139 (Tropic.Pack.spot (Nat.pow 23 9)) q141
     have q145 := @Iff.mp (Scale.R.val |(ravg fun k => tick X i (t (ieval x k))) - q27| ≤ Scale.R.val (m / Scale.res G q7)) (Tropic.Good q6 true true q32) (Tropic.Op.leSub q6 q29 q31) (@Iff.mp _ _ (@RTrop.le G _ _) v)
     have q146 := Tropic.Lin.ofGood _ _ _ q30 _ _ _ (Tropic.spot_intro q6 q37 13 q32 23 rfl rfl) q145
     have q147 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))) q146 2
     have q148 := Tropic.Lin.ofGood _ _ true q30 false _ _ (@Tropic.spot_intro q6 q37 10 _ 23 rfl rfl) (@Tropic.Op.maxX q6 _ _)
     have q182 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q37 _ (@Tropic.Lin.radd q6 q37 _ _ (@Tropic.spot_intro q6 q37 10 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q37 8 _ 23 rfl rfl) q29 _ (Tropic.spot_intro q6 q37 11 q29 23 rfl rfl)
       (@Tropic.Op.subRow q6 q29 _))) _ (@Tropic.Lin.rzNeg q6 q37 _ (@Tropic.Lin.radd q6 q37 q30 _ (Tropic.spot_intro q6 q37 12 q30 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q37 7 _ 23 rfl rfl) q29 _
       (Tropic.spot_intro q6 q37 11 q29 23 rfl rfl) (@Tropic.Op.subRow q6 q29 _)))
     have q183 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q37 _ _ (@Tropic.spot_intro q6 q37 7 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q37 8 _ 23 rfl rfl) q16 _ (Tropic.spot_intro q6 q37 9 q16 23 rfl rfl)
       (@Tropic.Op.negRow q6 _)) _ q182
     have q184 := Tropic.Lin.ofGood _ _ _ q29 _ _ _ (Tropic.spot_intro q6 q37 9 q16 23 rfl rfl) q140
     have q185 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q29 _ q183) (Tropic.Pack.spot (Nat.pow 23 9)) q184
     have q186 := Tropic.Lin.ofGood _ _ true q29 false _ _ (Tropic.spot_intro q6 q37 12 q30 23 rfl rfl) (@Tropic.Op.maxY q6 _ _)
     have q187 := Tropic.Lin.ofGood _ _ true q29 false _ _ (@Tropic.spot_intro q6 q37 10 _ 23 rfl rfl) (@Tropic.Op.maxX q6 _ _)
     have q188 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 10)) q187 (Tropic.Pack.spot (Nat.pow 23 12)) q186
     have q190 := fun (q181 : ¬Tropic.Good q6 true false q29) => Tropic.Lin.finish q6 q37 true q29 false (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.spot_intro q6 q37 11 q29 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot
       (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))))))) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 12))))
       (Tropic.Lin.plus _ _ _ _ _ q185 _ q188) 1 (@Tropic.checked q6 q37 _ 23 rfl rfl) q181
     have q192 := fun (q180 : Tropic.Promo q6 false q32 q29) => Tropic.Step.promo_sign _ _ _ _ q180 (Classical.byContradiction q190)
     have q193 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q37 11 q29 23 rfl rfl) q192
     have q209 := Tropic.checked q6 q37 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 22)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 23 22))))) 23 rfl rfl
     have q215 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q49)
     have q220 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q68)
     have q221 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q6 q37 2 q24 23 rfl rfl)
     have q224 := fun (q1 : ¬¬Small pebble m q3) => have q119 := (fun (q118 : ¬¬Grow q33 1 (Scale.R.val (q3 / m))) => q1 (@Iff.mpr _ _ (@Iff.refl _) q118) :); have q120 := (@Iff.mp _ (¬Tropic.Cmp q6 q33 q12 q36) (@Iff.refl _)
       (Classical.byContradiction q119) :); have q131 := (fun (q117 : Tropic.Cmp q6 q51 q28 q35) => have q127 := (Tropic.Step.prod_nz q6 q35 q18 q36 (Tropic.Op.divRow q6 q35 (Scale.R.val m)) (Tropic.Step.cmp_link _ _ _ _ q117 q123) q126 :);
       have q128 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q37 q33 _ (@Tropic.Mag.negUnit q6 q37 _ (@Tropic.Mag.ofMul q6 q37 q35 _ (Tropic.spot_intro q6 q37 25 q35 23 rfl rfl) q18 _
       (Tropic.spot_intro q6 q37 18 q18 23 rfl rfl) q36 _ (Tropic.spot_intro q6 q37 26 q36 23 rfl rfl) (Tropic.Op.divRow q6 q35 (Scale.R.val m)) q127))) _ (@Tropic.Mag.ofUnit q6 q37 q33 _ q64) :);
       have q129 := (Tropic.Mag.plus _ _ _ _ q128 _ (@Tropic.Mag.plus q6 q37 q33 _ (@Tropic.Mag.weak q6 q37 q33 q33 q12 _ (Tropic.spot_intro q6 q37 1 q12 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q37 21 _ 23 rfl rfl)
       (Classical.byContradiction q62) q14 (@Tropic.Mag.rootMark q6 q33)) _ (@Tropic.Mag.weak q6 q37 q33 q51 q28 _ (Tropic.spot_intro q6 q37 20 q28 23 rfl rfl) q35 _ (Tropic.spot_intro q6 q37 25 q35 23 rfl rfl) q117 q123
       (@Tropic.Mag.twoMark q6 q33))) :); have q130 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q37 26 q36 23 rfl rfl) _ _ (Tropic.spot_intro q6 q37 1 q12 23 rfl rfl) q120 q127 _ q129 (@Tropic.checked q6 q37 _ 23 rfl rfl) :);
       (Tropic.Mag.finish _ _ q130 :) :); have q132 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q37 25 q35 23 rfl rfl) q131 :); have q133 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 9)) q116
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 25))) q132 :); have q211 := (fun (q9 : Tropic.Promo q6 true q7 q8) => have q52 := (Tropic.Step.cmp_link _ q51 _ _ (Tropic.Step.promo_cmp _ _ _ _ q9)
       (Tropic.Step.cmp_link _ q51 _ _ q50 q14) :); have q53 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q6 q37 4 q8 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q37 19 _ 23 rfl rfl) rfl q52 :); have q54 := (Tropic.Mag.ofUnit _ _ q11 _
       (Tropic.Mag.negUnit _ _ _ q53) :); have q57 := (fun (q55 : Tropic.Good q6 false false (Tropic.Op.inv q6 q8)) => Tropic.Step.cmp_link _ q51 _ _ (Tropic.Step.promo_cmp _ _ _ _ q9) (Tropic.Step.cmp_link _ q51 _ _ q50 q14) (@Iff.mp _ _
       (@Tropic.Step.inv_good q6 q8 _ rfl _ _) q55) :); have q58 := (Tropic.Step.prod_nz q6 (Scale.R.val m) (Tropic.Op.inv q6 q8) q31 (Tropic.Op.divRow q6 (Scale.R.val m) q8) q23 q57 :); have q59 := (Tropic.Mag.ofMul _ _ _ _ q38 _ _
       (@Tropic.spot_intro q6 q37 19 _ 23 rfl rfl) _ _ (Tropic.spot_intro q6 q37 14 q31 23 rfl rfl) (Tropic.Op.divRow q6 (Scale.R.val m) q8) q58 :); have q65 := (Tropic.Mag.ofUnit _ _ q11 _ q59 :); have q67 := (Tropic.Mag.plus _ _ _ _ q54 _
       (Tropic.Mag.plus _ _ _ _ q65 _ q66) :); have q110 := (Tropic.Mag.weak _ _ _ q51 _ _ (Tropic.spot_intro q6 q37 3 q7 23 rfl rfl) _ _ (Tropic.spot_intro q6 q37 4 q8 23 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q9)
       (Tropic.Step.cmp_link _ q51 _ _ q50 q14) (Tropic.Mag.twoMark q6 q11) :); have q162 := (fun (q134 : Tropic.Cmp q6 q51 q28 q30) => have q135 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q37 20 q28 23 rfl rfl) _ _
       (Tropic.spot_intro q6 q37 12 q30 23 rfl rfl) q134 q123 (Tropic.Mag.twoMark q6 q11) :); have q152 := (fun (q150 : Tropic.Good q6 true true q30) => have q151 := (Tropic.Step.sign_zero _ q30 (@Tropic.Op.maxY q6 _ _) q150 :);
       (Tropic.Step.cmp_link _ _ _ _ q134 q123 q151 :) :); have q154 := (fun (q136 : ¬Tropic.Cmp q6 q51 q30 q31) => have q143 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q37 14 q31 23 rfl rfl) q136 :);
       have q144 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))) q143 2 :); have q149 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 10)) q148 _ (Tropic.Lin.plus _ _ _ _ _ q144 _ q147) :);
       (Tropic.Lin.finish q6 q37 true q30 true (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.spot_intro q6 q37 12 q30 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot
       (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 23 11))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11)))) 2)))
       (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))) 2) (Tropic.Pack.times (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 23 13))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q142 _ q149) 0 (@Tropic.checked q6 q37 _ 23 rfl rfl) q152 :) :); have q155 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q37 12 q30 23 rfl rfl) _ _
       (Tropic.spot_intro q6 q37 14 q31 23 rfl rfl) (Classical.byContradiction q154) (Tropic.Step.cmp_link _ _ _ _ q134 q123) (Tropic.Mag.twoMark q6 q11) :); have q156 := (Tropic.Mag.plus _ _ _ _ q110 _
       (Tropic.Mag.plus _ _ _ _ q135 _ q155) :); have q157 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q98 _ q109) _ q156 :); have q158 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q41 _ q67) _ q157 :);
       have q159 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q37 2 q24 23 rfl rfl) _ q158 (@Tropic.checked q6 q37 _ 23 rfl rfl) :); have q160 := (Tropic.Mag.weak _ _ _ _ _ _ q100 _ _ (Tropic.spot_intro q6 q37 1 q12 23 rfl rfl)
       (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q13) q159 :); have q161 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q37 1 q12 23 rfl rfl) _ _ q100 q13 q14 _ q160 (@Tropic.checked q6 q37 _ 23 rfl rfl) :);
       (Tropic.Mag.finish _ _ q161 :) :); have q163 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q37 12 q30 23 rfl rfl) q162 :); have q170 := (fun (q164 : Tropic.Cmp q6 q51 q28 q31) =>
       have q165 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q37 q11 _ q66 _ q98) _ (@Tropic.Mag.plus q6 q37 q11 _ q109 _ (@Tropic.Mag.plus q6 q37 q11 _ q110 _ (@Tropic.Mag.weak q6 q37 q11 q51 q28 _
       (Tropic.spot_intro q6 q37 20 q28 23 rfl rfl) q31 _ (Tropic.spot_intro q6 q37 14 q31 23 rfl rfl) q164 q123 (Tropic.Mag.twoMark q6 q11)))) :); have q166 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q37 q11 _ q41 _
       (@Tropic.Mag.plus q6 q37 q11 _ q54 _ q65)) _ q165 :); have q167 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q37 2 q24 23 rfl rfl) _ q166 (@Tropic.checked q6 q37 _ 23 rfl rfl) :);
       have q168 := (Tropic.Mag.weak _ _ _ _ _ _ q100 _ _ (Tropic.spot_intro q6 q37 1 q12 23 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q13) q167 :); have q169 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q6 q37 1 q12 23 rfl rfl) _ _ q100 q13 q14 _ q168 (@Tropic.checked q6 q37 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q169 :) :); have q171 := (Tropic.Lin.ofSmall _ _ false _ true _ _
       (Tropic.spot_intro q6 q37 14 q31 23 rfl rfl) q170 :); have q177 := (fun (q111 : ¬Tropic.Cmp q6 q51 q28 q32) => have q172 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q37 13 q32 23 rfl rfl) q111 :);
       have q173 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))) q171 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))) q172 :); have q174 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
       (Nat.pow 23 12)) q163 _ q173 :); have q175 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q115 _ q133) _ q174 :); (Tropic.Lin.finish q6 q37 false q28 true (Tropic.Pack.spot (Nat.pow 23 20))
       (Tropic.spot_intro q6 q37 20 q28 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot
       (Nat.pow 23 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 25))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11)))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 23 25))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13)))))) q175 0
       (@Tropic.checked q6 q37 _ 23 rfl rfl) q123 :) :); have q178 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q37 20 q28 23 rfl rfl) _ _ (Tropic.spot_intro q6 q37 13 q32 23 rfl rfl) (Classical.byContradiction q177) q123
       (Tropic.Mag.twoMark q6 q11) :); have q199 := (fun (q197 : Tropic.Good q6 true false q32) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q177) q123 (Tropic.Step.sign_zero _ _ q197 q145) :); have q201 := (fun
       (q179 : ¬Tropic.Cmp q6 q51 q32 q31) => have q194 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q37 14 q31 23 rfl rfl) q179 :); have q195 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 11)) q193
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))) q194 :); have q196 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q37 _ q32 _ q113) _ q195 :); (Tropic.Lin.finish q6 q37 true q32 false (Tropic.Pack.spot (Nat.pow 23 13))
       (Tropic.spot_intro q6 q37 13 q32 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))))) q196 0 (@Tropic.checked q6 q37 _ 23 rfl rfl) q199 :) :); have q202 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q177) q123 :); have q203 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q37 13 q32 23 rfl rfl) _ _ (Tropic.spot_intro q6 q37 14 q31 23 rfl rfl) (Classical.byContradiction q201) q202
       (Tropic.Mag.twoMark q6 q11) :); have q204 := (Tropic.Mag.plus _ _ _ _ q110 _ (Tropic.Mag.plus _ _ _ _ q178 _ q203) :); have q205 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q98 _ q109) _ q204 :);
       have q206 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q41 _ q67) _ q205 :); have q207 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 2 _ 23 rfl rfl) _ q206 (@Tropic.checked q6 q37 _ 23 rfl rfl) :);
       have q208 := (Tropic.Mag.weak _ _ _ _ _ _ q100 _ _ (Tropic.spot_intro q6 q37 1 q12 23 rfl rfl) (And.right (QS_cmp 510000000)) (Tropic.Step.cmp_z _ _ _ _ q13) q207 :); have q210 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q6 q37 1 q12 23 rfl rfl) _ _ q100 q13 q14 _ q208 q209 :); (Tropic.Mag.finish _ _ q210 :) :); have q212 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q37 4 q8 23 rfl rfl) q211 :); have q217 := (fun
       (q4 : ¬Tropic.Promo q6 true q7 (q7 - q8)) => have q213 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) q212 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) (@Tropic.Lin.ofNotPromo q6 q37 q7 _ _ _
       (@Tropic.spot_intro q6 q37 0 _ 23 rfl rfl) q4) :); have q214 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 _ _ q7 _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 0 _ 23 rfl rfl) q8 _
       (@Tropic.spot_intro q6 _ 4 q8 23 rfl rfl) q7 _ (@Tropic.spot_intro q6 _ 3 q7 23 rfl rfl) (@Tropic.Op.subRow q6 q7 q8))) _ q213 :); (Tropic.Lin.finish q6 q37 true q7 true (Tropic.Pack.spot (Nat.pow 23 3))
       (@Tropic.spot_intro q6 _ 3 q7 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))) q214 0 (@Tropic.checked q6 q37 _ 23 rfl rfl) q215 :) :); have q218 := (Tropic.Step.promo_cmp _ _ _ _
       (Classical.byContradiction q217) :); have q219 := (Tropic.Step.cmp_link _ q51 _ _ q218 (Tropic.Step.cmp_link _ q51 _ _ q50 q14) :); have q222 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q220 _ q221) _
       (@Tropic.Mag.plus q6 q37 _ _ (@Tropic.Mag.weak q6 q37 _ q51 q24 _ (Tropic.spot_intro q6 q37 2 q24 23 rfl rfl) q7 _ (Tropic.spot_intro q6 q37 3 q7 23 rfl rfl) (Tropic.Step.cost_ub _ _ q108) q103 (@Tropic.Mag.twoMark q6 _)) _
       (@Tropic.Mag.weak q6 q37 _ q51 q7 _ (Tropic.spot_intro q6 q37 3 q7 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q37 0 _ 23 rfl rfl) q218 (Tropic.Step.cmp_link _ q51 _ _ q50 q14) (@Tropic.Mag.twoMark q6 _))) :);
       have q223 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 23 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G _)
       (@Surf.coarse G κ C V A qi1 T f X m h))) q219 _ q222 (@Tropic.checked q6 q37 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q223 :)
     exact Classical.byContradiction q224)
  intro a b c d away
  have p := w (ipair (ipair {i} {i}) (ipair (ipair a b) (ipair c d)))
  simp [δ,F,H,ne] at p
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4
   have q2 := @instHFiniteOfTestable _ (@Scale.Small.testable _ _ g)
   let q3 := ravg fun j => rock X a b c d (t (ieval x j))
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Scale.v ledgerD
   let q8 := Scale.R.val (Scale.res G q7)
   have q10 := @Nat.le_of_ble_eq_true (Nat.succ 509999930) 510000000 rfl
   let q11 := Q 509999930
   let q12 := Tropic.Step.one q6
   have q13 := @Iff.mp _ (¬Tropic.Cmp q6 q11 (Q 510000000) q12) (@Iff.refl _) (Q_gap q10)
   have q14 := Tropic.Step.cmp_link q6 q7 (Q 510000000) q12 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q13)
   let q16 := Tropic.Step.zero q6
   have q17 := Iff.mp (@RTrop.lt G 0 m) (@Surf.pos _ _ _ _ _ qi1 _ _ _ _ h)
   let q18 := Tropic.Op.inv q6 (Scale.R.val m)
   have q19 := Tropic.Step.inv_good q6 (Scale.R.val m) q18 rfl true true
   have q20 := Tropic.Step.inv_good q6 (Scale.R.val m) q18 rfl false false
   have q23 := fun (q15 : Tropic.Good q6 false false (Scale.R.val m)) => have q21 := (Iff.mp q19 (Tropic.Step.of_zero _ _ true (Iff.mpr q20 q15)) :);
     (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val m)) (¬Tropic.Good q6 true true (Scale.R.val m)) (Tropic.Op.ltNot q6 q16 (Scale.R.val m)) q17 q21 :)
   let q24 := Tropic.Step.cost q6 q7
   have q25 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q26 := ravg fun k => rock X a b c d (t (ieval x k))
   have q27 := @instHFiniteOfTestable _ qi2
   let q28 := Scale.R.val (ravg fun j => rock X a b c d (t j))
   let q29 := |Scale.R.val (q26 - ravg fun j => rock X a b c d (t j))|
   let q30 := Tropic.Op.sub q6 q29 (Tropic.Op.neg q6 (Scale.R.val q26 - q28))
   let q31 := Scale.R.val m / q8
   let q32 := Tropic.Op.sub q6 q29 q31
   let q33 := Tropic.Step.cost q6 (Scale.v beach)
   let q34 := Scale.R.val q3
   let q35 : (Tropic.Basis q6) := { base := 23, env := Tropic.fork q6 12 (Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7 - q8) (Tropic.fork q6 1 (fun h => q12) fun h => q24)) (Tropic.fork q6 3 (fun h => q7)
                                      (Tropic.fork q6 4 (fun h => q8) fun h => 2))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => Tropic.Op.sub q6 2 q7) (Tropic.fork q6 7 (fun h => Tropic.Op.neg q6 (Scale.R.val q26 - q28)) fun h =>
                                      Scale.R.val q26 - q28)) (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h => q16) fun h => Tropic.Op.sub q6 q29 (Scale.R.val q26 - q28)) (Tropic.fork q6 11 (fun h => q29) fun h => q30)))) (Tropic.fork q6 19
     (Tropic.fork q6 15 (Tropic.fork q6 13 (fun h => q32) (Tropic.fork q6 14 (fun h => q31) fun h => q33)) (Tropic.fork q6 17 (Tropic.fork q6 16 (fun h => Scale.v beach) fun h => Scale.R.val m) (Tropic.fork q6 18 (fun h => q18) fun h =>
     q34))) (Tropic.fork q6 22 (Tropic.fork q6 20 (fun h => q34 / Scale.R.val m) (Tropic.fork q6 21 (fun h => Tropic.Op.inv q6 q8) fun h => Q 510000000)) (Tropic.fork q6 24 (Tropic.fork q6 23 (fun h => q11) fun h => Tropic.Op.sub q6 2
     (Scale.v beach)) (Tropic.fork q6 25 (fun h => q28) fun h => q28 / Scale.R.val m)))) }
   have q36 := Tropic.spot_intro q6 q35 17 (Scale.R.val m) 23 rfl rfl
   have q37 := Tropic.Mag.ofInv _ _ _ _ q36 _ _ (Tropic.spot_intro q6 q35 18 q18 23 rfl rfl) (@Eq.refl (Hy ℝ) q18) q23
   have q38 := Tropic.Mag.ofUnit _ _ q11 _ (Tropic.Mag.negUnit _ _ _ q37)
   have q39 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q11 _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 1 q12 23 rfl rfl))) _ q38
   have q44 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q35 1 q12 23 rfl rfl)
   have q45 := Tropic.Mag.ofUnit _ _ q11 _ (Tropic.Mag.negUnit _ _ _ q44)
   have q46 := Tropic.spot_intro q6 q35 16 (Scale.v beach) 23 rfl rfl
   let q48 := Tropic.Step.two q6
   have q51 := fun (q49 : Tropic.Good q6 false false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q6 true true q11) (Tropic.Op.ltNot q6 q16 q11) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q6 q11 true q49)
   have q52 := Tropic.Mag.ofUnit _ _ q48 _ (Tropic.Mag.negUnit _ _ _ q44)
   have q55 := fun (q53 : Tropic.Good q6 false false q33) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q53)
   have q59 := @Iff.mp _ (¬Tropic.Cmp q6 q48 q11 q12) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q60 := Tropic.checked q6 q35 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 23)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 23))))) 23 rfl rfl
   have q62 := fun (q47 : Tropic.Cmp q6 q48 q33 q12) => have q56 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q35 15 q33 23 rfl rfl) _ _ (Tropic.spot_intro q6 q35 1 q12 23 rfl rfl) q47 q55 (Tropic.Mag.rootMark q6 q48) :);
     have q57 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q35 15 q33 23 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q52 _ q56) (@Tropic.checked q6 q35 _ 23 rfl rfl) :); have q58 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q6 q35 23 q11 23 rfl rfl) _ _ (Tropic.spot_intro q6 q35 1 q12 23 rfl rfl) (@And.right _ _ (@QS_cmp _)) q51 q57 :); have q61 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q35 1 q12 23 rfl rfl) _ _
     (Tropic.spot_intro q6 q35 23 q11 23 rfl rfl) q59 q14 _ q58 q60 :); (Tropic.Mag.finish _ _ q61 :)
   have q63 := Tropic.Mag.weak _ _ _ q48 _ _ (Tropic.spot_intro q6 q35 15 q33 23 rfl rfl) _ _ q46 (Tropic.Step.cost_ub _ _ q62) q55 (Tropic.Mag.twoMark q6 q11)
   have q65 := Tropic.Lin.ofZero _ _ true q12 _ (@Tropic.Lin.rzPlus q6 q35 _ (@Tropic.Lin.rscale q6 q35 _ _ (@Tropic.spot_intro q6 q35 5 _ 23 rfl rfl) q12 _ (Tropic.spot_intro q6 q35 1 q12 23 rfl rfl) 1 2 (@Tropic.Op.castRow q6 2)) _
     (@Tropic.Lin.radd q6 q35 _ _ (@Tropic.spot_intro q6 q35 24 _ 23 rfl rfl) _ _ q46 _ _ (@Tropic.spot_intro q6 q35 5 _ 23 rfl rfl) (@Tropic.Op.subRow q6 _ _)))
   have q66 := Tropic.spot_intro q6 q35 24 (Tropic.Op.sub q6 2 (Scale.v beach)) 23 rfl rfl
   have q67 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 2 (Scale.v beach))) (Tropic.Op.leSub q6 2 (Scale.v beach)) (Scale.two_le (QS 509999930))
   have q70 := fun (q64 : ¬Tropic.Promo q6 true q12 (Scale.v beach)) => have q68 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 16))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q46 q64) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 24))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q66 q67) :); (Tropic.Lin.finish q6 q35 true q12 true (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.spot_intro q6 q35 1 q12 23 rfl rfl) (Tropic.Pack.plus
                                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                            (Nat.pow 23 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 24)) (Tropic.Pack.spot (Nat.pow 23 16))) (Tropic.Pack.swap
                                                                                            (Tropic.Pack.spot (Nat.pow 23 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 16))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                            (Nat.pow 23 24))))) (Tropic.Lin.plus _ _ _ _ _ q65 _ q68) 1 (@Tropic.checked q6 q35 _ 23 rfl rfl) (Tropic.Step.pos_one q6) :)
   have q71 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q70)
   have q72 := Tropic.Mag.weak _ _ _ _ _ _ q46 _ _ (Tropic.spot_intro q6 q35 1 q12 23 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q48 _ _ q71 q14) (Tropic.Mag.rootMark q6 q11)
   have q73 := Tropic.Mag.plus _ _ _ _ q45 _ (Tropic.Mag.plus _ _ _ _ q63 _ q72)
   have q74 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q35 15 q33 23 rfl rfl) _ q73 (@Tropic.checked q6 q35 _ 23 rfl rfl)
   have q77 := Tropic.Lin.ofZero _ _ true q12 _ (@Tropic.Lin.rzPlus q6 q35 _ (@Tropic.Lin.rscale q6 q35 _ _ (@Tropic.spot_intro q6 q35 5 _ 23 rfl rfl) q12 _ (Tropic.spot_intro q6 q35 1 q12 23 rfl rfl) 1 2 (@Tropic.Op.castRow q6 2)) _
     (@Tropic.Lin.radd q6 q35 _ _ (@Tropic.spot_intro q6 q35 6 _ 23 rfl rfl) q7 _ (@Tropic.spot_intro q6 q35 3 q7 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q35 5 _ 23 rfl rfl) (@Tropic.Op.subRow q6 _ q7)))
   have q79 := Tropic.spot_intro q6 q35 6 (Tropic.Op.sub q6 2 q7) 23 rfl rfl
   have q80 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 2 q7)) (Tropic.Op.leSub q6 2 q7) (Scale.two_le (QS 510000000))
   have q83 := fun (q76 : ¬Tropic.Promo q6 true q12 q7) => have q78 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q35 3 q7 23 rfl rfl) q76 :); have q81 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 3))) q78 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q79 q80) :);
     (Tropic.Lin.finish q6 q35 true q12 true (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.spot_intro q6 q35 1 q12 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 5)) 1)
        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 23 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))) (Tropic.Lin.plus _ _ _ _ _ q77 _ q81) 1 (@Tropic.checked q6 q35 _ 23 rfl rfl)
        (Tropic.Step.pos_one q6) :)
   have q84 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q83)
   have q97 := Tropic.spot_intro q6 q35 22 (Q 510000000) 23 rfl rfl
   have q100 := fun (q98 : Tropic.Good q6 false false q24) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q98)
   have q105 := fun (q96 : Tropic.Cmp q6 q48 q24 q12) => have q101 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q35 2 q24 23 rfl rfl) _ _ (Tropic.spot_intro q6 q35 1 q12 23 rfl rfl) q96 q100 (Tropic.Mag.twoMark q6 q11) :);
     have q102 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q35 2 q24 23 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q45 _ q101) (@Tropic.checked q6 q35 _ 23 rfl rfl) :); have q103 := (Tropic.Mag.weak _ _ _ _ _ _ q97 _ _
     (Tropic.spot_intro q6 q35 1 q12 23 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q13) q102 :); have q104 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q35 1 q12 23 rfl rfl) _ _ q97 q13 q14 _ q103
     (@Tropic.checked q6 q35 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q104 :)
   have q106 := Tropic.Mag.weak _ _ _ q48 _ _ (Tropic.spot_intro q6 q35 2 q24 23 rfl rfl) _ _ (Tropic.spot_intro q6 q35 3 q7 23 rfl rfl) (Tropic.Step.cost_ub _ _ q105) q100 (Tropic.Mag.twoMark q6 q11)
   have q110 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q35 _ (@Tropic.Lin.radd q6 q35 _ _ (@Tropic.spot_intro q6 q35 8 _ 23 rfl rfl) q28 _ (@Tropic.spot_intro q6 q35 25 q28 23 rfl rfl) q34 _
     (Tropic.spot_intro q6 q35 19 q34 23 rfl rfl) (@Tropic.Op.subRow q6 q34 q28))) _ (@Tropic.Lin.radd q6 q35 _ _ (@Tropic.spot_intro q6 q35 7 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q35 8 _ 23 rfl rfl) q16 _
     (@Tropic.spot_intro q6 q35 9 q16 23 rfl rfl) (@Tropic.Op.negRow q6 _))
   have q111 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q35 13 q32 23 rfl rfl) _ _ (Tropic.spot_intro q6 q35 14 q31 23 rfl rfl) _ _ (Tropic.spot_intro q6 q35 11 q29 23 rfl rfl) (Tropic.Op.subRow q6 q29 q31)
   have q112 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q35 _ (@Tropic.Lin.radd q6 q35 q30 _ (@Tropic.spot_intro q6 q35 12 q30 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q35 7 _ 23 rfl rfl) q29 _
     (@Tropic.spot_intro q6 q35 11 q29 23 rfl rfl) (@Tropic.Op.subRow q6 q29 _))) _ q111
   have q113 := Tropic.Lin.ofZero _ _ false q34 _ (Tropic.Lin.rzPlus _ _ _ q110 _ q112)
   have q114 := Tropic.Lin.ofGood _ _ false q34 false _ _ (Tropic.spot_intro q6 q35 9 q16 23 rfl rfl) rfl
   have q121 := fun (q119 : Tropic.Good q6 false false q18) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val m)) (¬Tropic.Good q6 true true (Scale.R.val m)) (Tropic.Op.ltNot q6 q16 (Scale.R.val m)) q17
     (@Iff.mp _ _ q19 (@Tropic.Step.of_zero q6 q18 _ q119))
   have q133 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q35 _ _ (@Tropic.spot_intro q6 q35 7 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q35 8 _ 23 rfl rfl) q16 _ (Tropic.spot_intro q6 q35 9 q16 23 rfl rfl) (@Tropic.Op.negRow q6 _)) _
     (@Tropic.Lin.rzNeg q6 q35 _ (@Tropic.Lin.radd q6 q35 _ _ (@Tropic.spot_intro q6 q35 10 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q35 8 _ 23 rfl rfl) q29 _ (Tropic.spot_intro q6 q35 11 q29 23 rfl rfl) (@Tropic.Op.subRow q6 q29 _)))
   have q134 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q35 _ (@Tropic.Lin.radd q6 q35 q30 _ (Tropic.spot_intro q6 q35 12 q30 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q35 7 _ 23 rfl rfl) q29 _
     (Tropic.spot_intro q6 q35 11 q29 23 rfl rfl) (@Tropic.Op.subRow q6 q29 _))) _ (@Tropic.Lin.rzTimes q6 q35 _ q111 2)
   have q135 := Tropic.Lin.ofZero _ _ true q30 _ (Tropic.Lin.rzPlus _ _ _ q133 _ q134)
   have q136 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q16)
   have q137 := Tropic.Lin.ofGood _ _ _ q30 _ _ _ (Tropic.spot_intro q6 q35 9 q16 23 rfl rfl) q136
   have q138 := Tropic.Lin.plus _ _ _ _ _ q135 (Tropic.Pack.spot (Nat.pow 23 9)) q137
   have q141 := @Iff.mp (Scale.R.val |q26 - ravg fun j => rock X a b c d (t j)| ≤ Scale.R.val (m / Scale.res G q7)) (Tropic.Good q6 true true q32) (Tropic.Op.leSub q6 q29 q31) (@Iff.mp _ _ (@RTrop.le G _ _) p)
   have q142 := Tropic.Lin.ofGood _ _ _ q30 _ _ _ (Tropic.spot_intro q6 q35 13 q32 23 rfl rfl) q141
   have q143 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))) q142 2
   have q144 := Tropic.Lin.ofGood _ _ true q30 false _ _ (@Tropic.spot_intro q6 q35 10 _ 23 rfl rfl) (@Tropic.Op.maxX q6 _ _)
   have q177 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q35 _ (@Tropic.Lin.radd q6 q35 _ _ (@Tropic.spot_intro q6 q35 10 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q35 8 _ 23 rfl rfl) q29 _ (Tropic.spot_intro q6 q35 11 q29 23 rfl rfl)
     (@Tropic.Op.subRow q6 q29 _))) _ (@Tropic.Lin.rzNeg q6 q35 _ (@Tropic.Lin.radd q6 q35 q30 _ (Tropic.spot_intro q6 q35 12 q30 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q35 7 _ 23 rfl rfl) q29 _ (Tropic.spot_intro q6 q35 11 q29 23 rfl rfl)
     (@Tropic.Op.subRow q6 q29 _)))
   have q178 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q35 _ _ (@Tropic.spot_intro q6 q35 7 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q35 8 _ 23 rfl rfl) q16 _ (Tropic.spot_intro q6 q35 9 q16 23 rfl rfl)
     (@Tropic.Op.negRow q6 _)) _ q177
   have q179 := Tropic.Lin.ofGood _ _ _ q29 _ _ _ (Tropic.spot_intro q6 q35 9 q16 23 rfl rfl) q136
   have q180 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q29 _ q178) (Tropic.Pack.spot (Nat.pow 23 9)) q179
   have q181 := Tropic.Lin.ofGood _ _ true q29 false _ _ (Tropic.spot_intro q6 q35 12 q30 23 rfl rfl) (@Tropic.Op.maxY q6 _ _)
   have q182 := Tropic.Lin.ofGood _ _ true q29 false _ _ (@Tropic.spot_intro q6 q35 10 _ 23 rfl rfl) (@Tropic.Op.maxX q6 _ _)
   have q183 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 10)) q182 (Tropic.Pack.spot (Nat.pow 23 12)) q181
   have q185 := fun (q176 : ¬Tropic.Good q6 true false q29) => Tropic.Lin.finish q6 q35 true q29 false (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.spot_intro q6 q35 11 q29 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot
     (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))))))) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 12))))
     (Tropic.Lin.plus _ _ _ _ _ q180 _ q183) 1 (@Tropic.checked q6 q35 _ 23 rfl rfl) q176
   have q187 := fun (q175 : Tropic.Promo q6 false q32 q29) => Tropic.Step.promo_sign _ _ _ _ q175 (Classical.byContradiction q185)
   have q188 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q35 11 q29 23 rfl rfl) q187
   have q203 := Tropic.checked q6 q35 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 22)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 22))))) 23 rfl rfl
   have q209 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q83)
   have q214 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q44)
   have q215 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q6 q35 2 q24 23 rfl rfl)
   have q218 := fun (q1 : ¬Small beach m q3) => have q41 := (fun (q40 : ¬Tropic.Cmp q6 (Scale.v beach) q12 (q34 / Scale.R.val m)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q40) :); have q42 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q41) q14 :); have q43 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q35 19 q34 23 rfl rfl) _ _ (Tropic.spot_intro q6 q35 18 q18 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q35 20 _ 23 rfl rfl)
     (Tropic.Op.divRow q6 q34 (Scale.R.val m)) q42 :); have q75 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q35 1 q12 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q35 20 _ 23 rfl rfl) (Classical.byContradiction q41) q14 q74 :);
     have q88 := (Tropic.Mag.ofUnit _ _ q11 _ q43 :); have q118 := (fun (q116 : Tropic.Good q6 false false q34) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q41) q14 (@Tropic.Step.prod_left q6 q34 q18 _
     (Tropic.Op.divRow q6 q34 (Scale.R.val m)) q116) :); have q127 := (fun (q115 : Tropic.Cmp q6 q48 q34 q28) => have q122 := (Tropic.Step.prod_nz q6 q28 q18 (q28 / Scale.R.val m) (Tropic.Op.divRow q6 q28 (Scale.R.val m))
     (Tropic.Step.cmp_link _ _ _ _ q115 q118) q121 :); have q123 := (Tropic.Mag.ofUnit _ _ (Scale.v beach) _ (@Tropic.Mag.negUnit q6 q35 _ (@Tropic.Mag.ofMul q6 q35 q28 _ (Tropic.spot_intro q6 q35 25 q28 23 rfl rfl) q18 _
     (Tropic.spot_intro q6 q35 18 q18 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q35 26 _ 23 rfl rfl) (Tropic.Op.divRow q6 q28 (Scale.R.val m)) q122)) :); have q124 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q6 q35 19 q34 23 rfl rfl) _ _ (Tropic.spot_intro q6 q35 25 q28 23 rfl rfl) q115 q118 (Tropic.Mag.twoMark q6 (Scale.v beach)) :); have q125 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q35 _ _
     (@Tropic.Mag.ofUnit q6 q35 _ _ q43) _ (@Tropic.Mag.weak q6 q35 _ _ q12 _ (Tropic.spot_intro q6 q35 1 q12 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q35 20 _ 23 rfl rfl) (Classical.byContradiction q41) q14 (@Tropic.Mag.rootMark q6 _))) _
     (Tropic.Mag.plus _ _ _ _ q123 _ q124) :); have q126 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 q35 26 _ 23 rfl rfl) _ _ (Tropic.spot_intro q6 q35 1 q12 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
     (@flat G κ C V A qi1 X m s i J qi2 qi3 t r a b c d away)) q122 _ q125 (@Tropic.checked q6 q35 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q126 :) :); have q128 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q6 q35 25 q28 23 rfl rfl) q127 :); have q129 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 9)) q114 (Tropic.Pack.spot (Nat.pow 23 25)) q128 :); have q205 := (fun (q9 : Tropic.Promo q6 true q7 q8) =>
     have q85 := (Tropic.Step.cmp_link _ q48 _ _ (Tropic.Step.promo_cmp _ _ _ _ q9) (Tropic.Step.cmp_link _ q48 _ _ q84 q14) :); have q86 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q6 q35 4 q8 23 rfl rfl) _ _
     (@Tropic.spot_intro q6 q35 21 _ 23 rfl rfl) rfl q85 :); have q87 := (Tropic.Mag.ofUnit _ _ q11 _ (Tropic.Mag.negUnit _ _ _ q86) :); have q89 := (Tropic.Mag.plus _ _ _ _ q75 _ q87 :); have q90 := (Tropic.Mag.plus _ _ _ _ q39 _
     (Tropic.Mag.plus _ _ _ _ q88 _ q89) :); have q93 := (fun (q91 : Tropic.Good q6 false false (Tropic.Op.inv q6 q8)) => Tropic.Step.cmp_link _ q48 _ _ (Tropic.Step.promo_cmp _ _ _ _ q9) (Tropic.Step.cmp_link _ q48 _ _ q84 q14)
     (@Iff.mp _ _ (@Tropic.Step.inv_good q6 q8 _ rfl _ _) q91) :); have q94 := (Tropic.Step.prod_nz q6 (Scale.R.val m) (Tropic.Op.inv q6 q8) q31 (Tropic.Op.divRow q6 (Scale.R.val m) q8) q23 q93 :);
     have q95 := (Tropic.Mag.ofMul _ _ _ _ q36 _ _ (@Tropic.spot_intro q6 q35 21 _ 23 rfl rfl) _ _ (Tropic.spot_intro q6 q35 14 q31 23 rfl rfl) (Tropic.Op.divRow q6 (Scale.R.val m) q8) q94 :);
     have q107 := (Tropic.Mag.ofUnit _ _ q11 _ q95 :); have q108 := (Tropic.Mag.weak _ _ _ q48 _ _ (Tropic.spot_intro q6 q35 3 q7 23 rfl rfl) _ _ (Tropic.spot_intro q6 q35 4 q8 23 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q9)
     (Tropic.Step.cmp_link _ q48 _ _ q84 q14) (Tropic.Mag.twoMark q6 q11) :); have q157 := (fun (q130 : Tropic.Cmp q6 q48 q34 q30) => have q131 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q35 19 q34 23 rfl rfl) _ _
     (Tropic.spot_intro q6 q35 12 q30 23 rfl rfl) q130 q118 (Tropic.Mag.twoMark q6 q11) :); have q148 := (fun (q146 : Tropic.Good q6 true true q30) => have q147 := (Tropic.Step.sign_zero _ q30 (@Tropic.Op.maxY q6 _ _) q146 :);
     (Tropic.Step.cmp_link _ _ _ _ q130 q118 q147 :) :); have q150 := (fun (q132 : ¬Tropic.Cmp q6 q48 q30 q31) => have q139 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q35 14 q31 23 rfl rfl) q132 :);
     have q140 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))) q139 2 :); have q145 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 10)) q144 _ (Tropic.Lin.plus _ _ _ _ _ q140 _ q143) :);
     (Tropic.Lin.finish q6 q35 true q30 true (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.spot_intro q6 q35 12 q30 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot
     (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 11))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11)))) 2)))
     (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))) 2) (Tropic.Pack.times (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 13))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q138 _ q145) 0 (@Tropic.checked q6 q35 _ 23 rfl rfl) q148 :) :); have q151 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q35 12 q30 23 rfl rfl) _ _
     (Tropic.spot_intro q6 q35 14 q31 23 rfl rfl) (Classical.byContradiction q150) (Tropic.Step.cmp_link _ _ _ _ q130 q118) (Tropic.Mag.twoMark q6 q11) :); have q152 := (Tropic.Mag.plus _ _ _ _ q108 _
     (Tropic.Mag.plus _ _ _ _ q131 _ q151) :); have q153 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q107 _ q106) _ q152 :); have q154 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q35 2 q24 23 rfl rfl) _
     (Tropic.Mag.plus _ _ _ _ q90 _ q153) (@Tropic.checked q6 q35 _ 23 rfl rfl) :); have q155 := (Tropic.Mag.weak _ _ _ _ _ _ q97 _ _ (Tropic.spot_intro q6 q35 1 q12 23 rfl rfl) (@And.right _ _ (@QS_cmp _))
     (Tropic.Step.cmp_z _ _ _ _ q13) q154 :); have q156 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q35 1 q12 23 rfl rfl) _ _ q97 q13 q14 _ q155 (@Tropic.checked q6 q35 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q156 :) :);
     have q158 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q35 12 q30 23 rfl rfl) q157 :); have q165 := (fun (q159 : Tropic.Cmp q6 q48 q34 q31) => have q160 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q6 q35 q11 _ q87 _ q107) _ (@Tropic.Mag.plus q6 q35 q11 _ q106 _ (@Tropic.Mag.plus q6 q35 q11 _ q108 _ (@Tropic.Mag.weak q6 q35 q11 q48 q34 _ (Tropic.spot_intro q6 q35 19 q34 23 rfl rfl) q31 _
     (Tropic.spot_intro q6 q35 14 q31 23 rfl rfl) q159 q118 (Tropic.Mag.twoMark q6 q11)))) :); have q161 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q35 q11 _ q39 _ (@Tropic.Mag.plus q6 q35 q11 _ q88 _ q75)) _ q160 :);
     have q162 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q35 2 q24 23 rfl rfl) _ q161 (@Tropic.checked q6 q35 _ 23 rfl rfl) :); have q163 := (Tropic.Mag.weak _ _ _ _ _ _ q97 _ _ (Tropic.spot_intro q6 q35 1 q12 23 rfl rfl)
     (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q13) q162 :); have q164 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q35 1 q12 23 rfl rfl) _ _ q97 q13 q14 _ q163 (@Tropic.checked q6 q35 _ 23 rfl rfl) :);
     (Tropic.Mag.finish _ _ q164 :) :); have q166 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q35 14 q31 23 rfl rfl) q165 :); have q172 := (fun (q109 : ¬Tropic.Cmp q6 q48 q34 q32) =>
     have q167 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q35 13 q32 23 rfl rfl) q109 :); have q168 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))) q166 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 13))) q167 :); have q169 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 12)) q158 _ q168 :); have q170 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q113 _ q129) _ q169 :);
     (Tropic.Lin.finish q6 q35 false q34 false (Tropic.Pack.spot (Nat.pow 23 19)) (Tropic.spot_intro q6 q35 19 q34 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 19))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot
     (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11)))))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 25)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 13)))))) q170 0 (@Tropic.checked q6 q35 _ 23 rfl rfl) q118 :) :); have q173 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q35 19 q34 23 rfl rfl) _ _ (Tropic.spot_intro q6 q35 13 q32 23 rfl rfl)
     (Classical.byContradiction q172) q118 (Tropic.Mag.twoMark q6 q11) :); have q194 := (fun (q192 : Tropic.Good q6 true false q32) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q172) q118
     (Tropic.Step.sign_zero _ _ q192 q141) :); have q196 := (fun (q174 : ¬Tropic.Cmp q6 q48 q32 q31) => have q189 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q35 14 q31 23 rfl rfl) q174 :);
     have q190 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 11)) q188 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))) q189 :); have q191 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q35 _ q32 _ q111) _ q190 :);
     (Tropic.Lin.finish q6 q35 true q32 false (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.spot_intro q6 q35 13 q32 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot
     (Nat.pow 23 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))))) q191 0
     (@Tropic.checked q6 q35 _ 23 rfl rfl) q194 :) :); have q197 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q172) q118 :); have q198 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q35 13 q32 23 rfl rfl) _ _
     (Tropic.spot_intro q6 q35 14 q31 23 rfl rfl) (Classical.byContradiction q196) q197 (Tropic.Mag.twoMark q6 q11) :); have q199 := (Tropic.Mag.plus _ _ _ _ q108 _ (Tropic.Mag.plus _ _ _ _ q173 _ q198) :);
     have q200 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q107 _ q106) _ q199 :); have q201 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 2 _ 23 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q90 _ q200)
     (@Tropic.checked q6 q35 _ 23 rfl rfl) :); have q202 := (Tropic.Mag.weak _ _ _ _ _ _ q97 _ _ (Tropic.spot_intro q6 q35 1 q12 23 rfl rfl) (And.right (QS_cmp 510000000)) (Tropic.Step.cmp_z _ _ _ _ q13) q201 :);
     have q204 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q35 1 q12 23 rfl rfl) _ _ q97 q13 q14 _ q202 q203 :); (Tropic.Mag.finish _ _ q204 :) :); have q206 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q6 q35 4 q8 23 rfl rfl) q205 :); have q211 := (fun (q4 : ¬Tropic.Promo q6 true q7 (q7 - q8)) => have q207 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) q206 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 0))) (@Tropic.Lin.ofNotPromo q6 q35 q7 _ _ _ (@Tropic.spot_intro q6 q35 0 _ 23 rfl rfl) q4) :); have q208 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 _ _ q7 _ (@Tropic.Lin.radd q6 _ _ _
     (@Tropic.spot_intro q6 _ 0 _ 23 rfl rfl) q8 _ (@Tropic.spot_intro q6 _ 4 q8 23 rfl rfl) q7 _ (@Tropic.spot_intro q6 _ 3 q7 23 rfl rfl) (@Tropic.Op.subRow q6 q7 q8))) _ q207 :); (Tropic.Lin.finish q6 q35 true q7 true (Tropic.Pack.spot
     (Nat.pow 23 3)) (@Tropic.spot_intro q6 _ 3 q7 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))) q208 0 (@Tropic.checked q6 q35 _ 23 rfl rfl) q209 :) :); have q212 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q211) :); have q213 := (Tropic.Step.cmp_link _ q48 _ _ q212 (Tropic.Step.cmp_link _ q48 _ _ q84 q14) :); have q216 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q214 _ q215) _
     (@Tropic.Mag.plus q6 q35 _ _ (@Tropic.Mag.weak q6 q35 _ q48 q24 _ (Tropic.spot_intro q6 q35 2 q24 23 rfl rfl) q7 _ (Tropic.spot_intro q6 q35 3 q7 23 rfl rfl) (Tropic.Step.cost_ub _ _ q105) q100 (@Tropic.Mag.twoMark q6 _)) _
     (@Tropic.Mag.weak q6 q35 _ q48 q7 _ (Tropic.spot_intro q6 q35 3 q7 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q35 0 _ 23 rfl rfl) q212 (Tropic.Step.cmp_link _ q48 _ _ q84 q14) (@Tropic.Mag.twoMark q6 _))) :);
     have q217 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 23 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G _)
     (@Surf.coarse G κ C V A qi1 T f X m h))) q213 _ q216 (@Tropic.checked q6 q35 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q217 :)
   exact Classical.byContradiction q218)
