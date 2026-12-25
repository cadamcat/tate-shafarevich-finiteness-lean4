-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.SAM.Gossip

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

open scoped Clock
open Classical

-- cf Flags/Score d₁
theorem d_sq_bracket {X Y : V.Flag} {a : ℝˢ} (m : G.Mod a)
    (l : X ≤ Y.shift a m) (r : Y ≤ X.shift a m) :
    X.d Y ^ 2 ≤ G.res a ^ 2 * V.dim := by
  obtain ⟨F,x,y,_⟩ := X.frame Y
  rw [x.d_sq y, ← F.sum_mass]
  (suffices q0 : ∀ (i : NSA.Obj.El F.index), (Frame.Code.res x i - Frame.Code.res y i) ^ 2 * Frame.mass F i ≤ Scale.res G a ^ 2 * Frame.mass F i from (by
      set_option backward.isDefEq.respectTransparency false in
      let q3 := F.index
      have q10 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q3) (q4 : Plot q2) => have q5 := (Plot.app (@Frame.Code.legal_res G kx C V F X x q1) q4 :); have q6 := (Plot.app (@Frame.Code.legal_res G kx C V F Y y q1) q4 :);
        have q7 := (Plot.app (Plot.app (@Scale.legal_sub G q1) q5) q6 :); have q8 := (Plot.app (@Scale.legal_mul G q1) (Plot.app (@Scale.legal_pow G 2 q1) q7) :); (Plot.app q8 (Plot.app (@Frame.legal_mass G kx C V F q1) q4) :)
      have q11 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i =>
        (Frame.Code.res x i - Frame.Code.res y i) ^ 2 * Frame.mass F i) q10
      have q12 := @Frame.small G kx C V F
      have q13 := @Scale.small_hFinite _ _ q12
      let q14 := HFinset.univ q3
      have q15 := @testable_sub _ (HFinset.pred q14) (@Scale.Small.testable _ _ q12)
      have q16 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q15
      have q17 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ q12)
      have q18 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval (HMeasure.count q14)) (fun i => (Frame.Code.res x i - Frame.Code.res y i) ^ 2 * Frame.mass F i) q11
      have q22 := fun (q19 : Probe) (q20 : NSA.Obj.El q19.obj → NSA.Obj.El q3) (q21 : Plot q20) => Plot.app (@Frame.legal_mass G kx C V F q19) q21
      have q23 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Frame.mass F i) q22
      have q24 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval (HMeasure.count q14)) (fun i => Frame.mass F i) q23
      have q25 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q16 q17 _ (@instSupportCount q3 q14)
      have q26 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe Scale.sum false) _ _ _ _ q18 (Sums.mul_left _ (Scale.res G a ^ 2) q24) True.intro q0))
  intro i
  rcases (F.mass_nonneg i).eq_or_lt with e|e
  · rw [← e]; simp
  apply mul_le_mul_of_nonneg_right _ e.le
  have p := (x.le_iff (y.shift _ m)).mp l i e
  have q := (y.le_iff (x.shift _ m)).mp r i e
  simp only [Frame.Code.val_shift] at p q
  rw [Frame.Code.res_eq,Frame.Code.res_eq]
  rw [sq_le_sq]; (set_option backward.isDefEq.respectTransparency false in
                  let qq2 := x.val i
                  let qq3 := y.val i
                  let qq4 := Scale.res G qq2 - Scale.res G qq3
                  let qq5 := |qq4|
                  let qq6 := Scale.res G a
                  have qq7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                  let qq8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq7 }
                  let qq9 := Scale.R.val (Scale.res G qq2)
                  let qq10 := Scale.R.val (Scale.res G qq3)
                  let qq11 := qq9 - qq10
                  let qq12 := |Scale.R.val qq4|
                  let qq13 := Scale.R.val qq6
                  let qq14 := Tropic.Op.sub qq8 qq12 |qq13|
                  let qq15 := Tropic.Op.sub qq8 qq2 (qq3 + a)
                  let qq16 := qq3 - qq10
                  let qq17 := Tropic.Step.zero qq8
                  let qq18 := Tropic.Op.sub qq8 qq12 (Tropic.Op.neg qq8 qq11)
                  let qq19 := Tropic.Op.sub qq8 qq3 (qq2 + a)
                  let qq20 := Tropic.Step.one qq8
                  let qq21 : (Tropic.Basis qq8) := { base := 39, env := Tropic.fork qq8 10 (Tropic.fork qq8 4 (Tropic.fork qq8 1 (Tropic.fork qq8 0 (fun h => qq11) fun h => qq10) (Tropic.fork qq8 2 (fun h => qq9) (Tropic.fork qq8 3
                                                       (fun h => Tropic.Op.sub qq8 qq12 qq11) fun h => qq12))) (Tropic.fork qq8 7 (Tropic.fork qq8 5 (fun h => Tropic.Op.sub qq8 |qq13| qq13) (Tropic.fork qq8 6 (fun h => qq13) fun h =>
                                                       |qq13|)) (Tropic.fork qq8 8 (fun h => qq14) (Tropic.fork qq8 9 (fun h => qq3) fun h => a)))) (Tropic.fork qq8 16 (Tropic.fork qq8 13 (Tropic.fork qq8 11 (fun h => qq3 + a)
                    (Tropic.fork qq8 12 (fun h => qq15) fun h => qq2)) (Tropic.fork qq8 14 (fun h => qq2 - qq9) (Tropic.fork qq8 15 (fun h => qq16) fun h => a - qq13))) (Tropic.fork qq8 19 (Tropic.fork qq8 17 (fun h =>
                    Tropic.Op.neg qq8 qq11) (Tropic.fork qq8 18 (fun h => qq17) fun h => qq18)) (Tropic.fork qq8 20 (fun h => qq2 + a) (Tropic.fork qq8 21 (fun h => qq19) fun h => qq20)))) }
                  have qq22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq8 qq21 0 qq11 39 rfl rfl) _ _ (Tropic.spot_intro qq8 qq21 1 qq10 39 rfl rfl) _ _ (Tropic.spot_intro qq8 qq21 2 qq9 39 rfl rfl) (Tropic.Op.subRow qq8 qq9 qq10)
                  have qq23 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro qq8 qq21 3 _ 39 rfl rfl) _ _ (Tropic.spot_intro qq8 qq21 0 qq11 39 rfl rfl) _ _ (Tropic.spot_intro qq8 qq21 4 qq12 39 rfl rfl) (Tropic.Op.subRow qq8 qq12 qq11)
                  have qq24 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq22) _ qq23
                  have qq25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq8 qq21 _ (@Tropic.Lin.radd qq8 qq21 _ _ (@Tropic.spot_intro qq8 qq21 5 _ 39 rfl rfl) qq13 _ (@Tropic.spot_intro qq8 qq21 6 qq13 39 rfl rfl) _ _
                    (@Tropic.spot_intro qq8 qq21 7 _ 39 rfl rfl) (@Tropic.Op.subRow qq8 _ qq13))) _ (@Tropic.Lin.rzNeg qq8 qq21 _ (@Tropic.Lin.radd qq8 qq21 qq14 _ (@Tropic.spot_intro qq8 qq21 8 qq14 39 rfl rfl) _ _
                    (@Tropic.spot_intro qq8 qq21 7 _ 39 rfl rfl) qq12 _ (Tropic.spot_intro qq8 qq21 4 qq12 39 rfl rfl) (@Tropic.Op.subRow qq8 qq12 _)))
                  have qq26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq8 qq21 _ (@Tropic.Lin.radd qq8 qq21 _ _ (@Tropic.spot_intro qq8 qq21 14 _ 39 rfl rfl) qq9 _ (Tropic.spot_intro qq8 qq21 2 qq9 39 rfl rfl) qq2 _
                    (@Tropic.spot_intro qq8 qq21 13 qq2 39 rfl rfl) (@Tropic.Op.subRow qq8 qq2 qq9))) _ (@Tropic.Lin.rzPlus qq8 qq21 _ (@Tropic.Lin.radd qq8 qq21 qq16 _ (@Tropic.spot_intro qq8 qq21 15 qq16 39 rfl rfl) qq10 _
                    (Tropic.spot_intro qq8 qq21 1 qq10 39 rfl rfl) qq3 _ (@Tropic.spot_intro qq8 qq21 9 qq3 39 rfl rfl) (@Tropic.Op.subRow qq8 qq3 qq10)) _ (@Tropic.Lin.radd qq8 qq21 _ _ (@Tropic.spot_intro qq8 qq21 16 _ 39 rfl rfl) qq13 _
                    (@Tropic.spot_intro qq8 qq21 6 qq13 39 rfl rfl) a _ (@Tropic.spot_intro qq8 qq21 10 a 39 rfl rfl) (@Tropic.Op.subRow qq8 a qq13)))
                  have qq27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus qq8 qq21 _ (@Tropic.Lin.radd qq8 qq21 qq3 _ (@Tropic.spot_intro qq8 qq21 9 qq3 39 rfl rfl) a _ (@Tropic.spot_intro qq8 qq21 10 a 39 rfl rfl) _ _
                    (@Tropic.spot_intro qq8 qq21 11 _ 39 rfl rfl) rfl) _ (@Tropic.Lin.radd qq8 qq21 qq15 _ (@Tropic.spot_intro qq8 qq21 12 qq15 39 rfl rfl) _ _ (@Tropic.spot_intro qq8 qq21 11 _ 39 rfl rfl) qq2 _
                    (@Tropic.spot_intro qq8 qq21 13 qq2 39 rfl rfl) (@Tropic.Op.subRow qq8 qq2 _))) _ qq26
                  have qq28 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq24 _ qq25) _ qq27
                  have qq30 := Tropic.Lin.rzPlus _ _ _ qq22 _ (@Tropic.Lin.rzNeg qq8 qq21 _ (@Tropic.Lin.radd qq8 qq21 _ _ (@Tropic.spot_intro qq8 qq21 17 _ 39 rfl rfl) qq11 _ (Tropic.spot_intro qq8 qq21 0 qq11 39 rfl rfl) qq17 _
                    (@Tropic.spot_intro qq8 qq21 18 qq17 39 rfl rfl) (@Tropic.Op.negRow qq8 qq11)))
                  have qq31 := Tropic.Lin.rzPlus _ _ _ qq30 _ (@Tropic.Lin.rzPlus qq8 qq21 _ (@Tropic.Lin.radd qq8 qq21 qq18 _ (@Tropic.spot_intro qq8 qq21 19 qq18 39 rfl rfl) _ _ (@Tropic.spot_intro qq8 qq21 17 _ 39 rfl rfl) qq12 _
                    (Tropic.spot_intro qq8 qq21 4 qq12 39 rfl rfl) (@Tropic.Op.subRow qq8 qq12 _)) _ qq25)
                  have qq32 := Tropic.spot_intro qq8 qq21 16 (a - qq13) 39 rfl rfl
                  have qq33 := Tropic.Lin.radd _ _ _ _ qq32 _ _ (Tropic.spot_intro qq8 qq21 6 qq13 39 rfl rfl) _ _ (Tropic.spot_intro qq8 qq21 10 a 39 rfl rfl) (Tropic.Op.subRow qq8 a qq13)
                  have qq34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq8 qq21 _ (@Tropic.Lin.radd qq8 qq21 qq16 _ (@Tropic.spot_intro qq8 qq21 15 qq16 39 rfl rfl) qq10 _ (Tropic.spot_intro qq8 qq21 1 qq10 39 rfl rfl) qq3 _
                    (@Tropic.spot_intro qq8 qq21 9 qq3 39 rfl rfl) (@Tropic.Op.subRow qq8 qq3 qq10))) _ qq33
                  have qq35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq8 qq21 _ _ (@Tropic.spot_intro qq8 qq21 14 _ 39 rfl rfl) qq9 _ (Tropic.spot_intro qq8 qq21 2 qq9 39 rfl rfl) qq2 _ (@Tropic.spot_intro qq8 qq21 13 qq2 39 rfl rfl)
                    (@Tropic.Op.subRow qq8 qq2 qq9)) _ qq34
                  have qq36 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus qq8 qq21 _ (@Tropic.Lin.radd qq8 qq21 qq2 _ (@Tropic.spot_intro qq8 qq21 13 qq2 39 rfl rfl) a _ (@Tropic.spot_intro qq8 qq21 10 a 39 rfl rfl) _ _
                    (@Tropic.spot_intro qq8 qq21 20 _ 39 rfl rfl) rfl) _ (@Tropic.Lin.radd qq8 qq21 qq19 _ (@Tropic.spot_intro qq8 qq21 21 qq19 39 rfl rfl) _ _ (@Tropic.spot_intro qq8 qq21 20 _ 39 rfl rfl) qq3 _
                    (@Tropic.spot_intro qq8 qq21 9 qq3 39 rfl rfl) (@Tropic.Op.subRow qq8 qq3 _))) _ qq35
                  have qq37 := Tropic.Lin.ofZero _ _ true qq14 _ (Tropic.Lin.rzPlus _ _ _ qq31 _ qq36)
                  have qq38 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) qq17)
                  have qq39 := Tropic.Lin.ofGood _ _ _ qq14 _ _ _ (Tropic.spot_intro qq8 qq21 18 qq17 39 rfl rfl) qq38
                  have qq40 := Tropic.Lin.plus _ _ _ _ _ qq37 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 18))) qq39
                  have qq43 := Tropic.Lin.ofGood _ _ true qq14 false _ _ (@Tropic.spot_intro qq8 qq21 5 _ 39 rfl rfl) (Tropic.Op.maxX qq8 qq13 (Tropic.Op.neg qq8 qq13))
                  have qq45 := @Iff.mp _ (Tropic.Good qq8 true true qq19) (Tropic.Op.leSub qq8 qq3 (qq2 + a)) q
                  have qq46 := Tropic.Lin.ofGood _ _ _ qq14 _ _ _ (Tropic.spot_intro qq8 qq21 21 qq19 39 rfl rfl) qq45
                  let qq49 := Scale.R.val qq5
                  let qq50 := Scale.R.val |qq6|
                  let qq53 := Tropic.Step.two qq8
                  have qq63 := @Iff.mp _ (¬Tropic.Cmp qq8 (Scale.v G) qq20 qq16) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G qq3) (@Frame.Code.mod G kx C V F Y y i))
                  have qq90 := @Iff.mp _ (Tropic.Good qq8 true true qq15) (Tropic.Op.leSub qq8 qq2 (qq3 + a)) p
                  have qq91 := Tropic.Lin.ofGood _ _ _ qq14 _ _ _ (Tropic.spot_intro qq8 qq21 12 qq15 39 rfl rfl) qq90
                  have qq105 := fun (qq1 : ¬qq5 ≤ |qq6|) => have qq52 := (fun (qq48 : Tropic.Good qq8 false false qq14) => have qq51 := (@Iff.mpr (qq49 ≤ qq50) (Tropic.Good qq8 true true qq14) (Tropic.Op.leSub qq8 qq12 (|qq13|))
                    (Tropic.Step.of_zero _ _ true qq48) :); (qq1 (Iff.mpr (@RTrop.le G qq5 (|qq6|)) qq51) :) :); have qq59 := (fun (qq56 : qq49 = qq50) => have qq57 := (@Iff.mp (qq49 = qq50) (Tropic.Good qq8 false false qq14)
                    (Tropic.Op.eqSub qq8 qq12 (|qq13|)) qq56 :); have qq58 := (@Iff.mpr (qq49 ≤ qq50) (Tropic.Good qq8 true true qq14) (Tropic.Op.leSub qq8 qq12 (|qq13|)) (Tropic.Step.of_zero _ _ true qq57) :); (qq1 (Iff.mpr
                    (@RTrop.le G qq5 (|qq6|)) qq58) :) :); have qq60 := (Tropic.Op.impApp _ _ (@Scale.R.gap G qq5 (|qq6|)) (Iff.mpr (@Iff.refl _) qq59) :); have qq62 := (fun (qq55 : ¬Tropic.Cmp qq8 (Scale.v G) qq20 qq14) => @Iff.mp _
                    (¬¬Grow (Scale.v G) 1 (qq49 - qq50)) (@Iff.refl _) qq60 (@Iff.mpr _ _ (@Iff.refl _) qq55) :); have qq64 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq8 qq21 22 qq20 39 rfl rfl) _ _
                    (Tropic.spot_intro qq8 qq21 8 qq14 39 rfl rfl) (byContradiction qq62) (Tropic.Step.cmp_z _ _ _ _ qq63) (Tropic.Mag.rootMark qq8 (Scale.v G)) :); have qq67 := (fun (qq47 : Tropic.Promo qq8 true qq14 (qq2 - qq9)) =>
                    have qq54 := (Tropic.Step.cmp_link _ qq53 _ _ (@Tropic.Step.promo_cmp qq8 qq14 _ _ qq47) qq52 :); have qq65 := (Tropic.Mag.plus _ _ _ _ qq64 _ (@Tropic.Mag.weak qq8 qq21 _ qq53 qq14 _
                    (Tropic.spot_intro qq8 qq21 8 qq14 39 rfl rfl) _ _ (@Tropic.spot_intro qq8 qq21 14 _ 39 rfl rfl) (@Tropic.Step.promo_cmp qq8 qq14 _ _ qq47) qq52 (@Tropic.Mag.twoMark qq8 _)) :);
                    have qq66 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro qq8 qq21 14 _ 39 rfl rfl) _ _ (Tropic.spot_intro qq8 qq21 22 qq20 39 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G qq2)
                    (@Frame.Code.mod G kx C V F X x i))) qq54 _ qq65 (@Tropic.checked qq8 qq21 _ 39 rfl rfl) :); (Tropic.Mag.finish _ _ qq66 :) :); have qq68 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                    (@Tropic.spot_intro qq8 qq21 14 _ 39 rfl rfl) qq67 :); have qq69 := (Tropic.Lin.plus qq8 qq21 true qq14 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 21))) qq46 (Tropic.Pack.swap (Tropic.Pack.spot
                    (Nat.pow 39 14))) qq68 :); have qq73 := (fun (qq70 : Tropic.Promo qq8 false qq14 qq16) => have qq71 := (Tropic.Step.cmp_link _ qq53 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq70) qq52 :);
                    have qq72 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq8 qq21 15 qq16 39 rfl rfl) _ _ (Tropic.spot_intro qq8 qq21 22 qq20 39 rfl rfl) qq63 qq71 _ (@Tropic.Mag.plus qq8 qq21 _ _ qq64 _
                    (@Tropic.Mag.weak qq8 qq21 _ qq53 qq14 _ (Tropic.spot_intro qq8 qq21 8 qq14 39 rfl rfl) qq16 _ (Tropic.spot_intro qq8 qq21 15 qq16 39 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq70) qq52 (@Tropic.Mag.twoMark qq8 _)))
                    (@Tropic.checked qq8 qq21 _ 39 rfl rfl) :); (Tropic.Mag.finish _ _ qq72 :) :); have qq74 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq8 qq21 15 qq16 39 rfl rfl) qq73 :); have qq78 := (fun
                    (qq75 : Tropic.Promo qq8 true qq14 (a - qq13)) => have qq76 := (Tropic.Step.cmp_link _ qq53 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq75) qq52 :); have qq77 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq32 _ _
                    (Tropic.spot_intro qq8 qq21 22 qq20 39 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G a) m)) qq76 _ (@Tropic.Mag.plus qq8 qq21 _ _ qq64 _ (@Tropic.Mag.weak qq8 qq21 _ qq53 qq14 _
                    (Tropic.spot_intro qq8 qq21 8 qq14 39 rfl rfl) _ _ qq32 (Tropic.Step.promo_cmp _ _ _ _ qq75) qq52 (@Tropic.Mag.twoMark qq8 _))) (@Tropic.checked qq8 qq21 _ 39 rfl rfl) :); (Tropic.Mag.finish _ _ qq77 :) :);
                    have qq79 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 15)) qq74 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 16))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq32 qq78) :); have qq83 := (fun
                    (qq81 : Tropic.Good qq8 true true qq14) => qq1 (@Iff.mpr _ _ (@RTrop.le G qq5 (|qq6|)) (@Iff.mpr _ _ (Tropic.Op.leSub qq8 qq12 (|qq13|)) qq81)) :); have qq85 := (fun (qq29 : ¬Tropic.Good qq8 false false
                    (Tropic.Op.sub qq8 qq12 qq11)) => have qq41 := (Tropic.Step.of_zero _ qq18 true (@Tropic.Op.maxComp qq8 qq11 _ qq29) :); have qq42 := (Tropic.Lin.ofGood qq8 qq21 true qq14 true qq18 (Tropic.Pack.spot (Nat.pow 39 19))
                    (Tropic.spot_intro qq8 qq21 19 qq18 39 rfl rfl) qq41 :); have qq44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 19))) qq42 (Tropic.Pack.spot (Nat.pow 39 5)) qq43 :);
                    have qq80 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ qq40 _ qq44) _ (Tropic.Lin.plus _ _ _ _ _ qq69 _ qq79) :); (Tropic.Lin.finish qq8 qq21 true qq14 true (Tropic.Pack.spot (Nat.pow 39 8))
                    (Tropic.spot_intro qq8 qq21 8 qq14 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                    (Nat.pow 39 0)) (Tropic.Pack.spot (Nat.pow 39 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 17)) (Tropic.Pack.spot
                    (Nat.pow 39 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 18)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 19)) (Tropic.Pack.spot (Nat.pow 39 17))) (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 39 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 5)) (Tropic.Pack.spot (Nat.pow 39 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                    (Nat.pow 39 7))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 8)) (Tropic.Pack.spot (Nat.pow 39 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 4)))))))) (Tropic.Pack.plus
                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 13)) (Tropic.Pack.spot (Nat.pow 39 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 20)))) (Tropic.Pack.plus (Tropic.Pack.plus
                    (Tropic.Pack.spot (Nat.pow 39 21)) (Tropic.Pack.spot (Nat.pow 39 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 14))
                    (Tropic.Pack.spot (Nat.pow 39 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 13)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 15)) (Tropic.Pack.spot
                    (Nat.pow 39 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 16)) (Tropic.Pack.spot (Nat.pow 39 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                    (Nat.pow 39 10)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 18)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 19))) (Tropic.Pack.spot (Nat.pow 39 5)))) (Tropic.Pack.plus
                    (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 14)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 15)) (Tropic.Pack.swap (Tropic.Pack.spot
                    (Nat.pow 39 16)))))) qq80 0 (@Tropic.checked qq8 qq21 _ 39 rfl rfl) qq83 :) :); have qq86 := (Tropic.Step.of_zero _ _ true (byContradiction qq85) :); have qq87 := (Tropic.Lin.ofGood _ _ _ qq14 _ _ _
                    (@Tropic.spot_intro qq8 qq21 3 _ 39 rfl rfl) qq86 :); have qq88 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 3))) qq87 (Tropic.Pack.spot (Nat.pow 39 5)) qq43 :);
                    have qq89 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq14 _ qq28) _ qq88 :); have qq94 := (fun (qq92 : Tropic.Promo qq8 false qq14 (qq2 - qq9)) => have qq93 := (Tropic.Mag.forceOut _ _ _ _ _ _
                    (@Tropic.spot_intro qq8 qq21 14 _ 39 rfl rfl) _ _ (Tropic.spot_intro qq8 qq21 22 qq20 39 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G qq2) (@Frame.Code.mod G kx C V F X x i)))
                    (@Tropic.Step.cmp_link qq8 qq53 qq14 _ (@Tropic.Step.promo_cmp qq8 qq14 _ _ qq92) qq52) _ (@Tropic.Mag.plus qq8 qq21 _ _ qq64 _ (@Tropic.Mag.weak qq8 qq21 _ qq53 qq14 _ (Tropic.spot_intro qq8 qq21 8 qq14 39 rfl rfl) _ _
                    (@Tropic.spot_intro qq8 qq21 14 _ 39 rfl rfl) (@Tropic.Step.promo_cmp qq8 qq14 _ _ qq92) qq52 (@Tropic.Mag.twoMark qq8 _))) (@Tropic.checked qq8 qq21 _ 39 rfl rfl) :); (Tropic.Mag.finish _ _ qq93 :) :);
                    have qq95 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro qq8 qq21 14 _ 39 rfl rfl) qq94 :); have qq96 := (Tropic.Lin.plus qq8 qq21 true qq14 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 12))) qq91
                    (Tropic.Pack.spot (Nat.pow 39 14)) qq95 :); have qq100 := (fun (qq97 : Tropic.Promo qq8 true qq14 qq16) => have qq98 := (Tropic.Step.cmp_link _ qq53 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq97) qq52 :);
                    have qq99 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq8 qq21 15 qq16 39 rfl rfl) _ _ (Tropic.spot_intro qq8 qq21 22 qq20 39 rfl rfl) qq63 qq98 _ (@Tropic.Mag.plus qq8 qq21 _ _ qq64 _
                    (@Tropic.Mag.weak qq8 qq21 _ qq53 qq14 _ (Tropic.spot_intro qq8 qq21 8 qq14 39 rfl rfl) qq16 _ (Tropic.spot_intro qq8 qq21 15 qq16 39 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq97) qq52 (@Tropic.Mag.twoMark qq8 _)))
                    (@Tropic.checked qq8 qq21 _ 39 rfl rfl) :); (Tropic.Mag.finish _ _ qq99 :) :); have qq101 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq8 qq21 15 qq16 39 rfl rfl) qq100 :);
                    have qq102 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 15))) qq101 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 16))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq32 qq78) :);
                    have qq103 := (Tropic.Lin.plus _ _ _ _ _ qq89 _ (Tropic.Lin.plus _ _ _ _ _ qq96 _ qq102) :);
                    (Tropic.Lin.finish qq8 qq21 true qq14 true (Tropic.Pack.spot (Nat.pow 39 8)) (@Tropic.spot_intro _ _ 8 _ 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 0)) (Tropic.Pack.spot (Nat.pow 39 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
                       (Tropic.Pack.spot (Nat.pow 39 3)) (Tropic.Pack.spot (Nat.pow 39 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                       (Nat.pow 39 5)) (Tropic.Pack.spot (Nat.pow 39 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 8)) (Tropic.Pack.spot
                       (Nat.pow 39 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 4))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 9)) (Tropic.Pack.spot (Nat.pow 39 10)))
                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 12)) (Tropic.Pack.spot (Nat.pow 39 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 13)))))
                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 14)) (Tropic.Pack.spot (Nat.pow 39 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 13))))) (Tropic.Pack.plus
                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 15)) (Tropic.Pack.spot (Nat.pow 39 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                       (Nat.pow 39 16)) (Tropic.Pack.spot (Nat.pow 39 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 10)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 3))) (Tropic.Pack.spot (Nat.pow 39 5))))
                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 12))) (Tropic.Pack.spot (Nat.pow 39 14))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 15))) (Tropic.Pack.swap
                       (Tropic.Pack.spot (Nat.pow 39 16)))))) qq103 0 (@Tropic.checked qq8 qq21 _ 39 rfl rfl) qq83 :)
                  exact byContradiction qq105)

theorem d_sq_unit {X Y : V.Flag} (x : X.Within 0 1) (y : Y.Within 0 1) :
    X.d Y ^ 2 ≤ V.dim := by
  have h {X Y : V.Flag} (x : X.Within 0 1) (y : Y.Within 0 1) : X ≤ Y.shift (ma := by (set_option backward.isDefEq.respectTransparency false in
                                                                            have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                            let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                            let q4 := Tropic.Step.one q3
                                                                            let q5 : (Tropic.Basis q3) := { base := 3, env := fun h => q4 }
                                                                            have q7 := fun (q1 : ¬Scale.Mod G 1) => have q6 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) _ _
                                                                              (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) q1 (Tropic.Step.cmp_z q3 (Scale.v G) q4 q4 q1) _ (Tropic.Mag.zero q3 q5 (Scale.v G))
                                                                              (@Tropic.checked q3 q5 _ 3 rfl rfl) :); (Tropic.Mag.finish _ _ q6 :)
                                                                            exact byContradiction q7)) 1 := by
    intro t; rw [Flag.cut_shift]
    rcases lt_or_ge 1 t with l|l
    · rw [x.high l]; exact bot_le
    · rw [y.low (sub_nonpos.mpr l)]; exact le_top
  simpa using d_sq_bracket G.mod_one (h x y) (h y x)

abbrev Holds (g : V ⟶ₕ V) (X : V.Flag) := ∀ t, g.image (X.cut t) ≤ X.cut t

def tick (m k : ℕˢ) : ℝˢ := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℝ) (fun ρ => Nat.cast (delta% (delta% ρ.1).2) / Nat.cast (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ)
  (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty k) m) (fixed ℝ) (by
                                (set_option backward.isDefEq.respectTransparency false in
                                 have q13 := fun (q1 : ShelfModel.Stage) => have q11 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 k q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q2
                                   (@Transfer.Prog.models_empty q1) q3 :); have q9 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 m q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q4 q6 q5 :);
                                   have q8 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast ρ.1.2 / Nat.cast ρ.2) _ (fixed ℝ) _ q7 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                   (@Transfer.tr_std q1 Type ℕ) q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q11 :)
                                 exact Transfer.doneClose _ _ q13))
abbrev Rung (M : ℕˢ) := HFin (M+1)
set_option maxHeartbeats 4000000 in
def rung (M k : ℕˢ) : Rung M := (@Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => @Fin (@HAdd.hAdd ℕ ℕ ℕ _ (delta% (delta% ρ.1).2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (fun ρ => ⟨min
  (delta% ρ.2) (delta% (delta% ρ.1).2), ((fun hpb0 => (by
                                    (set_option backward.isDefEq.respectTransparency false in
                                     exact Nat.lt_succ_of_le (Nat.min_le_right hpb0.snd hpb0.fst.snd)))) : ∀ (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ), min (delta% ρ.2) (delta% (delta% ρ.1).2) < Nat.succ (delta% (delta% ρ.1).2)) ρ⟩) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty M) k) (Rung M) (by
                                    (set_option backward.isDefEq.respectTransparency false in
                                     have q17 := fun (q1 : ShelfModel.Stage) => have q15 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 k q2) => have q13 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 M q4) =>
                                       have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ M _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q2 q6 q3 :);
                                       have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q6 (@Transfer.tr_std q1 ℕ 1) :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _
                                       (@instAddHy._proof_1 ℕ instAddNat M 1) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (M + 1) _ (fun i => q4 i + 1) (@Transfer.Prog.models_empty q1) q9 :);
                                       have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q10 :); have q12 := (@Transfer.Prog.fits q1 ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin (ρ.1.2 + 1)) (fun ρ =>
                                       ⟨min ρ.2 ρ.1.2, Nat.lt_succ_of_le (Nat.min_le_right ρ.2 ρ.1.2)⟩) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
                                       (fixed ℕ) Transfer.Prog.empty M) k) (Rung M) (fun i => ⟨⟨PUnit.unit, q4 i⟩, q2 i⟩) q7 q11 :); (Transfer.doneBase q1 _ q12 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                       (@Transfer.tr_std q1 Type ℕ) q13 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q15 :)
                                     exact Transfer.doneClose _ _ q17)))

variable {M : ℕˢ}
instance : Nonempty (HFin (M+1)) := ⟨rung M 0⟩

/-- Mark cuts U k for scores k/m, using through k=m. -/
structure Marks (m : ℕˢ) (U : ℕˢ → V.Sub) : Prop where
  pos : 0 < m
  lic : Legal U
  mono : Antitone U
  zero : U 0 = ⊤

namespace Marks
variable {m : ℕˢ} {U : ℕˢ → V.Sub} (mu : Marks m U)
include mu

def stepAt (m : ℕˢ) (j : Rung M) := min (hval j) m

theorem mod (j : Rung M) : G.Mod (tick m (stepAt m j)) := by
  have mp := mu.pos
  have : 0 ≤ tick m (stepAt m j) ∧ tick m (stepAt m j) ≤ 1 := by
    (suffices q0 : ∀ {m : Nat}, @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) m → ∀ {M : Nat} (j : Fin (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) M
       (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HDiv.hDiv Real Real Real (@instHDiv Real
       (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Nat.cast Real Real.instNatCast (@min Nat instMinNat (@Fin.val (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) M (@OfNat.ofNat Nat (nat_lit 1)
       (@One.toOfNat1 Nat Nat.instOne))) j) m)) (@Nat.cast Real Real.instNatCast m))) (@LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Nat.cast Real Real.instNatCast
       (@min Nat instMinNat (@Fin.val (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) M (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne))) j) m)) (@Nat.cast Real Real.instNatCast m)) (@OfNat.ofNat Real (nat_lit 1)
       (@One.toOfNat1 Real Real.instOne))) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q14 := M + 1
        have q33 := fun (q21 : ShelfModel.Stage) => have q31 := (fun (q22 : ShelfModel.Sample → ℕ) (q23 : Rep q21 (stepAt m j) q22) => have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (stepAt m j) _ q22
          (@Transfer.Prog.models_empty q21) q23 :); have q29 := (fun (q24 : ShelfModel.Sample → ℕ) (q25 : Rep q21 m q24) => have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q24 q26 q25 :);
          have q28 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast ρ.1.2 / Nat.cast ρ.2) _ (fixed ℝ) _ q27 (@Transfer.tr_std q21 Type ℝ) :); (Transfer.doneBase q21 _ q28 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q21 Type ℕ) q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21 Type ℕ) q31 :)
        have q61 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :); have q59 := (fun
          (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 m q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q5 :); have q58 := (fun
          (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), 0 < q2 (q7.run i)) => have q56 := (fun (q9 : ShelfModel.Sample → ℕ) (q10 : Rep q7.stage M q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ M _ q9
          (@Transfer.Prog.models_empty q7.stage) q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q11 (@Transfer.tr_std q7.stage ℕ 1) :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instAddHy._proof_1 ℕ instAddNat M 1) _ q12 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14 _ (fun i => q9 i + 1) (@Transfer.Prog.models_empty q7.stage) q13 :); have q16 := (Transfer.Prog.rep_readType _
          (fun ρ => Fin ρ.2) _ _ q15 :); have q55 := (fun (q17 : Reidx q7.stage) (q18 : (i : ShelfModel.Sample) → Fin (q9 (q17.run i) + 1)) (q19 : Rep q17.stage j q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _
          (fun i => 0) (@Transfer.Prog.models_empty q17.stage) (@Transfer.tr_std q17.stage ℝ 0) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ M _ (fun i => q9 (q17.run i)) (@Transfer.Prog.models_empty q17.stage)
          (Rep.reidx q10 q17) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q34 (@Transfer.tr_std q17.stage ℕ 1) :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instAddHy._proof_1 ℕ instAddNat M 1) _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14 _ (fun i => q9 (q17.run i) + 1) (@Transfer.Prog.models_empty q17.stage) q36 :);
          have q38 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin q14) _ j _ q18 q37 q19 :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q14 j) _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ (hval j) _ (fun i => (q18 i).val) (@Transfer.Prog.models_empty q17.stage) q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q2 (q7.run (q17.run i))) q40 (Rep.reidx
          (Rep.reidx q3 q7) q17) :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMinHy._proof_1 ℕ instMinNat (hval j) m) _ q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (stepAt m j) _ (fun i => min
          (q18 i).val (q2 (q7.run (q17.run i)))) (@Transfer.Prog.models_empty q17.stage) q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q2 (q7.run (q17.run i))) q43 (Rep.reidx
          (Rep.reidx q3 q7) q17) :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q33) _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (tick m (stepAt m j)) _ (fun i => Nat.cast (min
          (q18 i).val (q2 (q7.run (q17.run i)))) / Nat.cast (q2 (q7.run (q17.run i)))) q20 q45 :); have q47 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
          (tick m (stepAt m j)) _ (fun i => Nat.cast (min (q18 i).val (q2 (q7.run (q17.run i)))) / Nat.cast (q2 (q7.run (q17.run i)))) (@Transfer.Prog.models_empty q17.stage) q45 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
          (fixed ℝ) _ 1 _ (fun i => 1) q48 (@Transfer.tr_std q17.stage ℝ 1) :); have q50 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q49 :); have q53 := (fun (q51 : ShelfModel.Sample) => @q0 _ (q8 (q17.run q51)) (q9
          (q17.run q51)) (q18 q51) :); have q54 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q47 q50) q53 :); (Transfer.doneBase q17.stage _ q54 :) :); (Transfer.discharge _ _ (Rung M) _ _ q16 q55 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage Type ℕ) q56 :) :); (Transfer.dischargeProof _ _ _ mp _ q6 q58 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q59 :)
        exact Transfer.doneClose _ _ q61); clear M m mu mod j mp; intro m mp M j); exact ⟨by positivity, (div_le_one (by positivity)).mpr
      (by exact_mod_cast min_le_right _ _)⟩
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := tick m (stepAt m j)
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Tropic.Step.one q5
   have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
   have q10 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.sub q5 q2 q6) }) 0 q6 7 rfl rfl
   have q11 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.sub q5 q2 q6) }) 2 (Tropic.Op.sub q5 q2 q6) 7 rfl rfl
   have q12 := @Iff.mp (q2 ≤ 1) (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 q6)) (Tropic.Op.leSub q5 q2 q6) (And.right this)
   have q20 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.sub q5 q2 q6) }) 1 q2 7 rfl rfl
   have q22 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.sub q5 q2 q6) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
   have q24 := fun (q1 : ¬Scale.Mod G q2) => have q17 := (fun (q15 : Tropic.Good q5 true true q2) => Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1 (Tropic.Step.sign_zero q5 q2 (And.left this) q15) :); have q19 := (fun (q9 : ¬Tropic.Cmp q5
     (Tropic.Step.two q5) q2 q6) => have q13 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q10 q9) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))
     (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q11 q12) :); have q14 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q2 _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) q6 _ (@Tropic.spot_intro q5 _ 0 q6 7 rfl rfl) q2 _
     (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (@Tropic.Op.subRow q5 q2 q6))) _ q13 :); (Tropic.Lin.finish q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h =>
     Tropic.Op.sub q5 q2 q6) }) true q2 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.spot (Nat.pow 7 0)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) q14 0 (@Tropic.checked q5 _ _ 7 rfl rfl) q17 :) :);
     have q21 := (Tropic.Mag.weak _ _ _ _ _ _ q20 _ _ q10 (byContradiction q19) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q23 := (Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ q20 q1 q8 _ q21 q22 :);
     (Tropic.Mag.finish _ _ q23 :)
   exact byContradiction q24)

variable (M) [G.Small (Rung M)]

theorem span : (⋁ₕ j : Rung M, U (stepAt m j)) = ⊤ := by
  apply top_unique; apply le_trans _ (Sub.le_join _ (rung M 0))
  rw [show stepAt m (rung M 0) = 0 by (suffices q0 : ∀ (x10 : ℕ), ∀ {x11 : ℕ}, @Eq ℕ (@min ℕ _ (@Fin.val (@HAdd.hAdd ℕ ℕ ℕ _ x10 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) (@Fin.mk (@HAdd.hAdd ℕ ℕ ℕ _ x10 (@OfNat.ofNat ℕ
                                         (nat_lit 1) One.toOfNat1)) (@min ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) x10) (@rung._proof_1 (@Sigma.mk ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (⟨PUnit.unit, x10⟩) (@OfNat.ofNat ℕ
                                         (nat_lit 0) Zero.toOfNat0))))) x11) (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) from (by
                                          set_option backward.isDefEq.respectTransparency false in
                                          let q6 := M + 1
                                          let q7 := rung M 0
                                          have q26 := fun (q12 : ShelfModel.Stage) => have q24 := (fun (q13 : ShelfModel.Sample → ℕ) (q14 : @Rep q12 (fixed ℕ) (fun i => ℕ) 0 q13) => have q22 := (fun (q15 : ShelfModel.Sample → ℕ)
                                            (q16 : Rep q12 M q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ M _ q15 (@Transfer.Prog.models_empty q12) q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                            (fixed ℕ) _ 0 _ q13 q17 q14 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q6 _ (fun i => q15 i + 1) (@Transfer.Prog.models_empty q12) (@Transfer.Prog.rep_read q12 _ _ _ _ _
                                            (@instAddHy._proof_1 ℕ instAddNat M 1) _ (@Transfer.Prog.models_push q12 _ _ _ _ _ _ _ q17 (@Transfer.tr_std q12 ℕ _))) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q19 :);
                                            have q21 := (@Transfer.Prog.fits q12 ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin (ρ.1.2 + 1)) (fun ρ => ⟨min ρ.2 ρ.1.2, rung._proof_1 ρ⟩) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ)
                                            (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty M) 0) (Rung M) (fun i => ⟨⟨PUnit.unit, q15 i⟩, q13 i⟩) q18 q20 :); (Transfer.doneBase q12 _ q21 :) :);
                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 Type ℕ) q22 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 Type ℕ) q24 :)
                                          have q42 := fun (q1 : ShelfModel.Stage) => have q40 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 M q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ M _ q2
                                            (@Transfer.Prog.models_empty q1) q3 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q8 (@Transfer.tr_std q1 ℕ 1) :);
                                            have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat M 1) _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q6 _ (fun i => q2 i + 1)
                                            (@Transfer.Prog.models_empty q1) q10 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) q8 (@Transfer.tr_std q1 ℕ 0) :);
                                            have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q26) _ q27 :); have q29 := (@Transfer.Prog.models_push q1 ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (HFin q6)
                                            (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q6) q7 (fun i => ⟨PUnit.unit, q2 i + 1⟩) (fun i => ⟨min 0 (q2 i), rung._proof_1 ⟨⟨PUnit.unit, q2 i⟩, 0⟩⟩) q11 q28 :);
                                            have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q6 q7) _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval q7) _ (fun (i : ShelfModel.Sample) => Fin.val
                                            (n := q2 i + OfNat.ofNat (nat_lit 1)) (⟨min (OfNat.ofNat (nat_lit 0)) (q2 i), rung._proof_1 (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit
                                            (q2 i)) (OfNat.ofNat (nat_lit 0)))⟩ : Fin (q2 i + OfNat.ofNat (nat_lit 1)))) (@Transfer.Prog.models_empty q1) q30 :); have q38 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 m q4) =>
                                            have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q4 q31 q5 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMinHy._proof_1 ℕ instMinNat (hval q7) m) _ q32 :);
                                            have q34 := (Transfer.tr_eq _ _ (stepAt m q7) _ _ _ q33 (@Transfer.tr_std q1 ℕ 0) :); have q36 := (fun (q35 : ShelfModel.Sample) => @q0 (q2 q35) (q4 q35) :); (Transfer.doneBase q1 _
                                            (Transfer.finish _ _ q34 q36) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q38 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q40 :)
                                          exact Transfer.doneClose _ _ q42); rename_i qc0; clear M m mu qc0 span; intro M m); simp, mu.zero]

def flag : V.Flag :=
  have := mu.lic
  Flag.span (lw := by exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℝ) (fun ρ => ↑ρ.1.2 / ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ)
    (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => min ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ =>
    ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ =>
    Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (M + 1)) J) a))) (legal_auto m J)))) (legal_auto m J)))
    (lu := by exact fun I => plot_fun fun J r x a => Plot.app (this J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => min ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ)
    (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ =>
    Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (M + 1)) J) a))) (legal_auto m J)))) _ _ (mod mu) (span M mu)

omit mu in
set_option maxRecDepth 100000 in
theorem legal_flag : Legal (@flag G kx C) := by unfold flag; (set_option backward.isDefEq.respectTransparency false in
                                                                       let q6 := C.zoneSpace
                                                                       let q11 := internalSpace Dyn
                                                                       have q161 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℕ)))
                                                                       have q201 := @mod G kx C
                                                                       have q202 := @span G kx C
                                                                       have q227 := fun {q203 : HX.Obj C} (q204 : NSA.Obj.El (fixed ℕ)) {q205 : NSA.Obj.El (fixed ℕ)} {q206 : NSA.Obj.El (fixed ℕ) → Obj.Sub q203} (q207 : Legal q206)
                                                                         (q208 : Probe) => have q225 := (fun (q209 : Probe) (q210 : NSA.Obj.El (Arr q209.obj q208.obj)) (q211 : NSA.Obj.El q209.obj → NSA.Obj.El (Rung q204))
                                                                         (q212 : Plot q211) => have q215 := (fun (q213 : NSA.Obj.El q209.obj) => @instMinHy._proof_1 ℕ instMinNat (hval (q211 q213)) q205 :); have q216 := (@legal_auto _ _ _
                                                                         (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q209 :); have q218 := (fun (q217 : NSA.Obj.El q209.obj) => @hval._proof_1 (q204 + 1) (q211 q217) :);
                                                                         have q219 := (@legal_auto _ _ _ q161 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (q204 + 1)) q209 :);
                                                                         have q220 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2) q219 q212 :); have q221 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i => hval (q211 i)) q216
                                                                         (@Transfer.Prog.plot_read _ _ _ _ _ _ q218 q220) :); have q222 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) q205 q209 :);
                                                                         have q223 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q215 (Transfer.Prog.plot_push _ (fun ρ => ℕ) q221 q222) :); (@Plot.app _ _ _ _ _ _ _ _ (q207 q209) (fun i =>
                                                                         stepAt q205 (q211 i)) q223 :) :); (@plot_fun q208 (fun i => NSA.Obj.El (Rung q204)) (fun i x => Obj.Sub q203) q11 q6 (fun i => instLawElInternalSpaceDyn (Rung q204))
                                                                                                              (fun i x => Sub.instLawZoneSpace) (fun i j => q206 (stepAt q205 j)) q225 :)
                                                                       have q228 := @lic G kx C
                                                                       let q234 := Space.hom (trivialSpace Unit) (Space.hom (trivialSpace Unit) (Flag.space C))
                                                                       let q237 := Space.hom (Space.hom q11 q6) q234
                                                                       let q240 := Space.hom q11 q237
                                                                       exact fun (q1 : Probe) => have q242 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → HX.Obj C) (q5 : Plot q4) => have q239 := (fun
                                                                         (q7 : Probe) (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : NSA.Obj.El q7.obj → NSA.Obj.El (fixed ℕ)) (q10 : Plot q9) => have q236 := (fun (q12 : Probe) (q13 : NSA.Obj.El
                                                                         (Arr q12.obj q7.obj)) (q14 : NSA.Obj.El q12.obj → NSA.Obj.El (fixed ℕ)) (q15 : Plot q14) => have q233 := (fun (q16 : Probe) (q17 : NSA.Obj.El (Arr q16.obj q12.obj))
                                                                         (q18 : (j : NSA.Obj.El q16.obj) → NSA.Obj.El (fixed ℕ) → Obj.Sub (q4 (ieval q8 (ieval q13 (ieval q17 j))))) (q19 : Plot q18) => have q231 := (fun (q20 : Probe)
                                                                         (q21 : NSA.Obj.El (Arr q20.obj q16.obj)) (q22 : ∀ (j : NSA.Obj.El q20.obj), Marks (q14 (ieval q17 (ieval q21 j))) (q18 (ieval q21 j))) (q23 : Plot q22) =>
                                                                         have q229 : (∀ (q24 : Probe) (q25 : NSA.Obj.El (Arr q24.obj q20.obj)) (q26 : ∀ (j : NSA.Obj.El q24.obj), Scale.Small G (Rung (q9 (ieval q13 (ieval q17 (ieval q21
                                                                           (ieval q25 j))))))), Plot q26 → Plot fun i => Flag.span (fun i_1 => tick (q14 (ieval q17 (ieval q21 (ieval q25 i)))) (stepAt (q14 (ieval q17 (ieval q21
                                                                           (ieval q25 i)))) i_1)) (fun j => q18 (ieval q21 (ieval q25 i)) (stepAt (q14 (ieval q17 (ieval q21 (ieval q25 i)))) j)) ((fun i => q201 (q22 (ieval q25 i))) i)
                                                                           ((fun i => q202 (q9 (ieval q13 (ieval q17 (ieval q21 (ieval q25 i))))) (q22 (ieval q25 i))) i) ((fun i => flag._proof_1 (q9 (ieval q13 (ieval q17 (ieval q21
                                                                           (ieval q25 i)))))) i) ((fun i => q227 (q9 (ieval q13 (ieval q17 (ieval q21 (ieval q25 i))))) (q228 (q22 (ieval q25 i)))) i)) := (fun (q24 : Probe) (q25 : NSA.Obj.El
                                                                         (Arr q24.obj q20.obj)) (q26 : ∀ (j : NSA.Obj.El q24.obj), Scale.Small G (Rung (q9 (ieval q13 (ieval q17 (ieval q21 (ieval q25 j))))))) (q27 : Plot q26) =>
                                                                         have q28 := (Plot.app (@legal_ieval_const q24.obj q20.obj q25 q24) (plot_id q24) :); have q29 := (Plot.app (@legal_ieval_const q20.obj q16.obj q21 q24) q28 :);
                                                                         have q30 := (Plot.app (@legal_ieval_const q16.obj q12.obj q17 q24) q29 :); have q31 := (Plot.app (@legal_ieval_const q12.obj q7.obj q13 q24) q30 :);
                                                                         have q32 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q24) q31 :); have q33 := (Plot.app (@Flag.legal_span G kx C q24) (Plot.app (Plot.asLegal q5 q24) q32) :);
                                                                         have q34 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q24 :); have q37 := (fun (q35 : NSA.Obj.El q24.obj) =>
                                                                         @instAddHy._proof_1 ℕ instAddNat (q9 (ieval q13 (ieval q17 (ieval q21 (ieval q25 q35))))) 1 :); have q38 := (Transfer.Prog.plot_push _ (fun ρ => ℕ) q34 (Plot.app
                                                                         (Plot.asLegal q10 q24) q31) :); have q39 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) 1 q24 :); have q40 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q37
                                                                         (Transfer.Prog.plot_push _ (fun ρ => ℕ) q38 q39) :); have q41 := (Transfer.Prog.plot_readType _ (fun ρ => Fin ρ.2) (Transfer.Prog.plot_push _ (fun ρ => ℕ) q34 q40) :);
                                                                         have q42 := (@Plot.app _ _ _ _ _ _ _ _ q33 (fun i => Rung (q9 (ieval q13 (ieval q17 (ieval q21 (ieval q25 i)))))) q41 :); have q44 := (@Plot.app _ _ _ _ _ _ _ _ q42
                                                                         (fun (q43 : NSA.Obj.El q24.obj) => q26 q43) (@plot_proof q24 _ (fun (q43 : NSA.Obj.El q24.obj) => q26 q43)) :); have q47 := (fun (q45 : NSA.Obj.El q24.obj) =>
                                                                         @instNonemptyElHFinHAddFixedNatOfNat (q9 (ieval q13 (ieval q17 (ieval q21 (ieval q25 q45))))) :); have q48 := (@Plot.app _ _ _ _ _ _ _ _ q44 q47
                                                                         (@plot_proof q24 _ q47) :); have q91 := (fun (q49 : Probe) (q50 : NSA.Obj.El (Arr q49.obj q24.obj)) (q51 : (j : NSA.Obj.El q49.obj) → NSA.Obj.El (Rung (q9 (ieval q13
                                                                         (ieval q17 (ieval q21 (ieval q25 (ieval q50 j)))))))) (q52 : Plot q51) => have q67 := (fun (q53 : NSA.Obj.El q49.obj) => have q66 := (fun (q54 : ShelfModel.Stage) =>
                                                                         have q64 := (fun (q55 : ShelfModel.Sample → ℕ) (q56 : Rep q54 (stepAt (q14 (ieval q17 (ieval q21 (ieval q25 (ieval q50 q53))))) (q51 q53)) q55) =>
                                                                         have q59 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (stepAt (q14 (ieval q17 (ieval q21 (ieval q25 (ieval q50 q53))))) (q51 q53)) _ q55
                                                                         (@Transfer.Prog.models_empty q54) q56 :); have q62 := (fun (q57 : ShelfModel.Sample → ℕ) (q58 : Rep q54 (q14 (ieval q17 (ieval q21 (ieval q25
                                                                         (ieval q50 q53))))) q57) => have q60 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q14 (ieval q17 (ieval q21 (ieval q25
                                                                         (ieval q50 q53))))) _ q57 q59 q58 :); have q61 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast ρ.1.2 / Nat.cast ρ.2) _ (fixed ℝ) _ q60
                                                                         (@Transfer.tr_std q54 Type ℝ) :); (Transfer.doneBase q54 _ q61 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q54 Type ℕ) q62 :) :);
                                                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q54 Type ℕ) q64 :) :); (Transfer.doneClose _ _ q66 :) :); have q68 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                                                                         (fixed (Option Unit))) Transfer.Prog.empty q49 :); have q71 := (fun (q69 : NSA.Obj.El q49.obj) => @instMinHy._proof_1 ℕ instMinNat (hval (q51 q69)) (q14 (ieval q17
                                                                         (ieval q21 (ieval q25 (ieval q50 q69))))) :); have q74 := (fun (q72 : NSA.Obj.El q49.obj) => @hval._proof_1 (q9 (ieval q13 (ieval q17 (ieval q21 (ieval q25
                                                                         (ieval q50 q72))))) + 1) (q51 q72) :); have q77 := (fun (q75 : NSA.Obj.El q49.obj) => @instAddHy._proof_1 ℕ instAddNat (q9 (ieval q13 (ieval q17 (ieval q21 (ieval q25
                                                                         (ieval q50 q75)))))) 1 :); have q78 := (Plot.app (@legal_ieval_const q49.obj q24.obj q50 q49) (plot_id q49) :); have q79 := (Plot.app
                                                                         (@legal_ieval_const q24.obj q20.obj q25 q49) q78 :); have q80 := (Plot.app (@legal_ieval_const q20.obj q16.obj q21 q49) q79 :); have q81 := (Plot.app
                                                                         (@legal_ieval_const q16.obj q12.obj q17 q49) q80 :); have q82 := (Plot.app (@legal_ieval_const q12.obj q7.obj q13 q49) q81 :); have q83 := (Transfer.Prog.plot_push _
                                                                         (fun ρ => ℕ) q68 (Plot.app (Plot.asLegal q10 q49) q82) :); have q84 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) 1 q49 :);
                                                                         have q85 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q77 (Transfer.Prog.plot_push _ (fun ρ => ℕ) q83 q84) :); have q86 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2)
                                                                         (Transfer.Prog.plot_push _ (fun ρ => ℕ) q68 q85) q52 :); have q87 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i => hval (q51 i)) q68
                                                                         (@Transfer.Prog.plot_read _ _ _ _ _ _ q74 q86) :); have q88 := (Transfer.Prog.plot_push _ (fun ρ => ℕ) q87 (Plot.app (Plot.asLegal q15 q49) q81) :);
                                                                         have q89 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i => stepAt (q14 (ieval q17 (ieval q21 (ieval q25 (ieval q50 i))))) (q51 i)) q68
                                                                         (@Transfer.Prog.plot_read _ _ _ _ _ _ q71 q88) :); have q90 := (Transfer.Prog.plot_push _ (fun ρ => ℕ) q89 (Plot.app (Plot.asLegal q15 q49) q81) :);
                                                                         (@Transfer.Prog.plot_read _ _ _ _ _ _ q67 q90 :) :); let q92 := (fun i => NSA.Obj.El (Rung (q9 (ieval q13 (ieval q17 (ieval q21 (ieval q25 i)))))) :);
                                                                         have q93 := (@plot_fun q24 q92 (fun i x => NSA.Obj.El (fixed ℝ)) q11 q11 (fun i => instLawElInternalSpaceDyn (Rung (q9 (ieval q13 (ieval q17 (ieval q21
                                                                         (ieval q25 i))))))) (fun i x => instLawElInternalSpaceDyn (fixed ℝ)) (fun i i_1 => tick (q14 (ieval q17 (ieval q21 (ieval q25 i)))) (stepAt (q14 (ieval q17 (ieval q21
                                                                         (ieval q25 i)))) i_1)) q91 :); have q120 := (fun (q94 : Probe) (q95 : NSA.Obj.El (Arr q94.obj q24.obj)) (q96 : (j : NSA.Obj.El q94.obj) → NSA.Obj.El (Rung (q9
                                                                         (ieval q13 (ieval q17 (ieval q21 (ieval q25 (ieval q95 j)))))))) (q97 : Plot q96) => have q98 := (Plot.app (@legal_ieval_const q94.obj q24.obj q95 q94)
                                                                         (plot_id q94) :); have q99 := (Plot.app (@legal_ieval_const q24.obj q20.obj q25 q94) q98 :); have q100 := (Plot.app
                                                                         (@legal_ieval_const q20.obj q16.obj q21 q94) q99 :); have q103 := (fun (q101 : NSA.Obj.El q94.obj) => @instMinHy._proof_1 ℕ instMinNat (hval (q96 q101)) (q14
                                                                         (ieval q17 (ieval q21 (ieval q25 (ieval q95 q101))))) :); have q104 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q94 :);
                                                                         have q107 := (fun (q105 : NSA.Obj.El q94.obj) => @hval._proof_1 (q9 (ieval q13 (ieval q17 (ieval q21 (ieval q25 (ieval q95 q105))))) + 1) (q96 q105) :);
                                                                         have q110 := (fun (q108 : NSA.Obj.El q94.obj) => @instAddHy._proof_1 ℕ instAddNat (q9 (ieval q13 (ieval q17 (ieval q21 (ieval q25 (ieval q95 q108)))))) 1 :);
                                                                         have q111 := (Plot.app (@legal_ieval_const q16.obj q12.obj q17 q94) q100 :); have q112 := (Plot.app (@legal_ieval_const q12.obj q7.obj q13 q94) q111 :);
                                                                         have q113 := (Transfer.Prog.plot_push _ (fun ρ => ℕ) q104 (Plot.app (Plot.asLegal q10 q94) q112) :); have q114 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                                                                         (fixed ℕ)) 1 q94 :); have q115 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q110 (Transfer.Prog.plot_push _ (fun ρ => ℕ) q113 q114) :);
                                                                         have q116 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2) (Transfer.Prog.plot_push _ (fun ρ => ℕ) q104 q115) q97 :); have q117 := (@Transfer.Prog.plot_push _ _
                                                                         (fun ρ => ℕ) _ _ (fun i => hval (q96 i)) q104 (@Transfer.Prog.plot_read _ _ _ _ _ _ q107 q116) :); have q118 := (Transfer.Prog.plot_push _ (fun ρ => ℕ) q117 (Plot.app
                                                                         (Plot.asLegal q15 q94) q111) :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.asLegal q19 q94) q100) (fun i => stepAt (q14 (ieval q17 (ieval q21 (ieval q25
                                                                         (ieval q95 i))))) (q96 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q103 q118) :) :); have q121 := (@plot_fun q24 q92 (fun i x => Obj.Sub (q4 (ieval q8 (ieval q13
                                                                         (ieval q17 (ieval q21 (ieval q25 i))))))) q11 q6 (fun i => instLawElInternalSpaceDyn (Rung (q9 (ieval q13 (ieval q17 (ieval q21 (ieval q25 i))))))) (fun i x =>
                                                                         Sub.instLawZoneSpace) (fun i j => q18 (ieval q21 (ieval q25 i)) (stepAt (q14 (ieval q17 (ieval q21 (ieval q25 i)))) j)) q120 :); have q124 := (fun
                                                                         (q122 : NSA.Obj.El q24.obj) => @mod _ _ _ _ (q9 (ieval q13 (ieval q17 (ieval q21 (ieval q25 q122))))) _ _ (q22 (ieval q25 q122)) :);
                                                                         have q125 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.app q48 q93) q121) q124 (@plot_proof q24 _ q124) :); have q128 := (fun (q126 : NSA.Obj.El q24.obj) =>
                                                                         @span _ _ _ _ _ _ _ (q22 (ieval q25 q126)) (q26 q126) :); have q129 := (@Plot.app _ _ _ _ _ _ _ _ q125 q128 (@plot_proof q24 _ q128) :);
                                                                         have q172 : (∀ (q130 : NSA.Obj.El q24.obj) (q131 : Probe), Plot fun (i : NSA.Obj.El q131.obj) (i_1 : NSA.Obj.El (Rung (q9 (ieval q13 (ieval q17 (ieval q21
                                                                           (ieval q25 q130))))))) => tick (q14 (ieval q17 (ieval q21 (ieval q25 q130)))) (stepAt (q14 (ieval q17 (ieval q21 (ieval q25 q130)))) i_1)) := (fun
                                                                         (q130 : NSA.Obj.El q24.obj) => let q135 := (ieval q17 (ieval q21 (ieval q25 q130)) :); let q136 := (Rung (q9 (ieval q13 q135)) :); let q142 := (q14 q135 :);
                                                                         let q156 := (q9 (ieval q13 q135) + 1 :); (fun (q131 : Probe) => have q169 := (fun (q132 : Probe) (q133 : NSA.Obj.El (Arr q132.obj q131.obj))
                                                                         (q134 : NSA.Obj.El q132.obj → NSA.Obj.El q136) (q137 : Plot q134) => have q153 := (fun (q138 : NSA.Obj.El q132.obj) => have q152 := (fun (q139 : ShelfModel.Stage) =>
                                                                         have q150 := (fun (q140 : ShelfModel.Sample → ℕ) (q141 : Rep q139 (stepAt q142 (q134 q138)) q140) => have q145 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                                                         (stepAt q142 (q134 q138)) _ q140 (@Transfer.Prog.models_empty q139) q141 :); have q148 := (fun (q143 : ShelfModel.Sample → ℕ) (q144 : Rep q139 q142 q143) =>
                                                                         have q146 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q142 _ q143 q145 q144 :); have q147 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ =>
                                                                         Nat.cast ρ.1.2 / Nat.cast ρ.2) _ (fixed ℝ) _ q146 (@Transfer.tr_std q139 Type ℝ) :); (Transfer.doneBase q139 _ q147 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                         (@Transfer.tr_std q139 Type ℕ) q148 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q139 Type ℕ) q150 :) :); (Transfer.doneClose _ _ q152 :) :);
                                                                         have q154 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q132 :); have q158 := (fun (q155 : NSA.Obj.El q132.obj) =>
                                                                         @instMinHy._proof_1 ℕ instMinNat (hval (q134 q155)) q142 :); have q160 := (fun (q159 : NSA.Obj.El q132.obj) => @hval._proof_1 q156 (q134 q159) :);
                                                                         have q162 := (@legal_auto _ _ _ q161 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q156) q132 :); have q163 := (Transfer.Prog.plot_push _
                                                                         (fun ρ => Fin ρ.2) q162 q137 :); have q164 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i => hval (q134 i)) q154
                                                                         (@Transfer.Prog.plot_read _ _ _ _ _ _ q160 q163) :); have q165 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) q142 q132 :);
                                                                         have q166 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q158 (Transfer.Prog.plot_push _ (fun ρ => ℕ) q164 q165) :); have q167 := (@Transfer.Prog.plot_push _ _ (fun ρ =>
                                                                         ℕ) _ _ (fun i => stepAt q142 (q134 i)) q154 q166 :); (@Transfer.Prog.plot_read _ _ _ _ _ _ q153 (Transfer.Prog.plot_push _ (fun ρ => ℕ) q167 q165) :) :);
                                                                         (@plot_fun q131 (fun i => NSA.Obj.El q136) (fun i x => NSA.Obj.El (fixed ℝ)) q11 q11 (fun i => instLawElInternalSpaceDyn q136) (fun i x => instLawElInternalSpaceDyn
                                                                         (fixed ℝ)) (fun i i_1 => tick q142 (stepAt q142 i_1)) q169 :) :) :); have q173 := (@Plot.app _ _ _ _ _ _ _ _ q129 q172 (@plot_proof q24 _ q172) :);
                                                                         have q199 : (∀ (q174 : NSA.Obj.El q24.obj) (q175 : Probe), Plot fun (i : NSA.Obj.El q175.obj) (j : NSA.Obj.El (Rung (q9 (ieval q13 (ieval q17 (ieval q21
                                                                           (ieval q25 q174))))))) => q18 (ieval q21 (ieval q25 q174)) (stepAt (q14 (ieval q17 (ieval q21 (ieval q25 q174)))) j)) := (fun (q174 : NSA.Obj.El q24.obj) =>
                                                                         let q179 := (ieval q13 (ieval q17 (ieval q21 (ieval q25 q174))) :); let q180 := (Rung (q9 q179) :); let q183 := (q9 q179 + 1 :); let q184 := (q14 (ieval q17 (ieval q21
                                                                         (ieval q25 q174))) :); (fun (q175 : Probe) => have q196 := (fun (q176 : Probe) (q177 : NSA.Obj.El (Arr q176.obj q175.obj))
                                                                         (q178 : NSA.Obj.El q176.obj → NSA.Obj.El q180) (q181 : Plot q178) => have q186 := (fun (q182 : NSA.Obj.El q176.obj) => @instMinHy._proof_1 ℕ instMinNat (hval
                                                                         (q178 q182)) q184 :); have q187 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q176 :); have q189 := (fun
                                                                         (q188 : NSA.Obj.El q176.obj) => @hval._proof_1 q183 (q178 q188) :); have q190 := (@legal_auto _ _ _ q161 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
                                                                         (fixed ℕ) Transfer.Prog.empty q183) q176 :); have q191 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2) q190 q181 :); have q192 := (@Transfer.Prog.plot_push _ _
                                                                         (fun ρ => ℕ) _ _ (fun i => hval (q178 i)) q187 (@Transfer.Prog.plot_read _ _ _ _ _ _ q189 q191) :); have q193 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                                                                         (fixed ℕ)) q184 q176 :); have q194 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q186 (Transfer.Prog.plot_push _ (fun ρ => ℕ) q192 q193) :); (@Plot.app _ _ _ _ _ _ _ _ (lic
                                                                         (q22 (ieval q25 q174)) q176) (fun i => stepAt q184 (q178 i)) q194 :) :); (@plot_fun q175 (fun i => NSA.Obj.El q180) (fun i x => Obj.Sub (q4 (ieval q8 q179))) q11 q6
                                                                         (fun i => instLawElInternalSpaceDyn q180) (fun i x => Sub.instLawZoneSpace) (fun i j => q18 (ieval q21 (ieval q25 q174)) (stepAt q184 j)) q196 :) :) :);
                                                                         (@Plot.app _ _ _ _ _ _ _ _ q173 q199 (@plot_proof q24 _ q199) :) :); (@plot_fun q20 (fun i => Scale.Small G (Rung (q9 (ieval q13 (ieval q17 (ieval q21 i))))))
                                                                         (fun i x => Obj.Flag (q4 (ieval q8 (ieval q13 (ieval q17 (ieval q21 i)))))) (trivialSpace Unit) (Flag.space C) (fun i => instLawTrivialSpaceUnit (Scale.Small G (Rung
                                                                         (q9 (ieval q13 (ieval q17 (ieval q21 i))))))) (fun i x => Flag.instLawSpace) (fun i [Scale.Small G (Rung (q9 (ieval q13 (ieval q17 (ieval q21 i)))))] =>
                                                                         have this := q228 (q22 i); Flag.span (fun i_1 => tick (q14 (ieval q17 (ieval q21 i))) (stepAt (q14 (ieval q17 (ieval q21 i))) i_1)) (fun j => q18 (ieval q21 i) (stepAt
                                                                         (q14 (ieval q17 (ieval q21 i))) j)) (q201 (q22 i)) (q202 (q9 (ieval q13 (ieval q17 (ieval q21 i)))) (q22 i)) (flag._proof_1 (q9 (ieval q13 (ieval q17 (ieval q21 i)))))
                                                                         (q227 (q9 (ieval q13 (ieval q17 (ieval q21 i)))) this)) q229 :) :); (@plot_fun q16 (fun i => Marks (q14 (ieval q17 i)) (q18 i)) (fun i x => [Scale.Small G (Rung (q9
                                                                         (ieval q13 (ieval q17 i))))] → Obj.Flag (q4 (ieval q8 (ieval q13 (ieval q17 i))))) (trivialSpace Unit) (Space.hom (trivialSpace Unit) (Flag.space C)) (fun i =>
                                                                         instLawTrivialSpaceUnit (Marks (q14 (ieval q17 i)) (q18 i))) (fun i x => instLawForallHom) (fun i mu [Scale.Small G (Rung (q9 (ieval q13 (ieval q17 i))))] =>
                                                                         have this := q228 mu; Flag.span (fun i_1 => tick (q14 (ieval q17 i)) (stepAt (q14 (ieval q17 i)) i_1)) (fun j => q18 i (stepAt (q14 (ieval q17 i)) j)) (q201 mu) (q202
                                                                         (q9 (ieval q13 (ieval q17 i))) mu) (flag._proof_1 (q9 (ieval q13 (ieval q17 i)))) (q227 (q9 (ieval q13 (ieval q17 i))) this)) q231 :) :); (@plot_fun q12 (fun i =>
                                                                         NSA.Obj.El (fixed ℕ) → Obj.Sub (q4 (ieval q8 (ieval q13 i)))) (fun i x => Marks (q14 i) x → [Scale.Small G (Rung (q9 (ieval q13 i)))] → Obj.Flag (q4 (ieval q8
                                                                         (ieval q13 i)))) (Space.hom q11 q6) q234 (fun i => instLawForallHom) (fun i x => instLawForallHom) (fun i {U} mu [Scale.Small G (Rung (q9 (ieval q13 i)))] =>
                                                                         have this := q228 mu; Flag.span (fun i_1 => tick (q14 i) (stepAt (q14 i) i_1)) (fun j => U (stepAt (q14 i) j)) (q201 mu) (q202 (q9 (ieval q13 i)) mu) (flag._proof_1
                                                                         (q9 (ieval q13 i))) (q227 (q9 (ieval q13 i)) this)) q233 :) :); (@plot_fun q7 (fun i => NSA.Obj.El (fixed ℕ)) (fun i x => {U : NSA.Obj.El (fixed ℕ) → Obj.Sub (q4
                                                                         (ieval q8 i))} → Marks x U → [Scale.Small G (Rung (q9 i))] → Obj.Flag (q4 (ieval q8 i))) q11 q237 (fun i => instLawElInternalSpaceDyn (fixed ℕ)) (fun i x =>
                                                                         instLawForallHom) (fun i {m} {U} mu [Scale.Small G (Rung (q9 i))] => have this := q228 mu; Flag.span (fun i_1 => tick m (stepAt m i_1)) (fun j => U (stepAt m j))
                                                                         (q201 mu) (q202 (q9 i) mu) (flag._proof_1 (q9 i)) (q227 (q9 i) this)) q236 :) :); (@plot_fun q2 (fun i => NSA.Obj.El (fixed ℕ)) (fun i x =>
                                                                         {m : NSA.Obj.El (fixed ℕ)} → {U : NSA.Obj.El (fixed ℕ) → Obj.Sub (q4 i)} → Marks m U → [Scale.Small G (Rung x)] → Obj.Flag (q4 i)) q11 q240 (fun i =>
                                                                         instLawElInternalSpaceDyn (fixed ℕ)) (fun i x => instLawForallHom) (fun i M {m} {U} mu [Scale.Small G (Rung M)] => have this := q228 mu; Flag.span (fun i => tick m
                                                                         (stepAt m i)) (fun j => U (stepAt m j)) (q201 mu) (q202 M mu) (flag._proof_1 M) (q227 M this)) q239 :) :);
                                                                         (@plot_fun q1 (fun i => HX.Obj C) (fun i x => (M : NSA.Obj.El
                                                                            (fixed ℕ)) → {m : NSA.Obj.El (fixed ℕ)} → {U : NSA.Obj.El (fixed ℕ) → Obj.Sub x} → Marks m U → [Scale.Small G (Rung M)] → Obj.Flag x)
                                                                            (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} q6 q6)) (Space.hom q11 q240) (fun i => instLawProdInternalSpaceDynZoneSpace) (fun i x =>
                                                                            instLawForallHom) (fun i {V} M {m} {U} mu [Scale.Small G (Rung M)] => have this := q228 mu; Flag.span (fun i => tick m (stepAt m i)) (fun j => U (stepAt m j))
                                                                            (q201 mu) (q202 M mu) (flag._proof_1 M) (q227 M this)) q242 :))

/-- Presentation by marked scores. -/
structure Shows (m : ℕˢ) (U : ℕˢ → V.Sub) (X : V.Flag) : Prop extends Marks m U where
  cut_le {t S} : X.cut t ≤ S ↔ ∀ k ≤ m, t ≤ tick m k → U k ≤ S

theorem shows (le : m ≤ M) : Shows m U (mu.flag M) where
  toMarks := mu
  cut_le := by
    intro t S; rw [flag,Flag.cut_span_le]; constructor
    · intro h k km
      have e : stepAt m (rung M k) = k := by (suffices q0 : ∀ (k : ℕ) {m : ℕ}, k ≤ m → ∀ (M : ℕ), m ≤ M → min (Fin.val (n := M + OfNat.ofNat (nat_lit 1)) (⟨min k M, rung._proof_1 (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk
                                                (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit M) k)⟩ : Fin (M + OfNat.ofNat (nat_lit 1)))) m = k from (by
                                                 set_option backward.isDefEq.respectTransparency false in
                                                 let q18 := M + 1
                                                 have q19 := @instMinHy._proof_1 ℕ instMinNat (hval (rung M k)) m
                                                 have q38 := fun (q24 : ShelfModel.Stage) => have q36 := (fun (q25 : ShelfModel.Sample → ℕ) (q26 : Rep q24 k q25) => have q34 := (fun (q27 : ShelfModel.Sample → ℕ) (q28 : Rep q24 M q27) =>
                                                   have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ M _ q27 (@Transfer.Prog.models_empty q24) q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                   (fixed ℕ) _ k _ q25 q29 q26 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q18 _ (fun i => q27 i + 1) (@Transfer.Prog.models_empty q24)
                                                   (@Transfer.Prog.rep_read q24 _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat M 1) _ (@Transfer.Prog.models_push q24 _ _ _ _ _ _ _ q29 (@Transfer.tr_std q24 ℕ _))) :);
                                                   have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q31 :); have q33 := (@Transfer.Prog.fits q24 ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin (ρ.1.2 + 1)) (fun ρ =>
                                                   ⟨min ρ.2 ρ.1.2, rung._proof_1 ρ⟩) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty M) k) (Rung M)
                                                   (fun i => ⟨⟨PUnit.unit, q27 i⟩, q25 i⟩) q30 q32 :); (Transfer.doneBase q24 _ q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24 Type ℕ) q34 :) :);
                                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24 Type ℕ) q36 :)
                                                 have q57 := fun (q1 : ShelfModel.Stage) => have q55 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 k q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q2
                                                   (@Transfer.Prog.models_empty q1) q3 :); have q53 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 m q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q4 q6 q5 :);
                                                   have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q7 :); have q52 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) ≤ q4 (q9.run i)) =>
                                                   have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q4 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q5 q9) :); have q50 := (fun
                                                   (q11 : ShelfModel.Sample → ℕ) (q12 : Rep q9.stage M q11) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ M _ q11 q13 q12 :); have q15 := (Transfer.Prog.tr_readProp _
                                                   (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q14 :); have q49 := (fun (q16 : Reidx q9.stage) (q17 : ∀ (i : ShelfModel.Sample), q4 (q9.run (q16.run i)) ≤ q11 (q16.run i)) =>
                                                   have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ M _ (fun i => q11 (q16.run i)) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q12 q16) :);
                                                   have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q20 (@Transfer.tr_std q16.stage ℕ 1) :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _
                                                   (@instAddHy._proof_1 ℕ instAddNat M 1) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q18 _ (fun i => q11 (q16.run i) + 1)
                                                   (@Transfer.Prog.models_empty q16.stage) q22 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q2 (q9.run (q16.run i))) q20 (Rep.reidx
                                                   (Rep.reidx q3 q9) q16) :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q38) _ q39 :); have q41 := (@Transfer.Prog.models_push q16.stage ((_ : PUnit.{1}) × ℕ)
                                                   (fun ρ => Fin ρ.2) (HFin q18) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q18) (rung M k) (fun i => ⟨PUnit.unit, q11 (q16.run i) + 1⟩) (fun i => ⟨min (q2
                                                   (q9.run (q16.run i))) (q11 (q16.run i)), rung._proof_1 ⟨⟨PUnit.unit, q11 (q16.run i)⟩, q2 (q9.run (q16.run i))⟩⟩) q23 q40 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _
                                                   (@hval._proof_1 q18 (rung M k)) _ q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval (rung M k)) _ (fun (i : ShelfModel.Sample) => Fin.val (n := q11
                                                   (q16.run i) + OfNat.ofNat (nat_lit 1)) (⟨min (q2 (q9.run (q16.run i))) (q11 (q16.run i)), rung._proof_1 (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun
                                                   (ρ : PUnit.{1}) => ℕ) PUnit.unit (q11 (q16.run i))) (q2 (q9.run (q16.run i))))⟩ : Fin (q11 (q16.run i) + OfNat.ofNat (nat_lit 1)))) (@Transfer.Prog.models_empty q16.stage) q42 :);
                                                   have q44 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q4 (q9.run (q16.run i))) q43 (Rep.reidx (Rep.reidx q5 q9) q16) :); have q45 := (Transfer.tr_eq _ _ (stepAt m
                                                   (rung M k)) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q19 _ q44) (Rep.reidx (Rep.reidx q3 q9) q16) :); have q47 := (fun (q46 : ShelfModel.Sample) => q0 _ (q10 (q16.run q46)) _ (q17 q46) :);
                                                   (Transfer.doneBase q16.stage _ (Transfer.finish _ _ q45 q47) :) :); (Transfer.dischargeProof _ _ _ le _ q15 q49 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                   (@Transfer.tr_std q9.stage Type ℕ) q50 :) :); (Transfer.dischargeProof _ _ _ km _ q8 q52 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q53 :) :);
                                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q55 :)
                                                 exact Transfer.doneClose _ _ q57); rename_i qc0; clear M m mu qc0 shows le h k km; intro k m km M le); dsimp; omega
      simpa only [e] using h (rung M k)
    · exact fun h j => h _ (min_le_right ..)

omit mu
variable {X : V.Flag} (s : Shows m U X)
include s

theorem Shows.within : X.Within 0 1 where
  low h := top_unique <| s.zero ▸ s.cut_le.mp le_rfl 0 s.pos.le
    (h.trans (by (suffices q0 : ∀ {m : Nat}, @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HDiv.hDiv Real Real Real (@instHDiv Real
                    (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))))
                    (@Nat.cast Real Real.instNatCast m)) from (by
                     set_option backward.isDefEq.respectTransparency false in
                     have q17 := fun (q5 : ShelfModel.Stage) => have q15 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : @Rep q5 (fixed ℕ) (fun i => ℕ) 0 q6) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ q6
                       (@Transfer.Prog.models_empty q5) q7 :); have q13 := (fun (q8 : ShelfModel.Sample → ℕ) (q9 : Rep q5 m q8) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q8 q10 q9 :);
                       have q12 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast ρ.1.2 / Nat.cast ρ.2) _ (fixed ℝ) _ q11 (@Transfer.tr_std q5 Type ℝ) :); (Transfer.doneBase q5 _ q12 :) :); (Transfer.dischargeFixed _ _ _ _ _
                       (@Transfer.tr_std q5 Type ℕ) q13 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5 Type ℕ) q15 :)
                     have q25 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q23 := (fun
                       (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 m q2) => have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q17) _ (@Transfer.Prog.models_push q1 _ _ _ _ m _ q2 (@Transfer.Prog.models_push q1
                       (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ _)) q3) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (tick m 0) _ (fun i => Nat.cast 0 / Nat.cast
                       (q2 i)) q4 q18 :); have q20 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q19 :); have q22 := (Transfer.finish _ _ q20 (fun (q21 : ShelfModel.Sample) => @q0 (q2 q21)) :);
                       (Transfer.doneBase q1 _ q22 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q23 :)
                     exact Transfer.doneClose _ _ q25); clear m s; intro m); simp))
  high h := bot_unique <| s.cut_le.mpr fun k km l =>
    ((h.trans_le l).not_ge (by
      have p := s.pos; (suffices q0 : ∀ {m : ℕ}, OfNat.ofNat (nat_lit 0) < m → ∀ k ≤ m, HDiv.hDiv (α := ℝ) (Nat.cast k) (Nat.cast m) ≤ OfNat.ofNat (nat_lit 1) from (by
                           set_option backward.isDefEq.respectTransparency false in
                           have q28 := fun (q16 : ShelfModel.Stage) => have q26 := (fun (q17 : ShelfModel.Sample → ℕ) (q18 : Rep q16 k q17) => have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q17
                             (@Transfer.Prog.models_empty q16) q18 :); have q24 := (fun (q19 : ShelfModel.Sample → ℕ) (q20 : Rep q16 m q19) => have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q19 q21 q20 :);
                             have q23 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast ρ.1.2 / Nat.cast ρ.2) _ (fixed ℝ) _ q22 (@Transfer.tr_std q16 Type ℝ) :); (Transfer.doneBase q16 _ q23 :) :); (Transfer.dischargeFixed _ _ _ _ _
                             (@Transfer.tr_std q16 Type ℕ) q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 Type ℕ) q26 :)
                           have q44 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :); have q42 := (fun
                             (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 m q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q5 :);
                             have q41 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), 0 < q2 (q7.run i)) => have q39 := (fun (q9 : ShelfModel.Sample → ℕ) (q10 : Rep q7.stage k q9) => have q11 := (Transfer.Prog.models_push _
                             (fun ρ => ℕ) (fixed ℕ) _ k _ q9 (@Transfer.Prog.models_empty q7.stage) q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q2 (q7.run i)) q11 (Rep.reidx q3 q7) :);
                             have q13 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q12 :); have q38 := (fun (q14 : Reidx q7.stage) (q15 : ∀ (i : ShelfModel.Sample), q9 (q14.run i) ≤ q2 (q7.run (q14.run i))) =>
                             have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q9 (q14.run i)) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q10 q14) :); have q30 := (Transfer.Prog.models_push _ (fun ρ =>
                             ℕ) (fixed ℕ) _ m _ (fun i => q2 (q7.run (q14.run i))) q29 (Rep.reidx (Rep.reidx q3 q7) q14) :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q28) _ q30 :);
                             have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (tick m k) _ (fun i => Nat.cast (q9 (q14.run i)) / Nat.cast (q2 (q7.run (q14.run i)))) (@Transfer.Prog.models_empty q14.stage) q31 :);
                             have q33 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) q32 (@Transfer.tr_std q14.stage ℝ 1) :); have q34 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q33 :);
                             have q36 := (fun (q35 : ShelfModel.Sample) => q0 (q8 (q14.run q35)) _ (q15 q35) :); (Transfer.doneBase q14.stage _ (Transfer.finish _ _ q34 q36) :) :); (Transfer.dischargeProof _ _ _ km _ q13 q38 :) :);
                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage Type ℕ) q39 :) :); (Transfer.dischargeProof _ _ _ p _ q6 q41 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q42 :)
                           exact Transfer.doneClose _ _ q44); clear m s k km l p; intro m p k km)
      exact (div_le_one (by positivity)).mpr (by exact_mod_cast km))).elim

theorem Shows.holds {g : V ⟶ₕ V} (h : ∀ k, g.image (U k) ≤ U k) : Holds g X := by
  intro t; rw [Hom.image_le,s.cut_le]
  intro k km l; rw [←Hom.image_le]
  exact (h k).trans (s.cut_le.mp le_rfl k km l)

theorem Shows.witness {a : ℝˢ} (l : a ≤ 1) :
    ∃ k ≤ m, a ≤ tick m k ∧ X.cut a ≤ U k := by
  obtain ⟨k,km,h,min⟩ : ∃ k ≤ m, a ≤ tick m k ∧ ∀ j, a ≤ tick m j → k ≤ j := by
    have p := s.pos
    (suffices q0 : ∀ {m : ℕ}, 0 < m → ∀ {a : ℝ}, a ≤ 1 → ∃ k ≤ m, a ≤ Nat.cast k / Nat.cast m ∧ ∀ (j : ℕ), a ≤ Nat.cast j / Nat.cast m → k ≤ j from (by
        set_option backward.isDefEq.respectTransparency false in
        let q11 := fixed ℝ
        have q80 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :); have q78 := (fun
          (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 m q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q5 :); have q77 := (fun
          (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), 0 < q2 (q7.run i)) => have q75 := (fun (q9 : ShelfModel.Sample → ℝ) (q10 : Rep q7.stage a q9) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ a _ q9
          (@Transfer.Prog.models_empty q7.stage) q10 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ 1 _ (fun i => 1) q12 (@Transfer.tr_std q7.stage ℝ 1) :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 ≤ ρ.2) _ _ q13 :); have q74 := (fun (q15 : Reidx q7.stage) (q16 : ∀ (i : ShelfModel.Sample), q9 (q15.run i) ≤ 1) => have q69 := (fun (q17 : NSA.Obj.El (fixed ℕ)) (q18 : Reidx q15.stage) (q19 : ShelfModel.Sample → ℕ)
          (q20 : Rep q18.stage q17 q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q17 _ q19 (@Transfer.Prog.models_empty q18.stage) q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _
          (fun i => q2 (q7.run (q15.run (q18.run i)))) q21 (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q15) q18) :); have q23 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q11 _ a _ (fun i => q9 (q15.run (q18.run i))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx q10 q15) q18) :); have q37 := (fun (q25 : ShelfModel.Stage) => have q35 := (fun (q26 : ShelfModel.Sample → ℕ)
          (q27 : Rep q25 q17 q26) => have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q17 _ q26 (@Transfer.Prog.models_empty q25) q27 :); have q33 := (fun (q28 : ShelfModel.Sample → ℕ) (q29 : Rep q25 m q28) =>
          have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q28 q30 q29 :); have q32 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast ρ.1.2 / Nat.cast ρ.2) _ q11 _ q31 (@Transfer.tr_std q25 Type ℝ) :);
          (Transfer.doneBase q25 _ q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25 Type ℕ) q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25 Type ℕ) q35 :) :);
          have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q37) _ q22 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (tick m q17) _ (fun i => Nat.cast (q19 i) / Nat.cast (q2 (q7.run (q15.run
          (q18.run i))))) q24 q38 :); have q40 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q39 :); have q66 := (fun (q41 : NSA.Obj.El (fixed ℕ)) (q42 : Reidx q18.stage) (q43 : ShelfModel.Sample → ℕ)
          (q44 : Rep q42.stage q41 q43) => have q45 := (Rep.reidx (Rep.reidx (Rep.reidx q10 q15) q18) q42 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ a _ (fun i => q9 (q15.run (q18.run (q42.run i))))
          (@Transfer.Prog.models_empty q42.stage) q45 :); have q59 := (fun (q47 : ShelfModel.Stage) => have q57 := (fun (q48 : ShelfModel.Sample → ℕ) (q49 : Rep q47 q41 q48) => have q52 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ q41 _ q48 (@Transfer.Prog.models_empty q47) q49 :); have q55 := (fun (q50 : ShelfModel.Sample → ℕ) (q51 : Rep q47 m q50) => have q53 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q50 q52 q51 :);
          have q54 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast ρ.1.2 / Nat.cast ρ.2) _ q11 _ q53 (@Transfer.tr_std q47 Type ℝ) :); (Transfer.doneBase q47 _ q54 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q47 Type ℕ) q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q47 Type ℕ) q57 :) :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q59) _
          (@Transfer.Prog.models_push _ _ _ _ _ m _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q41 _ q43 (@Transfer.Prog.models_empty q42.stage) q44) (@Rep.reidx _ _ _ m _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q15) q18) q42)) :);
          have q61 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (tick m q41) _ (fun i => Nat.cast (q43 i) / Nat.cast (q2 (q7.run (q15.run (q18.run (q42.run i)))))) q46 q60 :); have q62 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 ≤ ρ.2) _ _ q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q17 _ (fun i => q19 (q42.run i)) (@Transfer.Prog.models_empty q42.stage) (Rep.reidx q20 q42) :); have q64 := (Transfer.Prog.models_push _
          (fun ρ => ℕ) (fixed ℕ) _ q41 _ q43 q63 q44 :); have q65 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q64 :); (Transfer.tr_arrow _ _ _ _ q62 q65 :) :); have q67 := (Transfer.tr_all _ _ (fun j =>
          a ≤ tick m j → q17 ≤ j) (fun i j => q9 (q15.run (q18.run i)) ≤ Nat.cast j / Nat.cast (q2 (q7.run (q15.run (q18.run i)))) → q19 i ≤ j) (@Transfer.tr_std q18.stage Type ℕ) q66 :); (Transfer.tr_and _ _ _ _ q23
          (Transfer.tr_and _ _ _ _ q40 q67) :) :); have q70 := (Transfer.tr_ex _ _ (fun k => k ≤ m ∧ a ≤ tick m k ∧ ∀ (j : NSA.Obj.El (fixed ℕ)), a ≤ tick m j → k ≤ j) (fun i k => k ≤ q2 (q7.run (q15.run i)) ∧ q9
          (q15.run i) ≤ Nat.cast k / Nat.cast (q2 (q7.run (q15.run i))) ∧ ∀ (j : ℕ), q9 (q15.run i) ≤ Nat.cast j / Nat.cast (q2 (q7.run (q15.run i))) → k ≤ j) (@Transfer.tr_std q15.stage Type ℕ) q69 :); have q72 := (fun
          (q71 : ShelfModel.Sample) => q0 (q8 (q15.run q71)) (q16 q71) :); (Transfer.doneBase q15.stage _ (Transfer.finish _ _ q70 q72) :) :); (Transfer.dischargeProof _ _ _ l _ q14 q74 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q7.stage Type ℝ) q75 :) :); (Transfer.dischargeProof _ _ _ p _ q6 q77 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q78 :)
        exact Transfer.doneClose _ _ q80); clear m s witness a l p; intro m p a l)
    have endp : a ≤ (m:ℝ)/m := by rwa [div_self (by positivity)]
    have ex : ∃ k : ℕ, a ≤ (k:ℝ)/m := ⟨_,endp⟩
    exact ⟨Nat.find ex,Nat.find_min' ex endp,Nat.find_spec ex,fun _ => Nat.find_min' ex⟩
  exact ⟨k,km,h,s.cut_le.mpr fun _ _ b => s.mono (min _ b)⟩

set_option maxHeartbeats 4000000 in
/-- Discretize flag on marks. -/
theorem Shows.round {F : V.Flag} (f : F.Within 0 1)
    (h : ∀ k, U k = F.cut (tick m k)) :
    X.d F ^ 2 ≤ G.res (m:ℝˢ)⁻¹ ^ 2 * V.dim := by
  have p := s.pos
  have lower : (1 : ℝˢ) ≤ m := by (suffices q0 : ∀ {m : Nat}, @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) m → @LE.le Real Real.instLE (@OfNat.ofNat Real
                                     (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast m) from (by
                                      set_option backward.isDefEq.respectTransparency false in
                                      have q19 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :);
                                        have q17 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 m q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                        ρ.1.2 < ρ.2) _ _ q5 :); have q16 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), 0 < q2 (q7.run i)) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1)
                                        (@Transfer.Prog.models_empty q7.stage) (@Transfer.tr_std q7.stage ℝ 1) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q2 (q7.run i))
                                        (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast m) _ q10 :); have q12 := (Transfer.Prog.models_push _
                                        (fun ρ => ℝ) (fixed ℝ) _ (hnatCast m) _ (fun i => Nat.cast (q2 (q7.run i))) q9 q11 :); have q13 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q12 :); have q15 := (Transfer.finish _ _ q13
                                        (fun (q14 : ShelfModel.Sample) => q0 (q8 q14)) :); (Transfer.doneBase q7.stage _ q15 :) :); (Transfer.dischargeProof _ _ _ p _ q6 q16 :) :);
                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q17 :)
                                      exact Transfer.doneClose _ _ q19); clear m s round h p; intro m p); exact_mod_cast p
  apply d_sq_bracket (by (set_option backward.isDefEq.respectTransparency false in
                          let q2 : (Hy ℝ) := hnatCast m
                          let q3 := q2⁻¹
                          have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                          let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                          let q7 := Tropic.Step.one q6
                          have q9 := fun (q4 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
                          let q10 := Tropic.Op.sub q6 q7 q2
                          let q11 : (Tropic.Basis q6) := { base := 9, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => q2) fun h => q10) }
                          have q12 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q11 0 q7 9 rfl rfl)
                          have q13 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q12) 2
                          have q21 := @Iff.mp (1 ≤ q2) (Tropic.Good q6 true true q10) (Tropic.Op.leSub q6 q7 q2) lower
                          have q22 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q6 q11 3 q10 9 rfl rfl) q21
                          have q26 := fun (q19 : ¬Tropic.Cmp q6 (Tropic.Step.two q6) q7 q2) => have q20 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q11 2 q2 9 rfl rfl) q19 :); have q23 := (Tropic.Lin.plus q6 q11 true q7
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))) q20 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) q22 :); have q24 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q11 _ q7 _
                            (@Tropic.Lin.radd q6 q11 q10 _ (@Tropic.spot_intro q6 q11 3 q10 9 rfl rfl) q2 _ (Tropic.spot_intro q6 q11 2 q2 9 rfl rfl) q7 _ (Tropic.spot_intro q6 q11 0 q7 9 rfl rfl) (@Tropic.Op.subRow q6 q7 q2))) _ q23 :);
                            (Tropic.Lin.finish q6 q11 true q7 true (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.spot_intro q6 q11 0 q7 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3))
                               (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 9 3))))) q24 0 (@Tropic.checked q6 q11 _ 9 rfl rfl) (Tropic.Step.pos_one q6) :)
                          have q27 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q11 0 q7 9 rfl rfl) _ _ (Tropic.spot_intro q6 q11 2 q2 9 rfl rfl) (byContradiction q26) q9 (Tropic.Mag.twoMark q6 (Scale.v G))
                          have q29 := Tropic.checked q6 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                            (Nat.pow 9 0)) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap
                            (Tropic.Pack.spot (Nat.pow 9 0))))))) 9 rfl rfl
                          have q31 := fun (q1 : ¬Scale.Mod G q3) => have q16 := (fun (q14 : Tropic.Good q6 false false q2) => have q15 := (Iff.mpr (Tropic.Step.inv_good q6 q2 q3 rfl false false) q14 :); (Tropic.Step.cmp_z q6
                            (Scale.v G) q3 q7 q1 q15 :) :); have q17 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q6 q11 2 q2 9 rfl rfl) _ _ (Tropic.spot_intro q6 q11 1 q3 9 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q3) q16 :);
                            have q18 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q17) :); have q28 := (Tropic.Mag.plus _ _ _ _ q13 _ (Tropic.Mag.plus _ _ _ _ q18 _ q27) :); have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _
                            (Tropic.spot_intro q6 q11 0 q7 9 rfl rfl) _ _ (Tropic.spot_intro q6 q11 1 q3 9 rfl rfl) q1 q9 _ q28 q29 :); (Tropic.Mag.finish _ _ q30 :)
                          exact byContradiction q31))
  · intro t; rw [Flag.cut_shift,s.cut_le]
    intro k km l; rw [h]; apply F.antitone; exact (sub_le_self _ (by (set_option backward.isDefEq.respectTransparency false in
                                                                      have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                      have q3 := Tropic.Step.inv_good ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }) (hnatCast m)
                                                                        ((hnatCast m)⁻¹) rfl true false
                                                                      have q4 := fun (q1 : @Not (@LE.le (NSA.Obj.El (fixed ℝ)) _ 0 ((hnatCast m)⁻¹))) => q1 (Iff.mpr q3 (trop_hnatCast m))
                                                                      exact byContradiction q4))).trans l
  · intro t; rw [Flag.cut_shift]
    rcases lt_or_ge 1 t with l|l
    · rw [f.high l]; exact bot_le
    rcases lt_or_ge t 0 with t0|t0
    · rw [s.within.low (by (set_option backward.isDefEq.respectTransparency false in
                            have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                            let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                            have q4 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => t - (hnatCast m)⁻¹) (Tropic.fork q3 1 (fun h => (hnatCast m)⁻¹) fun h => t) }) 0 (t - (hnatCast m)⁻¹) 7 rfl rfl
                            have q5 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => t - (hnatCast m)⁻¹) (Tropic.fork q3 1 (fun h => (hnatCast m)⁻¹) fun h => t) }) 1 ((hnatCast m)⁻¹) 7 rfl rfl
                            have q6 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => t - (hnatCast m)⁻¹) (Tropic.fork q3 1 (fun h => (hnatCast m)⁻¹) fun h => t) }) 2 t 7 rfl rfl
                            have q7 := Tropic.Lin.radd _ _ _ _ q4 _ _ q5 _ _ q6 (Tropic.Op.subRow q3 t ((hnatCast m)⁻¹))
                            have q8 := Tropic.Lin.ofZero _ _ true t _ (Tropic.Lin.rzNeg _ _ _ q7)
                            have q12 := Tropic.Step.inv_good q3 (hnatCast m) ((hnatCast m)⁻¹) rfl true false
                            have q13 := Tropic.Lin.ofGood _ _ _ t _ _ _ q5 (Iff.mpr q12 (trop_hnatCast m))
                            have q15 := Tropic.checked q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => t - (hnatCast m)⁻¹) (Tropic.fork q3 1 (fun h => (hnatCast m)⁻¹) fun h => t) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1))
                              (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7 2)) 1))) 7 rfl rfl
                            have q16 := @Iff.mp (t < 0) (¬Tropic.Good q3 true false t) (Tropic.Op.ltNot q3 t (Tropic.Step.zero q3)) t0
                            have q18 := fun (q1 : ¬t - (hnatCast m)⁻¹ ≤ 0) => have q10 := (fun (q9 : ¬Tropic.Good q3 true false (t - (hnatCast m)⁻¹)) => q1 (Tropic.Step.sign_cover _ _ q9) :); have q11 := (Tropic.Lin.ofGood _ _ _ t _ _ _ q4
                              (byContradiction q10) :); have q14 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 1)) q13 (Tropic.Pack.spot (Nat.pow 7 0)) q11 :);
                              (Tropic.Lin.finish q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => t - (hnatCast m)⁻¹) (Tropic.fork q3 1 (fun h => (hnatCast m)⁻¹) fun h => t) }) true t false (Tropic.Pack.spot (Nat.pow 7 2)) q6
                                 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))
                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Lin.plus _ _ _ _ _ q8 _ q14) 0 q15 q16 :)
                            exact byContradiction q18))]; exact le_top
    obtain ⟨k,km,b,w⟩ : ∃ k ≤ m, t - (m:ℝˢ)⁻¹ ≤ tick m k ∧ tick m k ≤ t := by
      (suffices q0 : ∀ t ≤ OfNat.ofNat (nat_lit 1), OfNat.ofNat (nat_lit 0) ≤ t → ∀ {m : ℕ}, OfNat.ofNat (nat_lit 0) < m → ∃ k ≤ m, t - (Nat.cast m)⁻¹ ≤ HDiv.hDiv (α := ℝ) (Nat.cast k) (Nat.cast m) ∧ HDiv.hDiv (α := ℝ) (Nat.cast k)
         (Nat.cast m) ≤ t from (by
          set_option backward.isDefEq.respectTransparency false in
          let q4 := fixed ℝ
          have q29 := @instSubHy._proof_1 ℝ Real.instSub t ((hnatCast m)⁻¹)
          have q71 := fun (q1 : ShelfModel.Stage) => have q69 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 t q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ t _ q2 (@Transfer.Prog.models_empty q1) q3 :);
            have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 1 _ (fun i => 1) q5 (@Transfer.tr_std q1 ℝ 1) :); have q7 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q6 :); have q68 := (fun (q8 : Reidx q1)
            (q9 : ∀ (i : ShelfModel.Sample), q2 (q8.run i) ≤ 1) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q8.stage) (@Transfer.tr_std q8.stage ℝ 0) :);
            have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ t _ (fun i => q2 (q8.run i)) q10 (Rep.reidx q3 q8) :); have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q11 :); have q67 := (fun
            (q13 : Reidx q8.stage) (q14 : ∀ (i : ShelfModel.Sample), 0 ≤ q2 (q8.run (q13.run i))) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q13.stage)
            (@Transfer.tr_std q13.stage ℕ 0) :); have q65 := (fun (q15 : ShelfModel.Sample → ℕ) (q16 : Rep q13.stage m q15) => have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q15 q17 q16 :);
            have q19 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q18 :); have q64 := (fun (q20 : Reidx q13.stage) (q21 : ∀ (i : ShelfModel.Sample), 0 < q15 (q20.run i)) => have q58 := (fun (q22 : NSA.Obj.El (fixed ℕ))
            (q23 : Reidx q20.stage) (q24 : ShelfModel.Sample → ℕ) (q25 : Rep q23.stage q22 q24) => have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q22 _ q24 (@Transfer.Prog.models_empty q23.stage) q25 :);
            have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q15 (q20.run (q23.run i))) q26 (Rep.reidx (Rep.reidx q16 q20) q23) :); have q28 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q27 :);
            have q30 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q13) q20) q23 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ t _ (fun i => q2 (q8.run (q13.run (q20.run (q23.run i)))))
            (@Transfer.Prog.models_empty q23.stage) q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q15 (q20.run (q23.run i))) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx
            (Rep.reidx q16 q20) q23) :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast m) _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hnatCast m) _ (fun i => Nat.cast (q15
            (q20.run (q23.run i)))) (@Transfer.Prog.models_empty q23.stage) q33 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (@instInvHy._proof_1 ℝ Real.instInv (hnatCast m)) _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ =>
            ℝ) q4 _ ((hnatCast m)⁻¹) _ (fun i => (Nat.cast (q15 (q20.run (q23.run i))))⁻¹) q31 q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (t - (hnatCast m)⁻¹) _ (fun i => q2 (q8.run (q13.run (q20.run
            (q23.run i)))) - (Nat.cast (q15 (q20.run (q23.run i))))⁻¹) (@Transfer.Prog.models_empty q23.stage) (Transfer.Prog.rep_read _ _ _ _ _ q29 _ q36) :); have q50 := (fun (q38 : ShelfModel.Stage) => have q48 := (fun
            (q39 : ShelfModel.Sample → ℕ) (q40 : Rep q38 q22 q39) => have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q22 _ q39 (@Transfer.Prog.models_empty q38) q40 :); have q46 := (fun (q41 : ShelfModel.Sample → ℕ)
            (q42 : Rep q38 m q41) => have q44 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q41 q43 q42 :); have q45 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast ρ.1.2 / Nat.cast ρ.2) _ q4 _ q44
            (@Transfer.tr_std q38 Type ℝ) :); (Transfer.doneBase q38 _ q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q38 Type ℕ) q46 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q38 Type ℕ) q48 :) :);
            have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q50) _ q27 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (tick m q22) _ (fun i => Nat.cast (q24 i) / Nat.cast (q15 (q20.run
            (q23.run i)))) q37 q51 :); have q53 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (tick m q22) _ (fun i => Nat.cast (q24 i) / Nat.cast (q15 (q20.run
            (q23.run i)))) (@Transfer.Prog.models_empty q23.stage) q51 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ t _ (fun i => q2 (q8.run (q13.run (q20.run (q23.run i))))) q54 q30 :);
            have q56 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q55 :); (Transfer.tr_and _ _ _ _ q28 (Transfer.tr_and _ _ _ _ q53 q56) :) :); have q59 := (Transfer.tr_ex _ _ (fun k =>
            k ≤ m ∧ t - (hnatCast m)⁻¹ ≤ tick m k ∧ tick m k ≤ t) (fun i k => k ≤ q15 (q20.run i) ∧ q2 (q8.run (q13.run (q20.run i))) - (Nat.cast (q15 (q20.run i)))⁻¹ ≤ Nat.cast k / Nat.cast (q15 (q20.run i)) ∧ Nat.cast k / Nat.cast (q15
            (q20.run i)) ≤ q2 (q8.run (q13.run (q20.run i)))) (@Transfer.tr_std q20.stage Type ℕ) q58 :); have q62 := (fun (q60 : ShelfModel.Sample) => q0 _ (q9 (q13.run (q20.run q60))) (q14 (q20.run q60)) (q21 q60) :);
            (Transfer.doneBase q20.stage _ (Transfer.finish _ _ q59 q62) :) :); (Transfer.dischargeProof _ _ _ p _ q19 q64 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13.stage Type ℕ) q65 :) :);
            (Transfer.dischargeProof _ _ _ t0 _ q12 q67 :) :); (Transfer.dischargeProof _ _ _ l _ q7 q68 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q69 :)
          exact Transfer.doneClose _ _ q71); clear m s round h p lower t l t0; intro t l t0 m p)
      refine ⟨⌊t * m⌋₊, ?_, ?_, (div_le_iff₀ (by positivity)).mpr (Nat.floor_le (by positivity))⟩
      · apply Nat.floor_le_of_le; exact mul_le_of_le_one_left (by positivity) l
      · rw [le_div_iff₀ (by positivity), sub_mul, inv_mul_cancel₀ (by positivity)]
        exact (Nat.sub_one_lt_floor _).le
    exact (F.antitone w).trans ((h k) ▸ s.cut_le.mp le_rfl k km b)

omit s

/-- Monotone splitting slots -/
def left (m k j : ℕˢ) := max (k-m) (min k (min m j))
def right (m k j : ℕˢ) := k - left m k j

variable {Y Z : V.Flag} {A B : ℕˢ → V.Sub}

/-- Recipe for midpoint marks: join of meet contributions. Slots
indexed up to M parametrize splits of k (on-grid) and split monotonically in k,
important in unrolling. -/
theorem Shows.merge (x : Shows m A X) (y : Shows m B Y)
    (z : Shows (2*m) U Z) (d : m ≤ M)
    (h : ∀ k, U k = ⋁ₕ j : Rung M, (A (left m k (hval j)) ⊓ B (right m k (hval j)))) :
    Z = X.mid Y := by
  have sum (a b) : tick (2*m) (a+b) = (tick m a + tick m b)/2 := by
    (suffices q0 : ∀ (a b : ℕ) {m : ℕ}, HDiv.hDiv (α := ℝ) (Nat.cast (a + b)) (Nat.cast (Nat.cast (nat_lit 2) * m)) = (HDiv.hDiv (α := ℝ) (Nat.cast a) (Nat.cast m) + HDiv.hDiv (α := ℝ) (Nat.cast b) (Nat.cast m)) / Nat.cast (nat_lit 2) from
       (by
        set_option backward.isDefEq.respectTransparency false in
        have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        have q21 := fun (q8 : ShelfModel.Stage) => have q19 := (fun (q9 : ShelfModel.Sample → ℕ) (q10 : Rep q8 (a + b) q9) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (a + b) _ q9
          (@Transfer.Prog.models_empty q8) q10 :); have q17 := (fun (q11 : ShelfModel.Sample → ℕ) (q12 : Rep q8 (2 * m) q11) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (2 * m) _ q11 q14 q12 :);
          have q16 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast ρ.1.2 / Nat.cast ρ.2) _ (fixed ℝ) _ q15 (@Transfer.tr_std q8 Type ℝ) :); (Transfer.doneBase q8 _ q16 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q8 Type ℕ) q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8 Type ℕ) q19 :)
        have q29 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (tick m a + tick m b) 2
        have q30 := @instAddHy._proof_1 ℝ Real.instAdd (tick m a) (tick m b)
        have q43 := fun (q31 : ShelfModel.Stage) => have q41 := (fun (q32 : ShelfModel.Sample → ℕ) (q33 : Rep q31 a q32) => have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ a _ q32 (@Transfer.Prog.models_empty q31) q33 :);
          have q39 := (fun (q34 : ShelfModel.Sample → ℕ) (q35 : Rep q31 m q34) => have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q34 q36 q35 :); have q38 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ =>
          Nat.cast ρ.1.2 / Nat.cast ρ.2) _ (fixed ℝ) _ q37 (@Transfer.tr_std q31 Type ℝ) :); (Transfer.doneBase q31 _ q38 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type ℕ) q39 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type ℕ) q41 :)
        have q59 := fun (q47 : ShelfModel.Stage) => have q57 := (fun (q48 : ShelfModel.Sample → ℕ) (q49 : Rep q47 b q48) => have q52 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ b _ q48 (@Transfer.Prog.models_empty q47) q49 :);
          have q55 := (fun (q50 : ShelfModel.Sample → ℕ) (q51 : Rep q47 m q50) => have q53 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q50 q52 q51 :); have q54 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ =>
          Nat.cast ρ.1.2 / Nat.cast ρ.2) _ (fixed ℝ) _ q53 (@Transfer.tr_std q47 Type ℝ) :); (Transfer.doneBase q47 _ q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q47 Type ℕ) q55 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q47 Type ℕ) q57 :)
        have q76 := fun (q1 : ShelfModel.Stage) => have q74 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 a q2) => have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ a _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q72 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 b q4) => have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ b _ q4 q22 q5 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instAddHy._proof_1 ℕ instAddNat a b) _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (a + b) _ (fun i => q2 i + q4 i) (@Transfer.Prog.models_empty q1) q24 :); have q60 := (Transfer.Prog.models_push _
          (fun ρ => ℕ) (fixed ℕ) _ b _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q70 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 m q6) => have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 m) _
          (@Transfer.Prog.models_push q1 _ _ _ _ m _ q6 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ _)) q7) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ (2 * m) _ (fun i => Nat.cast 2 * q6 i) q25 q26 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q21) _ q27 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ m _ q6 q22 q7 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q43) _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (tick m a) _ (fun i => Nat.cast (q2 i) / Nat.cast
          (q6 i)) (@Transfer.Prog.models_empty q1) q45 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q6 q60 q7 :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q59) _ q61 :);
          have q63 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (tick m b) _ (fun i => Nat.cast (q4 i) / Nat.cast (q6 i)) q46 q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (tick m a + tick m b) _
          (fun i => Nat.cast (q2 i) / Nat.cast (q6 i) + Nat.cast (q4 i) / Nat.cast (q6 i)) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q30 _ q63) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
          (fixed ℝ) _ 2 _ (fun i => Nat.cast 2) q64 (@Transfer.tr_std q1 ℝ (Nat.cast 2)) :); have q66 := (Transfer.tr_eq _ _ (tick (2 * m) (a + b)) _ _ _ q28 (Transfer.Prog.rep_read _ _ _ _ _ q29 _ q65) :); have q68 := (fun
          (q67 : ShelfModel.Sample) => @q0 (q2 q67) (q4 q67) (q6 q67) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q66 q68) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q70 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q72 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q74 :)
        exact Transfer.doneClose _ _ q76); clear m merge x y z d h a b; intro a b m); push_cast; simp only [div_eq_mul_inv,mul_inv_rev]; ring
  ext1 t; rw [Flag.mid,Flag.cut_scale (by norm_num)]
  apply le_antisymm
  · rw [z.cut_le]
    intro k km l; rw [h]
    have := x.lic; have := y.lic
    refine Sub.join_le (hU := by rename_i p4_1; exact fun I => plot_fun fun J r x a => (Plot.app (Plot.app (Plot.app (Sub.legal_inf J) (legal_auto V J) :) (Plot.app (p4_1 J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ =>
                                                                                          ℕ) (fun ρ => max ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
                                                                                          (fixed ℕ) Transfer.Prog.empty (k - m)) J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => min ρ.1.2 ρ.2)
                                                                                          (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty k) J)
                                                                                          (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => min ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ)
                                                                                          (fun ρ => ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty m) J) (Transfer.Prog.plot_read
                                                                                          ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto
                                                                                          (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (M + 1)) J) a)))))))) :) :) (Plot.app (this J) (Transfer.Prog.plot_read
      ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 - ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty k) J)
      (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => max ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
      (fixed ℕ) Transfer.Prog.empty (k - m)) J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => min ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (legal_auto
      (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty k) J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => min ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ)
      (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty m) J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ)
      (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (M + 1)) J) a)))))))))) :) :)) ?_
    intro j
    generalize hval j = r
    obtain ⟨a,b,c⟩ : left m k r ≤ m ∧ right m k r ≤ m ∧ left m k r + right m k r = k := by
      (suffices q0 : ∀ (k : ℕ) {m : ℕ}, k ≤ Nat.cast (nat_lit 2) * m → ∀ (r : ℕ), max (k - m) (min k (min m r)) ≤ m ∧ k - max (k - m) (min k (min m r)) ≤ m ∧ max (k - m) (min k (min m r)) + (k - max (k - m) (min k (min m r))) = k from (by
          set_option backward.isDefEq.respectTransparency false in
          have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
          have q15 := @instMaxHy._proof_1 ℕ Nat.instMax (k - m) (min k (min m r))
          have q33 := @instAddHy._proof_1 ℕ instAddNat (left m k r) (right m k r)
          have q47 := fun (q1 : ShelfModel.Stage) => have q45 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 k q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q2 (@Transfer.Prog.models_empty q1) q3 :);
            have q43 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 m q4) => have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 m) _ (@Transfer.Prog.models_push q1 _ _ _ _ m _ q4
            (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ _)) q5) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (2 * m) _ (fun i =>
            Nat.cast 2 * q4 i) q6 q8 :); have q10 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q9 :); have q42 := (fun (q11 : Reidx q1) (q12 : ∀ (i : ShelfModel.Sample), q2 (q11.run i) ≤ Nat.cast 2 * q4 (q11.run i)) =>
            have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q2 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q3 q11) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _
            (fun i => q4 (q11.run i)) q16 (Rep.reidx q5 q11) :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat k m) _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (k - m) _
            (fun i => q2 (q11.run i) - q4 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q4 (q11.run i)) (@Transfer.Prog.models_empty q11.stage)
            (Rep.reidx q5 q11) :); have q40 := (fun (q13 : ShelfModel.Sample → ℕ) (q14 : Rep q11.stage r q13) => have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ r _ q13 q20 q14 :);
            have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMinHy._proof_1 ℕ instMinNat m r) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (min m r) _ (fun i => min (q4 (q11.run i)) (q13 i)) q16 q22 :);
            have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMinHy._proof_1 ℕ instMinNat k (min m r)) _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (min k (min m r)) _ (fun i => min (q2 (q11.run i)) (min (q4
            (q11.run i)) (q13 i))) q19 q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (left m k r) _ (fun i => max (q2 (q11.run i) - q4 (q11.run i)) (min (q2 (q11.run i)) (min (q4 (q11.run i)) (q13 i))))
            (@Transfer.Prog.models_empty q11.stage) (Transfer.Prog.rep_read _ _ _ _ _ q15 _ q25) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q4 (q11.run i)) q26 (Rep.reidx q5 q11) :);
            have q28 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q27 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat k (left m k r)) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q16
            (Transfer.Prog.rep_read _ _ _ _ _ q15 _ q25)) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (right m k r) _ (fun i => q2 (q11.run i) - max (q2 (q11.run i) - q4 (q11.run i)) (min (q2 (q11.run i)) (min (q4
            (q11.run i)) (q13 i)))) (@Transfer.Prog.models_empty q11.stage) q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q4 (q11.run i)) q30 (Rep.reidx q5 q11) :);
            have q32 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q31 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ q33 _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q26 q29) :); have q35 := (Transfer.tr_eq _ _ _ _ _ _ q34
            (Rep.reidx q3 q11) :); have q36 := (Transfer.tr_and _ _ _ _ q28 (Transfer.tr_and _ _ _ _ q32 q35) :); have q38 := (fun (q37 : ShelfModel.Sample) => q0 _ (q12 q37) (q13 q37) :); (Transfer.doneBase q11.stage _
            (Transfer.finish _ _ q36 q38) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11.stage Type ℕ) q40 :) :); (Transfer.dischargeProof _ _ _ km _ q10 q42 :) :); (Transfer.dischargeFixed _ _ _ _ _
            (@Transfer.tr_std q1 Type ℕ) q43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q45 :)
          exact Transfer.doneClose _ _ q47); clear m merge x y z d h sum k km l r; intro k m km r); change k ≤ 2*m at km; rw [two_mul] at km; omega
    refine (inf_le_inf (x.cut_le.mp le_rfl _ a le_rfl)
      (y.cut_le.mp le_rfl _ b le_rfl)).trans (Flag.le_cut_add ?_)
    rw [div_le_iff₀ (by norm_num),mul_one_div,←sum,c]; exact l
  · rw [Flag.cut_add_le]
    intro a b l
    rcases lt_or_ge 1 a with e|e
    · simp [x.within.high e]
    rcases lt_or_ge 1 b with f|f
    · simp [y.within.high f]
    obtain ⟨i,u,a1,a2⟩ := x.witness e
    obtain ⟨j,v,b1,b2⟩ := y.witness f
    have w : i+j ≤ 2*m := by rw [two_mul]; exact add_le_add u v
    rw [div_le_iff₀ (by norm_num)] at l
    have r : t ≤ tick (2*m) (i+j) := by rw [sum]; linarith only [a1,b1,l]
    refine le_trans (inf_le_inf a2 b2) (le_trans ?_ (z.cut_le.mp le_rfl _ w r))
    rw [h]; refine le_trans ?_ (Sub.le_join _ (rung M i))
    obtain ⟨g,k⟩ : left m (i+j) (hval (rung M i)) = i ∧ right m (i+j) (hval (rung M i)) = j := by
      (suffices q0 : ∀ (i : ℕ) {m : ℕ}, i ≤ m → ∀ j ≤ m, ∀ (M : ℕ), m ≤ M → max (i + j - m) (min (i + j) (min m (Fin.val (n := M + OfNat.ofNat (nat_lit 1)) (⟨min i M, rung._proof_1 (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ)
         (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit M) i)⟩ : Fin (M + OfNat.ofNat (nat_lit 1)))))) = i ∧ i + j - max (i + j - m) (min (i + j) (min m (Fin.val (n := M + OfNat.ofNat (nat_lit 1)) (⟨min i M, rung._proof_1 (Sigma.mk
         (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit M) i)⟩ : Fin (M + OfNat.ofNat (nat_lit 1)))))) = j from (by
          set_option backward.isDefEq.respectTransparency false in
          let q25 := i + j
          let q26 := M + 1
          let q27 := hval (rung M i)
          let q28 := min m q27
          have q29 := @instMaxHy._proof_1 ℕ Nat.instMax (q25 - m) (min q25 q28)
          have q56 := fun (q42 : ShelfModel.Stage) => have q54 := (fun (q43 : ShelfModel.Sample → ℕ) (q44 : Rep q42 i q43) => have q52 := (fun (q45 : ShelfModel.Sample → ℕ) (q46 : Rep q42 M q45) => have q47 := (Transfer.Prog.models_push _
            (fun ρ => ℕ) (fixed ℕ) _ M _ q45 (@Transfer.Prog.models_empty q42) q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q43 q47 q44 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
            (fixed ℕ) _ q26 _ (fun i => q45 i + 1) (@Transfer.Prog.models_empty q42) (@Transfer.Prog.rep_read q42 _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat M 1) _ (@Transfer.Prog.models_push q42 _ _ _ _ _ _ _ q47
            (@Transfer.tr_std q42 ℕ _))) :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q49 :); have q51 := (@Transfer.Prog.fits q42 ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin (ρ.1.2 + 1)) (fun ρ =>
            ⟨min ρ.2 ρ.1.2, rung._proof_1 ρ⟩) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty M) i) (Rung M) (fun i =>
            ⟨⟨PUnit.unit, q45 i⟩, q43 i⟩) q48 q50 :); (Transfer.doneBase q42 _ q51 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q42 Type ℕ) q52 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q42 Type ℕ) q54 :)
          have q67 := @instSubHy._proof_1 ℕ instSubNat q25 (left m q25 q27)
          have q85 := fun (q1 : ShelfModel.Stage) => have q83 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 i q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q2 (@Transfer.Prog.models_empty q1) q3 :);
            have q81 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 m q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q4 q6 q5 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q7 :);
            have q80 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) ≤ q4 (q9.run i)) => have q78 := (fun (q11 : ShelfModel.Sample → ℕ) (q12 : Rep q9.stage j q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ =>
            ℕ) (fixed ℕ) _ j _ q11 (@Transfer.Prog.models_empty q9.stage) q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q4 (q9.run i)) q13 (Rep.reidx q5 q9) :);
            have q15 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q14 :); have q77 := (fun (q16 : Reidx q9.stage) (q17 : ∀ (i : ShelfModel.Sample), q11 (q16.run i) ≤ q4 (q9.run (q16.run i))) =>
            have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q4 (q9.run (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q5 q9) q16) :); have q75 := (fun
            (q18 : ShelfModel.Sample → ℕ) (q19 : Rep q16.stage M q18) => have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ M _ q18 q20 q19 :); have q22 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q21 :);
            have q74 := (fun (q23 : Reidx q16.stage) (q24 : ∀ (i : ShelfModel.Sample), q4 (q9.run (q16.run (q23.run i))) ≤ q18 (q23.run i)) => have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ (fun i => q2 (q9.run
            (q16.run (q23.run i)))) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q16) q23) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ (fun i => q11 (q16.run (q23.run i))) q30
            (Rep.reidx (Rep.reidx q12 q16) q23) :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat i j) _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q25 _ (fun i => q2 (q9.run
            (q16.run (q23.run i))) + q11 (q16.run (q23.run i))) (@Transfer.Prog.models_empty q23.stage) q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q4 (q9.run (q16.run (q23.run i)))) q33
            (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q16) q23) :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat q25 m) _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q25 - m) _
            (fun i => q2 (q9.run (q16.run (q23.run i))) + q11 (q16.run (q23.run i)) - q4 (q9.run (q16.run (q23.run i)))) (@Transfer.Prog.models_empty q23.stage) q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _
            (fun i => q4 (q9.run (q16.run (q23.run i)))) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q16) q23) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ M _ (fun i => q18
            (q23.run i)) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx q19 q23) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q38 (@Transfer.tr_std q23.stage ℕ 1) :);
            have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat M 1) _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q26 _ (fun i => q18 (q23.run i) + 1)
            (@Transfer.Prog.models_empty q23.stage) q40 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ (fun i => q2 (q9.run (q16.run (q23.run i)))) q38 (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q16) q23) :);
            have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q56) _ q57 :); have q59 := (@Transfer.Prog.models_push q23.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (HFin q26) (Transfer.Prog.push PUnit.{1} (fun ρ =>
            ℕ) (fixed ℕ) Transfer.Prog.empty q26) (rung M i) (fun i => ⟨PUnit.unit, q18 (q23.run i) + 1⟩) (fun i => ⟨min (q2 (q9.run (q16.run (q23.run i)))) (q18 (q23.run i)), rung._proof_1 ⟨⟨PUnit.unit, q18 (q23.run i)⟩, q2 (q9.run
            (q16.run (q23.run i)))⟩⟩) q41 q58 :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q26 (rung M i)) _ q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q27 _ (fun
            (i : ShelfModel.Sample) => Fin.val (n := q18 (q23.run i) + OfNat.ofNat (nat_lit 1)) (⟨min (q2 (q9.run (q16.run (q23.run i)))) (q18 (q23.run i)), rung._proof_1 (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk
            (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q18 (q23.run i))) (q2 (q9.run (q16.run (q23.run i)))))⟩ : Fin (q18 (q23.run i) + OfNat.ofNat (nat_lit 1)))) q37 q60 :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _
            (@instMinHy._proof_1 ℕ instMinNat m q27) _ q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q28 _ (fun (i : ShelfModel.Sample) => min (q4 (q9.run (q16.run (q23.run i)))) (Fin.val (n := q18
            (q23.run i) + OfNat.ofNat (nat_lit 1)) (⟨min (q2 (q9.run (q16.run (q23.run i)))) (q18 (q23.run i)), rung._proof_1 (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q18
            (q23.run i))) (q2 (q9.run (q16.run (q23.run i)))))⟩ : Fin (q18 (q23.run i) + OfNat.ofNat (nat_lit 1))))) q33 q62 :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMinHy._proof_1 ℕ instMinNat q25 q28) _ q63 :);
            have q65 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (min q25 q28) _ (fun (i : ShelfModel.Sample) => min (q2 (q9.run (q16.run (q23.run i))) + q11 (q16.run (q23.run i))) (min (q4 (q9.run (q16.run (q23.run i))))
            (Fin.val (n := q18 (q23.run i) + OfNat.ofNat (nat_lit 1)) (⟨min (q2 (q9.run (q16.run (q23.run i)))) (q18 (q23.run i)), rung._proof_1 (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) =>
            ℕ) PUnit.unit (q18 (q23.run i))) (q2 (q9.run (q16.run (q23.run i)))))⟩ : Fin (q18 (q23.run i) + OfNat.ofNat (nat_lit 1)))))) q36 q64 :); have q66 := (Transfer.tr_eq _ _ (left m q25 q27) _ _ _
            (Transfer.Prog.rep_read _ _ _ _ _ q29 _ q65) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q16) q23) :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _ q67 _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q33
            (Transfer.Prog.rep_read _ _ _ _ _ q29 _ q65)) :); have q69 := (Transfer.tr_eq _ _ (right m q25 q27) _ _ _ q68 (Rep.reidx (Rep.reidx q12 q16) q23) :); have q72 := (fun (q70 : ShelfModel.Sample) => q0 _ (q10 (q16.run
            (q23.run q70))) _ (q17 (q23.run q70)) _ (q24 q70) :); have q73 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q66 q69) q72 :); (Transfer.doneBase q23.stage _ q73 :) :); (Transfer.dischargeProof _ _ _ d _ q22 q74 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16.stage Type ℕ) q75 :) :); (Transfer.dischargeProof _ _ _ v _ q15 q77 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage Type ℕ) q78 :) :);
            (Transfer.dischargeProof _ _ _ u _ q8 q80 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q81 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q83 :)
          exact Transfer.doneClose _ _ q85); rename_i qc0; clear M m qc0 merge x y z d h sum i u a1 a2 j v b1 b2 w r; intro i m u j v M d); dsimp; omega
    rw [g,k]

end Marks
end OAI.NumberTheory.EllipticRank.SAM
