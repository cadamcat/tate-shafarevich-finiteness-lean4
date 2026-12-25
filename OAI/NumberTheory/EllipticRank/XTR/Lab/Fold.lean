-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Bay
public import OAI.NumberTheory.RankCircuits.NSA.Step

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Lab
open NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {E : Lab C}

variable {p : G.R} {X X' Y Y' Z W : E.Ray}

open Ray
namespace Bay

variable (F : Bay E p)
variable {I : NSA.Obj.{0}} [G.Small I]

/-- A sum certificate. 'Exact' through p. -/
structure Score (a : I → E.Ray) (X : E.Ray) : Prop where
  legal : Legal a
  card : G.res (hcard I) ≼ₐ[p] 1
  span : ∀ i, F.Span (a i)
  cal : F.Cal X
  eq {Z : E.Ray} : F.Cal Z → X.pair Z =ₐ[p] Scale.sum (fun i => (a i).pair Z)
  le {Z : E.Ray} : Z.Mild p → Scale.sum (fun i => (a i).pair Z) ≤ₐ[p] X.pair Z

variable {F} {a b : I → E.Ray}

theorem Score.beam (h : F.Score a X) (k : F.Score b X')
    (g : ∀ i, F.Beam (a i) (b i)) : F.Beam X X' := by
  refine ⟨h.cal,k.cal,?_⟩
  intro Z mz
  have c := h.card
  have la : Legal a := h.legal
  have lb : Legal b := k.legal
  have zero : Scale.sum (fun i => (a i).pair Z) + Scale.sum (fun i => (b i).pair Z) =ₐ[p] 0 := by
    (suffices q0 : ∀ (i : NSA.Obj.El I), AlmostEq p (pair (a i) Z + pair (b i) Z) 0 from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        have q6 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El I) (q3 : Plot q2) => have q4 := (Plot.app (@legal_pair G κ C E q1) (Plot.app (la q1) q3) :); have q5 := (@legal_auto _ _ _ (@Ray.instAllLegal G κ C E) Z q1 :);
          (Plot.app q4 q5 :)
        have q7 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => pair (a i) Z) q6
        have q8 := @Scale.small_hFinite _ _ qi1
        have q9 := @testable_sub _ (@HFinset.pred I (@HFinset.univ I q8)) (@Scale.Small.testable _ _ qi1)
        have q10 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q9
        have q11 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ qi1)
        have q12 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) Scale.sum (@instSummatorRElReval I G (@HMeasure.count I (@HFinset.univ I q8)) _ _) (fun i => pair (a i) Z) q7
        have q18 := fun (q13 : Probe) (q14 : NSA.Obj.El q13.obj → NSA.Obj.El I) (q15 : Plot q14) => have q16 := (Plot.app (@legal_pair G κ C E q13) (Plot.app (lb q13) q15) :); have q17 := (@legal_auto _ _ _
          (@Ray.instAllLegal G κ C E) Z q13 :); (Plot.app q16 q17 :)
        have q19 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => pair (b i) Z) q18
        have q20 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) Scale.sum (@instSummatorRElReval I G (@HMeasure.count I (@HFinset.univ I q8)) _ _) (fun i => pair (b i) Z) q19
        have q21 := @Sums.zero (Scale.R G) Scale.instFieldR (NSA.Obj.El I) Scale.sum (@instSummatorRElReval I G (@HMeasure.count I (@HFinset.univ I q8)) _ _)
        have q22 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q10 q11 _ (@instSupportCount I (@HFinset.univ I q8))
        have q23 := @Scale.instIsStrictOrderedRingR G
        have q24 := @instDisplayRElRevalCountUnivModerateResHnatCastRealHcard._proof_1 _ _ q8 q11
        have q25 := @instDisplayRElRevalCountUnivModerateResHnatCastRealHcard _ _ q8 (@Scale.Small.testable _ _ qi1) q11
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendAlmostEqOfDisplay Scale.sum false p) _ _ _ _ (Sums.add _ q12 q20) q21 c q0))
    intro i
    exact ((g i).splits mz).eq
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q3 := @Scale.instIsStrictOrderedRingR G
   let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
   let q5 := Tropic.Step.two q4
   let q6 := pair Z X + pair Z X'
   let q7 := q6 - 0
   let q8 := Scale.sum fun i => pair (b i) Z
   let q9 := pair X' Z - q8
   let q10 := Tropic.Step.one q4
   let q11 := Scale.sum fun i => pair (a i) Z
   let q12 := q11 + q8
   let q13 := q12 - 0
   let q14 := Tropic.Op.sub q4 (pair Z X) (pair X Z)
   let q15 := Tropic.Op.sub q4 (pair Z X') (pair X' Z)
   let q16 : (Tropic.Basis q4) := { base := 31, env := Tropic.fork q4 7 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q9) fun h => q10) (Tropic.fork q4 2 (fun h => q7) fun h => pair Z X)) (Tropic.fork q4 5
                                      (Tropic.fork q4 4 (fun h => pair Z X') fun h => q6) (Tropic.fork q4 6 (fun h => Tropic.Step.zero q4) fun h => q11))) (Tropic.fork q4 11 (Tropic.fork q4 9 (Tropic.fork q4 8 (fun h => q8) fun h => q12)
     (Tropic.fork q4 10 (fun h => q13) fun h => pair X Z - q11)) (Tropic.fork q4 13 (Tropic.fork q4 12 (fun h => pair X Z) fun h => pair X' Z) (Tropic.fork q4 14 (fun h => q14) fun h => q15))) }
   have q17 := Tropic.spot_intro q4 q16 4 (pair Z X') 31 rfl rfl
   have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q16 3 (pair Z X) 31 rfl rfl) _ _ q17 _ _ (Tropic.spot_intro q4 q16 5 q6 31 rfl rfl) (@Eq.refl (Scale.R G) q6)
   have q19 := Tropic.spot_intro q4 q16 6 (Tropic.Step.zero q4) 31 rfl rfl
   have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q16 2 q7 31 rfl rfl) _ _ q19 _ _ (Tropic.spot_intro q4 q16 5 q6 31 rfl rfl) (Tropic.Op.subRow q4 q6 (Tropic.Step.zero q4))
   have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q18) _ q20
   have q22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q16 7 q11 31 rfl rfl) _ _ (Tropic.spot_intro q4 q16 8 q8 31 rfl rfl) _ _ (Tropic.spot_intro q4 q16 9 q12 31 rfl rfl) (@Eq.refl (Scale.R G) q12)
   have q23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q16 10 q13 31 rfl rfl) _ _ q19 _ _ (Tropic.spot_intro q4 q16 9 q12 31 rfl rfl) (Tropic.Op.subRow q4 q12 (Tropic.Step.zero q4))
   have q24 := Tropic.Lin.rzPlus _ _ _ q22 _ (Tropic.Lin.rzNeg _ _ _ q23)
   have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q16 _ (@Tropic.Lin.radd q4 q16 _ _ (@Tropic.spot_intro q4 q16 11 _ 31 rfl rfl) q11 _ (Tropic.spot_intro q4 q16 7 q11 31 rfl rfl) _ _ (@Tropic.spot_intro q4 q16 12 _ 31 rfl rfl)
     (@Tropic.Op.subRow q4 _ q11))) _ (@Tropic.Lin.rzNeg q4 q16 _ (@Tropic.Lin.radd q4 q16 q9 _ (@Tropic.spot_intro q4 q16 0 q9 31 rfl rfl) q8 _ (Tropic.spot_intro q4 q16 8 q8 31 rfl rfl) _ _ (@Tropic.spot_intro q4 q16 13 _ 31 rfl rfl)
     (@Tropic.Op.subRow q4 _ q8)))
   have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q16 _ (@Tropic.Lin.radd q4 q16 q14 _ (@Tropic.spot_intro q4 q16 14 q14 31 rfl rfl) _ _ (@Tropic.spot_intro q4 q16 12 _ 31 rfl rfl) _ _ (Tropic.spot_intro q4 q16 3
     (pair Z X) 31 rfl rfl) (@Tropic.Op.subRow q4 _ _))) _ (@Tropic.Lin.rzNeg q4 q16 _ (@Tropic.Lin.radd q4 q16 q15 _ (@Tropic.spot_intro q4 q16 15 q15 31 rfl rfl) _ _ (@Tropic.spot_intro q4 q16 13 _ 31 rfl rfl) _ _ q17
     (@Tropic.Op.subRow q4 _ _)))
   have q27 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q21 _ q24) _ (Tropic.Lin.rzPlus _ _ _ q25 _ q26)
   have q31 := @Iff.mp _ (¬Tropic.Cmp q4 p q10 q9) (@Iff.refl _) (@eq _ _ _ _ _ _ _ qi1 _ _ k _ mz)
   have q33 := @Iff.mp _ (¬Tropic.Cmp q4 p q10 q13) (@Iff.refl _) zero
   have q36 := Tropic.checked q4 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))))) 31 rfl rfl
   have q43 := Tropic.spot_intro q4 q16 11 (pair X Z - q11) 31 rfl rfl
   have q45 := Tropic.Lin.ofZero _ _ false q7 _ q27
   have q47 := @Iff.mp _ (Tropic.Good q4 false false q14) (Tropic.Op.eqSub q4 (pair Z X) (pair X Z)) (@pair_comm G κ C E Z X)
   have q48 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q4 q16 14 q14 31 rfl rfl) q47
   have q49 := @Iff.mp _ (Tropic.Good q4 false false q15) (Tropic.Op.eqSub q4 (pair Z X') (pair X' Z)) (@pair_comm G κ C E Z X')
   have q50 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q4 q16 15 q15 31 rfl rfl) q49
   have q51 := Tropic.Lin.plus q4 q16 false q7 (Tropic.Pack.spot (Nat.pow 31 14)) q48 (Tropic.Pack.spot (Nat.pow 31 15)) q50
   have q58 := Tropic.checked q4 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))))) 31 rfl rfl
   have q60 := fun (q1 : ¬Splits p Z X X') => have q30 := (fun (q29 : ¬Tropic.Cmp q4 p q10 q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q29) :); have q32 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30)
     (Tropic.Step.cmp_z _ _ _ _ q31) :); have q34 := (Tropic.Mag.weak q4 q16 p p q10 (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.spot_intro q4 q16 1 q10 31 rfl rfl) q7 (Tropic.Pack.spot (Nat.pow 31 2))
     (Tropic.spot_intro q4 q16 2 q7 31 rfl rfl) (Classical.byContradiction q30) (Tropic.Step.cmp_z _ _ _ _ q31) (Tropic.Mag.rootMark q4 p) :); have q38 := (fun (q28 : Tropic.Cmp q4 q5 q7 q13) => have q35 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q16 2 q7 31 rfl rfl) _ _ (Tropic.spot_intro q4 q16 10 q13 31 rfl rfl) q28 q32 (Tropic.Mag.twoMark q4 p) :); have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q16 10 q13 31 rfl rfl) _ _
     (Tropic.spot_intro q4 q16 1 q10 31 rfl rfl) q33 (Tropic.Step.cmp_link _ _ _ _ q28 q32) _ (Tropic.Mag.plus _ _ _ _ q34 _ q35) q36 :); (Tropic.Mag.finish _ _ q37 :) :); have q39 := (Tropic.Lin.ofSmall q4 q16 false q7 false q13
     (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.spot_intro q4 q16 10 q13 31 rfl rfl) q38 :); have q42 := (fun (q40 : Tropic.Cmp q4 q5 q7 (pair X Z - q11)) => have q41 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q4 q16 11 _ 31 rfl rfl) _ _ (Tropic.spot_intro q4 q16 1 q10 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@eq G κ C E p F I qi1 a X h Z mz)) (@Tropic.Step.cmp_link q4 q5 q7 _ q40 q32) _ (@Tropic.Mag.plus q4 q16 p _ q34 _
     (@Tropic.Mag.weak q4 q16 p q5 q7 _ (Tropic.spot_intro q4 q16 2 q7 31 rfl rfl) _ _ (@Tropic.spot_intro q4 q16 11 _ 31 rfl rfl) q40 q32 (Tropic.Mag.twoMark q4 p))) (@Tropic.checked q4 q16 _ 31 rfl rfl) :);
     (Tropic.Mag.finish _ _ q41 :) :); have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 10)) q39 (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q43 q42) :); have q55 := (fun
     (q2 : ¬Tropic.Cmp q4 q5 q7 q9) => have q46 := (Tropic.Lin.ofSmall q4 q16 false q7 false q9 (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.spot_intro q4 q16 0 q9 31 rfl rfl) q2 :); have q52 := (Tropic.Lin.plus q4 q16 false q7
     (Tropic.Pack.spot (Nat.pow 31 0)) q46 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 14)) (Tropic.Pack.spot (Nat.pow 31 15))) q51 :); have q53 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q45 _ q44) _ q52 :);
     (Tropic.Lin.finish q4 q16 false q7 false (Tropic.Pack.spot (Nat.pow 31 2)) (@Tropic.spot_intro q4 _ 2 q7 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2))
     (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 31 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 31 14)) (Tropic.Pack.spot (Nat.pow 31 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 15)) (Tropic.Pack.spot (Nat.pow 31 13)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 11)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 31 14)) (Tropic.Pack.spot (Nat.pow 31 15))))) q53 0 (@Tropic.checked q4 q16 _ 31 rfl rfl) q32 :) :); have q56 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q55) q32 :); have q57 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q16 2 q7 31 rfl rfl) _ _ (Tropic.spot_intro q4 q16 0 q9 31 rfl rfl) (Classical.byContradiction q55) q32 (Tropic.Mag.twoMark q4 p) :); have q59 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q4 q16 0 q9 31 rfl rfl) _ _ (Tropic.spot_intro q4 q16 1 q10 31 rfl rfl) q31 q56 _ (Tropic.Mag.plus _ _ _ _ q34 _ q57) q58 :); (Tropic.Mag.finish _ _ q59 :)
   exact Classical.byContradiction q60)

set_option maxHeartbeats 4000000 in
/-- Two sums of the same atoms, even in unrelated frames. -/
theorem match_values {F' : Bay E p} {J : NSA.Obj.{0}} [G.Small J] {b : J → E.Ray}
    (h : F.Score a X) (k : F'.Score b Y)
    (g : ∀ Z, Z.Mild p →
      Scale.sum (fun i => (a i).pair Z) =ₐ[p] Scale.sum (fun j => (b j).pair Z)) :
    X ≈ᵣ[p] Y := by
  rw [Near,d2_formula]
  unfold energy
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 := 2 * pair X Y
   let q4 := pair X X + pair Y Y - q3
   have q5 := g _ (Cal.mild (@Score.cal _ _ _ _ _ _ _ qi2 _ _ k))
   have q6 := @Scale.instIsStrictOrderedRingR G
   let q7 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q6 }
   let q8 := Tropic.Step.one q7
   let q9 := (Scale.sum fun i => pair (a i) Y) - Scale.sum fun j => pair (b j) Y
   have q10 := @Iff.mp _ (¬Tropic.Cmp q7 p q8 q9) (@Iff.refl _) q5
   let q12 := d2 X Y
   have q13 := Tropic.Op.scaleMul q7 2 (pair X Y) q3 1 2 rfl (Tropic.Op.castRow q7 2)
   let q14 := Scale.sum fun i => pair (a i) X
   let q15 := Scale.sum fun i => pair (b i) X
   let q16 := max (q15 - pair Y X) 0
   let q17 := q14 - q15
   let q18 := Tropic.Op.sub q7 (energy X) (pair X X)
   let q19 := Tropic.Op.sub q7 (energy Y) (pair Y Y)
   let q20 : (Tropic.Basis q7) := { base := 59, env := Tropic.fork q7 14 (Tropic.fork q7 6 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => q8) fun h => q4)) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h => q12)
                                      fun h => q3) (Tropic.fork q7 5 (fun h => pair X Y) fun h => pair X X - q14))) (Tropic.fork q7 10 (Tropic.fork q7 8 (Tropic.fork q7 7 (fun h => q14) fun h => pair X X) (Tropic.fork q7 9 (fun h =>
                                      q15 - pair Y X) fun h => pair Y X)) (Tropic.fork q7 12 (Tropic.fork q7 11 (fun h => q15) fun h => Tropic.Op.sub q7 q16 (q15 - pair Y X)) (Tropic.fork q7 13 (fun h => q16) fun h => pair Y Y - Scale.sum
                                      fun i => pair (b i) Y)))) (Tropic.fork q7 22 (Tropic.fork q7 18 (Tropic.fork q7 16 (Tropic.fork q7 15 (fun h => Scale.sum fun i => pair (b i) Y) fun h => pair Y Y) (Tropic.fork q7 17 (fun h =>
     (Scale.sum fun i => pair (a i) Y) - pair X Y) fun h => Scale.sum fun i => pair (a i) Y)) (Tropic.fork q7 20 (Tropic.fork q7 19 (fun h => Tropic.Op.sub q7 (max ((Scale.sum fun i => pair (a i) Y) - pair X Y) 0) ((Scale.sum fun i => pair
     (a i) Y) - pair X Y)) fun h => max ((Scale.sum fun i => pair (a i) Y) - pair X Y) 0) (Tropic.fork q7 21 (fun h => q17) fun h => Tropic.Op.sub q7 (pair Y X) (pair X Y)))) (Tropic.fork q7 26 (Tropic.fork q7 24 (Tropic.fork q7 23
     (fun h => energy X) fun h => energy Y) (Tropic.fork q7 25 (fun h => energy X + energy Y) fun h => energy X + energy Y - q3)) (Tropic.fork q7 28 (Tropic.fork q7 27 (fun h => Tropic.Op.sub q7 q12 (energy X + energy Y - q3)) fun h => q18)
     (Tropic.fork q7 29 (fun h => q19) fun h => pair X X + pair Y Y)))) }
   have q21 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q20 4 q3 59 rfl rfl) _ _ (Tropic.spot_intro q7 q20 5 (pair X Y) 59 rfl rfl) _ _ q13
   have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q20 _ _ (@Tropic.spot_intro q7 q20 6 _ 59 rfl rfl) q14 _ (@Tropic.spot_intro q7 q20 7 q14 59 rfl rfl) _ _ (@Tropic.spot_intro q7 q20 8 _ 59 rfl rfl) (@Tropic.Op.subRow q7 _ q14)) _
     (@Tropic.Lin.radd q7 q20 _ _ (@Tropic.spot_intro q7 q20 9 _ 59 rfl rfl) _ _ (@Tropic.spot_intro q7 q20 10 _ 59 rfl rfl) q15 _ (@Tropic.spot_intro q7 q20 11 q15 59 rfl rfl) (@Tropic.Op.subRow q7 q15 _))
   have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q20 _ (@Tropic.Lin.radd q7 q20 _ _ (@Tropic.spot_intro q7 q20 12 _ 59 rfl rfl) _ _ (@Tropic.spot_intro q7 q20 9 _ 59 rfl rfl) q16 _ (@Tropic.spot_intro q7 q20 13 q16 59 rfl rfl)
     (@Tropic.Op.subRow q7 q16 _))) _ (@Tropic.Lin.radd q7 q20 _ _ (@Tropic.spot_intro q7 q20 14 _ 59 rfl rfl) _ _ (@Tropic.spot_intro q7 q20 15 _ 59 rfl rfl) _ _ (@Tropic.spot_intro q7 q20 16 _ 59 rfl rfl) (@Tropic.Op.subRow q7 _ _))
   have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q20 _ _ (@Tropic.spot_intro q7 q20 17 _ 59 rfl rfl) _ _ (Tropic.spot_intro q7 q20 5 (pair X Y) 59 rfl rfl) _ _ (@Tropic.spot_intro q7 q20 18 _ 59 rfl rfl)
     (@Tropic.Op.subRow q7 _ _)) _ (@Tropic.Lin.rzNeg q7 q20 _ (@Tropic.Lin.radd q7 q20 _ _ (@Tropic.spot_intro q7 q20 19 _ 59 rfl rfl) _ _ (@Tropic.spot_intro q7 q20 17 _ 59 rfl rfl) _ _ (@Tropic.spot_intro q7 q20 20 _ 59 rfl rfl)
     (@Tropic.Op.subRow q7 _ _)))
   have q25 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q21 _ q22) _ (Tropic.Lin.rzPlus _ _ _ q23 _ q24)
   have q26 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q20 21 q17 59 rfl rfl) _ _ (Tropic.spot_intro q7 q20 11 q15 59 rfl rfl) _ _ (Tropic.spot_intro q7 q20 7 q14 59 rfl rfl) (Tropic.Op.subRow q7 q14 q15)
   have q27 := Tropic.Lin.rzPlus _ _ _ q26 _ (@Tropic.Lin.rzNeg q7 q20 _ (@Tropic.Lin.radd q7 q20 q9 _ (@Tropic.spot_intro q7 q20 0 q9 59 rfl rfl) _ _ (@Tropic.spot_intro q7 q20 15 _ 59 rfl rfl) _ _
     (@Tropic.spot_intro q7 q20 18 _ 59 rfl rfl) (@Tropic.Op.subRow q7 _ _)))
   have q28 := Tropic.Lin.rzPlus _ _ _ q27 _ (@Tropic.Lin.rzPlus q7 q20 _ (@Tropic.Lin.radd q7 q20 _ _ (@Tropic.spot_intro q7 q20 22 _ 59 rfl rfl) _ _ (Tropic.spot_intro q7 q20 5 (pair X Y) 59 rfl rfl) _ _
     (@Tropic.spot_intro q7 q20 10 _ 59 rfl rfl) (@Tropic.Op.subRow q7 _ _)) _ (@Tropic.Lin.radd q7 q20 _ _ (@Tropic.spot_intro q7 q20 23 _ 59 rfl rfl) _ _ (@Tropic.spot_intro q7 q20 24 _ 59 rfl rfl) _ _
     (@Tropic.spot_intro q7 q20 25 _ 59 rfl rfl) rfl))
   have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q20 _ (@Tropic.Lin.radd q7 q20 _ _ (@Tropic.spot_intro q7 q20 26 _ 59 rfl rfl) q3 _ (Tropic.spot_intro q7 q20 4 q3 59 rfl rfl) _ _ (@Tropic.spot_intro q7 q20 25 _ 59 rfl rfl)
     (@Tropic.Op.subRow q7 _ q3))) _ (@Tropic.Lin.radd q7 q20 _ _ (@Tropic.spot_intro q7 q20 27 _ 59 rfl rfl) _ _ (@Tropic.spot_intro q7 q20 26 _ 59 rfl rfl) q12 _ (@Tropic.spot_intro q7 q20 3 q12 59 rfl rfl) (@Tropic.Op.subRow q7 q12 _))
   have q30 := Tropic.Lin.rzPlus _ _ _ q29 _ (@Tropic.Lin.rzPlus q7 q20 _ (@Tropic.Lin.radd q7 q20 q18 _ (@Tropic.spot_intro q7 q20 28 q18 59 rfl rfl) _ _ (@Tropic.spot_intro q7 q20 8 _ 59 rfl rfl) _ _
     (@Tropic.spot_intro q7 q20 23 _ 59 rfl rfl) (@Tropic.Op.subRow q7 _ _)) _ (@Tropic.Lin.radd q7 q20 q19 _ (@Tropic.spot_intro q7 q20 29 q19 59 rfl rfl) _ _ (@Tropic.spot_intro q7 q20 16 _ 59 rfl rfl) _ _
     (@Tropic.spot_intro q7 q20 24 _ 59 rfl rfl) (@Tropic.Op.subRow q7 _ _)))
   have q31 := Tropic.Lin.rzPlus _ _ _ q25 _ (Tropic.Lin.rzPlus _ _ _ q28 _ q30)
   let q34 := Tropic.Step.two q7
   have q35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q20 _ (@Tropic.Lin.radd q7 q20 _ _ (@Tropic.spot_intro q7 q20 8 _ 59 rfl rfl) _ _ (@Tropic.spot_intro q7 q20 16 _ 59 rfl rfl) _ _
     (@Tropic.spot_intro q7 q20 30 _ 59 rfl rfl) rfl)) _ (@Tropic.Lin.rzPlus q7 q20 _ (@Tropic.Lin.radd q7 q20 q4 _ (Tropic.spot_intro q7 q20 2 q4 59 rfl rfl) q3 _ (Tropic.spot_intro q7 q20 4 q3 59 rfl rfl) _ _
     (@Tropic.spot_intro q7 q20 30 _ 59 rfl rfl) (@Tropic.Op.subRow q7 _ q3)) _ (@Tropic.Lin.radd q7 q20 _ _ (@Tropic.spot_intro q7 q20 23 _ 59 rfl rfl) _ _ (@Tropic.spot_intro q7 q20 24 _ 59 rfl rfl) _ _
     (@Tropic.spot_intro q7 q20 25 _ 59 rfl rfl) rfl))
   have q36 := Tropic.Lin.ofZero _ _ false q4 _ (Tropic.Lin.rzPlus _ _ _ q35 _ q30)
   have q39 := @Iff.mp _ (Tropic.Good q7 false false q18) (Tropic.Op.eqSub q7 (energy X) (pair X X)) (@rfl (Scale.R G) (energy X))
   have q40 := Tropic.Lin.ofGood _ _ false q4 true _ _ (Tropic.spot_intro q7 q20 28 q18 59 rfl rfl) q39
   have q41 := @Iff.mp _ (Tropic.Good q7 false false q19) (Tropic.Op.eqSub q7 (energy Y) (pair Y Y)) (@rfl (Scale.R G) (energy Y))
   have q42 := Tropic.Lin.ofGood _ _ false q4 true _ _ (Tropic.spot_intro q7 q20 29 q19 59 rfl rfl) q41
   have q43 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 28))) q40 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 29))) q42
   have q44 := Tropic.Lin.ofGood _ _ false q4 true _ _ (@Tropic.spot_intro q7 q20 27 _ 59 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q12 _) (@d2_formula G κ C E X Y))
   have q45 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 27))) q44 _ q43
   have q60 := @Score.le _ _ _ _ _ _ _ qi2 _ _ k _ (Cal.mild (@Score.cal _ _ _ _ _ _ _ qi1 _ _ h))
   have q61 := @Iff.mp _ (¬Tropic.Cmp q7 p q8 q16) (@Iff.refl _) q60
   have q69 := Tropic.Lin.ofZero _ _ true q12 _ q31
   have q81 := Tropic.Lin.ofGood _ _ true q12 false _ _ (@Tropic.spot_intro q7 q20 12 _ 59 rfl rfl) (@Tropic.Op.maxX q7 _ _)
   have q85 := g _ (Cal.mild (@Score.cal _ _ _ _ _ _ _ qi1 _ _ h))
   have q86 := @Iff.mp _ (¬Tropic.Cmp q7 p q8 q17) (@Iff.refl _) q85
   have q94 := Tropic.Lin.ofGood _ _ true q12 false _ _ (@Tropic.spot_intro q7 q20 19 _ 59 rfl rfl) (@Tropic.Op.maxX q7 _ _)
   have q96 := Tropic.spot_intro q7 q20 22 (Tropic.Op.sub q7 (pair Y X) (pair X Y)) 59 rfl rfl
   have q97 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q7 _ _) (@pair_comm G κ C E Y X))
   have q98 := Tropic.spot_intro q7 q20 27 (Tropic.Op.sub q7 q12 (energy X + energy Y - q3)) 59 rfl rfl
   have q99 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q12 _) (@d2_formula G κ C E X Y))
   have q100 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 22))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q96 q97) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 27))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q98 q99)
   have q101 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q7 q20 28 q18 59 rfl rfl) (Tropic.Step.of_zero _ _ true q39)
   have q102 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q7 q20 29 q19 59 rfl rfl) (Tropic.Step.of_zero _ _ true q41)
   have q103 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 28))) q101 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 29))) q102
   have q113 := Tropic.checked q7 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 3))))))) 59 rfl rfl
   have q115 := fun (q1 : ¬Much p q4 1) => have q47 := (fun (q46 : ¬Tropic.Cmp q7 p q8 q4) => q1 (@Iff.mpr _ _ (@Iff.refl _) q46) :); have q48 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q47)
     (Tropic.Step.cmp_z _ _ _ _ q10) :); have q50 := (fun (q33 : ¬Tropic.Cmp q7 q34 q4 q12) => have q37 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q20 3 q12 59 rfl rfl) q33 :);
     have q38 := (Tropic.Lin.plus _ _ _ _ _ q36 (Tropic.Pack.spot (Nat.pow 59 3)) q37 :); (Tropic.Lin.finish q7 q20 false q4 false (Tropic.Pack.spot (Nat.pow 59 2)) (Tropic.spot_intro q7 q20 2 q4 59 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 8)) (Tropic.Pack.spot (Nat.pow 59 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 30)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 2)) (Tropic.Pack.spot (Nat.pow 59 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 30)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 59 23)) (Tropic.Pack.spot (Nat.pow 59 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 25)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 26))
     (Tropic.Pack.spot (Nat.pow 59 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 25))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 27)) (Tropic.Pack.spot (Nat.pow 59 26))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 59 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 28)) (Tropic.Pack.spot (Nat.pow 59 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 23)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 59 29)) (Tropic.Pack.spot (Nat.pow 59 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 24))))))) (Tropic.Pack.spot (Nat.pow 59 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 27)))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 29)))))) (Tropic.Lin.plus _ _ _ _ _ q38 _ q45) 0 (@Tropic.checked q7 q20 _ 59 rfl rfl) q48 :) :);
     have q51 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q50) q48 :); have q53 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q20 1 q8 59 rfl rfl) _ _ (Tropic.spot_intro q7 q20 2 q4 59 rfl rfl)
     (Classical.byContradiction q47) (Tropic.Step.cmp_z _ _ _ _ q10) (Tropic.Mag.rootMark q7 p) :); have q56 := (fun (q32 : Tropic.Promo q7 true q12 (pair X X - q14)) => have q52 := (Tropic.Step.cmp_link _ q34 _ _
     (@Tropic.Step.promo_cmp q7 q12 _ _ q32) q51 :); have q54 := (Tropic.Mag.plus _ _ _ _ q53 _ (@Tropic.Mag.plus q7 q20 p _ (@Tropic.Mag.weak q7 q20 p q34 q4 _ (Tropic.spot_intro q7 q20 2 q4 59 rfl rfl) q12 _
     (Tropic.spot_intro q7 q20 3 q12 59 rfl rfl) (Classical.byContradiction q50) q48 (@Tropic.Mag.twoMark q7 p)) _ (@Tropic.Mag.weak q7 q20 p q34 q12 _ (Tropic.spot_intro q7 q20 3 q12 59 rfl rfl) _ _
     (@Tropic.spot_intro q7 q20 6 _ 59 rfl rfl) (@Tropic.Step.promo_cmp q7 q12 _ _ q32) q51 (@Tropic.Mag.twoMark q7 p))) :); have q55 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 q20 6 _ 59 rfl rfl) _ _
     (Tropic.spot_intro q7 q20 1 q8 59 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Score.eq G κ C E p F I qi1 a X h X (@Score.cal G κ C E p F I qi1 a X h))) q52 _ q54 (@Tropic.checked q7 q20 _ 59 rfl rfl) :); (Tropic.Mag.finish _ _ q55 :) :);
     have q57 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q7 q20 6 _ 59 rfl rfl) q56 :); have q63 := (fun (q59 : Tropic.Cmp q7 q34 q4 q16) => have q62 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q7 q20 13 q16 59 rfl rfl) _ _ (Tropic.spot_intro q7 q20 1 q8 59 rfl rfl) q61 (Tropic.Step.cmp_link _ _ _ _ q59 q48) _ (@Tropic.Mag.plus q7 q20 p _ q53 _ (@Tropic.Mag.weak q7 q20 p q34 q4 _
     (Tropic.spot_intro q7 q20 2 q4 59 rfl rfl) q16 _ (Tropic.spot_intro q7 q20 13 q16 59 rfl rfl) q59 q48 (@Tropic.Mag.twoMark q7 p))) (@Tropic.checked q7 q20 _ 59 rfl rfl) :); (Tropic.Mag.finish _ _ q62 :) :); have q66 := (fun
     (q58 : Tropic.Promo q7 true q12 q16) => have q64 := (Tropic.Step.cmp_link _ q34 _ _ (Tropic.Step.promo_cmp _ _ _ _ q58) q51 :); have q65 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q20 13 q16 59 rfl rfl) _ _
     (Tropic.spot_intro q7 q20 2 q4 59 rfl rfl) q63 q64 _ (@Tropic.Mag.plus q7 q20 q34 _ (@Tropic.Mag.weak q7 q20 q34 q34 q4 _ (Tropic.spot_intro q7 q20 2 q4 59 rfl rfl) q12 _ (Tropic.spot_intro q7 q20 3 q12 59 rfl rfl)
     (Classical.byContradiction q50) q48 (@Tropic.Mag.rootMark q7 q34)) _ (@Tropic.Mag.weak q7 q20 q34 q34 q12 _ (Tropic.spot_intro q7 q20 3 q12 59 rfl rfl) q16 _ (Tropic.spot_intro q7 q20 13 q16 59 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q58) q51 (@Tropic.Mag.rootMark q7 q34))) (@Tropic.checked q7 q20 _ 59 rfl rfl) :); (Tropic.Mag.finish _ _ q65 :) :); have q67 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q7 q20 13 q16 59 rfl rfl) q66 :); have q68 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 6))) q57 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 13))) q67 :); have q73 := (fun
     (q70 : Tropic.Promo q7 true q12 (pair Y Y - Scale.sum fun i => pair (b i) Y)) => have q71 := (Tropic.Mag.plus _ _ _ _ q53 _ (@Tropic.Mag.plus q7 q20 p _ (@Tropic.Mag.weak q7 q20 p q34 q4 _
     (Tropic.spot_intro q7 q20 2 q4 59 rfl rfl) q12 _ (Tropic.spot_intro q7 q20 3 q12 59 rfl rfl) (Classical.byContradiction q50) q48 (@Tropic.Mag.twoMark q7 p)) _ (@Tropic.Mag.weak q7 q20 p q34 q12 _
     (Tropic.spot_intro q7 q20 3 q12 59 rfl rfl) _ _ (@Tropic.spot_intro q7 q20 14 _ 59 rfl rfl) (@Tropic.Step.promo_cmp q7 q12 _ _ q70) q51 (@Tropic.Mag.twoMark q7 p))) :); have q72 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q7 q20 14 _ 59 rfl rfl) _ _ (Tropic.spot_intro q7 q20 1 q8 59 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Score.eq G κ C E p F' J qi2 b Y k Y (@Score.cal _ _ _ _ _ _ _ qi2 _ _ k))) (@Tropic.Step.cmp_link q7 q34 q12 _
     (@Tropic.Step.promo_cmp q7 q12 _ _ q70) q51) _ q71 (@Tropic.checked q7 q20 _ 59 rfl rfl) :); (Tropic.Mag.finish _ _ q72 :) :); have q74 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q7 q20 14 _ 59 rfl rfl) q73 :);
     have q78 := (fun (q75 : Tropic.Promo q7 true q12 (max ((Scale.sum fun i => pair (a i) Y) - pair X Y) 0)) => have q76 := (Tropic.Mag.plus _ _ _ _ q53 _ (@Tropic.Mag.plus q7 q20 p _ (@Tropic.Mag.weak q7 q20 p q34 q4 _
     (Tropic.spot_intro q7 q20 2 q4 59 rfl rfl) q12 _ (Tropic.spot_intro q7 q20 3 q12 59 rfl rfl) (Classical.byContradiction q50) q48 (@Tropic.Mag.twoMark q7 p)) _ (@Tropic.Mag.weak q7 q20 p q34 q12 _
     (Tropic.spot_intro q7 q20 3 q12 59 rfl rfl) _ _ (@Tropic.spot_intro q7 q20 20 _ 59 rfl rfl) (@Tropic.Step.promo_cmp q7 q12 _ _ q75) q51 (@Tropic.Mag.twoMark q7 p))) :); have q77 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q7 q20 20 _ 59 rfl rfl) _ _ (Tropic.spot_intro q7 q20 1 q8 59 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Score.le G κ C E p F I qi1 a X h Y (Cal.mild (@Score.cal _ _ _ _ _ _ _ qi2 _ _ k))))
     (@Tropic.Step.cmp_link q7 q34 q12 _ (@Tropic.Step.promo_cmp q7 q12 _ _ q75) q51) _ q76 (@Tropic.checked q7 q20 _ 59 rfl rfl) :); (Tropic.Mag.finish _ _ q77 :) :); have q79 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (@Tropic.spot_intro q7 q20 20 _ 59 rfl rfl) q78 :); have q80 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 14))) q74 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 20))) q79 :);
     have q82 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 59 12)) q81 _ q80 :); have q83 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q69 _ q68) _ q82 :); have q90 := (fun (q84 : Tropic.Promo q7 true q12 q17) =>
     have q87 := (Tropic.Step.cmp_link _ q34 _ _ (Tropic.Step.promo_cmp _ _ _ _ q84) q51 :); have q88 := (Tropic.Mag.plus _ _ _ _ q53 _ (@Tropic.Mag.plus q7 q20 p _ (@Tropic.Mag.weak q7 q20 p q34 q4 _
     (Tropic.spot_intro q7 q20 2 q4 59 rfl rfl) q12 _ (Tropic.spot_intro q7 q20 3 q12 59 rfl rfl) (Classical.byContradiction q50) q48 (@Tropic.Mag.twoMark q7 p)) _ (@Tropic.Mag.weak q7 q20 p q34 q12 _
     (Tropic.spot_intro q7 q20 3 q12 59 rfl rfl) q17 _ (Tropic.spot_intro q7 q20 21 q17 59 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q84) q51 (@Tropic.Mag.twoMark q7 p))) :); have q89 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q7 q20 21 q17 59 rfl rfl) _ _ (Tropic.spot_intro q7 q20 1 q8 59 rfl rfl) q86 q87 _ q88 (@Tropic.checked q7 q20 _ 59 rfl rfl) :); (Tropic.Mag.finish _ _ q89 :) :); have q91 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q7 q20 21 q17 59 rfl rfl) q90 :); have q108 := (fun (q105 : Tropic.Good q7 true true q12) => have q106 := (Tropic.Step.sign_zero q7 q12 (@d2_nonneg G κ C E X Y) q105 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q50) q48 q106 :) :); have q110 := (fun (q11 : ¬Tropic.Promo q7 false q12 q9) => have q92 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q20 0 q9 59 rfl rfl) q11 :);
     have q93 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 21))) q91 (Tropic.Pack.spot (Nat.pow 59 0)) q92 :); have q95 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 59 19)) q94 _ q93 :);
     have q104 := (Tropic.Lin.plus _ _ _ _ _ q95 _ (Tropic.Lin.plus _ _ _ _ _ q100 _ q103) :); (Tropic.Lin.finish q7 q20 true q12 true (Tropic.Pack.spot (Nat.pow 59 3)) (@Tropic.spot_intro q7 _ 3 q12 59 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 59 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 59 5)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 6)) (Tropic.Pack.spot (Nat.pow 59 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 8)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 59 9)) (Tropic.Pack.spot (Nat.pow 59 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 11)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 59 12)) (Tropic.Pack.spot (Nat.pow 59 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 14)) (Tropic.Pack.spot (Nat.pow 59 15))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 59 16))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 17)) (Tropic.Pack.spot (Nat.pow 59 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 18)))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 19)) (Tropic.Pack.spot (Nat.pow 59 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 20)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 21)) (Tropic.Pack.spot (Nat.pow 59 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 59 0)) (Tropic.Pack.spot (Nat.pow 59 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 18)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 22)) (Tropic.Pack.spot (Nat.pow 59 5)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 23)) (Tropic.Pack.spot (Nat.pow 59 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 25))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 26)) (Tropic.Pack.spot (Nat.pow 59 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 25))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 27)) (Tropic.Pack.spot (Nat.pow 59 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 28))
     (Tropic.Pack.spot (Nat.pow 59 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 23)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 29)) (Tropic.Pack.spot (Nat.pow 59 16))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 59 24)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 13))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 12)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 20)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 19)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 59 21))) (Tropic.Pack.spot (Nat.pow 59 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 27)))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 59 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 29))))))) (Tropic.Lin.plus _ _ _ _ _ q83 _ q104) 0 (@Tropic.checked q7 q20 _ 59 rfl rfl) q108 :) :); have q111 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q110) :); have q112 := (Tropic.Mag.plus _ _ _ _ q53 _ (@Tropic.Mag.plus q7 q20 p _ (@Tropic.Mag.weak q7 q20 p q34 q4 _ (Tropic.spot_intro q7 q20 2 q4 59 rfl rfl) q12 _
     (Tropic.spot_intro q7 q20 3 q12 59 rfl rfl) (Classical.byContradiction q50) q48 (@Tropic.Mag.twoMark q7 p)) _ (@Tropic.Mag.weak q7 q20 p q34 q12 _ (Tropic.spot_intro q7 q20 3 q12 59 rfl rfl) q9 _
     (Tropic.spot_intro q7 q20 0 q9 59 rfl rfl) q111 q51 (@Tropic.Mag.twoMark q7 p))) :); have q114 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q20 0 q9 59 rfl rfl) _ _ (Tropic.spot_intro q7 q20 1 q8 59 rfl rfl) q10
     (Tropic.Step.cmp_link _ q34 _ _ q111 q51) _ q112 q113 :); (Tropic.Mag.finish _ _ q114 :)
   exact Classical.byContradiction q115)

theorem cal_of_support (l : Legal a) (c : G.res (hcard I) ≼ₐ[p] 1)
    (ha : ∀ i, F.Cal (a i)) (m : X.Mild p)
    (s : ∀ Z, Z.Mild p → Scale.sum (fun i => (a i).pair Z) ≤ₐ[p] X.pair Z) :
    F.Cal X := by
  refine ⟨m, ?_⟩
  intro y y' k
  have zero : Scale.sum (fun i => (a i).pair y) + Scale.sum (fun i => (a i).pair y') =ₐ[p] 0 := by
    (suffices q0 : ∀ (i : NSA.Obj.El I), AlmostEq p (pair (a i) y + pair (a i) y') 0 from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        have q6 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El I) (q3 : Plot q2) => have q4 := (Plot.app (@legal_pair G κ C E q1) (Plot.app (l q1) q3) :); have q5 := (@legal_auto _ _ _ (@Ray.instAllLegal G κ C E) y q1 :);
          (Plot.app q4 q5 :)
        have q7 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => pair (a i) y) q6
        have q8 := @Scale.small_hFinite _ _ qi1
        have q9 := @testable_sub _ (@HFinset.pred I (@HFinset.univ I q8)) (@Scale.Small.testable _ _ qi1)
        have q10 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q9
        have q11 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ qi1)
        have q12 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) Scale.sum (@instSummatorRElReval I G (@HMeasure.count I (@HFinset.univ I q8)) _ _) (fun i => pair (a i) y) q7
        have q18 := fun (q13 : Probe) (q14 : NSA.Obj.El q13.obj → NSA.Obj.El I) (q15 : Plot q14) => have q16 := (Plot.app (@legal_pair G κ C E q13) (Plot.app (l q13) q15) :); have q17 := (@legal_auto _ _ _
          (@Ray.instAllLegal G κ C E) y' q13 :); (Plot.app q16 q17 :)
        have q19 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => pair (a i) y') q18
        have q20 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) Scale.sum (@instSummatorRElReval I G (@HMeasure.count I (@HFinset.univ I q8)) _ _) (fun i => pair (a i) y') q19
        have q21 := @Sums.zero (Scale.R G) Scale.instFieldR (NSA.Obj.El I) Scale.sum (@instSummatorRElReval I G (@HMeasure.count I (@HFinset.univ I q8)) _ _)
        have q22 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q10 q11 _ (@instSupportCount I (@HFinset.univ I q8))
        have q23 := @Scale.instIsStrictOrderedRingR G
        have q24 := @instDisplayRElRevalCountUnivModerateResHnatCastRealHcard._proof_1 _ _ q8 q11
        have q25 := @instDisplayRElRevalCountUnivModerateResHnatCastRealHcard _ _ q8 (@Scale.Small.testable _ _ qi1) q11
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendAlmostEqOfDisplay Scale.sum false p) _ _ _ _ (Sums.add _ q12 q20) q21 c q0))
    intro i
    exact (ha i).splits k
  have u := (F.beam k).opp
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q3 := @Scale.instIsStrictOrderedRingR G
   let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
   let q5 := Tropic.Step.two q4
   let q6 := pair X y + pair X y' - 0
   let q7 := Scale.sum fun i => pair (a i) y
   let q8 := max (q7 - pair X y) 0
   let q9 := Tropic.Step.one q4
   have q10 := @Iff.mp _ (¬Tropic.Cmp q4 p q9 q8) (@Iff.refl _) (s _ (Opp.fst u))
   let q13 := Scale.sum fun i => pair (a i) y'
   let q14 := max (q13 - pair X y') 0
   have q15 := @Iff.mp _ (¬Tropic.Cmp q4 p q9 q14) (@Iff.refl _) (s _ (Opp.snd u))
   let q17 := Tropic.Op.sub q4 q14 (q13 - pair X y')
   let q18 := q7 + q13 - 0
   let q19 := max q6 0
   let q20 := Tropic.Op.sub q4 q8 (q7 - pair X y)
   let q21 : (Tropic.Basis q4) := { base := 39, env := Tropic.fork q4 9 (Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q8) fun h => q6) (Tropic.fork q4 2 (fun h => q17) (Tropic.fork q4 3 (fun h => q9) fun h => pair X y)))
                                      (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => pair X y') fun h => pair X y + pair X y') (Tropic.fork q4 7 (fun h => Tropic.Step.zero q4) (Tropic.fork q4 8 (fun h => q7) fun h => q13))))
                                      (Tropic.fork q4 14 (Tropic.fork q4 11 (Tropic.fork q4 10 (fun h => q7 + q13) fun h => q18) (Tropic.fork q4 12 (fun h => Tropic.Op.sub q4 q19 q6) (Tropic.fork q4 13 (fun h => q19) fun h =>
     q7 - pair X y))) (Tropic.fork q4 16 (Tropic.fork q4 15 (fun h => q20) fun h => q13 - pair X y') (Tropic.fork q4 17 (fun h => q14) (Tropic.fork q4 18 (fun h => Tropic.Op.sub q4 q14 (Tropic.Step.zero q4)) fun h => Tropic.Op.sub q4 q8
     (Tropic.Step.zero q4))))) }
   have q24 := Tropic.checked q4 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 1))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 1)))))) 39 rfl rfl
   have q28 := Tropic.spot_intro q4 q21 7 (Tropic.Step.zero q4) 39 rfl rfl
   have q29 := Tropic.spot_intro q4 q21 6 (pair X y + pair X y') 39 rfl rfl
   have q30 := Tropic.Op.subRow q4 (pair X y + pair X y') (Tropic.Step.zero q4)
   have q31 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q21 1 q6 39 rfl rfl) _ _ q28 _ _ q29 q30
   have q32 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q21 _ (@Tropic.Lin.radd q4 q21 _ _ (@Tropic.spot_intro q4 q21 4 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q4 q21 5 _ 39 rfl rfl) _ _
     (@Tropic.spot_intro q4 q21 6 _ 39 rfl rfl) rfl)) _ q31
   have q33 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q21 _ (@Tropic.Lin.radd q4 q21 q18 _ (@Tropic.spot_intro q4 q21 11 q18 39 rfl rfl) _ _ q28 _ _ (@Tropic.spot_intro q4 q21 10 _ 39 rfl rfl) (@Tropic.Op.subRow q4 _ _))) _
     (@Tropic.Lin.rzNeg q4 q21 _ (@Tropic.Lin.radd q4 q21 _ _ (@Tropic.spot_intro q4 q21 12 _ 39 rfl rfl) q6 _ (Tropic.spot_intro q4 q21 1 q6 39 rfl rfl) q19 _ (@Tropic.spot_intro q4 q21 13 q19 39 rfl rfl) (@Tropic.Op.subRow q4 q19 q6)))
   have q34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q21 q7 _ (@Tropic.spot_intro q4 q21 8 q7 39 rfl rfl) q13 _ (@Tropic.spot_intro q4 q21 9 q13 39 rfl rfl) _ _ (@Tropic.spot_intro q4 q21 10 _ 39 rfl rfl) rfl) _ q33
   have q35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q21 _ _ (@Tropic.spot_intro q4 q21 14 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q4 q21 4 _ 39 rfl rfl) q7 _ (@Tropic.spot_intro q4 q21 8 q7 39 rfl rfl) (@Tropic.Op.subRow q4 q7 _)) _
     (@Tropic.Lin.rzNeg q4 q21 _ (@Tropic.Lin.radd q4 q21 q20 _ (@Tropic.spot_intro q4 q21 15 q20 39 rfl rfl) _ _ (@Tropic.spot_intro q4 q21 14 _ 39 rfl rfl) q8 _ (Tropic.spot_intro q4 q21 0 q8 39 rfl rfl) (@Tropic.Op.subRow q4 q8 _)))
   have q36 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q21 _ (@Tropic.Lin.radd q4 q21 q17 _ (Tropic.spot_intro q4 q21 2 q17 39 rfl rfl) _ _ (@Tropic.spot_intro q4 q21 16 _ 39 rfl rfl) q14 _
     (@Tropic.spot_intro q4 q21 17 q14 39 rfl rfl) (@Tropic.Op.subRow q4 q14 _))) _ (@Tropic.Lin.radd q4 q21 _ _ (@Tropic.spot_intro q4 q21 18 _ 39 rfl rfl) _ _ q28 q14 _ (@Tropic.spot_intro q4 q21 17 q14 39 rfl rfl)
     (@Tropic.Op.subRow q4 q14 _))
   have q37 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q21 _ _ (@Tropic.spot_intro q4 q21 16 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q4 q21 5 _ 39 rfl rfl) q13 _ (@Tropic.spot_intro q4 q21 9 q13 39 rfl rfl)
     (@Tropic.Op.subRow q4 q13 _)) _ q36
   have q38 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q32 _ q34) _ (Tropic.Lin.rzPlus _ _ _ q35 _ q37)
   have q39 := Tropic.Step.of_zero _ _ true (@Eq.refl (Scale.R G) (Tropic.Step.zero q4))
   have q40 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q17 _ q38) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7))) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q28 q39)
   have q43 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q21 _ (@Tropic.Lin.radd q4 q21 q7 _ (@Tropic.spot_intro q4 q21 8 q7 39 rfl rfl) q13 _ (@Tropic.spot_intro q4 q21 9 q13 39 rfl rfl) _ _
     (@Tropic.spot_intro q4 q21 10 _ 39 rfl rfl) rfl)) _ (@Tropic.Lin.radd q4 q21 q18 _ (Tropic.spot_intro q4 q21 11 q18 39 rfl rfl) _ _ q28 _ _ (@Tropic.spot_intro q4 q21 10 _ 39 rfl rfl) (@Tropic.Op.subRow q4 _ _))
   have q44 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q4 q21 _ (@Tropic.Lin.radd q4 q21 _ _ (@Tropic.spot_intro q4 q21 4 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q4 q21 5 _ 39 rfl rfl) _ _ q29 rfl) _
     (@Tropic.Lin.rzNeg q4 q21 _ q31)) _ q43
   have q45 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q21 _ (@Tropic.Lin.radd q4 q21 _ _ (@Tropic.spot_intro q4 q21 14 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q4 q21 4 _ 39 rfl rfl) q7 _ (@Tropic.spot_intro q4 q21 8 q7 39 rfl rfl)
     (@Tropic.Op.subRow q4 q7 _))) _ (@Tropic.Lin.radd q4 q21 q20 _ (@Tropic.spot_intro q4 q21 15 q20 39 rfl rfl) _ _ (@Tropic.spot_intro q4 q21 14 _ 39 rfl rfl) q8 _ (Tropic.spot_intro q4 q21 0 q8 39 rfl rfl) (@Tropic.Op.subRow q4 q8 _))
   have q46 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q21 _ (@Tropic.Lin.radd q4 q21 _ _ (@Tropic.spot_intro q4 q21 16 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q4 q21 5 _ 39 rfl rfl) q13 _ (@Tropic.spot_intro q4 q21 9 q13 39 rfl rfl)
     (@Tropic.Op.subRow q4 q13 _))) _ (@Tropic.Lin.radd q4 q21 q17 _ (Tropic.spot_intro q4 q21 2 q17 39 rfl rfl) _ _ (@Tropic.spot_intro q4 q21 16 _ 39 rfl rfl) q14 _ (@Tropic.spot_intro q4 q21 17 q14 39 rfl rfl)
     (@Tropic.Op.subRow q4 q14 _))
   have q47 := Tropic.Lin.rzPlus _ _ _ q44 _ (Tropic.Lin.rzPlus _ _ _ q45 _ q46)
   have q54 := Tropic.Lin.ofZero _ _ false q6 _ q47
   have q57 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q21 _ _ (@Tropic.spot_intro q4 q21 16 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q4 q21 5 _ 39 rfl rfl) q13 _ (@Tropic.spot_intro q4 q21 9 q13 39 rfl rfl)
     (@Tropic.Op.subRow q4 q13 _)) _ (@Tropic.Lin.rzNeg q4 q21 _ (@Tropic.Lin.radd q4 q21 q17 _ (Tropic.spot_intro q4 q21 2 q17 39 rfl rfl) _ _ (@Tropic.spot_intro q4 q21 16 _ 39 rfl rfl) q14 _ (Tropic.spot_intro q4 q21 17 q14 39 rfl rfl)
     (@Tropic.Op.subRow q4 q14 _)))
   have q58 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q21 _ _ (@Tropic.spot_intro q4 q21 19 _ 39 rfl rfl) _ _ q28 q8 _ (Tropic.spot_intro q4 q21 0 q8 39 rfl rfl) (@Tropic.Op.subRow q4 q8 _)) _ q57
   have q59 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q32 _ q34) _ (Tropic.Lin.rzPlus _ _ _ q35 _ q58)
   have q60 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q20 _ q59) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7))) (Tropic.Lin.ofGood _ _ _ q20 _ _ _ q28 q39)
   have q72 := Tropic.Lin.ofGood _ _ true q20 false _ _ (@Tropic.spot_intro q4 q21 12 _ 39 rfl rfl) (Tropic.Op.maxX q4 q6 (Tropic.Step.zero q4))
   have q73 := Tropic.spot_intro q4 q21 19 (Tropic.Op.sub q4 q8 (Tropic.Step.zero q4)) 39 rfl rfl
   have q77 := Tropic.Lin.ofGood _ _ true q20 false _ _ (Tropic.spot_intro q4 q21 2 q17 39 rfl rfl) (@Tropic.Op.maxX q4 _ _)
   have q112 := Tropic.Lin.ofGood _ _ true q17 false _ _ (@Tropic.spot_intro q4 q21 12 _ 39 rfl rfl) (Tropic.Op.maxX q4 q6 (Tropic.Step.zero q4))
   have q114 := Tropic.Lin.ofGood _ _ true q17 false _ _ (Tropic.spot_intro q4 q21 15 q20 39 rfl rfl) (@Tropic.Op.maxX q4 _ _)
   have q115 := Tropic.spot_intro q4 q21 18 (Tropic.Op.sub q4 q14 (Tropic.Step.zero q4)) 39 rfl rfl
   have q128 := Tropic.checked q4 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2)))))) 39 rfl rfl
   have q130 := fun (q1 : ¬Splits p X y y') => have q12 := (fun (q11 : ¬Tropic.Cmp q4 p q9 q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q11) :); have q16 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q12)
     (Tropic.Step.cmp_z _ _ _ _ q15) :); have q22 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q21 3 q9 39 rfl rfl) _ _ (Tropic.spot_intro q4 q21 1 q6 39 rfl rfl) (Classical.byContradiction q12) (Tropic.Step.cmp_z _ _ _ _ q15)
     (Tropic.Mag.rootMark q4 p) :); have q26 := (fun (q2 : Tropic.Cmp q4 q5 q6 q8) => have q23 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q21 1 q6 39 rfl rfl) _ _ (Tropic.spot_intro q4 q21 0 q8 39 rfl rfl) q2 q16
     (Tropic.Mag.twoMark q4 p) :); have q25 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q21 0 q8 39 rfl rfl) _ _ (Tropic.spot_intro q4 q21 3 q9 39 rfl rfl) q10 (Tropic.Step.cmp_link _ _ _ _ q2 q16) _
     (Tropic.Mag.plus _ _ _ _ q22 _ q23) q24 :); (Tropic.Mag.finish _ _ q25 :) :); have q50 := (fun (q48 : Tropic.Cmp q4 q5 q6 q18) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q4 q21 p p q18 _
     (Tropic.spot_intro q4 q21 11 q18 39 rfl rfl) q9 _ (Tropic.spot_intro q4 q21 3 q9 39 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) zero) (@Tropic.Step.cmp_link q4 q5 q6 q18 q48 q16) _ (@Tropic.Mag.plus q4 q21 p _ q22 _
     (@Tropic.Mag.weak q4 q21 p q5 q6 _ (Tropic.spot_intro q4 q21 1 q6 39 rfl rfl) q18 _ (Tropic.spot_intro q4 q21 11 q18 39 rfl rfl) q48 q16 (Tropic.Mag.twoMark q4 p))) (@Tropic.checked q4 q21 _ 39 rfl rfl)) :);
     have q51 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q21 11 q18 39 rfl rfl) q50 :); have q52 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q21 0 q8 39 rfl rfl) q26 :);
     have q53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 11))) q51 (Tropic.Pack.spot (Nat.pow 39 0)) q52 :); have q88 := (fun (q55 : Tropic.Cmp q4 q5 q6 q20) => have q64 := (fun
     (q61 : Tropic.Promo q4 false q20 q18) => have q62 := (Tropic.Step.cmp_link _ q5 _ _ (Tropic.Step.promo_cmp _ _ _ _ q61) (Tropic.Step.cmp_link _ _ _ _ q55 q16) :); have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q4 q21 11 q18 39 rfl rfl) _ _ (Tropic.spot_intro q4 q21 1 q6 39 rfl rfl) q50 q62 _ (@Tropic.Mag.plus q4 q21 q5 _ (@Tropic.Mag.weak q4 q21 q5 q5 q6 _ (Tropic.spot_intro q4 q21 1 q6 39 rfl rfl) q20 _
     (Tropic.spot_intro q4 q21 15 q20 39 rfl rfl) q55 q16 (@Tropic.Mag.rootMark q4 q5)) _ (@Tropic.Mag.weak q4 q21 q5 q5 q20 _ (Tropic.spot_intro q4 q21 15 q20 39 rfl rfl) q18 _ (Tropic.spot_intro q4 q21 11 q18 39 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q61) (Tropic.Step.cmp_link _ _ _ _ q55 q16) (@Tropic.Mag.rootMark q4 q5))) (@Tropic.checked q4 q21 _ 39 rfl rfl) :); (Tropic.Mag.finish _ _ q63 :) :); have q65 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q4 q21 11 q18 39 rfl rfl) q64 :); have q69 := (fun (q66 : Tropic.Promo q4 true q20 q19) => have q67 := (Tropic.Step.cmp_link _ q5 _ _ (Tropic.Step.promo_cmp _ _ _ _ q66) (Tropic.Step.cmp_link _ _ _ _ q55 q16) :);
     have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q21 13 q19 39 rfl rfl) _ _ (Tropic.spot_intro q4 q21 3 q9 39 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Opp.upper G κ C E p y y' X u m)) q67 _
     (@Tropic.Mag.plus q4 q21 p _ q22 _ (@Tropic.Mag.plus q4 q21 p _ (@Tropic.Mag.weak q4 q21 p q5 q6 _ (Tropic.spot_intro q4 q21 1 q6 39 rfl rfl) q20 _ (Tropic.spot_intro q4 q21 15 q20 39 rfl rfl) q55 q16 (Tropic.Mag.twoMark q4 p)) _
     (@Tropic.Mag.weak q4 q21 p q5 q20 _ (Tropic.spot_intro q4 q21 15 q20 39 rfl rfl) q19 _ (Tropic.spot_intro q4 q21 13 q19 39 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q66) (Tropic.Step.cmp_link _ _ _ _ q55 q16) (Tropic.Mag.twoMark q4 p))))
     (@Tropic.checked q4 q21 _ 39 rfl rfl) :); (Tropic.Mag.finish _ _ q68 :) :); have q70 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q21 13 q19 39 rfl rfl) q69 :); have q71 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 39 11)) q65 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 13))) q70 :); have q74 := (Tropic.Step.of_zero _ (Tropic.Op.sub q4 q8 (Tropic.Step.zero q4)) true (@Tropic.Op.maxComp q4 _ _
     (Tropic.Step.cmp_link _ _ _ _ q55 q16)) :); have q75 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 12)) q72 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 19))) (Tropic.Lin.ofGood _ _ _ q20 _ _ _ q73 q74) :);
     have q82 := (fun (q80 : Tropic.Good q4 true true q20) => have q81 := (Tropic.Step.sign_zero _ q20 (@Tropic.Op.maxX q4 _ _) q80 :); (Tropic.Step.cmp_link _ _ _ _ q55 q16 q81 :) :); have q84 := (fun
     (q56 : ¬Tropic.Promo q4 true q20 q14) => have q76 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q21 17 q14 39 rfl rfl) q56 :); have q78 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 17))) q76
     (Tropic.Pack.spot (Nat.pow 39 2)) q77 :); have q79 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q60 _ q71) _ (Tropic.Lin.plus _ _ _ _ _ q75 _ q78) :); (Tropic.Lin.finish q4 q21 true q20 true (Tropic.Pack.spot
     (Nat.pow 39 15)) (Tropic.spot_intro q4 q21 15 q20 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 39 4)) (Tropic.Pack.spot (Nat.pow 39 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 1)) (Tropic.Pack.spot (Nat.pow 39 7)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 8)) (Tropic.Pack.spot (Nat.pow 39 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 10))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 11)) (Tropic.Pack.spot (Nat.pow 39 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 10))))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 12)) (Tropic.Pack.spot (Nat.pow 39 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 13)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 39 14)) (Tropic.Pack.spot (Nat.pow 39 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 15)) (Tropic.Pack.spot
     (Nat.pow 39 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 0)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 19)) (Tropic.Pack.spot (Nat.pow 39 7))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 39 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 16)) (Tropic.Pack.spot (Nat.pow 39 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 9)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 2)) (Tropic.Pack.spot (Nat.pow 39 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 17))))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 39 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 19)))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 17))) (Tropic.Pack.spot (Nat.pow 39 2))))) q79 0 (@Tropic.checked q4 q21 _ 39 rfl rfl) q82 :) :); have q85 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q84) :);
     have q86 := (Tropic.Step.cmp_link _ q5 _ _ q85 (Tropic.Step.cmp_link _ _ _ _ q55 q16) :); have q87 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q21 17 q14 39 rfl rfl) _ _
     (Tropic.spot_intro q4 q21 3 q9 39 rfl rfl) q15 q86 _ (@Tropic.Mag.plus q4 q21 p _ q22 _ (@Tropic.Mag.plus q4 q21 p _ (@Tropic.Mag.weak q4 q21 p q5 q6 _ (Tropic.spot_intro q4 q21 1 q6 39 rfl rfl) q20 _
     (Tropic.spot_intro q4 q21 15 q20 39 rfl rfl) q55 q16 (Tropic.Mag.twoMark q4 p)) _ (@Tropic.Mag.weak q4 q21 p q5 q20 _ (Tropic.spot_intro q4 q21 15 q20 39 rfl rfl) q14 _ (Tropic.spot_intro q4 q21 17 q14 39 rfl rfl) q85
     (Tropic.Step.cmp_link _ _ _ _ q55 q16) (Tropic.Mag.twoMark q4 p)))) (@Tropic.checked q4 q21 _ 39 rfl rfl) :); (Tropic.Mag.finish _ _ q87 :) :); have q89 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q4 q21 15 q20 39 rfl rfl) q88 :); have q92 := (fun (q90 : Tropic.Cmp q4 q5 q6 q14) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q4 q21 p p q14 _ (Tropic.spot_intro q4 q21 17 q14 39 rfl rfl) q9 _
     (Tropic.spot_intro q4 q21 3 q9 39 rfl rfl) q15 (@Tropic.Step.cmp_link q4 q5 q6 q14 q90 q16) _ (@Tropic.Mag.plus q4 q21 p _ q22 _ (@Tropic.Mag.weak q4 q21 p q5 q6 _ (Tropic.spot_intro q4 q21 1 q6 39 rfl rfl) q14 _
     (Tropic.spot_intro q4 q21 17 q14 39 rfl rfl) q90 q16 (Tropic.Mag.twoMark q4 p))) (@Tropic.checked q4 q21 _ 39 rfl rfl)) :); have q93 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q21 17 q14 39 rfl rfl) q92 :);
     have q99 := (fun (q42 : ¬Tropic.Cmp q4 q5 q6 q17) => have q94 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q21 2 q17 39 rfl rfl) q42 :); have q95 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 17)) q93
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2))) q94 :); have q96 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 15))) q89 _ q95 :); have q97 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.plus _ _ _ _ _ q54 _ q53) _ q96 :); (Tropic.Lin.finish q4 q21 false q6 true (Tropic.Pack.spot (Nat.pow 39 1)) (Tropic.spot_intro q4 q21 1 q6 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 4)) (Tropic.Pack.spot (Nat.pow 39 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 6)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 1)) (Tropic.Pack.spot (Nat.pow 39 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 6)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 39 8)) (Tropic.Pack.spot (Nat.pow 39 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 11)) (Tropic.Pack.spot (Nat.pow 39 7))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 39 10)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 14)) (Tropic.Pack.spot (Nat.pow 39 4))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 39 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 15)) (Tropic.Pack.spot (Nat.pow 39 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 16)) (Tropic.Pack.spot (Nat.pow 39 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 2)) (Tropic.Pack.spot
     (Nat.pow 39 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 17))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 11))) (Tropic.Pack.spot (Nat.pow 39 0)))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 39 15))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 17)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2)))))) q97 0 (@Tropic.checked q4 q21 _ 39 rfl rfl) q16 :) :);
     have q100 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q99) q16 :); have q103 := (fun (q41 : Tropic.Promo q4 false q17 q18) => have q101 := (Tropic.Step.cmp_link _ q5 _ _ (Tropic.Step.promo_cmp _ _ _ _ q41) q100 :);
     have q102 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q21 11 q18 39 rfl rfl) _ _ (Tropic.spot_intro q4 q21 3 q9 39 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) zero) q101 _ (@Tropic.Mag.plus q4 q21 p _ q22 _
     (@Tropic.Mag.plus q4 q21 p _ (@Tropic.Mag.weak q4 q21 p q5 q6 _ (Tropic.spot_intro q4 q21 1 q6 39 rfl rfl) q17 _ (Tropic.spot_intro q4 q21 2 q17 39 rfl rfl) (Classical.byContradiction q99) q16 (Tropic.Mag.twoMark q4 p)) _
     (@Tropic.Mag.weak q4 q21 p q5 q17 _ (Tropic.spot_intro q4 q21 2 q17 39 rfl rfl) q18 _ (Tropic.spot_intro q4 q21 11 q18 39 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q41) q100 (Tropic.Mag.twoMark q4 p))))
     (@Tropic.checked q4 q21 _ 39 rfl rfl) :); (Tropic.Mag.finish _ _ q102 :) :); have q104 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q21 11 q18 39 rfl rfl) q103 :); have q108 := (fun
     (q105 : Tropic.Promo q4 true q17 q19) => have q106 := (Tropic.Step.cmp_link _ q5 _ _ (Tropic.Step.promo_cmp _ _ _ _ q105) q100 :); have q107 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q21 13 q19 39 rfl rfl) _ _
     (Tropic.spot_intro q4 q21 3 q9 39 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Opp.upper G κ C E p y y' X u m)) q106 _ (@Tropic.Mag.plus q4 q21 p _ q22 _ (@Tropic.Mag.plus q4 q21 p _ (@Tropic.Mag.weak q4 q21 p q5 q6 _
     (Tropic.spot_intro q4 q21 1 q6 39 rfl rfl) q17 _ (Tropic.spot_intro q4 q21 2 q17 39 rfl rfl) (Classical.byContradiction q99) q16 (Tropic.Mag.twoMark q4 p)) _ (@Tropic.Mag.weak q4 q21 p q5 q17 _
     (Tropic.spot_intro q4 q21 2 q17 39 rfl rfl) q19 _ (Tropic.spot_intro q4 q21 13 q19 39 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q105) q100 (Tropic.Mag.twoMark q4 p)))) (@Tropic.checked q4 q21 _ 39 rfl rfl) :);
     (Tropic.Mag.finish _ _ q107 :) :); have q109 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q21 13 q19 39 rfl rfl) q108 :); have q110 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 11)) q104 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 39 13))) q109 :); have q116 := (Tropic.Step.of_zero _ (Tropic.Op.sub q4 q14 (Tropic.Step.zero q4)) true (@Tropic.Op.maxComp q4 _ _ q100) :); have q117 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 39 15)) q114 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 18))) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q115 q116) :); have q122 := (fun (q119 : Tropic.Good q4 true true q17) => have q120 := (Tropic.Step.sign_zero _ q17
     (@Tropic.Op.maxX q4 _ _) q119 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q99) q16 q120 :) :); have q124 := (fun (q27 : ¬Tropic.Promo q4 true q17 q8) => have q111 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q4 q21 0 q8 39 rfl rfl) q27 :); have q113 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 12)) q112 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 0))) q111 :); have q118 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.plus _ _ _ _ _ q40 _ q110) _ (Tropic.Lin.plus _ _ _ _ _ q113 _ q117) :); (Tropic.Lin.finish q4 q21 true q17 true (Tropic.Pack.spot (Nat.pow 39 2)) (Tropic.spot_intro q4 q21 2 q17 39 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 4)) (Tropic.Pack.spot (Nat.pow 39 5))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 39 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 1)) (Tropic.Pack.spot (Nat.pow 39 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 6))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 8)) (Tropic.Pack.spot (Nat.pow 39 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 39 11)) (Tropic.Pack.spot (Nat.pow 39 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 10))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 12)) (Tropic.Pack.spot (Nat.pow 39 1)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 13)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 14)) (Tropic.Pack.spot (Nat.pow 39 4))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 39 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 15)) (Tropic.Pack.spot (Nat.pow 39 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 0)))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 16)) (Tropic.Pack.spot (Nat.pow 39 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 39 2)) (Tropic.Pack.spot (Nat.pow 39 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 17))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 18)) (Tropic.Pack.spot (Nat.pow 39 7)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 17)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 13)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 15)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 39 18)))))) q118 0 (@Tropic.checked q4 q21 _ 39 rfl rfl) q122 :) :); have q125 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q124) :); have q126 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q21 1 q6 39 rfl rfl) _ _ (Tropic.spot_intro q4 q21 2 q17 39 rfl rfl) (Classical.byContradiction q99) q16 (Tropic.Mag.rootMark q4 q5) :); have q127 := (Tropic.Mag.weak _ _ _ q5 _ _
     (Tropic.spot_intro q4 q21 2 q17 39 rfl rfl) _ _ (Tropic.spot_intro q4 q21 0 q8 39 rfl rfl) q125 q100 (Tropic.Mag.rootMark q4 q5) :); have q129 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q21 0 q8 39 rfl rfl) _ _
     (Tropic.spot_intro q4 q21 1 q6 39 rfl rfl) q26 (Tropic.Step.cmp_link _ q5 _ _ q125 q100) _ (Tropic.Mag.plus _ _ _ _ q126 _ q127) q128 :); (Tropic.Mag.finish _ _ q129 :)
   exact Classical.byContradiction q130)

end Bay

variable {n : ℕˢ}

/-- Additive through p; required path values 0 through n. -/
structure Fold (p : G.R) (a : HFin n → E.Ray) (path : ℕˢ → E.Ray) : Prop where
  leg : Legal a
  legal : Legal path
  zero : path 0 ≈ᵣ[p] 0
  mild : ∀ i ≤ n, (path i).Mild p
  step : ∀ i, path (hval i + 1) ≈ᵣ[p] path (hval i) + a i

namespace Fold
variable {a : HFin n → E.Ray} {path : ℕˢ → E.Ray}

def mask {α : Type*} [Zero α] (a : HFin n → α) (j : ℕˢ) (i : HFin n) :=
  if hval i < j then a i else 0

theorem mask_all {α : Type*} [Zero α] (a : HFin n → α) : mask a n = a := by
  ext i; rw [mask, if_pos (by (suffices q0 : ∀ {n : ℕ} (i : Fin n), i.val < n from (by
                                  set_option backward.isDefEq.respectTransparency false in
                                  have q21 := fun (q1 : ShelfModel.Stage) => have q19 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
                                    (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q18 := (fun (q6 : Reidx q1) (q7 : (i : ShelfModel.Sample) → Fin (q2 (q6.run i)))
                                    (q8 : Rep q6.stage i q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :);
                                    have q10 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ i _ q7 q9 q8 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 n i) _ q10 :);
                                    have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q7 i).val) (@Transfer.Prog.models_empty q6.stage) q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                    (fixed ℕ) _ n _ (fun i => q2 (q6.run i)) q12 (Rep.reidx q3 q6) :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q13 :); have q16 := (fun (q15 : ShelfModel.Sample) => @q0 (q2
                                    (q6.run q15)) (q7 q15) :); (Transfer.doneBase q6.stage _ (Transfer.finish _ _ q14 q16) :) :); (Transfer.discharge _ _ (HFin n) _ _ q5 q18 :) :);
                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q19 :)
                                  exact Transfer.doneClose _ _ q21); clear n mask_all a i; intro n i); omega)]

theorem clip (h : Fold p a path) (j : ℕˢ) : Fold p (mask a j) (fun i => path (min i j)) where
  leg := by have l : Legal a := h.leg; unfold mask; exact fun I => plot_fun fun J r x a_1 => plot_ite (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ρ.1.2 < ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ)
              (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push
              ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J) ‹Plot x›))) (legal_auto j J))) (Plot.app (l J) ‹Plot x›) (legal_auto 0 J)
  legal := by have l : Legal path := h.legal; exact fun I => plot_fun fun J r x a => Plot.app (l J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => min ρ.1.2 ρ.2) (Transfer.Prog.plot_push
    ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J) ‹Plot x›) (legal_auto j J)))
  zero := by simpa [show min 0 j = 0 by (suffices q0 : ∀ (j : ℕ), min 0 j = 0 from (by
                                            set_option backward.isDefEq.respectTransparency false in
                                            have q10 := fun (q1 : ShelfModel.Stage) => have q8 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 j q2) => have q4 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMinHy._proof_1 ℕ instMinNat 0 j) _
                                              (@Transfer.Prog.models_push q1 _ _ _ _ j _ q2 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ _)) q3) :);
                                              have q5 := (Transfer.tr_eq _ _ _ _ _ _ q4 (@Transfer.tr_std q1 ℕ 0) :); have q7 := (Transfer.finish _ _ q5 (fun (q6 : ShelfModel.Sample) => q0 (q2 q6)) :); (Transfer.doneBase q1 _ q7 :) :);
                                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q8 :)
                                            exact Transfer.doneClose _ _ q10); clear j; intro j); omega] using h.zero
  mild _ k := h.mild _ ((min_le_left ..).trans k)
  step i := by
    unfold mask
    split_ifs with k
    · rw [min_eq_left k.le,min_eq_left (by (suffices q0 : ∀ {n : ℕ} (i : Fin n) (j : ℕ), i.val < j → i.val + 1 ≤ j from (by
                                               set_option backward.isDefEq.respectTransparency false in
                                               have q35 := fun (q1 : ShelfModel.Stage) => have q33 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
                                                 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q32 := (fun (q6 : Reidx q1) (q7 : (i : ShelfModel.Sample) → Fin (q2
                                                 (q6.run i))) (q8 : Rep q6.stage i q7) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage)
                                                 (Rep.reidx q3 q6) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ i _ q7 q11 q8 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 n i) _ q12 :);
                                                 have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q7 i).val) (@Transfer.Prog.models_empty q6.stage) q13 :); have q30 := (fun (q9 : ShelfModel.Sample → ℕ)
                                                 (q10 : Rep q6.stage j q9) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ q9 q14 q10 :); have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q15 :);
                                                 have q29 := (fun (q17 : Reidx q6.stage) (q18 : ∀ (i : ShelfModel.Sample), (q7 (q17.run i)).val < q9 (q17.run i)) => have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 n i) _
                                                 (@Transfer.Prog.models_push _ _ _ _ _ i _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ n _ _ (@Transfer.Prog.models_empty q17.stage) (@Rep.reidx _ _ _ n _ (Rep.reidx q3 q6) q17))
                                                 (@Rep.reidx _ _ _ i q7 q8 q17)) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q7 (q17.run i)).val)
                                                 (@Transfer.Prog.models_empty q17.stage) q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q20 (@Transfer.tr_std q17.stage ℕ 1) :);
                                                 have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (hval i) 1) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i + 1) _
                                                 (fun i => (q7 (q17.run i)).val + 1) (@Transfer.Prog.models_empty q17.stage) q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ (fun i => q9 (q17.run i)) q23
                                                 (Rep.reidx q10 q17) :); have q25 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q24 :); have q27 := (fun (q26 : ShelfModel.Sample) => q0 _ _ (q18 q26) :);
                                                 (Transfer.doneBase q17.stage _ (Transfer.finish _ _ q25 q27) :) :); (Transfer.dischargeProof _ _ _ k _ q16 q29 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                 (@Transfer.tr_std q6.stage Type ℕ) q30 :) :); (Transfer.discharge _ _ (HFin n) _ _ q5 q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q33 :)
                                               exact Transfer.doneClose _ _ q35); clear n a clip h j i k; intro n i j k); omega)]
      exact h.step i
    · rw [min_eq_right (le_of_not_gt k), min_eq_right (by (suffices q0 : ∀ {n : ℕ} (i : Fin n) (j : ℕ), ¬i.val < j → j ≤ i.val + 1 from (by
                                                              set_option backward.isDefEq.respectTransparency false in
                                                              have q36 := fun (q1 : ShelfModel.Stage) => have q34 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q33 := (fun (q6 : Reidx q1)
                                                                (q7 : (i : ShelfModel.Sample) → Fin (q2 (q6.run i))) (q8 : Rep q6.stage i q7) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q6.run i))
                                                                (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ i _ q7 q11 q8 :);
                                                                have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 n i) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q7 i).val)
                                                                (@Transfer.Prog.models_empty q6.stage) q13 :); have q31 := (fun (q9 : ShelfModel.Sample → ℕ) (q10 : Rep q6.stage j q9) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                (fixed ℕ) _ j _ q9 q14 q10 :); have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q15 :); have q29 := (fun (q17 : Reidx q6.stage)
                                                                (q18 : ∀ (i : ShelfModel.Sample), ¬(q7 (q17.run i)).val < q9 (q17.run i)) => have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ (fun i => q9 (q17.run i))
                                                                (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q10 q17) :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 n i) _ (@Transfer.Prog.models_push _ _ _ _ _ i _ _
                                                                (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ n _ _ (@Transfer.Prog.models_empty q17.stage) (@Rep.reidx _ _ _ n _ (Rep.reidx q3 q6) q17)) (@Rep.reidx _ _ _ i q7 q8 q17)) :);
                                                                have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q7 (q17.run i)).val) (@Transfer.Prog.models_empty q17.stage) q20 :);
                                                                have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q21 (@Transfer.tr_std q17.stage ℕ 1) :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                (@instAddHy._proof_1 ℕ instAddNat (hval i) 1) _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i + 1) _ (fun i => (q7
                                                                (q17.run i)).val + 1) q19 q23 :); have q25 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q24 :); have q27 := (fun (q26 : ShelfModel.Sample) => q0 _ _ (q18 q26) :);
                                                                (Transfer.doneBase q17.stage _ (Transfer.finish _ _ q25 q27) :) :); (Transfer.dischargeProof _ _ _ k _ (Transfer.tr_not _ _ q16) q29 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                (@Transfer.tr_std q6.stage Type ℕ) q31 :) :); (Transfer.discharge _ _ (HFin n) _ _ q5 q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q34 :)
                                                              exact Transfer.doneClose _ _ q36); clear n a clip h j i k; intro n i j k); omega),plus_zero]

variable [G.Small (HFin n)] (c : G.res (hcard (HFin n)) ≼ₐ[p] 1)
include c

theorem support (h : Fold p a path) (m : Z.Mild p) :
    Scale.sum (fun i => (a i).pair Z) ≤ₐ[p] (path n).pair Z := by
  have la : Legal a := h.leg
  have l : Legal path := h.legal
  have u : Scale.sum (fun i => (a i).pair Z) ≤ₐ[p] (path n).pair Z - (path 0).pair Z := by
    rw [← Legal.sum_step (f := fun i => (path i).pair Z) (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (legal_pair J) (Plot.app (l J) ‹Plot x›)) (legal_auto Z J))]
    (suffices q0 : ∀ (i : NSA.Obj.El (HFin n)), AlmostLE p (pair (a i) Z) (pair (path (hval i + 1)) Z - pair (path (hval i)) Z) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        have q6 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El (HFin n)) (q3 : Plot q2) => have q4 := (Plot.app (@legal_pair G κ C E q1) (Plot.app (la q1) q3) :); have q5 := (@legal_auto _ _ _ (@Ray.instAllLegal G κ C E) Z q1 :);
          (Plot.app q4 q5 :)
        have q7 := @legal_fun (NSA.Obj.El (HFin n)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (HFin n)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => pair
          (a i) Z) q6
        have q8 := @Scale.small_hFinite _ _ qi1
        have q9 := @testable_sub _ (HFinset.pred (HFinset.univ (HFin n))) (@Scale.Small.testable _ _ qi1)
        have q10 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q9
        have q11 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ qi1)
        have q12 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (HFin n)) Scale.sum (instSummatorRElReval (HMeasure.count (HFinset.univ (HFin n)))) (fun i => pair (a i) Z) q7
        have q22 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℕ)))
        have q33 := fun (q13 : Probe) (q14 : NSA.Obj.El q13.obj → NSA.Obj.El (HFin n)) (q15 : Plot q14) => have q18 := (fun (q16 : NSA.Obj.El q13.obj) => @instAddHy._proof_1 ℕ instAddNat (hval (q14 q16)) 1 :); have q19 := (@legal_auto _ _ _
          (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q13 :); have q21 := (fun (q20 : NSA.Obj.El q13.obj) => @hval._proof_1 n (q14 q20) :); have q23 := (@legal_auto _ _ _ q22 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
          (fixed ℕ) Transfer.Prog.empty n) q13 :); have q24 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2) q23 q15 :); have q25 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i => hval (q14 i)) q19
          (@Transfer.Prog.plot_read _ _ _ _ _ _ q21 q24) :); have q26 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) 1 q13 :); have q27 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q18 (Transfer.Prog.plot_push _ (fun ρ => ℕ) q25 q26) :);
          have q28 := (Plot.app (@legal_pair G κ C E q13) (Plot.app (l q13) q27) :); have q29 := (@legal_auto _ _ _ (@Ray.instAllLegal G κ C E) Z q13 :); have q30 := (Plot.app (@Scale.legal_sub G q13) (Plot.app q28 q29) :);
          have q31 := (@Plot.app _ _ _ _ _ _ _ _ (l q13) (fun i => hval (q14 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q21 q24) :); have q32 := (Plot.app (Plot.app (@legal_pair G κ C E q13) q31) q29 :); (Plot.app q30 q32 :)
        have q34 := @legal_fun (NSA.Obj.El (HFin n)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (HFin n)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => pair (path
          (hval i + 1)) Z - pair (path (hval i)) Z) q33
        have q35 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (HFin n)) Scale.sum (instSummatorRElReval (HMeasure.count (HFinset.univ (HFin n)))) (fun i => pair (path (hval i + 1)) Z - pair (path (hval i)) Z) q34
        have q36 := @instSupportCount (HFin n) (HFinset.univ (HFin n))
        have q37 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q10 q11 _ q36
        have q38 := @Scale.instIsStrictOrderedRingR G
        have q39 := @instDisplayRElRevalCountUnivModerateResHnatCastRealHcard._proof_1 _ _ q8 q11
        have q40 := @instDisplayRElRevalCountUnivModerateResHnatCastRealHcard _ _ q8 (@Scale.Small.testable _ _ qi1) q11
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendAlmostLEOfDisplay Scale.sum false p) _ _ _ _ q12 q35 c q0))
    intro i
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := pair (a i) Z
     let q3 := pair (path (hval i + 1)) Z - pair (path (hval i)) Z
     have q5 := @Scale.instIsStrictOrderedRingR G
     let q6 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q5 }
     let q7 := q2 - q3
     let q8 := max q7 0
     let q9 := Tropic.Step.zero q6
     let q10 := Tropic.Op.sub q6 q8 q9
     let q11 := pair (path (hval i) + a i) Z
     let q12 := pair (path (hval i + 1)) Z - q11
     let q13 := Tropic.Step.one q6
     let q14 := Tropic.Op.sub q6 (pair (path (hval i)) Z + q2) q11
     let q15 : (Tropic.Basis q6) := { base := 27, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q12) (Tropic.fork q6 1 (fun h => q13) fun h => q8)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q10) fun h => q3)
                                        (Tropic.fork q6 5 (fun h => pair (path (hval i)) Z) fun h => pair (path (hval i + 1)) Z))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => q7) (Tropic.fork q6 8 (fun h => q2) fun h =>
       Tropic.Op.sub q6 q8 q7)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => q9) fun h => q11) (Tropic.fork q6 12 (fun h => pair (path (hval i)) Z + q2) fun h => q14))) }
     have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q15 7 q7 27 rfl rfl) _ _ (Tropic.spot_intro q6 q15 4 q3 27 rfl rfl) _ _ (Tropic.spot_intro q6 q15 8 q2 27 rfl rfl) (Tropic.Op.subRow q6 q2 q3)
     have q17 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q6 q15 9 _ 27 rfl rfl) _ _ (Tropic.spot_intro q6 q15 7 q7 27 rfl rfl) _ _ (Tropic.spot_intro q6 q15 2 q8 27 rfl rfl) (Tropic.Op.subRow q6 q8 q7)
     have q18 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q16) _ q17
     have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 _ q3 _ (@Tropic.spot_intro q6 _ 4 q3 27 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 5 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 6 _ 27 rfl rfl) (@Tropic.Op.subRow q6 _ _)) _ q18
     have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q15 _ (@Tropic.Lin.radd q6 q15 q10 _ (@Tropic.spot_intro q6 q15 3 q10 27 rfl rfl) q9 _ (@Tropic.spot_intro q6 q15 10 q9 27 rfl rfl) q8 _
       (Tropic.spot_intro q6 q15 2 q8 27 rfl rfl) (@Tropic.Op.subRow q6 q8 q9))) _ (@Tropic.Lin.rzNeg q6 q15 _ (@Tropic.Lin.radd q6 q15 q12 _ (@Tropic.spot_intro q6 q15 0 q12 27 rfl rfl) q11 _
       (@Tropic.spot_intro q6 q15 11 q11 27 rfl rfl) _ _ (@Tropic.spot_intro q6 q15 6 _ 27 rfl rfl) (@Tropic.Op.subRow q6 _ q11)))
     have q21 := Tropic.spot_intro q6 q15 12 (pair (path (hval i)) Z + q2) 27 rfl rfl
     have q22 := Tropic.Op.subRow q6 (pair (path (hval i)) Z + q2) q11
     have q23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q15 13 q14 27 rfl rfl) _ _ (Tropic.spot_intro q6 q15 11 q11 27 rfl rfl) _ _ q21 q22
     have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q15 _ (@Tropic.Lin.radd q6 q15 _ _ (@Tropic.spot_intro q6 q15 5 _ 27 rfl rfl) q2 _ (Tropic.spot_intro q6 q15 8 q2 27 rfl rfl) _ _
       (@Tropic.spot_intro q6 q15 12 _ 27 rfl rfl) rfl)) _ q23
     have q25 := Tropic.Lin.rzPlus _ _ _ q19 _ (Tropic.Lin.rzPlus _ _ _ q20 _ q24)
     have q26 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R G) q9)
     have q27 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q6 q15 10 q9 27 rfl rfl) q26
     have q28 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q25) (Tropic.Pack.spot (Nat.pow 27 10)) q27
     let q31 := Tropic.Step.two q6
     have q32 := Tropic.Lin.ofZero _ _ false q8 _ (@Tropic.Lin.rzNeg q6 q15 _ (@Tropic.Lin.radd q6 q15 q10 _ (@Tropic.spot_intro q6 q15 3 q10 27 rfl rfl) q9 _ (Tropic.spot_intro q6 q15 10 q9 27 rfl rfl) q8 _
       (Tropic.spot_intro q6 q15 2 q8 27 rfl rfl) (@Tropic.Op.subRow q6 q8 q9)))
     have q33 := Tropic.Lin.ofGood _ _ false q8 false _ _ (Tropic.spot_intro q6 q15 10 q9 27 rfl rfl) rfl
     have q38 := @Iff.mp _ (¬Tropic.Cmp q6 p q13 q12) (@Iff.refl _) (Near.pair_l (step h i) m)
     have q47 := Tropic.Op.leSub q6 (pair (path (hval i)) Z + q2) q11
     have q48 := @Iff.mp _ (Tropic.Good q6 true true q14) q47 (@pair_super G κ C E (path (hval i)) (a i) Z)
     have q49 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q6 q15 13 q14 27 rfl rfl) q48
     have q62 := Tropic.checked q6 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))))))) 27 rfl rfl
     have q64 := fun (q1 : ¬AlmostLE p q2 q3) => have q37 := (fun (q36 : ¬Tropic.Cmp q6 p q13 q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q36) :); have q39 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37)
       (Tropic.Step.cmp_z _ _ _ _ q38) :); have q41 := (fun (q30 : ¬Tropic.Cmp q6 q31 q8 q10) => have q34 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q15 3 q10 27 rfl rfl) q30 :); have q35 := (Tropic.Lin.plus _ _ _ _
       (Tropic.Pack.spot (Nat.pow 27 10)) q33 (Tropic.Pack.spot (Nat.pow 27 3)) q34 :); (Tropic.Lin.finish q6 q15 false q8 false (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.spot_intro q6 q15 2 q8 27 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10))
       (Tropic.Pack.spot (Nat.pow 27 3)))) (Tropic.Lin.plus _ _ _ _ _ q32 _ q35) 0 (@Tropic.checked q6 q15 _ 27 rfl rfl) q39 :) :); have q43 := (fun (q29 : ¬Tropic.Good q6 false false (Tropic.Op.sub q6 q8 q7)) =>
       Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q41) q39 (Tropic.Op.maxComp q6 q7 q9 q29) :); have q44 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q43) :); have q45 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _
       (@Tropic.spot_intro q6 q15 9 _ 27 rfl rfl) q44 :); have q55 := (fun (q52 : Tropic.Good q6 true true q10) => have q53 := (Tropic.Step.sign_zero _ q10 (Tropic.Op.maxY q6 q7 q9) q52 :); (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q41) q39 q53 :) :); have q57 := (fun (q4 : ¬Tropic.Promo q6 false q10 q12) => have q46 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q15 0 q12 27 rfl rfl) q4 :);
       have q50 := (Tropic.Lin.plus q6 q15 true q10 (Tropic.Pack.spot (Nat.pow 27 0)) q46 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13))) q49 :); have q51 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 27 9))) q45 _ q50 :); (Tropic.Lin.finish q6 q15 true q10 true (Tropic.Pack.spot (Nat.pow 27 3)) (@Tropic.spot_intro q6 _ 3 q10 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 7)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))))))) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 27 9))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13)))))) (Tropic.Lin.plus _ _ _ _ _ q28 _ q51) 0 (@Tropic.checked q6 q15 _ 27 rfl rfl) q55 :) :);
       have q58 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q57) :); have q59 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q41) q39 :); have q60 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q6 q15 1 q13 27 rfl rfl) _ _ (Tropic.spot_intro q6 q15 2 q8 27 rfl rfl) (Classical.byContradiction q37) (Tropic.Step.cmp_z _ _ _ _ q38) (Tropic.Mag.rootMark q6 p) :); have q61 := (Tropic.Mag.plus _ _ _ _ q60 _
       (@Tropic.Mag.plus q6 q15 p _ (@Tropic.Mag.weak q6 q15 p q31 q8 _ (Tropic.spot_intro q6 q15 2 q8 27 rfl rfl) q10 _ (Tropic.spot_intro q6 q15 3 q10 27 rfl rfl) (Classical.byContradiction q41) q39 (@Tropic.Mag.twoMark q6 p)) _
       (@Tropic.Mag.weak q6 q15 p q31 q10 _ (Tropic.spot_intro q6 q15 3 q10 27 rfl rfl) q12 _ (Tropic.spot_intro q6 q15 0 q12 27 rfl rfl) q58 q59 (@Tropic.Mag.twoMark q6 p))) :); have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q6 q15 0 q12 27 rfl rfl) _ _ (Tropic.spot_intro q6 q15 1 q13 27 rfl rfl) q38 (Tropic.Step.cmp_link _ q31 _ _ q58 q59) _ q61 q62 :); (Tropic.Mag.finish _ _ q63 :)
     exact Classical.byContradiction q64)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := Scale.sum fun i => pair (a i) Z
   have q4 := @Scale.instIsStrictOrderedRingR G
   let q5 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q4 }
   let q6 := q2 - pair (path n) Z
   let q7 := max q6 0
   let q8 := Tropic.Op.sub q5 q7 (Tropic.Step.zero q5)
   let q9 : (Tropic.Basis q5) := { base := 29, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => pair (path 0) Z - pair 0 Z) (Tropic.fork q5 1 (fun h => Tropic.Step.one q5) fun h => q7)) (Tropic.fork q5 4
                                     (Tropic.fork q5 3 (fun h => q8) fun h => q6) (Tropic.fork q5 5 (fun h => pair (path n) Z) fun h => q2))) (Tropic.fork q5 10 (Tropic.fork q5 8 (Tropic.fork q5 7 (fun h => Tropic.Op.sub q5 q7 q6) fun h =>
     Tropic.Step.zero q5) (Tropic.fork q5 9 (fun h => pair (path n) Z - pair (path 0) Z) fun h => pair (path 0) Z)) (Tropic.fork q5 12 (Tropic.fork q5 11 (fun h => q2 - (pair (path n) Z - pair (path 0) Z)) fun h => Tropic.Op.sub q5 (max
     (q2 - (pair (path n) Z - pair (path 0) Z)) 0) (q2 - (pair (path n) Z - pair (path 0) Z))) (Tropic.fork q5 13 (fun h => max (q2 - (pair (path n) Z - pair (path 0) Z)) 0) fun h => pair 0 Z))) }
   have q10 := Tropic.spot_intro q5 q9 7 (Tropic.Op.sub q5 q7 q6) 29 rfl rfl
   have q11 := Tropic.Lin.radd _ _ _ _ q10 _ _ (Tropic.spot_intro q5 q9 4 q6 29 rfl rfl) _ _ (Tropic.spot_intro q5 q9 2 q7 29 rfl rfl) (Tropic.Op.subRow q5 q7 q6)
   have q12 := Tropic.spot_intro q5 q9 8 (Tropic.Step.zero q5) 29 rfl rfl
   have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q9 3 q8 29 rfl rfl) _ _ q12 _ _ (Tropic.spot_intro q5 q9 2 q7 29 rfl rfl) (Tropic.Op.subRow q5 q7 (Tropic.Step.zero q5))
   have q14 := Tropic.Lin.rzPlus _ _ _ q11 _ (Tropic.Lin.rzNeg _ _ _ q13)
   have q15 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ q6 _ (@Tropic.spot_intro q5 _ 4 q6 29 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 5 _ 29 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 6 q2 29 rfl rfl)
     (@Tropic.Op.subRow q5 q2 _))) _ q14
   have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q9 _ (@Tropic.Lin.radd q5 q9 _ _ (@Tropic.spot_intro q5 q9 9 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q5 q9 10 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q5 q9 5 _ 29 rfl rfl)
     (@Tropic.Op.subRow q5 _ _))) _ (@Tropic.Lin.radd q5 q9 _ _ (@Tropic.spot_intro q5 q9 11 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q5 q9 9 _ 29 rfl rfl) q2 _ (@Tropic.spot_intro q5 q9 6 q2 29 rfl rfl) (@Tropic.Op.subRow q5 q2 _))
   have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q9 _ (@Tropic.Lin.radd q5 q9 _ _ (@Tropic.spot_intro q5 q9 12 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q5 q9 11 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q5 q9 13 _ 29 rfl rfl)
     (@Tropic.Op.subRow q5 _ _))) _ (@Tropic.Lin.rzNeg q5 q9 _ (@Tropic.Lin.radd q5 q9 _ _ (@Tropic.spot_intro q5 q9 0 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q5 q9 14 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q5 q9 10 _ 29 rfl rfl)
     (@Tropic.Op.subRow q5 _ _)))
   have q18 := Tropic.Lin.rzPlus _ _ _ q15 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q17)
   have q19 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R G) (Tropic.Step.zero q5))
   let q22 := Tropic.Step.two q5
   have q25 := @Iff.mp _ (¬Tropic.Cmp q5 p (Tropic.Step.one q5) (pair (path 0) Z - pair 0 Z)) (@Iff.refl _) (Near.pair_l (zero h) m)
   have q28 := Tropic.Lin.ofGood _ _ false q7 false _ _ q12 rfl
   have q31 := Tropic.checked q5 q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 2)) 1))) 29 rfl rfl
   have q41 := Tropic.spot_intro q5 q9 1 (Tropic.Step.one q5) 29 rfl rfl
   have q47 := Tropic.Lin.ofGood _ _ true q8 false _ _ (@Tropic.spot_intro q5 q9 12 _ 29 rfl rfl) (@Tropic.Op.maxX q5 _ _)
   have q49 := Tropic.Step.of_zero q5 (pair 0 Z) false (@zero_pair G κ C E Z)
   have q50 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q5 q9 14 (pair 0 Z) 29 rfl rfl) q49
   have q62 := Tropic.spot_intro q5 q9 0 (pair (path 0) Z - pair 0 Z) 29 rfl rfl
   have q63 := Tropic.checked q5 q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))))))) 29 rfl rfl
   have q65 := fun (q1 : ¬AlmostLE p q2 (pair (path n) Z)) => have q24 := (fun (q23 : ¬Tropic.Cmp q5 p (Tropic.Step.one q5) q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q23) :); have q26 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q24) (Tropic.Step.cmp_z _ _ _ _ q25) :); have q33 := (fun (q21 : ¬Tropic.Cmp q5 q22 q7 q8) => have q27 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q9 3 q8 29 rfl rfl) q21 :);
     have q29 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 8)) q28 (Tropic.Pack.spot (Nat.pow 29 3)) q27 :); have q30 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q9 _ q7 _ (Tropic.Lin.rzNeg _ _ _ q13)) _ q29 :);
     (Tropic.Lin.finish q5 q9 false q7 false (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.spot_intro q5 q9 2 q7 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3))
     (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 3)))) q30 0 q31 q26 :) :); have q36 := (fun
     (q20 : ¬Tropic.Good q5 false false (Tropic.Op.sub q5 q7 q6)) => have q34 := (Tropic.Op.maxComp q5 q6 (Tropic.Step.zero q5) q20 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) q26 q34 :) :);
     have q37 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q36) :); have q38 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q12 q19) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 29 7))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q10 q37) :); have q39 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q18) _ q38 :); have q42 := (Tropic.Mag.weak _ _ _ _ _ _ q41 _ _
     (Tropic.spot_intro q5 q9 2 q7 29 rfl rfl) (Classical.byContradiction q24) (Tropic.Step.cmp_z _ _ _ _ q25) (Tropic.Mag.rootMark q5 p) :); have q45 := (fun (q40 : Tropic.Promo q5 true q8 (max (q2 - (pair (path n) Z - pair
     (path 0) Z)) 0)) => have q43 := (Tropic.Mag.plus _ _ _ _ q42 _ (@Tropic.Mag.plus q5 q9 p _ (@Tropic.Mag.weak q5 q9 p q22 q7 _ (Tropic.spot_intro q5 q9 2 q7 29 rfl rfl) q8 _ (Tropic.spot_intro q5 q9 3 q8 29 rfl rfl)
     (Classical.byContradiction q33) q26 (@Tropic.Mag.twoMark q5 p)) _ (@Tropic.Mag.weak q5 q9 p q22 q8 _ (Tropic.spot_intro q5 q9 3 q8 29 rfl rfl) _ _ (@Tropic.spot_intro q5 q9 13 _ 29 rfl rfl) (@Tropic.Step.promo_cmp q5 q8 _ _ q40)
     (@Tropic.Step.cmp_link q5 q22 q7 q8 (Classical.byContradiction q33) q26) (@Tropic.Mag.twoMark q5 p))) :); have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 q9 13 _ 29 rfl rfl) _ _ q41 (@Iff.mp _ _ (@Iff.refl _) u)
     (@Tropic.Step.cmp_link q5 q22 q8 _ (@Tropic.Step.promo_cmp q5 q8 _ _ q40) (@Tropic.Step.cmp_link q5 q22 q7 q8 (Classical.byContradiction q33) q26)) _ q43 (@Tropic.checked q5 q9 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q44 :) :);
     have q46 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q5 q9 13 _ 29 rfl rfl) q45 :); have q48 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13))) q46 (Tropic.Pack.spot (Nat.pow 29 12)) q47 :);
     have q56 := (fun (q53 : Tropic.Good q5 true true q8) => have q54 := (Tropic.Step.sign_zero _ q8 (Tropic.Op.maxY q5 q6 (Tropic.Step.zero q5)) q53 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) q26 q54 :) :);
     have q58 := (fun (q3 : ¬Tropic.Promo q5 false q8 (pair (path 0) Z - pair 0 Z)) => have q51 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 14)) q50 (Tropic.Pack.spot (Nat.pow 29 0)) (@Tropic.Lin.ofNotPromo q5 q9 q8 _ _ _
     (@Tropic.spot_intro q5 q9 0 _ 29 rfl rfl) q3) :); have q52 := (Tropic.Lin.plus _ _ _ _ _ q39 _ (Tropic.Lin.plus _ _ _ _ _ q48 _ q51) :); (Tropic.Lin.finish q5 q9 true q8 true (Tropic.Pack.spot (Nat.pow 29 3))
     (@Tropic.spot_intro q5 _ 3 q8 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.spot
     (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 29 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 9)) (Tropic.Pack.spot (Nat.pow 29 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 29 11)) (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.spot
     (Nat.pow 29 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 14))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 29 10)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13)))
     (Tropic.Pack.spot (Nat.pow 29 12))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 14)) (Tropic.Pack.spot (Nat.pow 29 0))))) q52 0 (@Tropic.checked q5 q9 _ 29 rfl rfl) q56 :) :); have q59 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q58) :); have q60 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) q26 :); have q61 := (Tropic.Mag.plus _ _ _ _ q42 _ (@Tropic.Mag.plus q5 q9 p _ (@Tropic.Mag.weak q5 q9 p q22 q7 _
     (Tropic.spot_intro q5 q9 2 q7 29 rfl rfl) q8 _ (Tropic.spot_intro q5 q9 3 q8 29 rfl rfl) (Classical.byContradiction q33) q26 (@Tropic.Mag.twoMark q5 p)) _ (@Tropic.Mag.weak q5 q9 p q22 q8 _ (Tropic.spot_intro q5 q9 3 q8 29 rfl rfl) _ _
     (@Tropic.spot_intro q5 q9 0 _ 29 rfl rfl) q59 q60 (@Tropic.Mag.twoMark q5 p))) :); have q64 := (Tropic.Mag.forceOut _ _ _ _ _ _ q62 _ _ q41 q25 (Tropic.Step.cmp_link _ q22 _ _ q59 q60) _ q61 q63 :); (Tropic.Mag.finish _ _ q64 :)
   exact Classical.byContradiction q65)

variable {F : Bay E p}

theorem cal (h : Fold p a path) (g : ∀ i, F.Cal (a i)) (j) (hj : j ≤ n) :
    F.Cal (path j) := by
  have k := h.clip j
  rw [← min_eq_right hj]
  refine Bay.cal_of_support k.leg c ?_ (k.mild _ le_rfl) (fun _ m =>
    support (path := fun i => path (min i j)) c k m)
  intro i; unfold mask; split_ifs
  · exact g i
  · exact .zero

set_option maxHeartbeats 4000000 in
theorem score (h : Fold p a path) (g : ∀ i, F.Span (a i)) :
    F.Score a (path n) := by
  have la : Legal a := h.leg
  have l : Legal path := h.legal
  have ca := h.cal c (fun i => (g i).cal)
  refine ⟨la,c,g,ca n le_rfl,?_,fun m => h.support c m⟩
  intro Z m
  have u : (path n).pair Z - (path 0).pair Z =ₐ[p] Scale.sum (fun i => (a i).pair Z) := by
    rw [← Legal.sum_step (f := fun i => (path i).pair Z) (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (legal_pair J) (Plot.app (l J) ‹Plot x›)) (legal_auto Z J))]
    (suffices q0 : ∀ (i : NSA.Obj.El (HFin n)), AlmostEq p (pair (path (hval i + 1)) Z - pair (path (hval i)) Z) (pair (a i) Z) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        have q10 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℕ)))
        have q21 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El (HFin n)) (q3 : Plot q2) => have q6 := (fun (q4 : NSA.Obj.El q1.obj) => @instAddHy._proof_1 ℕ instAddNat (hval (q2 q4)) 1 :); have q7 := (@legal_auto _ _ _
          (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q1 :); have q9 := (fun (q8 : NSA.Obj.El q1.obj) => @hval._proof_1 n (q2 q8) :); have q11 := (@legal_auto _ _ _ q10 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
          (fixed ℕ) Transfer.Prog.empty n) q1 :); have q12 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2) q11 q3 :); have q13 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i => hval (q2 i)) q7
          (@Transfer.Prog.plot_read _ _ _ _ _ _ q9 q12) :); have q14 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) 1 q1 :); have q15 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q6 (Transfer.Prog.plot_push _ (fun ρ => ℕ) q13 q14) :);
          have q16 := (Plot.app (@legal_pair G κ C E q1) (Plot.app (l q1) q15) :); have q17 := (@legal_auto _ _ _ (@Ray.instAllLegal G κ C E) Z q1 :); have q18 := (Plot.app (@Scale.legal_sub G q1) (Plot.app q16 q17) :);
          have q19 := (@Plot.app _ _ _ _ _ _ _ _ (l q1) (fun i => hval (q2 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q9 q12) :); have q20 := (Plot.app (Plot.app (@legal_pair G κ C E q1) q19) q17 :); (Plot.app q18 q20 :)
        have q22 := @legal_fun (NSA.Obj.El (HFin n)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (HFin n)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => pair (path
          (hval i + 1)) Z - pair (path (hval i)) Z) q21
        have q23 := @Scale.small_hFinite _ _ qi1
        have q24 := @testable_sub _ (HFinset.pred (HFinset.univ (HFin n))) (@Scale.Small.testable _ _ qi1)
        have q25 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q24
        have q26 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ qi1)
        have q27 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (HFin n)) Scale.sum (instSummatorRElReval (HMeasure.count (HFinset.univ (HFin n)))) (fun i => pair (path (hval i + 1)) Z - pair (path (hval i)) Z) q22
        have q33 := fun (q28 : Probe) (q29 : NSA.Obj.El q28.obj → NSA.Obj.El (HFin n)) (q30 : Plot q29) => have q31 := (Plot.app (@legal_pair G κ C E q28) (Plot.app (la q28) q30) :); have q32 := (@legal_auto _ _ _
          (@Ray.instAllLegal G κ C E) Z q28 :); (Plot.app q31 q32 :)
        have q34 := @legal_fun (NSA.Obj.El (HFin n)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (HFin n)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => pair
          (a i) Z) q33
        have q35 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (HFin n)) Scale.sum (instSummatorRElReval (HMeasure.count (HFinset.univ (HFin n)))) (fun i => pair (a i) Z) q34
        have q36 := @instSupportCount (HFin n) (HFinset.univ (HFin n))
        have q37 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q25 q26 _ q36
        have q38 := @Scale.instIsStrictOrderedRingR G
        have q39 := @instDisplayRElRevalCountUnivModerateResHnatCastRealHcard._proof_1 _ _ q23 q26
        have q40 := @instDisplayRElRevalCountUnivModerateResHnatCastRealHcard _ _ q23 (@Scale.Small.testable _ _ qi1) q26
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendAlmostEqOfDisplay Scale.sum false p) _ _ _ _ q27 q35 c q0))
    intro i
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := pair (path (hval i + 1)) Z - pair (path (hval i)) Z
     have q23 := fun (q3 : ShelfModel.Stage) => have q21 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q3 n q4) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q4 (@Transfer.Prog.models_empty q3) q5 :);
       have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q6 :); have q20 := (fun (q8 : Reidx q3) (q9 : (i : ShelfModel.Sample) → Fin (q4 (q8.run i))) (q10 : Rep q8.stage i q9) => have q11 := (Transfer.Prog.models_push _
       (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q5 q8) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ i _ q9 q11 q10 :);
       have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 n i) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q9 i).val) (@Transfer.Prog.models_empty q8.stage) q13 :);
       have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q8.run i)) q14 (Rep.reidx q5 q8) :); have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q15 :); have q18 := (fun
       (q17 : ShelfModel.Sample) => (by omega : ((q9 q17).val ≤ q4 (q8.run q17))) :); (Transfer.doneBase q8.stage _ (Transfer.finish _ _ q16 q18) :) :); (Transfer.discharge _ _ (HFin n) _ _ q7 q20 :) :);
       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q3 Type ℕ) q21 :)
     have q24 := Bay.Span.add_pair (g i) (ca _ (Transfer.doneClose _ _ q23)) m
     have q25 := @Scale.instIsStrictOrderedRingR G
     let q26 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q25 }
     let q27 := Tropic.Step.one q26
     let q28 := pair (path (hval i)) Z + pair (a i) Z
     let q29 := pair (path (hval i) + a i) Z - q28
     have q30 := @Iff.mp _ (¬Tropic.Cmp q26 p q27 q29) (@Iff.refl _) q24
     let q32 := Tropic.Step.two q26
     let q33 := q2 - pair (a i) Z
     let q34 := pair (path (hval i + 1)) Z - pair (path (hval i) + a i) Z
     let q35 : (Tropic.Basis q26) := { base := 19, env := Tropic.fork q26 4 (Tropic.fork q26 1 (Tropic.fork q26 0 (fun h => q29) fun h => q27) (Tropic.fork q26 2 (fun h => q33) (Tropic.fork q26 3 (fun h => q2) fun h => pair (path
                                         (hval i)) Z))) (Tropic.fork q26 6 (Tropic.fork q26 5 (fun h => pair (path (hval i + 1)) Z) fun h => pair (a i) Z) (Tropic.fork q26 7 (fun h => q34) (Tropic.fork q26 8 (fun h => pair (path
       (hval i) + a i) Z) fun h => q28))) }
     have q36 := Tropic.spot_intro q26 q35 4 (pair (path (hval i)) Z) 19 rfl rfl
     have q37 := Tropic.spot_intro q26 q35 6 (pair (a i) Z) 19 rfl rfl
     have q38 := Tropic.Lin.radd _ _ _ _ q36 _ _ q37 _ _ (Tropic.spot_intro q26 q35 9 q28 19 rfl rfl) (@Eq.refl (Scale.R G) q28)
     have q39 := Tropic.spot_intro q26 q35 8 (pair (path (hval i) + a i) Z) 19 rfl rfl
     have q40 := Tropic.Op.subRow q26 (pair (path (hval i) + a i) Z) q28
     have q41 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q26 q35 0 q29 19 rfl rfl) _ _ (Tropic.spot_intro q26 q35 9 q28 19 rfl rfl) _ _ q39 q40
     have q42 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q38) _ (Tropic.Lin.rzNeg _ _ _ q41)
     have q43 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q26 _ _ (@Tropic.Lin.radd q26 _ _ _ (@Tropic.spot_intro q26 _ 7 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q26 _ 8 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q26 _ 5 _ 19 rfl rfl)
       (@Tropic.Op.subRow q26 _ _))) _ q42
     have q44 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q26 _ _ (@Tropic.Lin.radd q26 _ q2 _ (@Tropic.spot_intro q26 _ 3 q2 19 rfl rfl) _ _ (@Tropic.spot_intro q26 _ 4 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q26 _ 5 _ 19 rfl rfl)
       (@Tropic.Op.subRow q26 _ _)) _ (@Tropic.Lin.radd q26 _ q33 _ (@Tropic.spot_intro q26 _ 2 q33 19 rfl rfl) _ _ (@Tropic.spot_intro q26 _ 6 _ 19 rfl rfl) q2 _ (@Tropic.spot_intro q26 _ 3 q2 19 rfl rfl)
       (@Tropic.Op.subRow q26 q2 _))) _ q43
     have q49 := @Iff.mp _ (¬Tropic.Cmp q26 p q27 q34) (@Iff.refl _) (Near.pair_l (step h i) (Bay.Cal.mild m))
     have q52 := Tropic.checked q26 q35 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))) 19 rfl rfl
     have q58 := Tropic.Lin.ofZero _ _ false q33 _ q44
     have q63 := fun (q1 : ¬AlmostEq p q2 (pair (a i) Z)) => have q47 := (fun (q46 : ¬Tropic.Cmp q26 p q27 q33) => q1 (@Iff.mpr _ _ (@Iff.refl _) q46) :); have q48 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q47)
       (Tropic.Step.cmp_z _ _ _ _ q30) :); have q50 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q26 q35 1 q27 19 rfl rfl) _ _ (Tropic.spot_intro q26 q35 2 q33 19 rfl rfl) (Classical.byContradiction q47)
       (Tropic.Step.cmp_z _ _ _ _ q30) (Tropic.Mag.rootMark q26 p) :); have q54 := (fun (q45 : Tropic.Cmp q26 q32 q33 q34) => have q51 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q26 q35 2 q33 19 rfl rfl) _ _
       (Tropic.spot_intro q26 q35 7 q34 19 rfl rfl) q45 q48 (Tropic.Mag.twoMark q26 p) :); have q53 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q26 q35 7 q34 19 rfl rfl) _ _ (Tropic.spot_intro q26 q35 1 q27 19 rfl rfl) q49
       (Tropic.Step.cmp_link _ _ _ _ q45 q48) _ (Tropic.Mag.plus _ _ _ _ q50 _ q51) q52 :); (Tropic.Mag.finish _ _ q53 :) :); have q55 := (Tropic.Lin.ofSmall q26 q35 false q33 false q34 (Tropic.Pack.spot (Nat.pow 19 7))
       (Tropic.spot_intro q26 q35 7 q34 19 rfl rfl) q54 :); have q60 := (fun (q31 : ¬Tropic.Cmp q26 q32 q33 q29) => have q56 := (Tropic.Lin.ofSmall q26 q35 false q33 false q29 (Tropic.Pack.spot (Nat.pow 19 0))
       (Tropic.spot_intro q26 q35 0 q29 19 rfl rfl) q31 :); have q57 := (Tropic.Lin.plus q26 q35 false q33 (Tropic.Pack.spot (Nat.pow 19 7)) q55 (Tropic.Pack.spot (Nat.pow 19 0)) q56 :); (Tropic.Lin.finish q26 q35 false q33 false
       (Tropic.Pack.spot (Nat.pow 19 2)) (@Tropic.spot_intro q26 _ 2 q33 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot
       (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 0))))
       (Tropic.Lin.plus _ _ _ _ _ q58 _ q57) 0 (@Tropic.checked q26 q35 _ 19 rfl rfl) q48 :) :); have q61 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q60) q48 :); have q62 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (@Tropic.spot_intro _ _ 0 _ 19 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 19 rfl rfl) q30 q61 _ (@Tropic.Mag.plus q26 q35 p _ q50 _ (@Tropic.Mag.weak q26 q35 p q32 q33 _ (Tropic.spot_intro q26 q35 2 q33 19 rfl rfl) q29 _
       (Tropic.spot_intro q26 q35 0 q29 19 rfl rfl) (Classical.byContradiction q60) q48 (Tropic.Mag.twoMark q26 p))) (@Tropic.checked q26 q35 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q62 :)
     exact Classical.byContradiction q63)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := pair (path n) Z
   let q3 := Scale.sum fun i => pair (a i) Z
   have q5 := @Scale.instIsStrictOrderedRingR G
   let q6 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q5 }
   let q7 := Tropic.Step.two q6
   let q8 := q2 - q3
   let q9 := pair (path 0) Z - pair 0 Z
   let q10 := Tropic.Step.one q6
   let q11 := q2 - pair (path 0) Z - q3
   let q12 : (Tropic.Basis q6) := { base := 17, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => q10) (Tropic.fork q6 2 (fun h => q8) fun h => q3)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q2) fun h =>
     q2 - pair (path 0) Z) (Tropic.fork q6 6 (fun h => pair (path 0) Z) (Tropic.fork q6 7 (fun h => q11) fun h => pair 0 Z))) }
   have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q12 2 q8 17 rfl rfl) _ _ (Tropic.spot_intro q6 q12 3 q3 17 rfl rfl) _ _ (Tropic.spot_intro q6 q12 4 q2 17 rfl rfl) (Tropic.Op.subRow q6 q2 q3)
   have q14 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q6 q12 _ _ (@Tropic.spot_intro q6 q12 5 _ 17 rfl rfl) _ _ (@Tropic.spot_intro q6 q12 6 _ 17 rfl rfl) q2 _ (Tropic.spot_intro q6 q12 4 q2 17 rfl rfl) (@Tropic.Op.subRow q6 q2 _))
   have q15 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q12 _ (@Tropic.Lin.radd q6 q12 q11 _ (@Tropic.spot_intro q6 q12 7 q11 17 rfl rfl) q3 _ (Tropic.spot_intro q6 q12 3 q3 17 rfl rfl) _ _ (@Tropic.spot_intro q6 q12 5 _ 17 rfl rfl)
     (@Tropic.Op.subRow q6 _ q3))) _ (@Tropic.Lin.rzNeg q6 q12 _ (@Tropic.Lin.radd q6 q12 q9 _ (@Tropic.spot_intro q6 q12 0 q9 17 rfl rfl) _ _ (@Tropic.spot_intro q6 q12 8 _ 17 rfl rfl) _ _ (@Tropic.spot_intro q6 q12 6 _ 17 rfl rfl)
     (@Tropic.Op.subRow q6 _ _)))
   have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q13 _ q14) _ q15
   have q20 := @Iff.mp _ (¬Tropic.Cmp q6 p q10 q9) (@Iff.refl _) (Near.pair_l (zero h) (Bay.Cal.mild m))
   have q22 := @Iff.mp _ (¬Tropic.Cmp q6 p q10 q11) (@Iff.refl _) u
   have q25 := Tropic.checked q6 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))))) 17 rfl rfl
   have q29 := Tropic.Lin.ofZero _ _ false q8 _ q16
   have q31 := Tropic.Lin.ofGood q6 q12 false q8 false (pair 0 Z) (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.spot_intro q6 q12 8 (pair 0 Z) 17 rfl rfl) (@zero_pair G κ C E Z)
   have q39 := Tropic.checked q6 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))))) 17 rfl rfl
   have q41 := fun (q1 : ¬AlmostEq p q2 q3) => have q19 := (fun (q18 : ¬Tropic.Cmp q6 p q10 q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q18) :); have q21 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q19)
     (Tropic.Step.cmp_z _ _ _ _ q20) :); have q23 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q12 1 q10 17 rfl rfl) _ _ (Tropic.spot_intro q6 q12 2 q8 17 rfl rfl) (Classical.byContradiction q19) (Tropic.Step.cmp_z _ _ _ _ q20)
     (Tropic.Mag.rootMark q6 p) :); have q27 := (fun (q17 : Tropic.Cmp q6 q7 q8 q11) => have q24 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q12 2 q8 17 rfl rfl) _ _ (Tropic.spot_intro q6 q12 7 q11 17 rfl rfl) q17 q21
     (Tropic.Mag.twoMark q6 p) :); have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q12 7 q11 17 rfl rfl) _ _ (Tropic.spot_intro q6 q12 1 q10 17 rfl rfl) q22 (Tropic.Step.cmp_link _ _ _ _ q17 q21) _
     (Tropic.Mag.plus _ _ _ _ q23 _ q24) q25 :); (Tropic.Mag.finish _ _ q26 :) :); have q28 := (Tropic.Lin.ofSmall q6 q12 false q8 false q11 (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.spot_intro q6 q12 7 q11 17 rfl rfl) q27 :);
     have q30 := (Tropic.Lin.plus _ _ _ _ _ q29 (Tropic.Pack.spot (Nat.pow 17 7)) q28 :); have q36 := (fun (q4 : ¬Tropic.Cmp q6 q7 q8 q9) => have q32 := (Tropic.Lin.ofSmall q6 q12 false q8 false q9 (Tropic.Pack.spot (Nat.pow 17 0))
     (Tropic.spot_intro q6 q12 0 q9 17 rfl rfl) q4 :); have q33 := (Tropic.Lin.plus q6 q12 false q8 (Tropic.Pack.spot (Nat.pow 17 8)) q31 (Tropic.Pack.spot (Nat.pow 17 0)) q32 :); have q34 := (Tropic.Lin.plus q6 q12 false q8
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot
     (Nat.pow 17 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))))) (Tropic.Pack.spot (Nat.pow 17 7))) q30 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.spot (Nat.pow 17 0))) q33 :);
     (Tropic.Lin.finish q6 q12 false q8 false (Tropic.Pack.spot (Nat.pow 17 2)) (@Tropic.spot_intro q6 _ 2 q8 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot
     (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 17 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))))) (Tropic.Pack.spot
     (Nat.pow 17 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.spot (Nat.pow 17 0)))) q34 0 (@Tropic.checked q6 q12 _ 17 rfl rfl) q21 :) :); have q37 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q36) q21 :); have q38 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q12 2 q8 17 rfl rfl) _ _ (Tropic.spot_intro q6 q12 0 q9 17 rfl rfl) (Classical.byContradiction q36) q21
     (Tropic.Mag.twoMark q6 p) :); have q40 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q12 0 q9 17 rfl rfl) _ _ (Tropic.spot_intro q6 q12 1 q10 17 rfl rfl) q20 q37 _ (Tropic.Mag.plus _ _ _ _ q23 _ q38) q39 :);
     (Tropic.Mag.finish _ _ q40 :)
   exact Classical.byContradiction q41)

theorem score_at (h : Fold p a path) (g : ∀ i, F.Span (a i)) (j) (hj : j ≤ n) :
    F.Score (mask a j) (path j) := by
  conv => rhs; rw [← min_eq_right hj]
  refine (h.clip j).score c ?_
  intro i; unfold mask; split_ifs
  · exact g i
  · exact .zero

theorem beam {b : HFin n → E.Ray} {path' : ℕˢ → E.Ray}
    (h : Fold p a path) (k : Fold p b path') (g : ∀ i, F.Beam (a i) (b i))
    (j) (hj : j ≤ n) : F.Beam (path j) (path' j) := by
  refine (h.score_at c (fun i => (g i).span) j hj).beam
    (k.score_at c (fun i => (g i).symm.span) j hj) ?_
  intro i; unfold mask; split_ifs
  · exact g i
  · exact .zero

end Fold
end OAI.NumberTheory.RankCircuits.XTR.Lab
