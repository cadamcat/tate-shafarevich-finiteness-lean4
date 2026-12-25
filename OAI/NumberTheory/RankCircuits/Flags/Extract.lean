-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.Flags.GridCompact
public import OAI.NumberTheory.RankCircuits.Flags.Leakage
public import OAI.NumberTheory.RankCircuits.Flags.Mesh

/-!
# Extracting cut bounds

Uniform cut spacing converts integral bounds to pointwise bounds.
Also with no spacing, a variant for leakage between cuts at
slightly offset thresholds.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G}

namespace NSA.Grain

def MassFloor (s : Grain G) (d : G.R) := ∀ i, d ≤ s.mass i

theorem HasMesh.massFloor {s : Grain G} {a b d e} (h : s.HasMesh a b d e)
    (m : G.Mod d) : s.MassFloor (G.res d) :=
  fun i => by rw [mass_eq]; (set_option backward.isDefEq.respectTransparency false in
                             let q2 := Scale.res G (width s i)
                             have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                             let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                             let q6 := right s i - left s i
                             let q7 := Tropic.Step.one q5
                             let q9 := Scale.R.val q2
                             let q10 := width s i - q9
                             let q12 := Scale.R.val (Scale.res G d)
                             let q13 := Tropic.Op.sub q5 q12 q9
                             let q14 : (Tropic.Basis q5) := { base := 17, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q6) fun h => Grain.hi s)) (Tropic.fork q5 4 (Tropic.fork q5 3
                                                                (fun h => q10) fun h => q13) (Tropic.fork q5 5 (fun h => q9) fun h => q12))) (Tropic.fork q5 10 (Tropic.fork q5 8 (Tropic.fork q5 7 (fun h => Tropic.Op.sub q5 d q6) fun h => d)
                               (Tropic.fork q5 9 (fun h => d - q12) fun h => left s i)) (Tropic.fork q5 12 (Tropic.fork q5 11 (fun h => right s i) fun h => Tropic.Op.sub q5 (Grain.lo s) (left s i)) (Tropic.fork q5 13 (fun h => Grain.lo s)
                               fun h => Tropic.Op.sub q5 (right s i) (Grain.hi s)))) }
                             have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q14 4 q13 17 rfl rfl) _ _ (Tropic.spot_intro q5 q14 5 q9 17 rfl rfl) _ _ (Tropic.spot_intro q5 q14 6 q12 17 rfl rfl) (Tropic.Op.subRow q5 q12 q9)
                             have q16 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q5 q14 7 _ 17 rfl rfl) _ _ (Tropic.spot_intro q5 q14 1 q6 17 rfl rfl) _ _ (Tropic.spot_intro q5 q14 8 d 17 rfl rfl) (Tropic.Op.subRow q5 d q6)
                             have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q15) _ q16
                             have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q14 3 q10 17 rfl rfl) _ _ (Tropic.spot_intro q5 q14 5 q9 17 rfl rfl) _ _ (Tropic.spot_intro q5 q14 1 q6 17 rfl rfl) (Tropic.Op.subRow q5 q6 q9)
                             have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q14 _ (@Tropic.Lin.radd q5 q14 _ _ (@Tropic.spot_intro q5 q14 9 _ 17 rfl rfl) q12 _ (Tropic.spot_intro q5 q14 6 q12 17 rfl rfl) d _
                               (Tropic.spot_intro q5 q14 8 d 17 rfl rfl) (@Tropic.Op.subRow q5 d q12))) _ q18
                             have q20 := Tropic.Lin.ofZero _ _ true q13 _ (Tropic.Lin.rzPlus _ _ _ q17 _ q19)
                             have q21 := Tropic.spot_intro q5 q14 7 (Tropic.Op.sub q5 d q6) 17 rfl rfl
                             have q22 := @Iff.mp (d ≤ width s i) (Tropic.Good q5 true true (Tropic.Op.sub q5 d q6)) (Tropic.Op.leSub q5 d q6) (lower h i)
                             have q23 := Tropic.Lin.plus _ _ _ _ _ q20 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q21 q22)
                             let q29 := Tropic.Step.two q5
                             have q40 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q7 (d - q12)) (@Iff.refl _) (Tropic.Op.impApp _ _ (@Scale.res_approx G d) m)
                             have q58 := Tropic.spot_intro q5 q14 2 (Grain.hi s) 17 rfl rfl
                             have q60 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q14 _ (@Tropic.Lin.radd q5 q14 q6 _ (Tropic.spot_intro q5 q14 1 q6 17 rfl rfl) _ _ (@Tropic.spot_intro q5 q14 10 _ 17 rfl rfl) _ _
                               (@Tropic.spot_intro q5 q14 11 _ 17 rfl rfl) (@Tropic.Op.subRow q5 _ _))) _ (@Tropic.Lin.rzPlus q5 q14 _ (@Tropic.Lin.radd q5 q14 _ _ (@Tropic.spot_intro q5 q14 12 _ 17 rfl rfl) _ _
                               (@Tropic.spot_intro q5 q14 10 _ 17 rfl rfl) _ _ (@Tropic.spot_intro q5 q14 13 _ 17 rfl rfl) (@Tropic.Op.subRow q5 _ _)) _ (@Tropic.Lin.radd q5 q14 _ _ (@Tropic.spot_intro q5 q14 14 _ 17 rfl rfl) _ _ q58 _ _
                               (@Tropic.spot_intro q5 q14 11 _ 17 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
                             have q61 := Tropic.spot_intro q5 q14 13 (Grain.lo s) 17 rfl rfl
                             have q66 := fun (q63 : Tropic.Good q5 false false q6) => have q64 := (@Iff.mpr _ (Tropic.Good q5 true true q6) (Tropic.Op.leSub q5 (right s i) (left s i)) (Tropic.Step.of_zero q5 q6 true q63) :);
                               (Iff.mp (Tropic.Op.ltNot q5 (left s i) (right s i)) (And.left (@And.right _ _ (@cell_bounds G s i))) q64 :)
                             have q73 := Tropic.spot_intro q5 q14 12 (Tropic.Op.sub q5 (Grain.lo s) (left s i)) 17 rfl rfl
                             have q74 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (Grain.lo s) (left s i))) (Tropic.Op.leSub q5 (Grain.lo s) (left s i)) (@And.left _ _ (@cell_bounds G s i))
                             have q75 := Tropic.spot_intro q5 q14 14 (Tropic.Op.sub q5 (right s i) (Grain.hi s)) 17 rfl rfl
                             have q76 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (right s i) (Grain.hi s))) (Tropic.Op.leSub q5 (right s i) (Grain.hi s)) (And.right (@And.right _ _ (@cell_bounds G s i)))
                             have q81 := fun (q79 : Tropic.Good q5 true true q6) => Iff.mp (Tropic.Op.ltNot q5 (left s i) (right s i)) (And.left (@And.right _ _ (@cell_bounds G s i))) (@Iff.mpr _ _ (Tropic.Op.leSub q5 (right s i)
                               (left s i)) q79)
                             have q88 := fun (q1 : ¬Scale.res G d ≤ q2) => have q28 := (fun (q25 : Tropic.Good q5 false false q13) => have q26 := (@Iff.mpr _ (Tropic.Good q5 true true q13) (Tropic.Op.leSub q5 q12 q9)
                               (Tropic.Step.of_zero _ _ true q25) :); (q1 (Iff.mpr (@RTrop.le G (Scale.res G d) q2) q26) :) :); have q36 := (fun (q32 : q12 = q9) => have q33 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _
                               (@Tropic.Op.eqSub q5 q12 q9) q32) :); have q34 := (@Iff.mpr _ (Tropic.Good q5 true true q13) (Tropic.Op.leSub q5 q12 q9) q33 :); (q1 (Iff.mpr (@RTrop.le G (Scale.res G d) q2) q34) :) :);
                               have q37 := (Tropic.Op.impApp _ _ (@Scale.R.gap G (Scale.res G d) q2) (Iff.mpr (@Iff.refl _) q36) :); have q39 := (fun (q31 : ¬Tropic.Cmp q5 (Scale.v G) q7 q13) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 (q12 - q9))
                               (@Iff.refl _) q37 (@Iff.mpr _ _ (@Iff.refl _) q31) :); have q41 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 0 q7 17 rfl rfl) _ _ (Tropic.spot_intro q5 q14 4 q13 17 rfl rfl)
                               (Classical.byContradiction q39) (Tropic.Step.cmp_z _ _ _ _ q40) (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q44 := (fun (q24 : Tropic.Promo q5 false q13 (d - q12)) =>
                               have q30 := (Tropic.Step.cmp_link _ q29 _ _ (Tropic.Step.promo_cmp _ _ _ _ q24) q28 :); have q42 := (Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q5 q14 4 q13 17 rfl rfl) _ _ (Tropic.spot_intro q5 q14 9
                               (d - q12) 17 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q24) q28 (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q14 9 (d - q12) 17 rfl rfl) _ _
                               (Tropic.spot_intro q5 q14 0 q7 17 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G d) m)) q30 _ (Tropic.Mag.plus _ _ _ _ q41 _ q42) (@Tropic.checked q5 q14 _ 17 rfl rfl) :);
                               (Tropic.Mag.finish _ _ q43 :) :); have q45 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q14 9 (d - q12) 17 rfl rfl) q44 :); have q50 := (fun (q48 : Tropic.Good q5 true true q13) => q1
                               (@Iff.mpr _ _ (@RTrop.le G (Scale.res G d) q2) (@Iff.mpr _ _ (Tropic.Op.leSub q5 q12 q9) q48)) :); have q52 := (fun (q11 : ¬Tropic.Promo q5 true q13 q10) => have q46 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                               (Tropic.spot_intro q5 q14 3 q10 17 rfl rfl) q11 :); have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 9)) q45 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))) q46 :);
                               (Tropic.Lin.finish q5 q14 true q13 true (Tropic.Pack.spot (Nat.pow 17 4)) (@Tropic.spot_intro q5 _ 4 q13 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))) (Tropic.Pack.plus (Tropic.Pack.plus
                               (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                               (Tropic.Pack.spot (Nat.pow 17 9)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3))
                               (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 9))
                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))))) (Tropic.Lin.plus _ _ _ _ _ q23 _ q47) 0 (@Tropic.checked q5 q14 _ 17 rfl rfl) q50 :) :); have q53 := (Tropic.Step.promo_cmp _ _ _ _
                               (Classical.byContradiction q52) :); have q55 := (fun (q8 : ¬Tropic.Cmp q5 (Scale.v G) q7 q10) => have q54 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 3 q10 17 rfl rfl) _ _
                               (@Tropic.spot_intro q5 _ 0 q7 17 rfl rfl) q8 (Tropic.Step.cmp_link _ q29 _ _ q53 q28) _ (@Tropic.Mag.plus q5 q14 _ _ q41 _ (@Tropic.Mag.weak q5 q14 _ q29 q13 _ (Tropic.spot_intro q5 q14 4 q13 17 rfl rfl) q10 _
                               (Tropic.spot_intro q5 q14 3 q10 17 rfl rfl) q53 q28 (Tropic.Mag.twoMark q5 (Scale.v G)))) (@Tropic.checked q5 q14 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q54 :) :); have q57 := (fun (q3 : Tropic.Cmp q5
                               (Scale.v G) q6 q7) => @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q7 q10) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) q3) (Classical.byContradiction q55) :); have q71 := (fun
                               (q62 : Tropic.Promo q5 false q6 (Grain.lo s)) => have q67 := (Tropic.Step.cmp_link _ q29 _ _ (Tropic.Step.promo_cmp _ _ _ _ q62) q66 :); have q68 := (Tropic.Mag.weak _ _ _ _ _ _ q61 _ _
                               (Tropic.spot_intro q5 q14 0 q7 17 rfl rfl) (@lo_mod G s) q67 (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q69 := (Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q5 q14 1 q6 17 rfl rfl) _ _ q61
                               (Tropic.Step.promo_cmp _ _ _ _ q62) q66 (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q70 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q14 0 q7 17 rfl rfl) _ _
                               (Tropic.spot_intro q5 q14 1 q6 17 rfl rfl) q57 (Tropic.Step.cmp_z _ _ _ _ q40) _ (Tropic.Mag.plus _ _ _ _ q68 _ q69) (@Tropic.checked q5 q14 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q70 :) :);
                               have q72 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q60) (Tropic.Pack.spot (Nat.pow 17 13)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q61 q71) :); have q83 := (fun (q59 : ¬Tropic.Promo q5 true q6
                               (Grain.hi s)) => have q77 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q58 q59) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 14)))
                               (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q75 q76) :); have q78 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 12))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q73 q74) _ q77 :);
                               (Tropic.Lin.finish q5 q14 true q6 true (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.spot_intro q5 q14 1 q6 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.spot (Nat.pow 17 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                               (Tropic.Pack.spot (Nat.pow 17 12)) (Tropic.Pack.spot (Nat.pow 17 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 13)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 14))
                               (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 11)))))) (Tropic.Pack.spot (Nat.pow 17 13))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 12)))
                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 14)))))) (Tropic.Lin.plus _ _ _ _ _ q72 _ q78) 0
                               (@Tropic.checked q5 q14 _ 17 rfl rfl) q81 :) :); have q84 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q83) :); have q85 := (Tropic.Mag.weak _ _ _ _ _ _ q58 _ _
                               (Tropic.spot_intro q5 q14 0 q7 17 rfl rfl) (@hi_mod G s) (Tropic.Step.cmp_link _ q29 _ _ q84 q66) (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q86 := (Tropic.Mag.weak _ _ _ q29 _ _
                               (Tropic.spot_intro q5 q14 1 q6 17 rfl rfl) _ _ q58 q84 q66 (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q87 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 17 rfl rfl) _ _
                               (@Tropic.spot_intro _ _ 1 _ 17 rfl rfl) q57 (Tropic.Step.cmp_z _ _ _ _ q40) _ (Tropic.Mag.plus _ _ _ _ q85 _ q86) (@Tropic.checked q5 q14 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q87 :)
                             exact Classical.byContradiction q88)

end NSA.Grain

namespace HX.Obj.Flag

variable {C : HX G κ} {κ₁ : HX.Sig G} {D : HX G κ₁} {V : C.Obj} {W : D.Obj} {T : C.Obj}
variable {s : Grain G} {d : G.R} {X : V.Flag} {Y : W.Flag} {Z : T.Flag}

/-- Note neither sign nor positivity of d is required. -/
theorem On.mass_le_cross (hx : X.On s) (hy : Y.On s) (floor : s.MassFloor d)
    (h : V.Sub → W.Sub → G.R) (top : h ⊤ ⊤ = 0) (bot : h ⊥ ⊥ = 0)
    (p : ∀ t, 0 ≤ h (X.cut t) (Y.cut t))
    (t : ℝˢ) (l : Legal h) :
    d * h (X.cut t) (Y.cut t) ≤ X.cross Y h := by
  rw [hx.cross hy h l,top,bot,mul_zero,mul_zero,sub_zero,zero_add]
  have pos (i) := mul_nonneg (s.mass_nonneg i) (p (s.right i))
  rcases s.cases t with lo | hi | ⟨i,k⟩
  · rw [hx.low lo,hy.low lo,top,mul_zero]; (suffices q0 : ∀ (i : NSA.Obj.El (Grain.cell s)), 0 ≤ Grain.mass s i * h (X.cut (Grain.right s i)) (Y.cut (Grain.right s i)) from (by
                                               set_option backward.isDefEq.respectTransparency false in
                                               have q1 := @Grain.instSmallCell G s
                                               have q2 := @Scale.small_hFinite _ _ q1
                                               let q3 := @HFinset.univ (Grain.cell s) q2
                                               have q4 := @testable_sub _ (HFinset.pred q3) (@Scale.Small.testable _ _ q1)
                                               have q5 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q4
                                               have q6 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ q1)
                                               have q7 := @Sums.zero (Scale.R G) Scale.instFieldR (NSA.Obj.El (Grain.cell s)) Scale.sum (instSummatorRElReval (HMeasure.count q3))
                                               have q18 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop))))
                                               have q31 := fun (q8 : Probe) (q9 : NSA.Obj.El q8.obj → NSA.Obj.El (Grain.cell s)) (q10 : Plot q9) => have q11 := (Plot.app (@Grain.legal_mass G q8) (@legal_auto _ _ _
                                                 (@Grain.instAllLegal G) s q8) :); have q12 := (Plot.app (@Scale.legal_mul G q8) (Plot.app q11 q10) :); have q13 := (Plot.app (@legal_cut G κ C q8) (@legal_auto _ _ _
                                                 (@Obj.instAllLegal G κ C) V q8) :); have q14 := (Plot.app q13 (@legal_auto _ _ _ (@instAllLegal G κ C V) X q8) :); have q17 := (fun (q15 : NSA.Obj.El q8.obj) => @ival._proof_1 (fixed ℝ)
                                                 (HFinset.pred s.points) (ival (q9 q15)) :); have q19 := (@legal_auto _ _ _ q18 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred (fixed ℝ))
                                                 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)) (HFinset.pred s.points)) q8 :); have q22 := (fun (q20 : NSA.Obj.El q8.obj) =>
                                                 @ival._proof_1 (Grain.index s) (Grain.cellPred s) (q9 q20) :); have q23 := (@legal_auto _ _ _ q18 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred (Grain.index s))
                                                 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Grain.index s)) (Grain.cellPred s)) q8 :); have q24 := (@Transfer.Prog.plot_push _ _ (fun ρ =>
                                                 Subtype ρ.2) (fun i => ISub (Grain.cellPred s)) _ _ q23 q10 :); have q25 := (@Transfer.Prog.plot_push _ _ (fun ρ => Subtype ρ.2) (fun i => ISub (HFinset.pred s.points)) _ (fun i => ival
                                                 (q9 i)) q19 (@Transfer.Prog.plot_read _ _ _ _ _ _ q22 q24) :); have q26 := (@Plot.app _ _ _ _ _ _ _ _ q14 (fun i => Grain.right s (q9 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q17 q25) :);
                                                 have q27 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ₁ D) W q8 :); have q28 := (Plot.app (Plot.app (@legal_cut G κ₁ D q8) q27) (@legal_auto _ _ _ (@instAllLegal G κ₁ D W) Y q8) :);
                                                 have q29 := (@Plot.app _ _ _ _ _ _ _ _ q28 (fun i => Grain.right s (q9 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q17 q25) :); (Plot.app q12 (Plot.app (Plot.app (l q8) q26) q29) :)
                                               have q32 := @legal_fun (NSA.Obj.El (Grain.cell s)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (Grain.cell s)) (fun x =>
                                                 Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Grain.mass s i * h (X.cut (Grain.right s i)) (Y.cut (Grain.right s i))) q31
                                               have q33 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Grain.cell s)) Scale.sum (instSummatorRElReval (HMeasure.count q3)) (fun i => Grain.mass s i * h (X.cut (Grain.right s i))
                                                 (Y.cut (Grain.right s i))) q32
                                               have q34 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q5 q6 _ (@instSupportCount (Grain.cell s) q3)
                                               have q35 := @Scale.instIsStrictOrderedRingR G
                                               exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe Scale.sum false) _ _ _ _ q7 q33 True.intro q0)); exact pos
  · rw [hx.high hi,hy.high hi,bot,mul_zero]; (suffices q0 : ∀ (i : NSA.Obj.El (Grain.cell s)), 0 ≤ Grain.mass s i * h (X.cut (Grain.right s i)) (Y.cut (Grain.right s i)) from (by
                                                 set_option backward.isDefEq.respectTransparency false in
                                                 have q1 := @Grain.instSmallCell G s
                                                 have q2 := @Scale.small_hFinite _ _ q1
                                                 let q3 := @HFinset.univ (Grain.cell s) q2
                                                 have q4 := @testable_sub _ (HFinset.pred q3) (@Scale.Small.testable _ _ q1)
                                                 have q5 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q4
                                                 have q6 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ q1)
                                                 have q7 := @Sums.zero (Scale.R G) Scale.instFieldR (NSA.Obj.El (Grain.cell s)) Scale.sum (instSummatorRElReval (HMeasure.count q3))
                                                 have q18 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop))))
                                                 have q31 := fun (q8 : Probe) (q9 : NSA.Obj.El q8.obj → NSA.Obj.El (Grain.cell s)) (q10 : Plot q9) => have q11 := (Plot.app (@Grain.legal_mass G q8) (@legal_auto _ _ _
                                                   (@Grain.instAllLegal G) s q8) :); have q12 := (Plot.app (@Scale.legal_mul G q8) (Plot.app q11 q10) :); have q13 := (Plot.app (@legal_cut G κ C q8) (@legal_auto _ _ _
                                                   (@Obj.instAllLegal G κ C) V q8) :); have q14 := (Plot.app q13 (@legal_auto _ _ _ (@instAllLegal G κ C V) X q8) :); have q17 := (fun (q15 : NSA.Obj.El q8.obj) => @ival._proof_1 (fixed ℝ)
                                                   (HFinset.pred s.points) (ival (q9 q15)) :); have q19 := (@legal_auto _ _ _ q18 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred (fixed ℝ))
                                                   (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)) (HFinset.pred s.points)) q8 :); have q22 := (fun (q20 : NSA.Obj.El q8.obj) =>
                                                   @ival._proof_1 (Grain.index s) (Grain.cellPred s) (q9 q20) :); have q23 := (@legal_auto _ _ _ q18 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred (Grain.index s))
                                                   (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Grain.index s)) (Grain.cellPred s)) q8 :); have q24 := (@Transfer.Prog.plot_push _ _ (fun ρ =>
                                                   Subtype ρ.2) (fun i => ISub (Grain.cellPred s)) _ _ q23 q10 :); have q25 := (@Transfer.Prog.plot_push _ _ (fun ρ => Subtype ρ.2) (fun i => ISub (HFinset.pred s.points)) _ (fun i => ival
                                                   (q9 i)) q19 (@Transfer.Prog.plot_read _ _ _ _ _ _ q22 q24) :); have q26 := (@Plot.app _ _ _ _ _ _ _ _ q14 (fun i => Grain.right s (q9 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q17 q25) :);
                                                   have q27 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ₁ D) W q8 :); have q28 := (Plot.app (Plot.app (@legal_cut G κ₁ D q8) q27) (@legal_auto _ _ _ (@instAllLegal G κ₁ D W) Y q8) :);
                                                   have q29 := (@Plot.app _ _ _ _ _ _ _ _ q28 (fun i => Grain.right s (q9 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q17 q25) :); (Plot.app q12 (Plot.app (Plot.app (l q8) q26) q29) :)
                                                 have q32 := @legal_fun (NSA.Obj.El (Grain.cell s)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (Grain.cell s)) (fun x =>
                                                   Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Grain.mass s i * h (X.cut (Grain.right s i)) (Y.cut (Grain.right s i))) q31
                                                 have q33 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Grain.cell s)) Scale.sum (instSummatorRElReval (HMeasure.count q3)) (fun i => Grain.mass s i * h (X.cut (Grain.right s i))
                                                   (Y.cut (Grain.right s i))) q32
                                                 have q34 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q5 q6 _ (@instSupportCount (Grain.cell s) q3)
                                                 have q35 := @Scale.instIsStrictOrderedRingR G
                                                 exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe Scale.sum false) _ _ _ _ q7 q33 True.intro q0)); exact pos
  · rw [hx.cell k,hy.cell k]
    exact (mul_le_mul_of_nonneg_right (floor i) (p _)).trans
      (Scale.single_le_sum (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Scale.legal_mul J) (Plot.app (Plot.app (Grain.legal_mass J) (legal_auto s J)) ‹Plot x›)) (Plot.app (Plot.app (l J) (Plot.app (Plot.app (Plot.app
         (legal_cut J) (legal_auto V J)) (legal_auto X J)) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × Subtype ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push
         ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred (fixed ℝ)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
         (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)) (HFinset.pred s.points)) J) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × Subtype ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ↑ρ.2)
         (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred (Grain.index s))
         (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Grain.index s)) (Grain.cellPred s)) J) ‹Plot x›)))))) (Plot.app (Plot.app (Plot.app (legal_cut J) (legal_auto W J)) (legal_auto Y J))
         (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × Subtype ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (legal_auto
         (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred (fixed ℝ)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)) (HFinset.pred s.points)) J)
         (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × Subtype ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (legal_auto
         (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred (Grain.index s)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Grain.index s))
         (Grain.cellPred s)) J) ‹Plot x›))))))) pos i)

theorem On.mass_le_over {Y : V.Flag} (hx : X.On s) (hy : Y.On s) (floor : s.MassFloor d)
    (t : ℝˢ) : d * (X.cut t).leak (Y.cut t) ≤ X.over Y :=
  hx.mass_le_cross (l := by exact fun I => Plot.app (Sub.legal_leak I) (legal_auto V I)) hy floor Sub.leak (by simp) (by simp) (fun _ => Sub.leak_nonneg ..) _

theorem On.mass_le_leak (hx : X.On s) (hz : Z.On s) (floor : s.MassFloor d)
    (f : V ⟶ₕ T) (t : ℝˢ) :
    d * (f.image (X.cut t)).leak (Z.cut t) ≤ X.leak f Z :=
  hx.mass_le_cross (l := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (Sub.legal_leak J_1) (legal_auto T J_1)) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J_1)
                              (legal_auto V J_1)) (legal_auto T J_1)) (legal_auto f J_1)) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) ‹Plot x_1›) hz floor (fun x z => (f.image x).leak z)
    (by simp) (by simp) (fun _ => Sub.leak_nonneg ..) _

/-- Extract a bound at a cut on a cell. The cost h may be bounded
below by a negative k; account separately for endpoint costs.
For t outside, use `On.low`, `On.high`. -/
theorem On.mass_le_lift (hx : X.On s) (floor : s.MassFloor d)
    (h : V.Sub → G.R) (k : G.R) (p : ∀ t, s.Inside t → k ≤ h (X.cut t))
    {t : ℝˢ} (ht : s.Inside t) (l : Legal h) :
    d * (h (X.cut t)-k) ≤
      X.lift h - (G.res s.lo * h ⊤ - G.res s.hi * h ⊥) -
      (G.res s.hi - G.res s.lo) * k := by
  obtain ⟨i,hi⟩ := ht.exists_has
  rw [hx.within.lift (l := by exact fun I => l I) (ma := by (set_option backward.isDefEq.respectTransparency false in
                                                  have q2 := fun (q1 : ¬Scale.Mod G (Grain.lo s)) => q1 (@Grain.lo_mod G s)
                                                  exact Classical.byContradiction q2)) (mb := by (set_option backward.isDefEq.respectTransparency false in
                                                  have q2 := fun (q1 : ¬Scale.Mod G (Grain.hi s)) => q1 (@Grain.hi_mod G s)
                                                  exact Classical.byContradiction q2)) s.lo_le_hi h,add_sub_cancel_left]
  refine (mul_le_mul_of_nonneg_right (floor i) (sub_nonneg.mpr (p _ ht))).trans ?_
  rw [Grain.mass, ← lineInt_const (ma := s.left_mod i) (mb := s.right_mod i)
      (s.left_lt_right i).le,
      ← lineInt_const (ma := s.lo_mod) (mb := s.hi_mod) s.lo_le_hi]
  (suffices q0 : ∀ (u : NSA.Obj.El (fixed ℝ)), (if Grain.left s i < u ∧ u ≤ Grain.right s i then h (X.cut t) - k else 0) ≤ (if Grain.lo s < u ∧ u ≤ Grain.hi s then h (X.cut u) else 0) - if Grain.lo s < u ∧ u ≤ Grain.hi s then k else 0 from
     (by
      set_option backward.isDefEq.respectTransparency false in
      let q8 : (Space.{1}) := Space.witness (internalSpace Dyn)
      have q10 := fun (q1 : Probe) => have q7 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El (fixed ℝ)) (q5 : Plot q4) => @legal_auto _ _ _ (Scale.instAllLegalR G) (h (X.cut t) - k) q2 :);
        (@plot_fun q1 (fun i => NSA.Obj.El (fixed ℝ)) (fun i x => Scale.R G) (internalSpace Dyn) q8 (fun i => instLawElInternalSpaceDyn (fixed ℝ)) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i x => h (X.cut t) - k) q7 :)
      have q11 := lineInt_layer _ _ _ (@Grain.left_mod G s i) (@Grain.right_mod G s i) q10
      have q13 := fun (q12 : ¬Scale.Mod G (Grain.lo s)) => q12 (@Grain.lo_mod G s)
      have q15 := fun (q14 : ¬Scale.Mod G (Grain.hi s)) => q14 (@Grain.hi_mod G s)
      have q25 := fun (q16 : Probe) => have q23 := (fun (q17 : Probe) (q18 : NSA.Obj.El (Arr q17.obj q16.obj)) (q19 : NSA.Obj.El q17.obj → NSA.Obj.El (fixed ℝ)) (q20 : Plot q19) => have q21 := (@legal_auto _ _ _
        (@Obj.instAllLegal G κ C) V q17 :); have q22 := (Plot.app (Plot.app (@legal_cut G κ C q17) q21) (@legal_auto _ _ _ (@instAllLegal G κ C V) X q17) :); (Plot.app (l q17) (Plot.app q22 q20) :) :);
        (@plot_fun q16 (fun i => NSA.Obj.El (fixed ℝ)) (fun i x => Scale.R G) (internalSpace Dyn) q8 (fun i => instLawElInternalSpaceDyn (fixed ℝ)) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i t => h (X.cut t)) q23 :)
      have q26 := lineInt_layer _ _ _ (Classical.byContradiction q13) (Classical.byContradiction q15) q25
      have q27 := @congrArg _ (Scale.R G → Scale.R G) _ _ HSub.hSub q26
      have q35 := fun (q28 : Probe) => have q33 := (fun (q29 : Probe) (q30 : NSA.Obj.El (Arr q29.obj q28.obj)) (q31 : NSA.Obj.El q29.obj → NSA.Obj.El (fixed ℝ)) (q32 : Plot q31) => @legal_auto _ _ _ (Scale.instAllLegalR G) k q29 :);
        (@plot_fun q28 (fun i => NSA.Obj.El (fixed ℝ)) (fun i x => Scale.R G) (internalSpace Dyn) q8 (fun i => instLawElInternalSpaceDyn (fixed ℝ)) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i x => k) q33 :)
      have q36 := lineInt_layer _ _ _ (@Grain.lo_mod G s) (@Grain.hi_mod G s) q35
      have q37 := Classical.byContradiction q13
      have q38 := Classical.byContradiction q15
      have q39 := @Grain.lo_mod G s
      have q40 := @Grain.hi_mod G s
      have q41 := @Piece.integral_sub G (Piece.window (Grain.lo s) (Grain.hi s) q37 q38 (fun t => h (X.cut t)) q25) (Piece.window (Grain.lo s) (Grain.hi s) q39 q40 (fun x => k) q35)
      have q42 := congr (@congrArg _ (Scale.R G → Prop) _ _ LE.le q11) (Eq.trans (congr q27 q36) (Eq.symm q41))
      have q44 := @Grain.left_mod G s i
      have q45 := @Grain.right_mod G s i
      have q47 := fun (q43 : NSA.Obj.El (fixed ℝ)) => have q46 := (@id (Piece.Layer.Rule.Goal LE.le q43 ((Piece.window (Grain.left s i) (Grain.right s i) q44 q45 (fun x => h (X.cut t) - k) q10).val q43) ((Piece.window (Grain.lo s)
        (Grain.hi s) q37 q38 (fun t => h (X.cut t)) q25 - Piece.window (Grain.lo s) (Grain.hi s) q39 q40 (fun x => k) q35).val q43) = ((if Grain.left s i < q43 ∧ q43 ≤ Grain.right s i then h
        (X.cut t) - k else 0) ≤ (if Grain.lo s < q43 ∧ q43 ≤ Grain.hi s then h (X.cut q43) else 0) - if Grain.lo s < q43 ∧ q43 ≤ Grain.hi s then k else 0)) (@congrArg _ Prop _ _ _ (@Piece.sub_val G _ _ q43)) :); (Eq.mpr q46 (q0 q43) :)
      exact Eq.mpr (id q42) (Piece.Layer.both q47)); intro u)
  split
  · next e =>
      have eu : s.Has i u := e
      rw [if_pos (by exact eu.inside),if_pos (by exact eu.inside),hx.cell hi,hx.cell eu]
  · split
    · exact sub_nonneg.mpr (p _ ‹_›)
    · simp

theorem cut_le_over (X Y : V.Flag) (a b)
    (ma : G.Mod a) (mb : G.Mod b) :
    max (G.res b-G.res a) 0 * (X.cut b).leak (Y.cut a) ≤ X.over Y := by
  rw [← Piece.integral_pulse _ _ ma mb]
  (suffices q0 : ∀ (t : NSA.Obj.El (fixed ℝ)), (if a < t ∧ t ≤ b then Sub.leak (X.cut b) (Y.cut a) else 0) ≤ Sub.leak (X.cut t) (Y.cut t) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @congrArg _ Prop _ _ (LE.le (Piece.integral (Piece.pulse a b ma mb (Sub.leak (X.cut b) (Y.cut a))))) (@over_layer G κ C V X Y)
      have q4 := fun (q2 : NSA.Obj.El (fixed ℝ)) => have q3 := (@id (Piece.Layer.Rule.Goal LE.le q2 ((Piece.pulse a b ma mb (Sub.leak (X.cut b) (Y.cut a))).val q2) ((overDensity X Y).val q2) = ((if a < q2 ∧ q2 ≤ b then Sub.leak (X.cut b)
        (Y.cut a) else 0) ≤ Sub.leak (X.cut q2) (Y.cut q2))) (@congrArg _ Prop _ _ _ (@overDensity_val G κ C V X Y q2)) :); (Eq.mpr q3 (q0 q2) :)
      exact Eq.mpr (id q1) (Piece.Layer.both q4)); intro t)
  split
  · next h =>
      exact (Sub.leak_mono_left (X.antitone h.2) _).trans
        (Sub.leak_anti_right _ (Y.antitone h.1.le))
  · exact Sub.leak_nonneg ..

theorem cut_le_leak (X : V.Flag) (f : V ⟶ₕ T) (Z : T.Flag) (a b)
    (ma : G.Mod a) (mb : G.Mod b) :
    max (G.res b-G.res a) 0 * (f.image (X.cut b)).leak (Z.cut a) ≤ X.leak f Z := by
  rw [← Piece.integral_pulse _ _ ma mb]
  (suffices q0 : ∀ (t : NSA.Obj.El (fixed ℝ)), (if a < t ∧ t ≤ b then Sub.leak (Hom.image f (X.cut b)) (Z.cut a) else 0) ≤ Sub.leak (Hom.image f (X.cut t)) (Z.cut t) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @congrArg _ Prop _ _ (LE.le (Piece.integral (Piece.pulse a b ma mb (Sub.leak (Hom.image f (X.cut b)) (Z.cut a))))) (@leak_layer G κ C V T X f Z)
      have q4 := fun (q2 : NSA.Obj.El (fixed ℝ)) => have q3 := (@id (Piece.Layer.Rule.Goal LE.le q2 ((Piece.pulse a b ma mb (Sub.leak (Hom.image f (X.cut b)) (Z.cut a))).val q2)
        ((leakDensity X f Z).val q2) = ((if a < q2 ∧ q2 ≤ b then Sub.leak (Hom.image f (X.cut b)) (Z.cut a) else 0) ≤ Sub.leak (Hom.image f (X.cut q2)) (Z.cut q2))) (@congrArg _ Prop _ _ _ (@leakDensity_val G κ C V T X f Z q2)) :);
        (Eq.mpr q3 (q0 q2) :)
      exact Eq.mpr (id q1) (Piece.Layer.both q4)); intro t)
  split
  · next h =>
      exact (Sub.leak_mono_left (f.image_mono (X.antitone h.2)) _).trans
        (Sub.leak_anti_right _ (Z.antitone h.1.le))
  · exact Sub.leak_nonneg ..

end HX.Obj.Flag
end OAI.NumberTheory.RankCircuits
