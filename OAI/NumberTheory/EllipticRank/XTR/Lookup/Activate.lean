-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Lookup.Rep
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Room

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Lab
open NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {E : Lab C}

variable {p : G.R} {n : ℕˢ}

set_option maxHeartbeats 4000000 in
/-- Chain criterion insensitive to global size. -/
theorem Ray.chain {f : ℕˢ → E.Ray} (l : Legal f) (m : (n:ℝˢ) ≼ₐ[p.val] 1)
    (h : ∀ i : HFin n, f (hval i) ≈ᵣ[p] f (hval i + 1)) :
    f 0 ≈ᵣ[p] f n := by
  let d := (f 0).d2 (f n)
  have dd : 0 ≤ d := d2_nonneg ..
  let check i := ((f i).pair (f n) - (f i).pair (f 0)) / (1 + d)
  have lc : Legal check := by unfold check; simp only [div_eq_mul_inv]; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Scale.legal_mul J) (Plot.app (Plot.app (Scale.legal_sub J) (Plot.app (Plot.app (legal_pair J) (Plot.app
                                (l J) ‹Plot x›)) (legal_auto (f n) J))) (Plot.app (Plot.app (legal_pair J) (Plot.app (l J) ‹Plot x›)) (legal_auto (f 0) J)))) (legal_auto (1 + d)⁻¹ J)
  have : G.Small (HFin n) := Scale.small_hFin (by (set_option backward.isDefEq.respectTransparency false in
                                                   have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                   let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                   let q4 := Tropic.Step.one q3
                                                   let q7 := Tropic.Step.cost q3 (Scale.R.val p)
                                                   have q8 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q7) fun h => q4) (Tropic.fork q3 2 (fun h => Scale.R.val p) fun h =>
                                                     hnatCast n) }) 1 q4 7 rfl rfl
                                                   have q9 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q8)
                                                   let q11 := Tropic.Step.two q3
                                                   have q14 := fun (q12 : Tropic.Good q3 false false q7) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q12)
                                                   have q16 := Tropic.Mag.ofUnit q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q7) fun h => q4) (Tropic.fork q3 2 (fun h => Scale.R.val p) fun h => hnatCast n) })
                                                     (Scale.v G) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) q9
                                                   have q21 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q7) fun h => q4) (Tropic.fork q3 2 (fun h => Scale.R.val p) fun h =>
                                                     hnatCast n) }) 0 q7 7 rfl rfl
                                                   have q22 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q7) fun h => q4) (Tropic.fork q3 2 (fun h => Scale.R.val p) fun h => hnatCast n) }) 2
                                                     (Scale.R.val p) 7 rfl rfl
                                                   have q26 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q7) fun h => q4) (Tropic.fork q3 2 (fun h => Scale.R.val p) fun h => hnatCast n) }) 3
                                                     (hnatCast n) 7 rfl rfl
                                                   have q27 := Tropic.checked q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q7) fun h => q4) (Tropic.fork q3 2 (fun h => Scale.R.val p) fun h => hnatCast n) })
                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1))
                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) 7 rfl rfl
                                                   have q29 := fun (q1 : ¬Scale.Mod G (hnatCast n)) => have q5 := (Tropic.Step.cmp_z q3 (Scale.v G) (hnatCast n) q4 q1 :); have q6 := (Tropic.Step.cmp_link q3 (Scale.R.val p)
                                                     (hnatCast n) q4 m q5 :); have q20 := (fun (q10 : Tropic.Cmp q3 q11 q7 q4) => have q15 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q3 _ 0 q7 7 rfl rfl) _ _ q8 q10 q14
                                                     (Tropic.Mag.twoMark q3 (Scale.v G)) :); have q17 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q3 _ 0 q7 7 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q16 _ q15)
                                                     (@Tropic.checked q3 _ _ 7 rfl rfl) :); have q18 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q3 _ 3 _ 7 rfl rfl) _ _ q8 m q5 q17 :);
                                                     have q19 := (Tropic.Mag.forceOut _ _ _ _ _ _ q8 _ _ (@Tropic.spot_intro q3 _ 3 _ 7 rfl rfl) q1 q6 _ q18 (@Tropic.checked q3 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q19 :) :);
                                                     have q23 := (Tropic.Mag.weak _ _ _ q11 _ _ q21 _ _ q22 (Tropic.Step.cost_ub _ _ q20) q14 (Tropic.Mag.twoMark q3 (Scale.v G)) :); have q24 := (Tropic.Mag.plus _ _ _ _ q23 _
                                                     (@Tropic.Mag.weak q3 _ _ _ _ _ q22 q4 _ q8 (@Scale.R.mod G p) (@Tropic.Step.cmp_link q3 q11 q7 _ (Tropic.Step.cost_ub _ _ q20) q14) (@Tropic.Mag.rootMark q3 _)) :);
                                                     have q25 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q3 _ 0 _ 7 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q16 _ q24) (@Tropic.checked q3 _ _ 7 rfl rfl) :);
                                                     have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ q8 _ _ q26 q1 q6 _ (Tropic.Mag.weak _ _ _ _ _ _ q26 _ _ q8 m q5 q25) q27 :); (Tropic.Mag.finish _ _ q28 :)
                                                   exact Classical.byContradiction q29))
  have e : check n - check 0 =ₐ[p] 0 := by
    have sh : G.res (hcard (HFin n)) ≼ₐ[p] 1 := by rw [hcard_hFin]; (set_option backward.isDefEq.respectTransparency false in
                                                                     let q2 : (Hy ℝ) := hnatCast n
                                                                     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                     let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                     let q6 := Tropic.Step.one q5
                                                                     let q8 := Scale.R.val (Scale.res G q2)
                                                                     have q11 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q2 - q8) fun h => q6) (Tropic.fork q5 2 (fun h => q8) fun h =>
                                                                       q2) }) 1 q6 7 rfl rfl
                                                                     have q12 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q2 - q8) fun h => q6) (Tropic.fork q5 2 (fun h => q8) fun h =>
                                                                       q2) }) 3 q2 7 rfl rfl
                                                                     have q13 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Scale.v G) (Scale.R.val p))
                                                                     have q15 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q2 - q8) fun h => q6) (Tropic.fork q5 2 (fun h => q8) fun h => q2) })
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                       (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) 7 rfl rfl
                                                                     let q22 := Tropic.Step.two q5
                                                                     have q23 := Tropic.Lin.ofZero _ _ false q8 _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 0 _ 7 rfl rfl) q8 _
                                                                       (@Tropic.spot_intro q5 _ 2 q8 7 rfl rfl) q2 _ q12 (@Tropic.Op.subRow q5 q2 q8)))
                                                                     have q27 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q2 - q8) fun h => q6) (Tropic.fork q5 2 (fun h => q8) fun h => q2) }) 0
                                                                       (q2 - q8) 7 rfl rfl
                                                                     have q34 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q2 - q8) fun h => q6) (Tropic.fork q5 2 (fun h => q8) fun h => q2) })
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                       (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap
                                                                       (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
                                                                     have q36 := fun (q1 : ¬Grow p (Scale.res G q2) 1) => have q9 := (fun (q7 : Tropic.Cmp q5 (Scale.R.val p) q8 q6) => q1 (@Iff.mpr _ _ (@RTrop.grow G p _ _) q7) :);
                                                                       have q10 := (Tropic.Step.cmp_link q5 (Scale.v G) q8 q6 (@Scale.R.mod G (Scale.res G q2)) (Tropic.Step.cmp_z _ _ _ _ q9) :); have q18 := (fun (q3 : ¬Tropic.Cmp q5
                                                                       (Scale.v G) q2 q6) => have q14 := (Tropic.Mag.weak _ _ _ _ _ _ q12 _ _ q11 m (Tropic.Step.cmp_z _ _ _ _ q3) (Tropic.Mag.rightMark _ _ _ _ q13) :);
                                                                       have q16 := (Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _ q12 q3 q10 _ q14 q15 :); have q17 := (Tropic.Mag.joinOut _ _ _ _ q16 (@Tropic.Mag.forceOut q5 _ _ _ q6 _ q11 q8 _
                                                                       (@Tropic.spot_intro q5 _ 2 q8 7 rfl rfl) q9 q10 _ (@Tropic.Mag.weak q5 _ _ _ q8 _ (@Tropic.spot_intro q5 _ 2 q8 7 rfl rfl) q6 _ q11 (@Scale.R.mod G (Scale.res G q2))
                                                                       (Tropic.Step.cmp_z _ _ _ _ q9) (@Tropic.Mag.leftMark q5 _ _ _ q13)) (@Tropic.checked q5 _ _ 7 rfl rfl)) :); (Tropic.Mag.finish _ _ q17 :) :);
                                                                       have q19 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q18) :); have q20 := (@Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 (q2 - q8))
                                                                       (@Iff.refl _) q19 :); have q26 := (fun (q24 : Tropic.Cmp q5 q22 q8 q2) => have q25 := (Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _
                                                                       (@Tropic.spot_intro q5 _ 2 q8 7 rfl rfl) q9 q10 _ (@Tropic.Mag.plus q5 _ _ _ (@Tropic.Mag.weak q5 _ _ _ q2 _ q12 q6 _ q11 m (@Tropic.Step.cmp_link q5 q22 q8 q2 q24
                                                                       (Tropic.Step.cmp_z _ _ _ _ q9)) (@Tropic.Mag.rootMark q5 _)) _ (@Tropic.Mag.weak q5 _ _ q22 q8 _ (@Tropic.spot_intro q5 _ 2 q8 7 rfl rfl) q2 _ q12 q24
                                                                       (Tropic.Step.cmp_z _ _ _ _ q9) (@Tropic.Mag.twoMark q5 _))) (@Tropic.checked q5 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q25 :) :); have q30 := (fun
                                                                       (q21 : ¬Tropic.Cmp q5 q22 q8 (q2 - q8)) => have q28 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3)))
                                                                       (Tropic.Lin.ofSmall _ _ false _ true _ _ q12 q26) (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q27 q21) :);
                                                                       (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q5 _ 2 q8 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q23 _ q28) 0 (@Tropic.checked q5 _ _ 7 rfl rfl)
                                                                       (Tropic.Step.cmp_z _ _ _ _ q9) :) :); have q31 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30) (Tropic.Step.cmp_z _ _ _ _ q9) :);
                                                                       have q32 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ q11 _ _ (@Tropic.spot_intro q5 _ 2 q8 7 rfl rfl) q9 q10 :); have q33 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                       (@Tropic.spot_intro q5 _ 2 q8 7 rfl rfl) _ _ q27 (Classical.byContradiction q30) (Tropic.Step.cmp_z _ _ _ _ q9) (Tropic.Mag.twoMark q5 (Scale.v G)) :);
                                                                       have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _ q27 _ _ q11 q20 q31 _ (Tropic.Mag.plus _ _ _ _ q32 _ q33) q34 :); (Tropic.Mag.finish _ _ q35 :)
                                                                     exact Classical.byContradiction q36)
    rw [← lc.sum_step n]
    (suffices q0 : ∀ (i : NSA.Obj.El (HFin n)), AlmostEq p (check (hval i + 1) - check (hval i)) 0 from (by
        set_option backward.isDefEq.respectTransparency false in
        have q10 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℕ)))
        have q18 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El (HFin n)) (q3 : Plot q2) => have q6 := (fun (q4 : NSA.Obj.El q1.obj) => @instAddHy._proof_1 ℕ instAddNat (hval (q2 q4)) 1 :); have q7 := (@legal_auto _ _ _
          (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q1 :); have q9 := (fun (q8 : NSA.Obj.El q1.obj) => @hval._proof_1 n (q2 q8) :); have q11 := (@legal_auto _ _ _ q10 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
          (fixed ℕ) Transfer.Prog.empty n) q1 :); have q12 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2) q11 q3 :); have q13 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i => hval (q2 i)) q7
          (@Transfer.Prog.plot_read _ _ _ _ _ _ q9 q12) :); have q14 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) 1 q1 :); have q15 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q6 (Transfer.Prog.plot_push _ (fun ρ => ℕ) q13 q14) :);
          have q16 := (Plot.app (@Scale.legal_sub G q1) (Plot.app (lc q1) q15) :); have q17 := (@Plot.app _ _ _ _ _ _ _ _ (lc q1) (fun i => hval (q2 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q9 q12) :); (Plot.app q16 q17 :)
        have q19 := @legal_fun (NSA.Obj.El (HFin n)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (HFin n)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => check
          (hval i + 1) - check (hval i)) q18
        have q20 := @Scale.small_hFinite _ _ this
        have q21 := @testable_sub _ (HFinset.pred (HFinset.univ (HFin n))) (@Scale.Small.testable _ _ this)
        have q22 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q21
        have q23 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ this)
        have q24 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (HFin n)) Scale.sum (instSummatorRElReval (HMeasure.count (HFinset.univ (HFin n)))) (fun i => check (hval i + 1) - check (hval i)) q19
        have q25 := @Sums.zero (Scale.R G) Scale.instFieldR (NSA.Obj.El (HFin n)) Scale.sum (instSummatorRElReval (HMeasure.count (HFinset.univ (HFin n))))
        have q26 := @instSupportCount (HFin n) (HFinset.univ (HFin n))
        have q27 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q22 q23 _ q26
        have q28 := @Scale.instIsStrictOrderedRingR G
        have q29 := @instDisplayRElRevalCountUnivModerateResHnatCastRealHcard._proof_1 _ _ q20 q23
        have q30 := @instDisplayRElRevalCountUnivModerateResHnatCastRealHcard _ _ q20 (@Scale.Small.testable _ _ this) q23
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendAlmostEqOfDisplay Scale.sum false p) _ _ _ _ q24 q25 sh q0)); intro i; unfold check
    rw [← sub_div,sub_sub_sub_comm]
    unfold d
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := f (hval i + 1)
     let q3 := pair q2 (f n)
     let q4 := pair (f (hval i)) (f n)
     let q5 := q3 - q4
     let q6 := pair q2 (f 0)
     let q7 := pair (f (hval i)) (f 0)
     let q8 := q6 - q7
     let q9 := q5 - q8
     let q10 := d2 (f 0) (f n)
     let q11 := 1 + q10
     let q12 := q9 / q11
     have q13 := @Scale.instIsStrictOrderedRingR G
     let q14 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q13 }
     let q15 := Tropic.Step.one q14
     let q16 := d2 (f (hval i)) q2
     have q17 := @Iff.mp _ (¬Tropic.Cmp q14 p q15 q16) (@Iff.refl _) (h i)
     let q20 := Tropic.Step.two q14
     let q21 := q7 + q3
     let q22 := q21 - q4
     let q23 := q22 - q6
     let q24 := q23 ^ 2
     let q25 := q16 * q10
     let q28 := q12 - 0
     let q31 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q14) q4 (nat_lit 1) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q14))
     have q32 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q14) q31 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q33 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q14) q3 (nat_lit 1) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q14)))
     have q34 := @Cash.Proof.azr (Scale.R G) (Tropic.X.NF.setup q14) q33
     have q35 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q32 q34
     have q36 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q14 q3 q4) (Tropic.X.NF.atom q14 q3) (Tropic.X.NF.atom q14 q4) q35
     let q37 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q14) q7 (nat_lit 1) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q14))
     have q38 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q14) q37 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q39 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q14) q6 (nat_lit 1) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q14))
     let q40 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q39
     have q41 := @Cash.Proof.azl (Scale.R G) (Tropic.X.NF.setup q14) q40
     have q42 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q38 q41
     have q43 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q14 q6 q7) (Tropic.X.NF.atom q14 q6) (Tropic.X.NF.atom q14 q7) q42
     have q44 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q14) q37 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q45 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q44 q34
     have q46 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q14) q39 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q47 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q31
     have q48 := @Cash.Proof.azr (Scale.R G) (Tropic.X.NF.setup q14) q47
     have q49 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q46 q48
     have q50 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q14) q33 q47
     have q51 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q45 q49 q50
     have q52 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q14 q5 q8) q36 q43 q51
     let q53 := Tropic.Op.inv q14 q11
     let q54 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q14) q53 (nat_lit 1) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q14))
     have q55 := @Cash.Proof.epsL (Scale.R G) (Tropic.X.NF.setup q14) q54
     have q56 := @Cash.Proof.preL _ (Tropic.X.NF.setup q14) q3 _ _ _ 1 q55
     have q57 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q56 (@Eq.refl Bool true)
     have q58 := @Cash.Proof.preL _ (Tropic.X.NF.setup q14) q7 _ _ _ 1 q55
     have q59 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q58 rfl
     let q60 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q14) q3 (nat_lit 1) q54)
     let q61 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q14) q7 (nat_lit 1) q54)
     have q62 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q14) q60 q61
     have q63 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ q57 q59 q62
     have q64 := @Cash.Proof.preL _ (Tropic.X.NF.setup q14) q4 _ _ _ 1 q55
     have q65 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q64 rfl
     have q66 := @Cash.Proof.preL _ (Tropic.X.NF.setup q14) q6 _ _ _ 1 q55
     have q67 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q66 rfl
     let q68 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q14) q4 (nat_lit 1) q54)
     let q69 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q14) q6 (nat_lit 1) q54)
     have q70 := @Cash.Proof.ajs (Scale.R G) (Tropic.X.NF.setup q14) q68 q69
     have q71 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ q65 q67 q70
     let q72 := @Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q14) q60 q61
     let q73 := @Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q14) q69 q68
     have q74 := @Cash.Proof.ajs (Scale.R G) (Tropic.X.NF.setup q14) q72 q73
     have q75 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ q63 q71 q74
     let q76 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q37
     let q77 := @Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q14) q33 q76
     let q78 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q39
     let q79 := @Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q14) q47 q78
     let q80 := @Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q14) q77 q79
     let q81 := @Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q14) q73 q72
     have q82 := Tropic.X.NF.mul q14 q9 q53 q12 q80 (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q54) q81 (Tropic.Op.divRow q14 q9 q11) q52 (@Tropic.X.NF.atom q14 _) q75
     let q84 := Tropic.Step.zero q14
     have q85 := @Cash.Proof.azr (Scale.R G) (Tropic.X.NF.setup q14) q81
     have q86 := Tropic.X.NF.sub q14 q12 q84 q28 q81 (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q14)) q81 (Tropic.Op.subRow q14 q12 q84) q82 (@Eq.refl (Scale.R G) q84) q85
     have q90 := @Cash.Proof.ajs (Scale.R G) (Tropic.X.NF.setup q14) q76 q33
     have q91 := Tropic.X.NF.add q14 q7 q3 q21 q76 q33 q77 (@Eq.refl (Scale.R G) q21) (Tropic.X.NF.atom q14 q7) (Tropic.X.NF.atom q14 q3) q90
     have q92 := @Cash.Proof.azr (Scale.R G) (Tropic.X.NF.setup q14) q77
     have q93 := @Cash.Proof.left1 (Scale.R G) (Tropic.X.NF.setup q14) q77 q47 (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q31) (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q14)) q77 q32 q92
     have q94 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q14 q21 q4) q91 (Tropic.X.NF.atom q14 q4) q93
     have q95 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q14) q77 q47
     have q96 := @Cash.Proof.left1 (Scale.R G) (Tropic.X.NF.setup q14) q77 q79 q40 q47 (@Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q14) q77 q47) q49 q95
     have q97 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q14 q22 q6) q94 (Tropic.X.NF.atom q14 q6) q96
     have q107 := Tropic.Step.square q14 q23 q24 (Tropic.Op.powTwo q14 q23)
     let q108 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q14) q16 (nat_lit 1) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q14))
     have q109 := @Cash.Proof.epsR (Scale.R G) (Tropic.X.NF.setup q14) q108
     have q110 := @Cash.Proof.preR _ (Tropic.X.NF.setup q14) q10 _ _ _ 1 q109
     have q111 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q110 (@Eq.refl Bool true)
     let q112 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q108
     let q113 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q14) q10 (nat_lit 1) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q14)))
     let q114 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q14) q10 (nat_lit 1) q108
     let q115 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q114
     have q116 := Tropic.X.NF.mul q14 q16 q10 q25 q112 q113 q115 (@Eq.refl (Scale.R G) q25) (Tropic.X.NF.atom q14 q16) (Tropic.X.NF.atom q14 q10) q111
     have q118 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q14) q114 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q119 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q114
     have q121 := @Cash.Proof.epsL (Scale.R G) (Tropic.X.NF.setup q14) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q14))
     have q122 := @Cash.Proof.preB _ (Tropic.X.NF.setup q14) q3 _ _ _ 1 1 q121
     have q123 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q122 rfl
     have q124 := @Cash.Proof.epsL (Scale.R G) (Tropic.X.NF.setup q14) q37
     have q125 := @Cash.Proof.preL _ (Tropic.X.NF.setup q14) q3 _ _ _ 1 q124
     have q126 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q125 rfl
     let q127 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q14) q3 (nat_lit 2) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q14))
     let q128 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q127
     let q129 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q14) q3 (nat_lit 1) q37
     let q130 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q129
     have q131 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q14) q128 q130
     have q132 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ q123 q126 q131
     have q133 := @Cash.Proof.epsR (Scale.R G) (Tropic.X.NF.setup q14) q37
     have q134 := @Cash.Proof.preR _ (Tropic.X.NF.setup q14) q3 _ _ _ 1 q133
     have q135 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q134 rfl
     have q136 := @Cash.Proof.preB _ (Tropic.X.NF.setup q14) q7 _ _ _ 1 1 q121
     have q137 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q136 rfl
     let q138 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q14) q7 (nat_lit 2) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q14))
     let q139 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q138
     have q140 := @Cash.Proof.ajs (Scale.R G) (Tropic.X.NF.setup q14) q130 q139
     have q141 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ q135 q137 q140
     have q142 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q14) q128 q139
     have q143 := @Cash.Proof.aLeaf (Scale.R G) (Tropic.X.NF.setup q14) q129 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     let q144 := @Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q14) q128 q139
     let q145 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q14) (⟨2, 0, 0⟩) q129
     have q146 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q14) q144 q145
     have q147 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q142 q143 q146
     have q148 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ q132 q141 q147
     have q149 := @Cash.Proof.epsL (Scale.R G) (Tropic.X.NF.setup q14) q31
     have q150 := @Cash.Proof.preL _ (Tropic.X.NF.setup q14) q3 _ _ _ 1 q149
     have q151 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q150 rfl
     have q152 := @Cash.Proof.epsL (Scale.R G) (Tropic.X.NF.setup q14) q39
     have q153 := @Cash.Proof.preL _ (Tropic.X.NF.setup q14) q3 _ _ _ 1 q152
     have q154 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q153 rfl
     let q155 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q14) q3 (nat_lit 1) q31
     let q156 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q155
     let q157 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q14) q3 (nat_lit 1) q39
     let q158 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q157
     have q159 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q14) q156 q158
     have q160 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ q151 q154 q159
     have q161 := @Cash.Proof.preR _ (Tropic.X.NF.setup q14) q4 _ _ _ 1 q133
     have q162 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q161 rfl
     have q163 := @Cash.Proof.preR _ (Tropic.X.NF.setup q14) q6 _ _ _ 1 q133
     have q164 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q163 rfl
     let q165 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q14) q4 (nat_lit 1) q37
     let q166 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q165
     let q167 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q14) q6 (nat_lit 1) q37
     let q168 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q167
     have q169 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q14) q166 q168
     have q170 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ q162 q164 q169
     let q171 := @Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q14) q156 q158
     let q172 := @Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q14) q166 q168
     have q173 := @Cash.Proof.ajs (Scale.R G) (Tropic.X.NF.setup q14) q171 q172
     have q174 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ q160 q170 q173
     let q175 := @Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q14) q172 q171
     have q176 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q14) (@Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q14) q144 q145) q175
     have q177 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ q148 q174 q176
     have q178 := @Cash.Proof.epsR (Scale.R G) (Tropic.X.NF.setup q14) q31
     have q179 := @Cash.Proof.preR _ (Tropic.X.NF.setup q14) q3 _ _ _ 1 q178
     have q180 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q179 rfl
     have q181 := @Cash.Proof.epsR (Scale.R G) (Tropic.X.NF.setup q14) q39
     have q182 := @Cash.Proof.preR _ (Tropic.X.NF.setup q14) q3 _ _ _ 1 q181
     have q183 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q182 rfl
     have q184 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ q180 q183 q159
     have q185 := @Cash.Proof.preL _ (Tropic.X.NF.setup q14) q4 _ _ _ 1 q124
     have q186 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q185 rfl
     have q187 := @Cash.Proof.preL _ (Tropic.X.NF.setup q14) q6 _ _ _ 1 q124
     have q188 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q187 rfl
     have q189 := @Cash.Proof.mulL (Scale.R G) (Tropic.X.NF.setup q14) q47 q78 q76 q166 q168 q172 q186 q188 q169
     have q190 := @Cash.Proof.mulR (Scale.R G) (Tropic.X.NF.setup q14) q33 q76 q79 q171 q172 q175 q184 q189 q173
     have q191 := @Cash.Proof.preB _ (Tropic.X.NF.setup q14) q4 _ _ _ 1 1 q121
     have q192 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q191 rfl
     have q193 := @Cash.Proof.preL _ (Tropic.X.NF.setup q14) q4 _ _ _ 1 q152
     have q194 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q193 rfl
     let q195 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q14) q4 (nat_lit 2) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q14))
     let q196 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q195
     let q197 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q14) q4 (nat_lit 1) q39
     let q198 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q197
     have q199 := @Cash.Proof.ajs (Scale.R G) (Tropic.X.NF.setup q14) q196 q198
     have q200 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ q192 q194 q199
     have q201 := @Cash.Proof.preR _ (Tropic.X.NF.setup q14) q4 _ _ _ 1 q181
     have q202 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q201 rfl
     have q203 := @Cash.Proof.preB _ (Tropic.X.NF.setup q14) q6 _ _ _ 1 1 q121
     have q204 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q203 rfl
     let q205 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q14) q6 (nat_lit 2) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q14))
     let q206 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q205
     have q207 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q14) q198 q206
     have q208 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ q202 q204 q207
     have q209 := @Cash.Proof.aLeaf (Scale.R G) (Tropic.X.NF.setup q14) q197 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q210 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q14) q196 q206
     let q211 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q14) (⟨2, 0, 0⟩) q197
     let q212 := @Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q14) q196 q206
     have q213 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q14) q211 q212
     have q214 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q209 q210 q213
     have q215 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ q200 q208 q214
     let q216 := @Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q14) q211 q212
     have q217 := @Cash.Proof.ajs (Scale.R G) (Tropic.X.NF.setup q14) q175 q216
     have q218 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ q190 q215 q217
     have q219 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q14) q145 q216
     let q220 := @Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q14) q145 q216
     have q221 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q14) q144 q220
     have q222 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q219 q221
     have q223 := @Cash.Proof.aLeaf (Scale.R G) (Tropic.X.NF.setup q14) q165 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
     have q224 := @Cash.Proof.aLeaf (Scale.R G) (Tropic.X.NF.setup q14) q167 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
     let q225 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q14) (⟨0, 2, 0⟩) q165
     let q226 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q14) (⟨0, 2, 0⟩) q167
     have q227 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q14) q225 q226
     have q228 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q223 q224 q227
     have q229 := @Cash.Proof.aLeaf (Scale.R G) (Tropic.X.NF.setup q14) q155 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
     have q230 := @Cash.Proof.aLeaf (Scale.R G) (Tropic.X.NF.setup q14) q157 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
     let q231 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q14) (⟨0, 2, 0⟩) q155
     let q232 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q14) (⟨0, 2, 0⟩) q157
     have q233 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q14) q231 q232
     have q234 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q229 q230 q233
     let q235 := @Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q14) q225 q226
     let q236 := @Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q14) q231 q232
     have q237 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q14) q235 q236
     have q238 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q228 q234 q237
     let q239 := @Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q14) q144 q220
     let q240 := @Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q14) q235 q236
     have q241 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q14) q239 q240
     have q242 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q222 q238 q241
     have q243 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ q177 q218 q242
     have q244 := Tropic.X.NF.mul q14 q23 q23 q24 q80 q80 (@Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q14) q239 q240) (Tropic.Op.powTwo q14 q23) q97 q97 q243
     have q245 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q14) q114 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q246 := @Cash.Proof.azl (Scale.R G) (Tropic.X.NF.setup q14) q128
     have q247 := @Cash.Proof.left0 (Scale.R G) (Tropic.X.NF.setup q14) q119 q128 q115 (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q14)) q128 q245 q246
     have q248 := @Cash.Proof.left0 (Scale.R G) (Tropic.X.NF.setup q14) (@Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q14) q119 q128) q139 q115 q128 q144 q247 q142
     have q249 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q248 q221
     have q250 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q249 q241
     have q251 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q14 q24 q25) q244 q116 q250
     have q252 := @Iff.mp _ (Tropic.Good q14 true true (Tropic.Op.sub q14 q24 q25)) (Tropic.Op.leSub q14 q24 q25) (@quad_cs G κ C E (f (hval i)) q2 (f 0) (f n))
     have q253 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q14) q129 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q254 := @Cash.Proof.azl (Scale.R G) (Tropic.X.NF.setup q14) (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q14))
     have q255 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q14) q197 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q256 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q14) q195 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q257 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q14) q205 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q258 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q195
     let q259 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q205
     have q260 := @Cash.Proof.both (Scale.R G) (Tropic.X.NF.setup q14) q196 q206 q258 q259 (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q14)) (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q14)) (@Cash.Proof.z (Scale.R G)
       (Tropic.X.NF.setup q14)) q256 q257 q254
     have q261 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q255 q260 q254
     have q262 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q253 q261 q254
     have q263 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q14) q138 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q264 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q14) q127 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q265 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q127
     have q266 := @Cash.Proof.both (Scale.R G) (Tropic.X.NF.setup q14) q119 q128 q115 q265 (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q14)) (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q14)) (@Cash.Proof.z (Scale.R G)
       (Tropic.X.NF.setup q14)) q245 q264 q254
     have q267 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q266 q263 q254
     have q268 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q267 q262 q254
     have q269 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q14) q165 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q270 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q14) q167 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q271 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q14) (⟨2, 0, 0⟩) q165
     let q272 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q14) (⟨2, 0, 0⟩) q167
     have q273 := @Cash.Proof.both (Scale.R G) (Tropic.X.NF.setup q14) q225 q226 q271 q272 (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q14)) (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q14)) (@Cash.Proof.z (Scale.R G)
       (Tropic.X.NF.setup q14)) q269 q270 q254
     have q274 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q14) q155 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q275 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q14) q157 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q276 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q14) (⟨2, 0, 0⟩) q155
     let q277 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q14) (⟨2, 0, 0⟩) q157
     have q278 := @Cash.Proof.both (Scale.R G) (Tropic.X.NF.setup q14) q231 q232 q276 q277 (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q14)) (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q14)) (@Cash.Proof.z (Scale.R G)
       (Tropic.X.NF.setup q14)) q274 q275 q254
     have q279 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q273 q278 q254
     have q280 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q268 q279 q254
     have q281 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q24 _ _ _ q251 q252) q280
     have q282 := @Cash.Proof.azl (Scale.R G) (Tropic.X.NF.setup q14) q265
     have q283 := @Cash.Proof.right0 (Scale.R G) (Tropic.X.NF.setup q14) q115 q265 q119 (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q14)) q265 q245 q282
     let q284 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q138
     have q285 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q14) q265 q284
     have q286 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q283 q285
     let q287 := @Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q14) q265 q284
     let q288 := @Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q14) (⟨0, 2, 0⟩) q129) (@Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Scale.R G)
       (Tropic.X.NF.setup q14) (⟨0, 2, 0⟩) q197) (@Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q14) q258 q259))
     have q289 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q14) q287 q288
     have q290 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q286 q289
     let q291 := @Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q14) q287 q288
     let q292 := @Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q14) q271 q272
     let q293 := @Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q14) q276 q277
     let q294 := @Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q14) q292 q293
     have q295 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q14) q291 q294
     have q296 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q290 q295
     have q297 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q14) q127 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q298 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q14) q138 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q299 := @Cash.Proof.both (Scale.R G) (Tropic.X.NF.setup q14) q265 q284 q128 q139 (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q14)) (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q14)) (@Cash.Proof.z (Scale.R G)
       (Tropic.X.NF.setup q14)) q297 q298 q254
     have q300 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q14) q129 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q301 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q14) q197 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q302 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q14) q195 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q303 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q14) q205 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q304 := @Cash.Proof.both (Scale.R G) (Tropic.X.NF.setup q14) q258 q259 q196 q206 (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q14)) (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q14)) (@Cash.Proof.z (Scale.R G)
       (Tropic.X.NF.setup q14)) q302 q303 q254
     have q305 := @Cash.Proof.both (Scale.R G) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q14) (⟨0, 2, 0⟩) q197) (@Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q14) q258 q259) q211 q212 (@Cash.Proof.z
       (Scale.R G) (Tropic.X.NF.setup q14)) (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q14)) (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q14)) q301 q304 q254
     have q306 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q300 q305 q254
     have q307 := @Cash.Proof.both (Scale.R G) (Tropic.X.NF.setup q14) q287 q288 q144 q220 (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q14)) (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q14)) (@Cash.Proof.z (Scale.R G)
       (Tropic.X.NF.setup q14)) q299 q306 q254
     have q308 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q14) q165 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q309 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q14) q167 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q310 := @Cash.Proof.both (Scale.R G) (Tropic.X.NF.setup q14) q271 q272 q225 q226 (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q14)) (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q14)) (@Cash.Proof.z (Scale.R G)
       (Tropic.X.NF.setup q14)) q308 q309 q254
     have q311 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q14) q155 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q312 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q14) q157 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q313 := @Cash.Proof.both (Scale.R G) (Tropic.X.NF.setup q14) q276 q277 q231 q232 (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q14)) (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q14)) (@Cash.Proof.z (Scale.R G)
       (Tropic.X.NF.setup q14)) q311 q312 q254
     have q314 := @Cash.Proof.both (Scale.R G) (Tropic.X.NF.setup q14) q292 q293 q235 q236 (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q14)) (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q14)) (@Cash.Proof.z (Scale.R G)
       (Tropic.X.NF.setup q14)) q310 q313 q254
     have q315 := @Cash.Proof.both (Scale.R G) (Tropic.X.NF.setup q14) q291 q294 q239 q240 (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q14)) (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q14)) (@Cash.Proof.z (Scale.R G)
       (Tropic.X.NF.setup q14)) q307 q314 q254
     let q327 := Tropic.Op.mul q14 q11 q16
     let q328 : (Tropic.Basis q14) := { base := 39, env := Tropic.fork q14 4 (Tropic.fork q14 1 (Tropic.fork q14 0 (fun h => q16) fun h => q15) (Tropic.fork q14 2 (fun h => q11) (Tropic.fork q14 3 (fun h => q53) fun h => q9)))
                                          (Tropic.fork q14 6 (Tropic.fork q14 5 (fun h => q12) fun h => q28) (Tropic.fork q14 7 (fun h => q23) (Tropic.fork q14 8 (fun h => q24) fun h => q327))) }
     have q342 := Tropic.X.D.good q14 true q24 false q16 q112 (Tropic.X.NF.atom q14 q16) (@d2_nonneg G κ C E (f (hval i)) q2)
     have q343 := @Cash.Proof.epsL (Scale.R G) (Tropic.X.NF.setup q14) q108
     have q344 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q343 rfl
     have q345 := @Cash.Proof.preL _ (Tropic.X.NF.setup q14) q10 _ _ _ 1 q343
     have q346 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q345 rfl
     have q347 := @Cash.Proof.ajs (Scale.R G) (Tropic.X.NF.setup q14) q112 q115
     have q348 := @Cash.Proof.mulL (Scale.R G) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q14))) q113 q112 q112 q115 (@Cash.Proof.node
       (Scale.R G) (Tropic.X.NF.setup q14) q115 q112) q344 q346 q347
     have q349 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q14))) q113
     have q350 := Tropic.X.NF.add _ q15 _ q11 _ _ _ rfl (Tropic.X.NF.one q14) (Tropic.X.NF.atom q14 q10) q349
     have q351 := Tropic.X.NF.mul _ q11 q16 q327 _ _ _ (@Eq.refl (Scale.R G) q327) q350 (Tropic.X.NF.atom q14 q16) q348
     have q352 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q14) q108 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q353 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q118 q352 q254
     have q355 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q118 q282
     have q356 := @Cash.Proof.left0 (Scale.R G) (Tropic.X.NF.setup q14) (@Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q14) q115 q265) q284 q119 q265 q287 q355 q285
     have q357 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q356 q289
     let q358 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q108
     have q359 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q14) q292 q358
     let q360 := @Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q14) q292 q358
     have q361 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q14) q360 q293
     have q362 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q359 q361
     have q363 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q14) q291 (@Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q14) q360 q293)
     have q364 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q357 q362 q363
     have q365 := @Cash.Proof.azr (Scale.R G) (Tropic.X.NF.setup q14) q292
     have q366 := @Cash.Proof.right1 (Scale.R G) (Tropic.X.NF.setup q14) q292 q358 q112 (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q14)) q292 q352 q365
     have q367 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q14) q292 q293
     have q368 := @Cash.Proof.right0 (Scale.R G) (Tropic.X.NF.setup q14) q360 q293 q112 q292 q294 q366 q367
     have q369 := @Cash.Proof.right1 (Scale.R G) (Tropic.X.NF.setup q14) q291 (@Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q14) q360 q293) q112 q294 (@Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q14) q291 q294) q368 q295
     have q377 := Tropic.Step.prod_sign q14 q16 q10 q25 rfl false false (@d2_nonneg G κ C E (f (hval i)) q2) (@d2_nonneg G κ C E (f 0) (f n))
     have q378 := Tropic.X.D.good q14 true q16 false q25 q115 q116 q377
     have q379 := @Cash.Proof.azl (Scale.R G) (Tropic.X.NF.setup q14) q358
     have q380 := @Cash.Proof.right0 (Scale.R G) (Tropic.X.NF.setup q14) q119 q358 q115 (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q14)) q358 q118 q379
     have q382 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q14) q108 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q390 := Tropic.checked q14 q328 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 39 1)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 2)) (Tropic.Pack.spot (Nat.pow 39 3)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 39 4)) (Tropic.Pack.spot (Nat.pow 39 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 5)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 6)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 39 1)))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 7)) (Tropic.Pack.spot (Nat.pow 39 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 8))))))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 2)) (Tropic.Pack.spot (Nat.pow 39 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 9)))) 2)
       (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 6)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 7))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 4)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 9))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 0))))))))) 39 rfl rfl
     have q392 := fun (q1 : ¬AlmostEq p q12 0) => have q30 := (fun (q29 : ¬Tropic.Cmp q14 p q15 q28) => q1 (@Iff.mpr _ _ (@Iff.refl _) q29) :); have q88 := (fun (q27 : ¬Tropic.Cmp q14 q20 q28 q12) =>
       have q83 := (Tropic.X.D.small q14 false q28 false q12 q81 q82 q27 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30) (Tropic.Step.cmp_z _ _ _ _ q17) (Tropic.X.D.donePos q14 false q28 q81 q83 q86) :) :);
       have q89 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30) (Tropic.Step.cmp_z _ _ _ _ q17) :); have q101 := (fun (q26 : ¬Tropic.Cmp q14 q20 q9 q23) => have q98 := (Tropic.X.D.donePos _ _ _ _
       (Tropic.X.D.small _ false _ false _ _ q97 q26) q52 :); have q99 := (Tropic.Step.prod_left q14 q9 q53 q12 (Tropic.Op.divRow q14 q9 q11) q98 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q88) q89 q99 :) :);
       have q105 := (fun (q102 : Tropic.Good q14 false false q9) => have q103 := (Tropic.Step.prod_left q14 q9 q53 q12 (Tropic.Op.divRow q14 q9 q11) q102 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q88) q89 q103 :) :);
       have q106 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q101) q105 :); have q318 := (fun (q19 : ¬Tropic.Cmp q14 q20 q24 q25) => have q117 := (Tropic.X.D.small q14 true q24 true q25 q115 q116 q19 :);
       have q120 := (Tropic.X.D.negate q14 true q24 q115 q119 q117 q118 :); have q316 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q120 q281 q296) q244 q315 :); (Tropic.Step.prod_nz q14 q23 q23 q24
       (Tropic.Op.powTwo q14 q23) q106 q106 (Tropic.Step.sign_zero _ _ q107 q316) :) :); have q319 := (Tropic.Step.prod_nz q14 q23 q23 q24 (Tropic.Op.powTwo q14 q23) q106 q106 :); have q321 := (fun (q18 : Tropic.Good q14 false false q16) =>
       Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q318) q319 (Tropic.Step.prod_left q14 q16 q10 q25 rfl q18) :); have q326 := (fun (q322 : Tropic.Good q14 false false q11) => have q323 := (Iff.mpr
       (Tropic.Step.inv_good q14 q11 q53 rfl false false) q322 :); have q324 := (Tropic.Step.prod_right _ q9 _ q12 (Tropic.Op.divRow q14 q9 q11) q323 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q88) q89 q324 :) :);
       have q329 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q14 q328 2 q11 39 rfl rfl) _ _ (Tropic.spot_intro q14 q328 3 q53 39 rfl rfl) (@Eq.refl (Scale.R G) q53) q326 :); have q330 := (Tropic.Mag.ofUnit _ _ p _
       (Tropic.Mag.negUnit _ _ _ q329) :); have q331 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 _ p _ (@Tropic.Mag.ofOne q14 _ _ (@Tropic.spot_intro q14 _ 1 q15 39 rfl rfl))) _ (Tropic.Mag.times _ _ _ _ q330 2) :);
       have q332 := (Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q14 q328 p _ (@Tropic.Mag.ofMul q14 q328 q9 _ (@Tropic.spot_intro q14 q328 4 q9 39 rfl rfl) q53 _ (Tropic.spot_intro q14 q328 3 q53 39 rfl rfl) q12 _
       (@Tropic.spot_intro q14 q328 5 q12 39 rfl rfl) (Tropic.Op.divRow q14 q9 q11) (@Tropic.Step.cmp_link q14 q20 q28 q12 (Classical.byContradiction q88) q89))) 2 :); have q333 := (Tropic.Mag.ofMul q14 q328 q23 (Tropic.Pack.spot
       (Nat.pow 39 7)) (Tropic.spot_intro q14 q328 7 q23 39 rfl rfl) q23 (Tropic.Pack.spot (Nat.pow 39 7)) (Tropic.spot_intro q14 q328 7 q23 39 rfl rfl) q24 (Tropic.Pack.spot (Nat.pow 39 8)) (Tropic.spot_intro q14 q328 8 q24 39 rfl rfl)
       (Tropic.Op.powTwo q14 q23) q319 :); have q334 := (Tropic.Mag.negUnit q14 q328 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 7)) (Tropic.Pack.spot (Nat.pow 39 7))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 39 8)))) q333 :); have q335 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q328 1 q15 39 rfl rfl) _ _ (Tropic.spot_intro q14 q328 6 q28 39 rfl rfl) (Classical.byContradiction q30) (Tropic.Step.cmp_z _ _ _ _ q17)
       (Tropic.Mag.rootMark q14 p) :); have q336 := (Tropic.Mag.times _ _ _ _ q335 2 :); have q337 := (Tropic.Mag.ofUnit q14 q328 p (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 7)) (Tropic.Pack.spot
       (Nat.pow 39 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 8))))) q334 :); have q338 := (Tropic.Mag.plus _ _ _ _ q332 _ (Tropic.Mag.plus _ _ _ _ q336 _ q337) :); have q339 := (Tropic.Mag.times _ _ _ _
       (@Tropic.Mag.ofUnit q14 q328 p _ (@Tropic.Mag.ofMul q14 q328 q11 _ (Tropic.spot_intro q14 q328 2 q11 39 rfl rfl) q16 _ (@Tropic.spot_intro q14 q328 0 q16 39 rfl rfl) q327 _ (@Tropic.spot_intro q14 q328 9 q327 39 rfl rfl) rfl
       (@Tropic.Step.prod_nz q14 q11 q16 q327 rfl q326 q321))) 2 :); have q340 := (Tropic.Mag.plus _ _ _ _ q339 _ (@Tropic.Mag.times q14 q328 p _ (@Tropic.Mag.weak q14 q328 p q20 q28 _ (Tropic.spot_intro q14 q328 6 q28 39 rfl rfl) q12 _
       (@Tropic.spot_intro q14 q328 5 q12 39 rfl rfl) (Classical.byContradiction q88) q89 (@Tropic.Mag.twoMark q14 p)) 2) :); have q373 := (fun (q341 : ¬Tropic.Promo q14 true q24 q327) => have q354 := (Tropic.X.D.negate _ _ _ _ _
       (Tropic.X.D.lack _ _ _ _ _ q351 q341) q353 :); have q370 := (Tropic.X.D.plus _ _ _ _ _ _ q342 (Tropic.X.D.plus _ _ _ _ _ _ q281 q354 q364) q369 :); have q371 := (Tropic.Step.sign_zero _ _ q107
       (Tropic.X.D.doneNeg _ _ _ _ _ q370 q244 q315) :); (Tropic.Step.prod_nz q14 q23 q23 q24 (Tropic.Op.powTwo q14 q23) q106 q106 q371 :) :); have q374 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q373) :);
       have q375 := (Tropic.Mag.weak _ _ _ q20 _ _ (Tropic.spot_intro q14 q328 8 q24 39 rfl rfl) _ _ (Tropic.spot_intro q14 q328 9 q327 39 rfl rfl) q374 q319 (Tropic.Mag.twoMark q14 p) :); have q386 := (fun
       (q376 : ¬Tropic.Cmp q14 q20 q16 q327) => have q381 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q351 q376) q353 :); have q383 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q378 q381 q380)
       (Tropic.X.NF.atom q14 q16) q382 :); have q384 := (Tropic.Step.sign_zero q14 q16 (@d2_nonneg G κ C E (f (hval i)) q2) q383 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q318) q319
       (Tropic.Step.prod_left q14 q16 q10 q25 rfl q384) :) :); have q387 := (Tropic.Mag.weak q14 q328 p q20 q16 (Tropic.Pack.spot (Nat.pow 39 0)) (Tropic.spot_intro q14 q328 0 q16 39 rfl rfl) q327 (Tropic.Pack.spot (Nat.pow 39 9))
       (Tropic.spot_intro q14 q328 9 q327 39 rfl rfl) (Classical.byContradiction q386) q321 (Tropic.Mag.twoMark q14 p) :); have q388 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q14 q328 p _ (@Tropic.Mag.weak q14 q328 p q20 q9 _
       (@Tropic.spot_intro q14 q328 4 q9 39 rfl rfl) q23 _ (Tropic.spot_intro q14 q328 7 q23 39 rfl rfl) (Classical.byContradiction q101) q105 (@Tropic.Mag.twoMark q14 p)) 2) _ (Tropic.Mag.plus _ _ _ _ q375 _ q387) :);
       have q389 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q331 _ q338) _ (Tropic.Mag.plus _ _ _ _ q340 _ q388) :); have q391 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q328 0 q16 39 rfl rfl) _ _
       (Tropic.spot_intro q14 q328 1 q15 39 rfl rfl) q17 q321 _ q389 q390 :); (Tropic.Mag.finish _ _ q391 :)
     exact Classical.byContradiction q392)
  unfold check at e
  have eq : d = (f n).pair (f n) - (f n).pair (f 0) -
        ((f 0).pair (f n) - (f 0).pair (f 0)) := by
    unfold d; rw [d2_formula,energy,energy,(f n).pair_comm (f 0)]; ring
  rw [← sub_div, ← eq] at e
  change d ≺ₐ[p] 1; (set_option backward.isDefEq.respectTransparency false in
                     have q3 := @Scale.instIsStrictOrderedRingR G
                     let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
                     let q5 := 1 + d
                     let q6 := d / q5
                     let q7 := q6 - 0
                     let q8 := Tropic.Step.zero q4
                     let q9 := Tropic.Step.one q4
                     let q10 := Tropic.Op.inv q4 q5
                     let q11 : (Tropic.Basis q4) := { base := 15, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q7) (Tropic.fork q4 1 (fun h => q9) fun h => q5)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => q10) fun h => d)
                       (Tropic.fork q4 5 (fun h => q6) fun h => q8)) }
                     have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q11 0 q7 15 rfl rfl) _ _ (Tropic.spot_intro q4 q11 6 q8 15 rfl rfl) _ _ (Tropic.spot_intro q4 q11 5 q6 15 rfl rfl) (Tropic.Op.subRow q4 q6 q8)
                     have q13 := Tropic.Step.of_zero _ _ true (@Eq.refl (Scale.R G) q8)
                     have q14 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro q4 q11 6 q8 15 rfl rfl) q13
                     have q17 := Tropic.Lin.ofZero q4 q11 true q6 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) q12
                     have q21 := @Iff.mp _ (¬Tropic.Cmp q4 p q9 q7) (@Iff.refl _) e
                     have q25 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzNeg q4 q11 _ (@Tropic.Lin.radd q4 q11 q9 _ (Tropic.spot_intro q4 q11 1 q9 15 rfl rfl) d _ (@Tropic.spot_intro q4 q11 4 d 15 rfl rfl) q5 _
                       (@Tropic.spot_intro q4 q11 2 q5 15 rfl rfl) rfl))
                     have q26 := Tropic.Lin.ofGood _ _ true q9 false _ _ (Tropic.spot_intro q4 q11 4 d 15 rfl rfl) dd
                     have q30 := fun (q24 : ¬Tropic.Promo q4 true q9 q5) => have q27 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q11 2 q5 15 rfl rfl) q24 :); have q28 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                       (Nat.pow 15 4)) q26 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) q27 :); (Tropic.Lin.finish q4 q11 true q9 true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q4 q11 1 q9 15 rfl rfl) (Tropic.Pack.plus
                                                                                                           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.spot (Nat.pow 15 4)))
                                                                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap
                                                                                                           (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Lin.plus _ _ _ _ _ q25 _ q28) 0 (@Tropic.checked q4 q11 _ 15 rfl rfl)
                                                                                                           (Tropic.Step.pos_one q4) :)
                     have q31 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q30)
                     let q32 := Tropic.Step.two q4
                     have q34 := fun (q23 : Tropic.Good q4 false false q10) => Tropic.Step.cmp_link _ q32 _ _ q31 (Tropic.Step.cmp_z _ _ _ _ q21) (@Iff.mp _ _ (@Tropic.Step.inv_good q4 q5 q10 rfl _ _) q23)
                     have q37 := fun (q35 : ¬Tropic.Good q4 true false q10) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q30) (@Iff.mp _ _ (@Tropic.Step.inv_good q4 q5 q10 rfl _ _) (@Tropic.Step.sign_cover q4 q10 q35))
                     have q38 := Tropic.Step.prod_sign q4 d q10 q6 (Tropic.Op.divRow q4 d q5) false false dd (Classical.byContradiction q37)
                     have q45 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q11 1 q9 15 rfl rfl)
                     have q46 := Tropic.Mag.ofUnit _ _ p _ (Tropic.Mag.negUnit _ _ _ q45)
                     have q47 := Tropic.Step.cmp_link _ q32 _ _ q31 (Tropic.Step.cmp_z _ _ _ _ q21)
                     have q48 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q4 q11 2 q5 15 rfl rfl) _ _ (Tropic.spot_intro q4 q11 3 q10 15 rfl rfl) rfl q47
                     have q49 := Tropic.Mag.ofUnit _ _ p _ q48
                     have q61 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q30)
                     have q67 := Tropic.checked q4 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                       (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                       (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                       (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))))))) 15 rfl rfl
                     have q69 := fun (q1 : ¬Much p d 1) => have q20 := (fun (q19 : ¬Tropic.Cmp q4 p q9 d) => q1 (@Iff.mpr _ _ (@Iff.refl _) q19) :); have q22 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q20)
                       (Tropic.Step.cmp_z _ _ _ _ q21) :); have q40 := (fun (q18 : Tropic.Good q4 true true q6) => Tropic.Step.prod_nz _ d _ _ (Tropic.Op.divRow q4 d q5) q22 q34 (Tropic.Step.sign_zero _ _ q38 q18) :); have q42 := (fun
                       (q2 : ¬Tropic.Promo q4 true q6 q7) => have q15 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q11 0 q7 15 rfl rfl) q2 :); have q16 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                       (Nat.pow 15 6))) q14 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q15 :); (Tropic.Lin.finish q4 q11 true q6 true (Tropic.Pack.spot (Nat.pow 15 5)) (@Tropic.spot_intro q4 _ 5 q6 15 rfl rfl) (Tropic.Pack.plus
                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                       (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))) (Tropic.Lin.plus _ _ _ _ _ q17 _ q16) 0 (@Tropic.checked q4 q11 _ 15 rfl rfl) q40 :) :); have q43 := (Tropic.Step.promo_cmp _ _ _ _
                       (Classical.byContradiction q42) :); have q44 := (Tropic.Step.prod_nz _ d _ q6 (Tropic.Op.divRow q4 d q5) q22 q34 :); have q50 := (Tropic.Mag.weak _ _ _ q32 _ _ (Tropic.spot_intro q4 q11 5 q6 15 rfl rfl) _ _
                       (Tropic.spot_intro q4 q11 0 q7 15 rfl rfl) q43 q44 (Tropic.Mag.twoMark q4 p) :); have q53 := (Tropic.Mag.plus _ _ _ _ q46 _ (@Tropic.Mag.plus q4 q11 p _ (@Tropic.Mag.weak q4 q11 p p q9 _
                       (Tropic.spot_intro q4 q11 1 q9 15 rfl rfl) d _ (Tropic.spot_intro q4 q11 4 d 15 rfl rfl) (Classical.byContradiction q20) (Tropic.Step.cmp_z _ _ _ _ q21) (@Tropic.Mag.rootMark q4 p)) _ q49) :); have q56 := (fun
                       (q52 : Tropic.Cmp q4 q32 q5 q9) => have q54 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q11 p _ (@Tropic.Mag.negUnit q4 q11 _ (@Tropic.Mag.ofMul q4 q11 d _ (Tropic.spot_intro q4 q11 4 d 15 rfl rfl) q10 _
                       (Tropic.spot_intro q4 q11 3 q10 15 rfl rfl) q6 _ (Tropic.spot_intro q4 q11 5 q6 15 rfl rfl) (Tropic.Op.divRow q4 d q5) q44))) _ (@Tropic.Mag.plus q4 q11 p _ q50 _ (@Tropic.Mag.weak q4 q11 p q32 q5 _
                       (Tropic.spot_intro q4 q11 2 q5 15 rfl rfl) q9 _ (Tropic.spot_intro q4 q11 1 q9 15 rfl rfl) q52 q47 (Tropic.Mag.twoMark q4 p))) :); have q55 := (Tropic.Mag.forceOut _ _ _ _ _ _
                       (Tropic.spot_intro q4 q11 0 q7 15 rfl rfl) _ _ (Tropic.spot_intro q4 q11 1 q9 15 rfl rfl) q21 (Tropic.Step.cmp_link _ q32 _ _ q43 q44) _ (Tropic.Mag.plus _ _ _ _ q53 _ q54) (@Tropic.checked q4 q11 _ 15 rfl rfl) :);
                       (Tropic.Mag.finish _ _ q55 :) :); have q57 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q11 1 q9 15 rfl rfl) q56 :); have q63 := (fun (q51 : ¬Tropic.Cmp q4 q32 q5 d) =>
                       have q58 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q11 4 d 15 rfl rfl) q51 :); have q59 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) q57 (Tropic.Pack.swap
                       (Tropic.Pack.spot (Nat.pow 15 4))) q58 :); have q60 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q11 _ q5 _ (@Tropic.Lin.radd q4 q11 q9 _ (Tropic.spot_intro q4 q11 1 q9 15 rfl rfl) d _
                       (Tropic.spot_intro q4 q11 4 d 15 rfl rfl) q5 _ (Tropic.spot_intro q4 q11 2 q5 15 rfl rfl) rfl)) _ q59 :); (Tropic.Lin.finish q4 q11 true q5 true (Tropic.Pack.spot (Nat.pow 15 2))
                       (Tropic.spot_intro q4 q11 2 q5 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                       (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) q60 0 (@Tropic.checked q4 q11 _ 15 rfl rfl) q61 :) :);
                       have q64 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 2 q5 15 rfl rfl) _ _ (Tropic.spot_intro q4 q11 4 d 15 rfl rfl) (Classical.byContradiction q63) q47 (Tropic.Mag.twoMark q4 p) :);
                       have q65 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q11 p _ (@Tropic.Mag.negUnit q4 q11 _ (@Tropic.Mag.ofMul q4 q11 d _ (Tropic.spot_intro q4 q11 4 d 15 rfl rfl) q10 _
                       (Tropic.spot_intro q4 q11 3 q10 15 rfl rfl) q6 _ (Tropic.spot_intro q4 q11 5 q6 15 rfl rfl) (Tropic.Op.divRow q4 d q5) q44))) _ (Tropic.Mag.plus _ _ _ _ q50 _ q64) :); have q66 := (Tropic.Mag.plus _ _ _ _
                       (Tropic.Mag.plus _ _ _ _ q46 _ q49) _ q65 :); have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q11 0 q7 15 rfl rfl) _ _ (Tropic.spot_intro q4 q11 1 q9 15 rfl rfl) q21
                       (Tropic.Step.cmp_link _ q32 _ _ q43 q44) _ q66 q67 :); (Tropic.Mag.finish _ _ q68 :)
                     exact Classical.byContradiction q69)

open Lookup
variable {U R I : NSA.Obj.{0}}

theorem align_apply (g : HPerm (Packet U)) (x : Tape U R) (r) :
    align g x r = g (x r) := by (suffices q0 : ∀ {U R : Type} (g : (U → Bool) ≃ (U → Bool)) (x : R → U → Bool) (r : R), DFunLike.coe (Equiv.arrowCongr (Equiv.refl R) g) x r = DFunLike.coe g (x r) from (by
                                    set_option backward.isDefEq.respectTransparency false in
                                    let q4 := GermKit.U.standard Type
                                    let q10 := Packet U
                                    let q26 := Tape U R
                                    have q30 := @ieval._proof_1 R q10 (HEquiv.eval (align g) x) r
                                    have q66 := fun (q1 : ShelfModel.Stage) => have q64 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 U q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q2
                                      (@Transfer.Prog.models_empty q1) q3 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q7 (@Transfer.tr_std q1 Type Bool) :); have q9 := (Transfer.Prog.rep_readType _
                                      (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q10 _ (fun i => q2 i → Bool) (@Transfer.Prog.models_empty q1) q9 :);
                                      have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q10 _ (fun i => q2 i → Bool) q11 q9 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q12 :); have q62 := (fun
                                      (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 R q5) => have q61 := (fun (q14 : Reidx q1) (q15 : (i : ShelfModel.Sample) → (q2 (q14.run i) → Bool) ≃ (q2 (q14.run i) → Bool)) (q16 : Rep q14.stage g q15) =>
                                      have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ (fun i => q5 (q14.run i)) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q6 q14) :); have q18 := (Transfer.Prog.models_push _
                                      (fun ρ => Type) q4 _ U _ (fun i => q2 (q14.run i)) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q3 q14) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q18
                                      (@Transfer.tr_std q14.stage Type Bool) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q10 _ (fun i => q2
                                      (q14.run i) → Bool) q17 q20 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q21 :); have q60 := (fun (q23 : Reidx q14.stage) (q24 : (i : ShelfModel.Sample) → q5 (q14.run
                                      (q23.run i)) → q2 (q14.run (q23.run i)) → Bool) (q25 : Rep q23.stage x q24) => have q58 := (fun (q27 : Reidx q23.stage) (q28 : (i : ShelfModel.Sample) → q5 (q14.run (q23.run (q27.run i))))
                                      (q29 : Rep q27.stage r q28) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ (fun i => q5 (q14.run (q23.run (q27.run i)))) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx
                                      (Rep.reidx (Rep.reidx q6 q14) q23) q27) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q2 (q14.run (q23.run (q27.run i)))) (@Transfer.Prog.models_empty q27.stage)
                                      (Rep.reidx (Rep.reidx (Rep.reidx q3 q14) q23) q27) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q32 (@Transfer.tr_std q27.stage Type Bool) :);
                                      have q34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q10 _ (fun i => q2 (q14.run (q23.run
                                      (q27.run i))) → Bool) q31 q34 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@align._proof_1 U R g) _ (@Transfer.Prog.models_push _ _ _ _ _ g _ _ (@Transfer.Prog.models_push _ _ _ q4 _ U _ _ q31
                                      (Rep.reidx (Rep.reidx (Rep.reidx q3 q14) q23) q27)) (@Rep.reidx _ _ _ g _ (@Rep.reidx _ _ _ g q15 q16 q23) q27)) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q26 _ (fun i => q5
                                      (q14.run (q23.run (q27.run i))) → q2 (q14.run (q23.run (q27.run i))) → Bool) (@Transfer.Prog.models_empty q27.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q35) :);
                                      have q38 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q35 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q26 _ (fun i => q5 (q14.run (q23.run (q27.run i))) → q2
                                      (q14.run (q23.run (q27.run i))) → Bool) q37 q38 :); have q40 := (@Transfer.Prog.models_push q27.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv q26 q26) (Transfer.Prog.push
                                      ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q26) q26) (align g) (fun i => ⟨⟨PUnit.unit, q5 (q14.run (q23.run (q27.run i))) → q2
                                      (q14.run (q23.run (q27.run i))) → Bool⟩, q5 (q14.run (q23.run (q27.run i))) → q2 (q14.run (q23.run (q27.run i))) → Bool⟩) (fun i => Equiv.arrowCongr (Equiv.refl (q5 (q14.run (q23.run (q27.run i)))))
                                      (q15 (q23.run (q27.run i)))) q39 q36 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q26 _ x _ (fun i => q24 (q27.run i)) q40 (@Rep.reidx _ q26 _ x q24 q25 q27) :);
                                      have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 q26 q26 (align g) x) _ q41 :); have q43 := (@Transfer.Prog.models_push q27.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
                                      ρ.1.2 → ρ.2) (Arr R q10) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty R) q10) (HEquiv.eval (align g) x) (fun i =>
                                      ⟨⟨PUnit.unit, q5 (q14.run (q23.run (q27.run i)))⟩, q2 (q14.run (q23.run (q27.run i))) → Bool⟩) (fun i => DFunLike.coe (Equiv.arrowCongr (Equiv.refl (q5 (q14.run (q23.run (q27.run i))))) (q15 (q23.run
                                      (q27.run i)))) (q24 (q27.run i))) q35 q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) R _ r _ q28 q43 q29 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2)
                                      (Arr R q10) _ x _ (fun i => q24 (q27.run i)) q35 (@Rep.reidx _ q26 _ x q24 q25 q27) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) R _ r _ q28 q45 q29 :);
                                      have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 R q10 x r) _ q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q10 _ (fun i => q2 (q14.run (q23.run
                                      (q27.run i))) → Bool) (@Transfer.Prog.models_empty q27.stage) q34 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q10 _ (fun i => q2 (q14.run (q23.run (q27.run i))) → Bool) q48 q34 :);
                                      have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv q10 q10) _ g _ (fun i => q15 (q23.run (q27.run i))) q49 (Rep.reidx (@Rep.reidx _ _ _ g q15 q16 q23) q27) :);
                                      have q51 := (@Transfer.Prog.models_push q27.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) q10 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
                                      ρ.1.2 ≃ ρ.2) (HEquiv q10 q10) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q10) q10) g) (ieval x r) (fun i =>
                                      ⟨⟨⟨PUnit.unit, q2 (q14.run (q23.run (q27.run i))) → Bool⟩, q2 (q14.run (q23.run (q27.run i))) → Bool⟩, q15 (q23.run (q27.run i))⟩) (fun i => q24 (q27.run i) (q28 i)) q50 q47 :);
                                      have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 q10 q10 g (ieval x r)) _ q51 :); have q53 := (Transfer.tr_eq _ _ (ieval (HEquiv.eval (align g) x) r) (HEquiv.eval g (ieval x r)) _ _
                                      (Transfer.Prog.rep_read _ _ _ _ _ q30 _ q44) q52 :); have q56 := (fun (q54 : ShelfModel.Sample) => @q0 (q2 (q14.run (q23.run (q27.run q54)))) (q5 (q14.run (q23.run (q27.run q54)))) (q15 (q23.run
                                      (q27.run q54))) (q24 (q27.run q54)) (q28 q54) :); (Transfer.doneBase q27.stage _ (Transfer.finish _ _ q53 q56) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q6 q14) q23) q58 :) :);
                                      (Transfer.discharge _ _ q26 _ _ q22 q60 :) :); (Transfer.discharge _ _ (HPerm q10) _ _ q13 q61 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q62 :) :);
                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q64 :)
                                    exact Transfer.doneClose _ _ q66); clear U R align_apply g x r; intro U R g x r); rfl

theorem align_mul (g h : HPerm (Packet U)) :
    align (R:=R) (g*h) = align g * align h := by (suffices q0 : ∀ {R U : Type} (h g : (U → Bool) ≃ (U → Bool)), Equiv.arrowCongr (Equiv.refl R) (Equiv.trans h g) = Equiv.trans (Equiv.arrowCongr (Equiv.refl R) h) (Equiv.arrowCongr
                                                    (Equiv.refl R) g) from (by
                                                     set_option backward.isDefEq.respectTransparency false in
                                                     let q4 := GermKit.U.standard Type
                                                     let q10 := Packet U
                                                     let q36 := Tape U R
                                                     have q37 := @hetrans._proof_1 q36 q36 q36 (align h) (align g)
                                                     let q44 := HEquiv q36 q36
                                                     let q45 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
                                                       (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q36) q36) q36
                                                     have q60 := fun (q1 : ShelfModel.Stage) => have q58 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 R q2) => have q56 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 U q5) =>
                                                       have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i =>
                                                       Bool) q7 (@Transfer.tr_std q1 Type Bool) :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q11 := (Transfer.Prog.models_push _ (fun ρ =>
                                                       Type) q4 _ q10 _ (fun i => q5 i → Bool) (@Transfer.Prog.models_empty q1) q9 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q10 _ (fun i => q5 i → Bool) q11 q9 :);
                                                       have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q12 :); have q55 := (fun (q14 : Reidx q1) (q15 : (i : ShelfModel.Sample) → (q5 (q14.run i) → Bool) ≃ (q5
                                                       (q14.run i) → Bool)) (q16 : Rep q14.stage h q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q5 (q14.run i)) (@Transfer.Prog.models_empty q14.stage)
                                                       (Rep.reidx q6 q14) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q17 (@Transfer.tr_std q14.stage Type Bool) :);
                                                       have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q10 _ (fun i => q5 (q14.run i) → Bool)
                                                       (@Transfer.Prog.models_empty q14.stage) q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q10 _ (fun i => q5 (q14.run i) → Bool) q20 q19 :);
                                                       have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q21 :); have q54 := (fun (q23 : Reidx q14.stage) (q24 : (i : ShelfModel.Sample) → (q5 (q14.run
                                                       (q23.run i)) → Bool) ≃ (q5 (q14.run (q23.run i)) → Bool)) (q25 : Rep q23.stage g q24) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ (fun i => q2 (q14.run
                                                       (q23.run i))) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx (Rep.reidx q3 q14) q23) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q5 (q14.run
                                                       (q23.run i))) q26 (Rep.reidx (Rep.reidx q6 q14) q23) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q10 _ (fun i => q5 (q14.run (q23.run i)) → Bool)
                                                       (@Transfer.Prog.models_empty q23.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ U _ _
                                                       (@Transfer.Prog.models_empty q23.stage) (Rep.reidx (Rep.reidx q6 q14) q23)) (@Transfer.tr_std _ Type Bool))) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q10 _
                                                       (fun i => q5 (q14.run (q23.run i)) → Bool) q28 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ U _ _
                                                       (@Transfer.Prog.models_empty q23.stage) (Rep.reidx (Rep.reidx q6 q14) q23)) (@Transfer.tr_std _ Type Bool))) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q10 _
                                                       (fun i => q5 (q14.run (q23.run i)) → Bool) q29 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ U _ _
                                                       (@Transfer.Prog.models_empty q23.stage) (Rep.reidx (Rep.reidx q6 q14) q23)) (@Transfer.tr_std _ Type Bool))) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 ≃ ρ.1.2)
                                                       (HEquiv q10 q10) _ h _ (fun i => q15 (q23.run i)) q30 (@Rep.reidx _ _ _ h q15 q16 q23) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 ≃ ρ.1.2)
                                                       (HEquiv q10 q10) _ g _ q24 q31 q25 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@hetrans._proof_1 q10 q10 q10 h g) _ q32 :); have q34 := (@Transfer.Prog.models_push q23.stage
                                                       ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => (ρ.2 → Bool) ≃ (ρ.2 → Bool)) (HPerm q10) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
                                                       (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty R) U) (g * h) (fun i => ⟨⟨PUnit.unit, q2 (q14.run (q23.run i))⟩, q5 (q14.run (q23.run i))⟩) (fun i => Equiv.trans
                                                       (q15 (q23.run i)) (q24 i)) q27 q33 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (@align._proof_1 U R (g * h)) _ q34 :); have q38 := (Transfer.Prog.models_push _ (fun ρ =>
                                                       Type) q4 _ q10 _ (fun i => q5 (q14.run (q23.run i)) → Bool) q26 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _
                                                       (PUnit.{1}) _ q4 _ U _ _ (@Transfer.Prog.models_empty q23.stage) (Rep.reidx (Rep.reidx q6 q14) q23)) (@Transfer.tr_std _ Type Bool))) :); have q39 := (Transfer.Prog.rep_readType _
                                                       (fun ρ => ρ.1.2 → ρ.2) _ _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q36 _ (fun i => q2 (q14.run (q23.run i)) → q5 (q14.run (q23.run i)) → Bool)
                                                       (@Transfer.Prog.models_empty q23.stage) q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q36 _ (fun i => q2 (q14.run (q23.run i)) → q5 (q14.run
                                                       (q23.run i)) → Bool) q40 q39 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q36 _ (fun i => q2 (q14.run (q23.run i)) → q5 (q14.run (q23.run i)) → Bool) q41 q39 :);
                                                       have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (@align._proof_1 U R h) _ (@Transfer.Prog.models_push _ _ _ _ _ h _ _ q27 (@Rep.reidx _ _ _ h q15 q16 q23)) :);
                                                       have q46 := (@Transfer.Prog.models_push q23.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.1.2 ≃ ρ.1.2) q44 q45 (align h) (fun i => ⟨⟨⟨PUnit.unit, q2 (q14.run
                                                       (q23.run i)) → q5 (q14.run (q23.run i)) → Bool⟩, q2 (q14.run (q23.run i)) → q5 (q14.run (q23.run i)) → Bool⟩, q2 (q14.run (q23.run i)) → q5 (q14.run (q23.run i)) → Bool⟩) (fun i =>
                                                       Equiv.arrowCongr (Equiv.refl (q2 (q14.run (q23.run i)))) (q15 (q23.run i))) q42 q43 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (@align._proof_1 U R g) _
                                                       (@Transfer.Prog.models_push _ _ _ _ _ g _ q24 q27 q25) :); have q48 := (@Transfer.Prog.models_push q23.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.1.2 ≃ ρ.1.2))
                                                       (fun ρ => ρ.1.1.2 ≃ ρ.1.2) q44 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.1.2 ≃ ρ.1.2) q44 q45 (align h)) (align g) (fun i =>
                                                       ⟨⟨⟨⟨PUnit.unit, q2 (q14.run (q23.run i)) → q5 (q14.run (q23.run i)) → Bool⟩, q2 (q14.run (q23.run i)) → q5 (q14.run (q23.run i)) → Bool⟩, q2 (q14.run (q23.run i)) → q5 (q14.run
                                                       (q23.run i)) → Bool⟩, Equiv.arrowCongr (Equiv.refl (q2 (q14.run (q23.run i)))) (q15 (q23.run i))⟩) (fun i => Equiv.arrowCongr (Equiv.refl (q2 (q14.run (q23.run i))))
                                                       (q24 i)) q46 q47 :); have q49 := (Transfer.tr_eq _ _ (align (g * h)) (align g * align h) _ _ q35 (Transfer.Prog.rep_read _ _ _ _ _ q37 _ q48) :); have q52 := (fun
                                                       (q50 : ShelfModel.Sample) => @q0 (q2 (q14.run (q23.run q50))) (q5 (q14.run (q23.run q50))) (q15 (q23.run q50)) (q24 q50) :); (Transfer.doneBase q23.stage _
                                                       (Transfer.finish _ _ q49 q52) :) :); (Transfer.discharge _ _ (HPerm q10) _ _ q22 q54 :) :); (Transfer.discharge _ _ (HPerm q10) _ _ q13 q55 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                       (@Transfer.tr_std q1 (Type 1) Type) q56 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q58 :)
                                                     exact Transfer.doneClose _ _ q60); clear U R align_mul g h; intro R U h g); rfl

theorem align_one : align (U:=U) (R:=R) 1 = 1 := by (suffices q0 : ∀ {R U : Type}, Equiv.arrowCongr (Equiv.refl R) (Equiv.refl (U → Bool)) = Equiv.refl (R → U → Bool) from (by
                                                        set_option backward.isDefEq.respectTransparency false in
                                                        have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 R q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                          (GermKit.U.standard Type) _ R _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q20 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 U q4) =>
                                                          have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ U _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ =>
                                                          Type) (GermKit.U.standard Type) _ Bit _ (fun i => Bool) q6 (@Transfer.tr_std q1 Type Bool) :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :);
                                                          have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Packet U) _ (fun i => q4 i → Bool) (@Transfer.Prog.models_empty q1) q8 :);
                                                          have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (@instOneElHPerm._proof_1 (Packet U)) _ q9 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                          (GermKit.U.standard Type) _ U _ q4 q11 q5 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => (ρ.2 → Bool) ≃ (ρ.2 → Bool)) (HPerm (Packet U)) _ 1 _ (fun i => Equiv.refl
                                                          (q4 i → Bool)) q12 q10 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@align._proof_1 U R 1) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                          (GermKit.U.standard Type) _ (Tape U R) _ (fun i => q2 i → q4 i → Bool) (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_readType q1 _ _ _ _
                                                          (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ q11 q8)) :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@instOneElHPerm._proof_1 (Tape U R)) _ q15 :); have q18 := (fun
                                                          (q17 : ShelfModel.Sample) => @q0 (q2 q17) (q4 q17) :); have q19 := (Transfer.finish _ _ (Transfer.tr_eq _ _ (align 1) _ _ _ q14 q16) q18 :); (Transfer.doneBase q1 _ q19 :) :);
                                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q22 :)
                                                        exact Transfer.doneClose _ _ q24); clear U R align_one; intro R U); rfl

theorem mem_himage {σ : HPerm U} {S u} :
    u ∈ himage σ S ↔ ∃ i ∈ S, σ i = u := by (suffices q0 : ∀ {U : Type} {σ : U ≃ U} {S : Finset U} {u : U}, u ∈ Finset.map (Equiv.toEmbedding σ) S ↔ ∃ i ∈ S, DFunLike.coe σ i = u from (by
                                                set_option backward.isDefEq.respectTransparency false in
                                                have q51 := fun (q1 : ShelfModel.Stage) => have q49 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 U q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                  (GermKit.U.standard Type) _ U _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ U _ q2 q4 q3 :);
                                                  have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q5 :); have q48 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) ≃ q2 (q7.run i))
                                                  (q9 : Rep q7.stage σ q8) => have q46 := (fun (q10 : Reidx q7.stage) (q11 : (i : ShelfModel.Sample) → Finset (q2 (q7.run (q10.run i)))) (q12 : Rep q10.stage S q11) => have q44 := (fun
                                                  (q13 : Reidx q10.stage) (q14 : (i : ShelfModel.Sample) → q2 (q7.run (q10.run (q13.run i)))) (q15 : Rep q13.stage u q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                  (GermKit.U.standard Type) _ U _ (fun i => q2 (q7.run (q10.run (q13.run i)))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q10) q13) :);
                                                  have q17 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 ≃ ρ.2) (HPerm U) _ σ _ (fun i => q8 (q10.run (q13.run i))) q16 (@Rep.reidx _ _ _ σ _ (@Rep.reidx _ _ _ σ q8 q9 q10) q13) :);
                                                  have q18 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.2) (HFinset U) _ S _ (fun i => q11 (q13.run i)) q17 (Rep.reidx q12 q13) :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _
                                                  (@himage._proof_1 U σ S) _ q18 :); have q20 := (@Transfer.Prog.models_push q13.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset U) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                  (GermKit.U.standard Type) Transfer.Prog.empty U) (himage σ S) (fun i => ⟨PUnit.unit, q2 (q7.run (q10.run (q13.run i)))⟩) (fun i => Finset.map (Equiv.toEmbedding (q8 (q10.run (q13.run i))))
                                                  (q11 (q13.run i))) q16 q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) U _ u _ q14 q20 q15 :); have q22 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q21 :);
                                                  have q38 := (fun (q23 : NSA.Obj.El U) (q24 : Reidx q13.stage) (q25 : (i : ShelfModel.Sample) → q2 (q7.run (q10.run (q13.run (q24.run i))))) (q26 : Rep q24.stage q23 q25) =>
                                                  have q27 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q10) q13) q24 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ U _ (fun i => q2 (q7.run
                                                  (q10.run (q13.run (q24.run i))))) (@Transfer.Prog.models_empty q24.stage) q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset U) _ S _ (fun i => q11 (q13.run
                                                  (q24.run i))) q28 (Rep.reidx (Rep.reidx q12 q13) q24) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) U _ q23 _ q25 q29 q26 :); have q31 := (Transfer.Prog.tr_readProp _
                                                  (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ U _ (fun i => q2 (q7.run (q10.run (q13.run (q24.run i))))) q28 q27 :);
                                                  have q33 := (Rep.reidx (@Rep.reidx _ _ _ σ _ (@Rep.reidx _ _ _ σ q8 q9 q10) q13) q24 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv U U) _ σ _ (fun i => q8
                                                  (q10.run (q13.run (q24.run i)))) q32 q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) U _ q23 _ q25 q34 q26 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _
                                                  (@HEquiv.eval._proof_1 U U σ q23) _ q35 :); have q37 := (Transfer.tr_eq _ _ (HEquiv.eval σ q23) _ _ _ q36 (Rep.reidx q15 q24) :); (Transfer.tr_and _ _ _ _ q31 q37 :) :);
                                                  have q39 := (Transfer.tr_ex _ _ (fun i => i ∈ S ∧ HEquiv.eval σ i = u) (fun i i_1 => i_1 ∈ q11 (q13.run i) ∧ DFunLike.coe (q8 (q10.run (q13.run i))) i_1 = q14 i) (Rep.reidx (Rep.reidx
                                                  (Rep.reidx q3 q7) q10) q13) q38 :); have q42 := (fun (q40 : ShelfModel.Sample) => @q0 (q2 (q7.run (q10.run (q13.run q40)))) (q8 (q10.run (q13.run q40))) (q11 (q13.run q40)) (q14 q40) :);
                                                  have q43 := (Transfer.finish _ _ (Transfer.tr_iff _ _ _ _ q22 q39) q42 :); (Transfer.doneBase q13.stage _ q43 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx
                                                  (Rep.reidx q3 q7) q10) q44 :) :); (Transfer.discharge _ _ (HFinset U) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ U _ _
                                                  (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ U q2 q3 q7))) q46 :) :); (Transfer.discharge _ _ (HPerm U) _ _ q6 q48 :) :);
                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q49 :)
                                                exact Transfer.doneClose _ _ q51); clear U mem_himage σ S u; intro U σ S u); exact Finset.mem_map

theorem sew_apply (σ : HPerm U) (x u) : sew σ x (σ u) = x u := by
  (suffices q0 : ∀ {U : Type} (σ : U ≃ U) (x : U → Bool) (u : U), DFunLike.coe (Equiv.arrowCongr σ (Equiv.refl Bool)) x (DFunLike.coe σ u) = x u from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q17 := Packet U
      let q21 := HEquiv.eval (sew σ) x
      let q31 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty U) Bit
      have q53 := fun (q1 : ShelfModel.Stage) => have q51 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 U q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q2 q5 q3 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q6 :); have q50 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → q2
        (q8.run i) ≃ q2 (q8.run i)) (q10 : Rep q8.stage σ q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :);
        have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q11 (@Transfer.tr_std q8.stage Type Bool) :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q12 :); have q49 := (fun
        (q14 : Reidx q8.stage) (q15 : (i : ShelfModel.Sample) → q2 (q8.run (q14.run i)) → Bool) (q16 : Rep q14.stage x q15) => have q47 := (fun (q18 : Reidx q14.stage) (q19 : (i : ShelfModel.Sample) → q2 (q8.run (q14.run (q18.run i))))
        (q20 : Rep q18.stage u q19) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q2 (q8.run (q14.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q8) q14) q18) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q22 (@Transfer.tr_std q18.stage Type Bool) :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q17 _ (fun i => q2 (q8.run (q14.run (q18.run i))) → Bool) (@Transfer.Prog.models_empty q18.stage) q24 :);
        have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q17 _ (fun i => q2 (q8.run (q14.run (q18.run i))) → Bool) q25 q24 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@sew._proof_1 U σ) _
        (@Transfer.Prog.models_push _ _ _ _ _ σ _ _ q22 (@Rep.reidx _ _ _ σ _ (@Rep.reidx _ _ _ σ q9 q10 q14) q18)) :); have q28 := (@Transfer.Prog.models_push q18.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2)
        (HEquiv q17 q17) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q17) q17) (sew σ) (fun i => ⟨⟨PUnit.unit, q2 (q8.run (q14.run
        (q18.run i))) → Bool⟩, q2 (q8.run (q14.run (q18.run i))) → Bool⟩) (fun i => Equiv.arrowCongr (q9 (q14.run (q18.run i))) (Equiv.refl Bool)) q26 q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q17 _ x _ (fun i =>
        q15 (q18.run i)) q28 (Rep.reidx q16 q18) :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 q17 q17 (sew σ) x) _ q29 :); have q32 := (@Transfer.Prog.models_push q18.stage ((_ : (_ : PUnit.{1}) × Type) × Type)
        (fun ρ => ρ.1.2 → ρ.2) (Arr U Bit) q31 q21 (fun i => ⟨⟨PUnit.unit, q2 (q8.run (q14.run (q18.run i)))⟩, Bool⟩) (fun i => DFunLike.coe (Equiv.arrowCongr (q9 (q14.run (q18.run i))) (Equiv.refl Bool)) (q15 (q18.run i))) q23 q30 :);
        have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q2 (q8.run (q14.run (q18.run i)))) q22 (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q14) q18) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.2)
        (HEquiv U U) _ σ _ (fun i => q9 (q14.run (q18.run i))) q33 (Rep.reidx (Rep.reidx q10 q14) q18) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) U _ u _ q19 q34 q20 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _
        (@HEquiv.eval._proof_1 U U σ u) _ q35 :); have q37 := (@Transfer.Prog.models_push q18.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) U (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type)
        (fun ρ => ρ.1.2 → ρ.2) (Arr U Bit) q31 q21) (HEquiv.eval σ u) (fun i => ⟨⟨⟨PUnit.unit, q2 (q8.run (q14.run (q18.run i)))⟩, Bool⟩, DFunLike.coe (Equiv.arrowCongr (q9 (q14.run (q18.run i))) (Equiv.refl Bool)) (q15 (q18.run i))⟩)
        (fun i => DFunLike.coe (q9 (q14.run (q18.run i))) (q19 i)) q32 q36 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 U Bit q21 (HEquiv.eval σ u)) _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → ρ.2) (Arr U Bit) _ x _ (fun i => q15 (q18.run i)) q23 (Rep.reidx q16 q18) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) U _ u _ q19 q39 q20 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 U Bit x u) _ q40 :); have q42 := (Transfer.tr_eq _ _ (ieval q21 (HEquiv.eval σ u)) (ieval x u) _ _ q38 q41 :); have q45 := (fun (q43 : ShelfModel.Sample) => @q0 (q2 (q8.run (q14.run (q18.run q43)))) (q9 (q14.run
        (q18.run q43))) (q15 (q18.run q43)) (q19 q43) :); (Transfer.doneBase q18.stage _ (Transfer.finish _ _ q42 q45) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q8) q14) q47 :) :);
        (Transfer.discharge _ _ q17 _ _ q13 q49 :) :); (Transfer.discharge _ _ (HPerm U) _ _ q7 q50 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q51 :)
      exact Transfer.doneClose _ _ q53); clear U sew_apply σ x u; intro U σ x u); exact Local.here ..

variable [HFinite U] [HFinite R] [Testable (Tape U R)] {V : C.Obj} {pos : 0 < V.dim}

/-- Covariance on pure moves and on coordinate permutations. -/
structure Keyed (p : G.R) (menu : Menu U) (X : HFinset U → (room (Tape U R) pos).Ray) : Prop where
  reads (S) (x y : Tape U R) (h : ∀ r i, i ∈ S → x r i = y r i) : X S x = X S y
  key (S) (g) (hg : g ∈ menu) (ok : Pure g S) : (X S).pull (align g) ≈ᵣ[p] X S
  perm (S) (σ : HPerm U) : (X (himage σ S)).pull (align (sew σ)) ≈ᵣ[p] X S

theorem Ray.word {X : (room (Tape U R) pos).Ray} {w : HFin n ⟶ᵢ HPerm (Packet U)}
    (m : (n:ℝˢ) ≼ₐ[p.val] 1) (step : ∀ i, X.pull (align (w i)) ≈ᵣ[p] X) :
    X.pull (align (hword w)) ≈ᵣ[p] X := by
  have e : X.pull (align (hsuffix w 0)) ≈ᵣ[p] X.pull (align (hsuffix w n)) :=
    chain (f := fun i => X.pull (align (hsuffix w i))) (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (legal_pull J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ((ρ.2 → Bool) ≃ (ρ.2 → Bool)))
                                                             (fun ρ => (ρ.1.1.2 → ρ.1.2 → Bool) ≃ (ρ.1.1.2 → ρ.1.2 → Bool)) (fun ρ => Equiv.arrowCongr (Equiv.refl ρ.1.1.2) ρ.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type)
                                                             (fun ρ => (ρ.2 → Bool) ≃ (ρ.2 → Bool)) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                             Type) (GermKit.U.standard Type) Transfer.Prog.empty R) U) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (Fin ρ.2 → ρ.1.1.2 ≃ ρ.1.1.2)) (fun ρ =>
                                                             ρ.1.1.1.2 ≃ ρ.1.1.1.2) (fun ρ => List.prod (List.drop ρ.1.1.2 (List.ofFn ρ.2))) (Transfer.Prog.plot_push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) (fun ρ =>
                                                             Fin ρ.2 → ρ.1.1.2 ≃ ρ.1.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ℕ) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (legal_auto
                                                             (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Packet U)) J) ‹Plot x›) (legal_auto n J)) (legal_auto w J)))))) (legal_auto X J)) m
      (fun i => by
      rw [hsuffix_mul,align_mul,pull_mul]
      exact (step i).pull _)
  rwa [hsuffix_zero,hsuffix_end,align_one,pull_self] at e

namespace Keyed

variable {source : Menu I} {menu : Menu U} {m : ℕˢ}
variable {X : HFinset U → (room (Tape U R) pos).Ray}
    (k : Keyed p menu X) (scripts : Scripts source menu m)
    (short : (hlength m (hcard I):ℝˢ) ≼ₐ[p.val] 1)
include k scripts short

/-- Activate on one block large enough for scratch within reading
(more precisely, the reading in the ambient packet must be large). -/
theorem block {g} (req : g ∈ source) (e : Patch I U) (r : HFinset U) (s : HFinset I)
    (eq : ∀ i, e i ∈ r ↔ i ∈ s)
    (large : m*(m+1) + hcard I ≤ HFinset.card r)
    (pres : Preserves g s) :
    (X r).pull (align (implant e g)) ≈ᵣ[p] X r := by
  obtain ⟨σ,w,wk,a⟩ := scripts.event req e r s eq large pres
  apply ((k.perm r σ).symm.pull _).trans
  have v : (X (himage σ r)).pull (align (hword w)) ≈ᵣ[p] X (himage σ r) :=
    Ray.word short (fun i => k.key _ _ (wk i).1 (wk i).2)
  refine Ray.Near.trans ?_ ((v.pull _).trans (k.perm r σ))
  have eq : ((X (himage σ r)).pull (align (sew σ))).pull (align (implant e g)) =
      ((X (himage σ r)).pull (align (hword w))).pull (align (sew σ)) := by
    ext1; funext x; dsimp only [_root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.eval_mk, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.pull_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.bit_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.cut_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.eval_mk, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.scale_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.zero_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.inf_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.const_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.sup_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.top_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.bot_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.inf_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.sup_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.add_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.pull_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.bend_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.shift_val]
    apply k.reads
    intro z u m
    obtain ⟨i,h,rfl⟩ := mem_himage.mp m
    rw [align_apply,sew_apply,align_apply,align_apply,align_apply,a _ _ h]
  rw [eq]

/-- Echo invariance: replication ensures large enough reading unless trivial. -/
theorem echo_key {g} (req : g ∈ source) (e : FieldPatch n I U) (r : HFinset U) (s : HFinset I)
    (eq : ∀ j i, slotAt e j i ∈ r ↔ i ∈ s) (pres : Preserves g s)
    (many : m*(m+1) + hcard I ≤ n) (small : (n:ℝˢ) ≼ₐ[p.val] 1) :
    (X r).pull (align (echo e g)) ≈ᵣ[p] X r := by
  by_cases nonempty : ∃ i, i ∈ s
  · rw [echo_word]
    refine Ray.word small (fun j => by
      rw [echo_step]
      apply k.block scripts short req (slotAt e j) r s (eq j) _ pres
      apply many.trans
      obtain ⟨i,h⟩ := nonempty
      simp only [slotAt_apply] at eq
      (suffices q0 : ∀ {x35 : ℕ}, ∀ {x36 : Type}, ∀ {x37 : Type}, ∀ (x38 : Finset x37), ∀ (x39 : Fin x35 × x36 ↪ x37), ∀ (x40 : Finset x36), (∀ (j : Fin x35) (i : x36), DFunLike.coe x39
         (j, i) ∈ x38 ↔ i ∈ x40) → ∀ (x42 : x36), (x42 ∈ x40) → @LE.le ℕ Nat.instPreorder.toLE x35 (Finset.card x38) from (by
          set_option backward.isDefEq.respectTransparency false in
          let q6 := GermKit.U.standard Type
          let q17 := ProdObj (HFin n) I
          have q103 := fun (q1 : ShelfModel.Stage) => have q101 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q99 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 I q4) => have q97 := (fun
            (q7 : ShelfModel.Sample → Type) (q8 : Rep q1 U q7) => have q95 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → Finset (q7 (q9.run i))) (q11 : Rep q9.stage r q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
            (fixed ℕ) _ n _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ =>
            Type) q6 _ (HFin n) _ (fun i => Fin (q2 (q9.run i))) (@Transfer.Prog.models_empty q9.stage) q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ (fun i => q4 (q9.run i)) q14 (Rep.reidx q5 q9) :);
            have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q15 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q17 _ (fun i => Fin (q2 (q9.run i)) × q4 (q9.run i))
            (@Transfer.Prog.models_empty q9.stage) q16 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ U _ (fun i => q7 (q9.run i)) q18 (Rep.reidx q8 q9) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ =>
            ρ.1.2 ↪ ρ.2) _ _ q19 :); have q93 := (fun (q21 : Reidx q9.stage) (q22 : (i : ShelfModel.Sample) → Fin (q2 (q9.run (q21.run i))) × q4 (q9.run (q21.run i)) ↪ q7 (q9.run (q21.run i))) (q23 : Rep q21.stage e q22) => have q91 := (fun
            (q24 : Reidx q21.stage) (q25 : (i : ShelfModel.Sample) → Finset (q4 (q9.run (q21.run (q24.run i))))) (q26 : Rep q24.stage s q25) => have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q9.run
            (q21.run (q24.run i)))) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q21) q24) :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q27 :); have q63 := (fun (q29 : NSA.Obj.El
            (HFin n)) (q30 : Reidx q24.stage) (q31 : (i : ShelfModel.Sample) → Fin (q2 (q9.run (q21.run (q24.run (q30.run i)))))) (q32 : Rep q30.stage q29 q31) => have q33 := (Rep.reidx (Rep.reidx (Rep.reidx
            (Rep.reidx q5 q9) q21) q24) q30 :); have q38 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q8 q9) q21) q24) q30 :); have q61 := (fun (q34 : NSA.Obj.El I) (q35 : Reidx q30.stage) (q36 : (i : ShelfModel.Sample) → q4 (q9.run
            (q21.run (q24.run (q30.run (q35.run i)))))) (q37 : Rep q35.stage q34 q36) => have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ U _ (fun i => q7 (q9.run (q21.run (q24.run (q30.run (q35.run i))))))
            (@Transfer.Prog.models_empty q35.stage) (Rep.reidx q38 q35) :); have q40 := (Rep.reidx (@Rep.reidx _ _ _ r _ (@Rep.reidx _ _ _ r _ (@Rep.reidx _ _ _ r q10 q11 q21) q24) q30) q35 :); have q41 := (Transfer.Prog.models_push _
            (fun ρ => Finset ρ.2) (HFinset U) _ r _ (fun i => q10 (q21.run (q24.run (q30.run (q35.run i))))) q39 q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q9.run (q21.run (q24.run (q30.run
            (q35.run i)))))) (@Transfer.Prog.models_empty q35.stage) (@Rep.reidx _ _ _ n _ (@Rep.reidx _ _ _ n _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q21) q24) q30) q35) :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ =>
            Fin ρ.2) _ _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin n) _ (fun i => Fin (q2 (q9.run (q21.run (q24.run (q30.run (q35.run i))))))) (@Transfer.Prog.models_empty q35.stage) q43 :);
            have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ (fun i => q4 (q9.run (q21.run (q24.run (q30.run (q35.run i)))))) q44 (@Rep.reidx _ q6 _ I _ q33 q35) :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ =>
            ρ.1.2 × ρ.2) _ _ q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q17 _ (fun i => Fin (q2 (q9.run (q21.run (q24.run (q30.run (q35.run i)))))) × q4 (q9.run (q21.run (q24.run (q30.run (q35.run i))))))
            (@Transfer.Prog.models_empty q35.stage) q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ U _ (fun i => q7 (q9.run (q21.run (q24.run (q30.run (q35.run i)))))) q47 (Rep.reidx q38 q35) :);
            have q49 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ↪ ρ.2) (Patch q17 U) _ e _ (fun i => q22 (q24.run (q30.run (q35.run i)))) q48 (@Rep.reidx _ _ _ e _ (@Rep.reidx _ _ _ e _ (@Rep.reidx _ _ _ e q22 q23 q24) q30) q35) :);
            have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) (HFin n) _ q29 _ (fun i => q31 (q35.run i)) q45 (@Rep.reidx _ _ _ q29 q31 q32 q35) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ q34 _ q36 q50 q37 :);
            have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 (HFin n) I q29 q34) _ q51 :); have q53 := (@Transfer.Prog.models_push q35.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ↪ ρ.2)) (fun ρ => ρ.1.1.2) q17
            (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ↪ ρ.2) (Patch q17 U) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ =>
            Type) q6 Transfer.Prog.empty q17) U) e) (ipair q29 q34) (fun i => ⟨⟨⟨PUnit.unit, Fin (q2 (q9.run (q21.run (q24.run (q30.run (q35.run i)))))) × q4 (q9.run (q21.run (q24.run (q30.run (q35.run i)))))⟩, q7 (q9.run (q21.run (q24.run
            (q30.run (q35.run i)))))⟩, q22 (q24.run (q30.run (q35.run i)))⟩) (fun i => (q31 (q35.run i), q36 i)) q49 q52 :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (@Patch.eval._proof_1 q17 U e (ipair q29 q34)) _ q53 :);
            have q55 := (@Transfer.Prog.models_push q35.stage ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ρ.1.2) U (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset U)
            (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty U) r) (Patch.eval e (ipair q29 q34)) (fun i => ⟨⟨PUnit.unit, q7 (q9.run (q21.run (q24.run (q30.run (q35.run i)))))⟩, q10 (q21.run (q24.run (q30.run
            (q35.run i))))⟩) (fun i => DFunLike.coe (q22 (q24.run (q30.run (q35.run i)))) (q31 (q35.run i), q36 i)) q41 q54 :); have q56 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q55 :);
            have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ (fun i => q4 (q9.run (q21.run (q24.run (q30.run (q35.run i)))))) (@Transfer.Prog.models_empty q35.stage) (@Rep.reidx _ q6 _ I _ q33 q35) :);
            have q58 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ s _ (fun i => q25 (q30.run (q35.run i))) q57 (Rep.reidx (@Rep.reidx _ _ _ s q25 q26 q30) q35) :); have q59 := (Transfer.Prog.models_push _ (fun ρ =>
            ρ.1.2) I _ q34 _ q36 q58 q37 :); have q60 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q59 :); (Transfer.tr_iff _ _ _ _ q56 q60 :) :); (@Transfer.tr_all q30.stage I (fun i => q4 (q9.run (q21.run (q24.run
            (q30.run i))))) (fun i => Patch.eval e (ipair q29 i) ∈ r ↔ i ∈ s) (fun i i_1 => DFunLike.coe (q22 (q24.run (q30.run i))) (q31 i, i_1) ∈ q10 (q21.run (q24.run (q30.run i))) ↔ i_1 ∈ q25 (q30.run i)) q33 q61 :) :);
            have q64 := (Transfer.tr_all (HFin n) _ (fun j => ∀ (i : NSA.Obj.El I), Patch.eval e (ipair j i) ∈ r ↔ i ∈ s) (fun i j => ∀ (i_1 : q4 (q9.run (q21.run (q24.run i)))), DFunLike.coe (q22 (q24.run i)) (j, i_1) ∈ q10 (q21.run
            (q24.run i)) ↔ i_1 ∈ q25 i) q28 q63 :); have q90 := (fun (q65 : Reidx q24.stage) (q66 : ∀ (i : ShelfModel.Sample) (j : Fin (q2 (q9.run (q21.run (q24.run (q65.run i)))))) (i_1 : q4 (q9.run (q21.run (q24.run
            (q65.run i))))), DFunLike.coe (q22 (q24.run (q65.run i))) (j, i_1) ∈ q10 (q21.run (q24.run (q65.run i))) ↔ i_1 ∈ q25 (q65.run i)) => have q67 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q21) q24) q65 :);
            have q89 := (fun (q68 : Reidx q65.stage) (q69 : (i : ShelfModel.Sample) → q4 (q9.run (q21.run (q24.run (q65.run (q68.run i)))))) (q70 : Rep q68.stage i q69) => have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _
            (fun i => q4 (q9.run (q21.run (q24.run (q65.run (q68.run i)))))) (@Transfer.Prog.models_empty q68.stage) (@Rep.reidx _ q6 _ I _ q67 q68) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset I) _ s _
            (fun i => q25 (q65.run (q68.run i))) q71 (Rep.reidx (@Rep.reidx _ _ _ s q25 q26 q65) q68) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ q69 q72 q70 :); have q74 := (Transfer.Prog.tr_readProp _ (fun ρ =>
            ρ.2 ∈ ρ.1.2) _ _ q73 :); have q79 := (Rep.reidx (@Rep.reidx _ _ _ r _ (@Rep.reidx _ _ _ r _ (@Rep.reidx _ _ _ r q10 q11 q21) q24) q65) q68 :); have q88 := (fun (q75 : Reidx q68.stage) (q76 : ∀ (i : ShelfModel.Sample), q69
            (q75.run i) ∈ q25 (q65.run (q68.run (q75.run i)))) => have q77 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q9.run (q21.run (q24.run (q65.run (q68.run (q75.run i)))))))
            (@Transfer.Prog.models_empty q75.stage) (@Rep.reidx _ _ _ n _ (@Rep.reidx _ _ _ n _ (@Rep.reidx _ _ _ n _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q21) q24) q65) q68) q75) :); have q78 := (Transfer.Prog.models_push _ (fun ρ =>
            Type) q6 _ U _ (fun i => q7 (q9.run (q21.run (q24.run (q65.run (q68.run (q75.run i))))))) (@Transfer.Prog.models_empty q75.stage) (@Rep.reidx _ q6 _ U _ (@Rep.reidx _ q6 _ U _ (@Rep.reidx _ q6 _ U _ (Rep.reidx (Rep.reidx
            (Rep.reidx q8 q9) q21) q24) q65) q68) q75) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset U) _ r _ (fun i => q10 (q21.run (q24.run (q65.run (q68.run (q75.run i)))))) q78 (Rep.reidx q79 q75) :);
            have q81 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 U r) _ q80 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HFinset.card r) _ (fun i => Finset.card (q10 (q21.run (q24.run (q65.run
            (q68.run (q75.run i))))))) q77 q81 :); have q83 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q82 :); have q86 := (fun (q84 : ShelfModel.Sample) => q0 _ _ _ (q66 (q68.run (q75.run q84))) _ (q76 q84) :);
            (Transfer.doneBase q75.stage _ (Transfer.finish _ _ q83 q86) :) :); (Transfer.dischargeProof _ _ _ h _ q74 q88 :) :); (Transfer.discharge _ _ _ _ _ q67 q89 :) :); (Transfer.dischargeProof _ _ _ eq _ q64 q90 :) :);
            (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q6 _ I _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q6 _ I _ (Rep.reidx q5 q9) q21))) q91 :) :);
            (Transfer.discharge _ _ (FieldPatch n I U) _ _ q20 q93 :) :); (Transfer.discharge _ _ (HFinset U) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q6 _ U _ q7
            (@Transfer.Prog.models_empty q1) q8)) q95 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q97 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q99 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q101 :)
          exact Transfer.doneClose _ _ q103); rename_i qc2 _ qc0; clear n U I qc2 qc0 source menu X k scripts short echo_key g req e r s pres many small j i h eq; intro n I U r e s eq i h)
      simpa using Fintype.card_le_of_injective (fun j => (⟨e (j,i),(eq j i).mpr h⟩ : r))
        (fun _ _ z => congrArg Prod.fst (e.injective (congrArg Subtype.val z))))
  · have a : (X r).pull (align (echo e g)) = X r := by
      ext1; funext x; dsimp only [_root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.eval_mk, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.pull_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.bit_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.cut_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.eval_mk, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.scale_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.zero_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.inf_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.const_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.sup_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.top_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.bot_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.inf_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.sup_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.add_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.pull_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.bend_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.shift_val]
      apply k.reads; intro z u m
      rw [align_apply,echo_off]
      rintro j i rfl
      exact nonempty ⟨i,(eq j i).mp m⟩
    rw [a]

end Keyed
end OAI.NumberTheory.RankCircuits.XTR.Lab
