-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Whole
public import OAI.NumberTheory.RankCircuits.SQ.RawPts
public import OAI.NumberTheory.RankCircuits.Flags.Curvature

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth Tally Arena
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

theorem Frame.Code.d_sq {F : V.Frame} {X Y : V.Flag} (x : F.Code X) (y : F.Code Y) :
    X.d Y ^ 2 = Scale.sum (fun i => (x.res i - y.res i)^2 * F.mass i) := by
  rw [Flag.d_sq_pair, x.pair x,y.pair y,x.pair y]
  (suffices q0 : ∀ (i : NSA.Obj.El F.index), res x i * res x i * mass F i + res y i * res y i * mass F i - 2 * (res x i * res y i * mass F i) = (res x i - res y i) ^ 2 * mass F i from (by
      set_option backward.isDefEq.respectTransparency false in
      let q3 := F.index
      let q5 : (Space.{1}) := internalSpace Dyn
      have q9 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q3) (q4 : Plot q2) => have q6 := (Plot.app (@Scale.legal_mul G q1) (Plot.app (@legal_res G κ C V F X x q1) q4) :); have q7 := (Plot.app q6 (Plot.app
        (@legal_res G κ C V F X x q1) q4) :); (Plot.app (Plot.app (@Scale.legal_mul G q1) q7) (Plot.app (@legal_mass G κ C V F q1) q4) :)
      let q10 := Space.witness q5
      have q11 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) q5 q10 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => res x i * res x i * mass F i) q9
      have q12 := @small G κ C V F
      have q13 := @Scale.small_hFinite _ _ q12
      let q14 := @HMeasure.count q3 (@HFinset.univ q3 q13)
      have q15 := @testable_sub _ (@HFinset.pred q3 (@HFinset.univ q3 q13)) (@Scale.Small.testable _ _ q12)
      have q16 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q15
      have q17 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ q12)
      have q18 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval q14) (fun i => res x i * res x i * mass F i) q11
      have q25 := fun (q19 : Probe) (q20 : NSA.Obj.El q19.obj → NSA.Obj.El q3) (q21 : Plot q20) => have q22 := (Plot.app (@Scale.legal_mul G q19) (Plot.app (@legal_res G κ C V F Y y q19) q21) :); have q23 := (Plot.app q22 (Plot.app
        (@legal_res G κ C V F Y y q19) q21) :); (Plot.app (Plot.app (@Scale.legal_mul G q19) q23) (Plot.app (@legal_mass G κ C V F q19) q21) :)
      have q26 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) q5 q10 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => res y i * res y i * mass F i) q25
      have q27 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval q14) (fun i => res y i * res y i * mass F i) q26
      have q34 := fun (q28 : Probe) (q29 : NSA.Obj.El q28.obj → NSA.Obj.El q3) (q30 : Plot q29) => have q31 := (Plot.app (@Scale.legal_mul G q28) (Plot.app (@legal_res G κ C V F X x q28) q30) :); have q32 := (Plot.app q31 (Plot.app
        (@legal_res G κ C V F Y y q28) q30) :); (Plot.app (Plot.app (@Scale.legal_mul G q28) q32) (Plot.app (@legal_mass G κ C V F q28) q30) :)
      have q35 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) q5 q10 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => res x i * res y i * mass F i) q34
      have q36 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval q14) (fun i => res x i * res y i * mass F i) q35
      have q37 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q38 := Sums.sub _ (Sums.add _ q18 q27) (Sums.mul_left _ 2 q36)
      have q46 := fun (q39 : Probe) (q40 : NSA.Obj.El q39.obj → NSA.Obj.El q3) (q41 : Plot q40) => have q42 := (Plot.app (@Scale.legal_sub G q39) (Plot.app (@legal_res G κ C V F X x q39) q41) :); have q43 := (Plot.app q42 (Plot.app
        (@legal_res G κ C V F Y y q39) q41) :); have q44 := (Plot.app (@Scale.legal_mul G q39) (Plot.app (@Scale.legal_pow G 2 q39) q43) :); (Plot.app q44 (Plot.app (@legal_mass G κ C V F q39) q41) :)
      have q47 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) q5 q10 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => (res x i - res y i) ^ 2 * mass F i :) q46
      have q48 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval q14) (fun i => (res x i - res y i) ^ 2 * mass F i :) q47
      have q49 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q16 q17 _ (@instSupportCount q3 (@HFinset.univ q3 q13))
      have q50 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq Scale.sum false) _ _ _ _ q38 q48 True.intro q0))
  intro; ring

namespace Flag

variable (X Y Z W : V.Flag)

theorem d_triangle : X.d Z ≤ X.d Y + Y.d Z := Pt.d_triangle ..
theorem d_nonneg : 0 ≤ X.d Y := Pt.d_nonneg ..
theorem d_comm : X.d Y = Y.d X := Pt.d_comm ..
@[simp] theorem d_self : X.d X = 0 := Pt.d_self ..

theorem pair_diff_cs :
    X.pair Z + Y.pair W - X.pair W - Y.pair Z ≤ X.d Y * Z.d W := by
  simpa only [pair_finePt] using X.finePt.pair_diff_cs Y.finePt Z.finePt W.finePt

theorem d_add : (X+Z).d (Y+W) ≤ X.d Y + Z.d W := by
  simp only [d,finePt_add]; exact Pt.d_add ..

theorem d_scale (a : ℝˢ) (m : G.Mod a) :
    (X.scale a m).d (Y.scale a m) = max (G.res a) 0 * X.d Y := by
  simp only [d,finePt_scale,Pt.d_smul]

theorem d_shift (a : ℝˢ) (m : G.Mod a) :
    (X.shift a m).d (Y.shift a m) = X.d Y := by
  simp only [d,finePt_shift,Pt.d_shift_shift]

def mid : V.Flag := (X+Y).scale (ma := by (set_option backward.isDefEq.respectTransparency false in
                                have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                let q3 : (NSA.Obj.El (fixed ℝ)) := 1 / 2
                                have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                let q7 := Tropic.Step.one q6
                                have q9 := fun (q4 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
                                have q11 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q6 2)
                                have q12 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => Tropic.Op.inv q6 2) }) 2 (Tropic.Op.inv q6 2) 11 rfl rfl
                                have q13 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => Tropic.Op.inv q6 2) }) 0 q7 11 rfl rfl
                                have q14 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q12 _ _ q13 _ _ q11)
                                have q15 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q6 _ q3 _ (@Tropic.spot_intro q6 _ 1 q3 11 rfl rfl) _ _ q12 1 1 (@Tropic.Op.scaleMul q6 q7 _ q3 1 1 (@Tropic.Op.divRow q6 q7 _) (@Tropic.Op.oneRow q6)))
                                have q16 := Tropic.Lin.rzPlus _ _ _ q14 _ (Tropic.Lin.rzTimes _ _ _ q15 2)
                                have q18 := Tropic.Op.scaleMul _ _ _ q3 _ _ (Tropic.Op.divRow q6 q7 2) (Tropic.Op.oneRow q6)
                                have q19 := Tropic.Op.scalePos q6 q3 1 0 (Tropic.Op.chain _ q3 _ 1 1 _ _ q18 q11)
                                have q21 := fun (q10 : ¬Tropic.Cmp q6 (Tropic.Step.two q6) q3 q7) => have q17 := (Tropic.Lin.plus q6 ({ base := 11, env := Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h =>
                                  Tropic.Op.inv q6 2) }) true q3 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 2)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                  (Nat.pow 11 0)) 1)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                  (Nat.pow 11 2)) 1)))) 2)) (Tropic.Lin.ofZero _ _ true q3 _ q16) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q13 q10) :);
                                  (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q6 _ 1 q3 11 rfl rfl) _ q17 1 (@Tropic.checked q6 _ _ 11 rfl rfl) q19 :)
                                have q22 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => Tropic.Op.inv q6 2) }) 1 q3 11 rfl rfl
                                have q24 := Tropic.checked q6 ({ base := 11, env := Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => Tropic.Op.inv q6 2) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                  (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) 11 rfl rfl
                                have q26 := fun (q1 : ¬Scale.Mod G q3) => have q23 := (Tropic.Mag.weak _ _ _ _ _ _ q22 _ _ q13 (Classical.byContradiction q21) (Tropic.Step.cmp_z q6 (Scale.v G) q3 q7 q1) (Tropic.Mag.twoMark q6
                                  (Scale.v G)) :); have q25 := (Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ q22 q1 q9 _ q23 q24 :); (Tropic.Mag.finish _ _ q25 :)
                                exact Classical.byContradiction q26)) (1/2)
set_option maxRecDepth 100000 in
theorem legal_mid : Legal (@mid G κ C) := by unfold mid; (set_option backward.isDefEq.respectTransparency false in
                                                                   let q10 := space C
                                                                   let q20 : (NSA.Obj.El (fixed ℝ)) := 1 / 2
                                                                   have q24 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                   let q25 : (NSA.Obj.El (fixed ℝ)) := 1 / 2
                                                                   have q27 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                   let q28 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q27 }
                                                                   let q29 := Tropic.Step.one q28
                                                                   have q31 := fun (q26 : Tropic.Good q28 false false q29) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q26)
                                                                   have q33 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q28 2)
                                                                   have q34 := Tropic.spot_intro q28 ({ base := 11, env := Tropic.fork q28 0 (fun h => q29) (Tropic.fork q28 1 (fun h => q25) fun h => Tropic.Op.inv q28 2) }) 2
                                                                     (Tropic.Op.inv q28 2) 11 rfl rfl
                                                                   have q35 := Tropic.spot_intro q28 ({ base := 11, env := Tropic.fork q28 0 (fun h => q29) (Tropic.fork q28 1 (fun h => q25) fun h => Tropic.Op.inv q28 2) }) 0 q29 11 rfl rfl
                                                                   have q36 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q34 _ _ q35 _ _ q33)
                                                                   have q37 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q28 _ q25 _ (@Tropic.spot_intro q28 _ 1 q25 11 rfl rfl) _ _ q34 1 1 (@Tropic.Op.scaleMul q28 q29 _ q25 1 1
                                                                     (@Tropic.Op.divRow q28 q29 _) (@Tropic.Op.oneRow q28)))
                                                                   have q38 := Tropic.Lin.rzPlus _ _ _ q36 _ (Tropic.Lin.rzTimes _ _ _ q37 2)
                                                                   have q40 := Tropic.Op.scaleMul _ _ _ q25 _ _ (Tropic.Op.divRow q28 q29 2) (Tropic.Op.oneRow q28)
                                                                   have q41 := Tropic.Op.scalePos q28 q25 1 0 (Tropic.Op.chain _ q25 _ 1 1 _ _ q40 q33)
                                                                   have q43 := fun (q32 : ¬Tropic.Cmp q28 (Tropic.Step.two q28) q25 q29) => have q39 := (Tropic.Lin.plus q28
                                                                     ({ base := 11, env := Tropic.fork q28 0 (fun h => q29) (Tropic.fork q28 1 (fun h => q25) fun h => Tropic.Op.inv q28 2) }) true q25 (Tropic.Pack.plus (Tropic.Pack.swap
                                                                     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 2)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 0)) 1)))) (Tropic.Pack.times
                                                                     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                     (Nat.pow 11 2)) 1)))) 2)) (Tropic.Lin.ofZero _ _ true q25 _ q38) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q35 q32) :);
                                                                     (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q28 _ 1 q25 11 rfl rfl) _ q39 1 (@Tropic.checked q28 _ _ 11 rfl rfl) q41 :)
                                                                   have q44 := Tropic.spot_intro q28 ({ base := 11, env := Tropic.fork q28 0 (fun h => q29) (Tropic.fork q28 1 (fun h => q25) fun h => Tropic.Op.inv q28 2) }) 1 q25 11 rfl rfl
                                                                   have q46 := Tropic.checked q28 ({ base := 11, env := Tropic.fork q28 0 (fun h => q29) (Tropic.fork q28 1 (fun h => q25) fun h => Tropic.Op.inv q28 2) }) (Tropic.Pack.plus
                                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) 11 rfl rfl
                                                                   have q48 := fun (q23 : ¬Scale.Mod G q25) => have q45 := (Tropic.Mag.weak _ _ _ _ _ _ q44 _ _ q35 (Classical.byContradiction q43) (Tropic.Step.cmp_z q28
                                                                     (Scale.v G) q25 q29 q23) (Tropic.Mag.twoMark q28 (Scale.v G)) :); have q47 := (Tropic.Mag.forceOut _ _ _ _ _ _ q35 _ _ q44 q23 q31 _ q45 q46 :);
                                                                     (Tropic.Mag.finish _ _ q47 :)
                                                                   have q52 := Classical.byContradiction q48
                                                                   exact fun (q1 : Probe) => have q56 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → HX.Obj C) (q5 : Plot q4) => have q54 := (fun
                                                                     (q6 : Probe) (q7 : NSA.Obj.El (Arr q6.obj q2.obj)) (q8 : (j : NSA.Obj.El q6.obj) → Flag (q4 (ieval q7 j))) (q9 : Plot q8) => have q51 := (fun (q11 : Probe)
                                                                     (q12 : NSA.Obj.El (Arr q11.obj q6.obj)) (q13 : (j : NSA.Obj.El q11.obj) → Flag (q4 (ieval q7 (ieval q12 j)))) (q14 : Plot q13) => have q15 := (Plot.app
                                                                     (@legal_ieval_const q11.obj q6.obj q12 q11) (plot_id q11) :); have q16 := (Plot.app (@legal_ieval_const q6.obj q2.obj q7 q11) q15 :); have q17 := (Plot.app
                                                                     (@legal_scale G κ C q11) (Plot.app (Plot.asLegal q5 q11) q16) :); have q18 := (Plot.app (@legal_add G κ C q11) (Plot.app (Plot.asLegal q5 q11) q16) :);
                                                                     have q19 := (Plot.app q18 (Plot.app (Plot.asLegal q9 q11) q15) :); have q21 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℝ)) q20 q11 :); have q49 := (fun
                                                                     (q22 : NSA.Obj.El q11.obj) => Classical.byContradiction q48 :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.app q17 (Plot.app q19 q14)) q21) q49
                                                                     (@plot_proof q11 _ q49) :) :); (@plot_fun q6 (fun i => Flag (q4 (ieval q7 i))) (fun i x => Flag (q4 (ieval q7 i))) q10 q10 (fun i => instLawSpace) (fun i x =>
                                                                     instLawSpace) (fun i Y => scale (q8 i + Y) q20 q52) q51 :) :); (@plot_fun q2 (fun i => Flag (q4 i)) (fun i x => Flag (q4 i) → Flag (q4 i)) q10 (Space.hom q10 q10)
                                                                     (fun i => instLawSpace) (fun i x => instLawForallHom) (fun i X Y => scale (X + Y) q20 q52) q54 :) :);
                                                                     (@plot_fun q1 (fun i => HX.Obj C) (fun i x => Flag x → Flag x → Flag x) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G κ C)
                                                                        (@zoneSpace G κ C))) (Space.hom q10 (Space.hom q10 q10)) (fun i => instLawProdInternalSpaceDynZoneSpace) (fun i x => instLawForallHom) (fun i {V} X Y => scale
                                                                        (X + Y) q20 q52) q56 :))

theorem mid_comm : X.mid Y = Y.mid X := by rw [mid,mid,X.plus_comm]

theorem finePt_mid :
    (X.mid Y).finePt = X.finePt.seg Y.finePt (1/2) := by
  rw [mid, scale_add, finePt_add, finePt_scale, finePt_scale,
    Pt.seg_eq _ _ (by norm_num) (by norm_num),
    show G.res (1/2) = 1/2 by (set_option backward.isDefEq.respectTransparency false in
                               have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                               let q3 := Scale.res G (1 / 2)
                               let q4 : (Scale.R G) := 1 / 2
                               have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                               let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                               let q7 := Scale.R.val q3
                               let q8 := @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 1) (@Scale.R.val G 2)
                               let q9 := Tropic.Op.sub q6 q7 q8
                               let q10 := 1 / 2 - q7
                               let q11 := Tropic.Step.one q6
                               let q12 : (Tropic.Basis q6) := { base := nat_lit 9, env := Tropic.fork q6 (nat_lit 1) (Tropic.fork q6 (nat_lit 0) (fun (h : ℕ) => q9) fun (h : ℕ) => q8) (Tropic.fork q6 (nat_lit 2) (fun (h : ℕ) => q7)
                                 (Tropic.fork q6 (nat_lit 3) (fun (h : ℕ) => q10) fun (h : ℕ) => q11)) }
                               have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q12 0 q9 9 rfl rfl) _ _ (Tropic.spot_intro q6 q12 1 q8 9 rfl rfl) _ _ (Tropic.spot_intro q6 q12 2 q7 9 rfl rfl) (Tropic.Op.subRow q6 q7 q8)
                               have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q12 3 q10 9 rfl rfl) _ _ (Tropic.spot_intro q6 q12 2 q7 9 rfl rfl) _ _ (Tropic.spot_intro q6 q12 1 q8 9 rfl rfl) (Tropic.Op.subRow q6 q8 q7)
                               have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ (Tropic.Lin.rzNeg _ _ _ q14)
                               have q26 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q11 q10) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) (@Scale.R.mod G q4))
                               have q29 := Tropic.checked q6 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                 (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))))) 9 rfl rfl
                               have q35 := fun (q1 : ¬q3 = q4) => have q19 := (fun (q17 : Tropic.Good q6 false false q9) => q1 (@Iff.mpr _ _ (@RTrop.eq G q3 q4) (@Iff.mpr _ _ (@Tropic.Op.eqSub q6 q7 q8) q17)) :); have q22 := (fun
                                 (q21 : q7 = Scale.R.val q4) => q1 (@Iff.mpr _ _ (@RTrop.eq G q3 q4) q21) :); have q23 := (Tropic.Op.impApp _ _ (@Scale.R.gap G q3 q4) (Iff.mpr (@Iff.refl _) q22) :); have q25 := (fun (q20 : ¬Tropic.Cmp q6
                                 (Scale.v G) q11 q9) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 (q7 - Scale.R.val q4)) (@Iff.refl _) q23 (@Iff.mpr _ _ (@Iff.refl _) q20) :); have q27 := (Tropic.Mag.weak _ _ _ _ _ _
                                 (Tropic.spot_intro q6 q12 4 q11 9 rfl rfl) _ _ (Tropic.spot_intro q6 q12 0 q9 9 rfl rfl) (Classical.byContradiction q25) (Tropic.Step.cmp_z _ _ _ _ q26) (Tropic.Mag.rootMark q6 (Scale.v G)) :);
                                 have q31 := (fun (q16 : Tropic.Cmp q6 (Tropic.Step.two q6) q9 q10) => have q28 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q12 0 q9 9 rfl rfl) _ _ (Tropic.spot_intro q6 q12 3 q10 9 rfl rfl) q16 q19
                                 (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q12 3 q10 9 rfl rfl) _ _ (Tropic.spot_intro q6 q12 4 q11 9 rfl rfl) q26
                                 (Tropic.Step.cmp_link _ _ _ _ q16 q19) _ (Tropic.Mag.plus _ _ _ _ q27 _ q28) q29 :); (Tropic.Mag.finish _ _ q30 :) :); have q32 := (Tropic.Lin.ofSmall q6 q12 false q9 false q10 (Tropic.Pack.spot
                                 (Nat.pow 9 3)) (Tropic.spot_intro q6 q12 3 q10 9 rfl rfl) q31 :); have q33 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q9 _ q15) (Tropic.Pack.spot (Nat.pow 9 3)) q32 :);
                                 (Tropic.Lin.finish q6 q12 false q9 true (Tropic.Pack.spot (Nat.pow 9 0)) (@Tropic.spot_intro _ _ 0 _ 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                    (Nat.pow 9 3)) (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))))) (Tropic.Pack.spot (Nat.pow 9 3))) q33 0 (@Tropic.checked q6 q12 _ 9 rfl rfl) q19 :)
                               exact Classical.byContradiction q35), show (1:G.R)-1/2 = 1/2 by ring]

theorem d_mid_sq :
    (X.mid Y).d Z ^ 2 ≤ (X.d Z ^ 2 + Y.d Z ^ 2)/2 - X.d Y ^ 2/4 := by
  simp only [d,finePt_mid]
  exact le_trans (Pt.d_seg_sq _ _ _ (by norm_num) (by norm_num)) (by apply le_of_eq; ring)

theorem d_mid_diag_sq :
    (X.mid Y).d (Z.mid W) ^ 2 ≤ (X.d Z ^ 2 + Y.d W ^ 2)/2 := by
  simp only [d,finePt_mid]
  exact le_trans (Pt.d_seg_diag_sq _ _ _ _ (by norm_num) (by norm_num))
    (by apply le_of_eq; ring)

theorem mid_pair :
    (X.pair Z + Y.pair Z)/2 ≤ (X.mid Y).pair Z := by
  rw [mid,scale_pair,show G.res (1/2) = 1/2 by (set_option backward.isDefEq.respectTransparency false in
                                                have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                let q3 := Scale.res G (1 / 2)
                                                let q4 : (Scale.R G) := 1 / 2
                                                have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                let q7 := Scale.R.val q3
                                                let q8 := @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 1) (@Scale.R.val G 2)
                                                let q9 := Tropic.Op.sub q6 q7 q8
                                                let q10 := 1 / 2 - q7
                                                let q11 := Tropic.Step.one q6
                                                let q12 : (Tropic.Basis q6) := { base := nat_lit 9, env := Tropic.fork q6 (nat_lit 1) (Tropic.fork q6 (nat_lit 0) (fun (h : ℕ) => q9) fun (h : ℕ) => q8) (Tropic.fork q6 (nat_lit 2) (fun
                                                  (h : ℕ) => q7) (Tropic.fork q6 (nat_lit 3) (fun (h : ℕ) => q10) fun (h : ℕ) => q11)) }
                                                have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q12 0 q9 9 rfl rfl) _ _ (Tropic.spot_intro q6 q12 1 q8 9 rfl rfl) _ _ (Tropic.spot_intro q6 q12 2 q7 9 rfl rfl)
                                                  (Tropic.Op.subRow q6 q7 q8)
                                                have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q12 3 q10 9 rfl rfl) _ _ (Tropic.spot_intro q6 q12 2 q7 9 rfl rfl) _ _ (Tropic.spot_intro q6 q12 1 q8 9 rfl rfl)
                                                  (Tropic.Op.subRow q6 q8 q7)
                                                have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ (Tropic.Lin.rzNeg _ _ _ q14)
                                                have q26 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q11 q10) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) (@Scale.R.mod G q4))
                                                have q29 := Tropic.checked q6 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                  (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 9 0)))))) 9 rfl rfl
                                                have q35 := fun (q1 : ¬q3 = q4) => have q19 := (fun (q17 : Tropic.Good q6 false false q9) => q1 (@Iff.mpr _ _ (@RTrop.eq G q3 q4) (@Iff.mpr _ _ (@Tropic.Op.eqSub q6 q7 q8) q17)) :);
                                                  have q22 := (fun (q21 : q7 = Scale.R.val q4) => q1 (@Iff.mpr _ _ (@RTrop.eq G q3 q4) q21) :); have q23 := (Tropic.Op.impApp _ _ (@Scale.R.gap G q3 q4) (Iff.mpr (@Iff.refl _) q22) :);
                                                  have q25 := (fun (q20 : ¬Tropic.Cmp q6 (Scale.v G) q11 q9) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 (q7 - Scale.R.val q4)) (@Iff.refl _) q23 (@Iff.mpr _ _ (@Iff.refl _) q20) :);
                                                  have q27 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q12 4 q11 9 rfl rfl) _ _ (Tropic.spot_intro q6 q12 0 q9 9 rfl rfl) (Classical.byContradiction q25)
                                                  (Tropic.Step.cmp_z _ _ _ _ q26) (Tropic.Mag.rootMark q6 (Scale.v G)) :); have q31 := (fun (q16 : Tropic.Cmp q6 (Tropic.Step.two q6) q9 q10) => have q28 := (Tropic.Mag.weak _ _ _ _ _ _
                                                  (Tropic.spot_intro q6 q12 0 q9 9 rfl rfl) _ _ (Tropic.spot_intro q6 q12 3 q10 9 rfl rfl) q16 q19 (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                  (Tropic.spot_intro q6 q12 3 q10 9 rfl rfl) _ _ (Tropic.spot_intro q6 q12 4 q11 9 rfl rfl) q26 (Tropic.Step.cmp_link _ _ _ _ q16 q19) _ (Tropic.Mag.plus _ _ _ _ q27 _ q28) q29 :);
                                                  (Tropic.Mag.finish _ _ q30 :) :); have q32 := (Tropic.Lin.ofSmall q6 q12 false q9 false q10 (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.spot_intro q6 q12 3 q10 9 rfl rfl) q31 :);
                                                  have q33 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q9 _ q15) (Tropic.Pack.spot (Nat.pow 9 3)) q32 :);
                                                  (Tropic.Lin.finish q6 q12 false q9 true (Tropic.Pack.spot (Nat.pow 9 0)) (@Tropic.spot_intro _ _ 0 _ 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))))) (Tropic.Pack.spot (Nat.pow 9 3))) q33 0
                                                     (@Tropic.checked q6 q12 _ 9 rfl rfl) q19 :)
                                                exact Classical.byContradiction q35),max_eq_left (by norm_num)]
  linarith only [X.pair_superadd Y Z]

/-- Gap for a quadrilateral with cyclic order X Y Z W.
The comparison numerically charged during padding. -/
def quadGap :=
  X.d Y^2 + Y.d Z^2 + Z.d W^2 + W.d X^2 - X.d Z^2 - Y.d W^2
theorem legal_quadGap : Legal (@quadGap G κ C) := by unfold quadGap; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => Plot.app
                                                       (Plot.app (Scale.legal_sub J_4) (Plot.app (Plot.app (Scale.legal_sub J_4) (Plot.app (Plot.app (Scale.legal_add J_4) (Plot.app (Plot.app (Scale.legal_add J_4) (Plot.app (Plot.app
                                                       (Scale.legal_add J_4) (Plot.app (Scale.legal_pow 2 J_4) (Plot.app (Plot.app (Plot.app (legal_d J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app
                                                       (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app
                                                       (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_4) (Plot.app
                                                       (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Scale.legal_pow 2 J_4) (Plot.app (Plot.app (Plot.app (legal_d J_4) (Plot.app
                                                       (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
                                                       (plot_id J_4))))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))) (Plot.app
                                                       (Plot.asLegal ‹Plot x_3› J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Scale.legal_pow 2 J_4) (Plot.app (Plot.app (Plot.app (legal_d J_4) (Plot.app
                                                       (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
                                                       (plot_id J_4))))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))) ‹Plot x_4›)))) (Plot.app (Scale.legal_pow 2 J_4) (Plot.app (Plot.app
                                                       (Plot.app (legal_d J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
                                                       (legal_ieval_const r_3 J_4) (plot_id J_4))))))) ‹Plot x_4›) (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
                                                       (legal_ieval_const r_3 J_4) (plot_id J_4))))))))) (Plot.app (Scale.legal_pow 2 J_4) (Plot.app (Plot.app (Plot.app (legal_d J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app
                                                       (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app
                                                       (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app
                                                       (Plot.asLegal ‹Plot x_3› J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app
  (Scale.legal_pow 2 J_4) (Plot.app (Plot.app (Plot.app (legal_d J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
    (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))) ‹Plot x_4›))

private lemma d_mid_aux {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b c d e f u v t : K)
    (h : t ≤ (u + v)/2 - f/4) (k : u ≤ (a+b)/2-e/4) (m : v ≤ (d+c)/2-e/4) :
    t ≤ (a+b+c+d-e-f)/4 := by linarith

theorem d_mid_quad :
    (X.mid Z).d (Y.mid W)^2 ≤ X.quadGap Y Z W / 4 := by
  have h := Y.d_mid_sq W (X.mid Z)
  have k := X.d_mid_sq Z W
  have m := X.d_mid_sq Z Y
  unfold quadGap
  rw [d_comm (Y.mid W), d_comm Y (X.mid Z), d_comm W (X.mid Z)] at h
  rw [d_comm X W] at k
  rw [d_comm Z Y] at m
  exact d_mid_aux _ _ _ _ _ _ _ _ _ h m k

theorem quadGap_nonneg : 0 ≤ X.quadGap Y Z W :=
  by linarith only [X.d_mid_quad Y Z W,sq_nonneg ((X.mid Z).d (Y.mid W))]

end Flag
namespace Frame.Code
variable {F : V.Frame} {X Y : V.Flag} (x : F.Code X) (y : F.Code Y)

def zfloor : F.Code X.zfloor := x.rescore _ _ _ _
@[simp] theorem val_zfloor (i) : x.zfloor.val i = (hfloor (x.val i) : ℝˢ) := rfl

theorem d_sq_bound (b : ℝˢ) (m : G.Mod b)
    (h : ∀ i, |x.val i - y.val i| ≤ b) :
    X.d Y ^ 2 ≤ G.res b ^ 2 * V.dim := by
  rw [x.d_sq y,← F.sum_mass]
  (suffices q0 : ∀ (i : NSA.Obj.El F.index), (res x i - res y i) ^ 2 * mass F i ≤ Scale.res G b ^ 2 * mass F i from (by
      set_option backward.isDefEq.respectTransparency false in
      let q3 := F.index
      have q9 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q3) (q4 : Plot q2) => have q5 := (Plot.app (@Scale.legal_sub G q1) (Plot.app (@legal_res G κ C V F X x q1) q4) :); have q6 := (Plot.app q5 (Plot.app
        (@legal_res G κ C V F Y y q1) q4) :); have q7 := (Plot.app (@Scale.legal_mul G q1) (Plot.app (@Scale.legal_pow G 2 q1) q6) :); (Plot.app q7 (Plot.app (@legal_mass G κ C V F q1) q4) :)
      have q10 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i =>
        (res x i - res y i) ^ 2 * mass F i :) q9
      have q11 := @small G κ C V F
      have q12 := @Scale.small_hFinite _ _ q11
      let q13 := @HFinset.univ q3 q12
      have q14 := @testable_sub _ (HFinset.pred q13) (@Scale.Small.testable _ _ q11)
      have q15 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q14
      have q16 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ q11)
      have q17 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval (HMeasure.count q13)) (fun i => (res x i - res y i) ^ 2 * mass F i :) q10
      have q21 := fun (q18 : Probe) (q19 : NSA.Obj.El q18.obj → NSA.Obj.El q3) (q20 : Plot q19) => Plot.app (@legal_mass G κ C V F q18) q20
      have q22 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => mass F i) q21
      have q23 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval (HMeasure.count q13)) (fun i => mass F i) q22
      have q24 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q15 q16 _ (@instSupportCount q3 q13)
      have q25 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe Scale.sum false) _ _ _ _ q17 (Sums.mul_left _ (Scale.res G b ^ 2 :) q23) True.intro q0))
  intro i
  apply mul_le_mul_of_nonneg_right _ (F.mass_nonneg i)
  rw [res_eq,res_eq]
  have p : |G.res (x.val i) - G.res (y.val i)| ≤ G.res b := by
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := Scale.res G (x.val i) - Scale.res G (y.val i)
     let q3 := |q2|
     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
     let q6 := Scale.R.val (Scale.res G (x.val i))
     let q7 := Scale.R.val (Scale.res G (y.val i))
     let q8 := |Scale.R.val q2|
     let q9 := Scale.R.val (Scale.res G b)
     let q10 := Tropic.Op.sub q5 q8 q9
     let q11 : (Tropic.Basis q5) := { base := 41, env := Tropic.fork q5 10 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6 - q7) fun h => q7) (Tropic.fork q5 2 (fun h => q6) (Tropic.fork q5 3 (fun h => Tropic.Op.sub q5 q8
                                        (q6 - q7)) fun h => q8))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => q10) (Tropic.fork q5 6 (fun h => q9) fun h => x.val i - y.val i)) (Tropic.fork q5 8 (fun h => y.val i) (Tropic.fork q5 9
                                        (fun h => x.val i) fun h => Tropic.Op.sub q5 |x.val i - y.val i| (x.val i - y.val i))))) (Tropic.fork q5 16 (Tropic.fork q5 13 (Tropic.fork q5 11 (fun h => |x.val i - y.val i|) (Tropic.fork q5 12
       (fun h => Tropic.Op.sub q5 |x.val i - y.val i| b) fun h => b)) (Tropic.fork q5 14 (fun h => x.val i - q6) (Tropic.fork q5 15 (fun h => y.val i - q7) fun h => b - q9))) (Tropic.fork q5 19 (Tropic.fork q5 17 (fun h => Tropic.Op.neg q5
       (q6 - q7)) (Tropic.fork q5 18 (fun h => Tropic.Step.zero q5) fun h => Tropic.Op.sub q5 q8 (Tropic.Op.neg q5 (q6 - q7)))) (Tropic.fork q5 20 (fun h => Tropic.Op.neg q5 (x.val i - y.val i)) (Tropic.fork q5 21 (fun h =>
       Tropic.Op.sub q5 |x.val i - y.val i| (Tropic.Op.neg q5 (x.val i - y.val i))) fun h => Tropic.Step.one q5)))) }
     have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q11 0 (q6 - q7) 41 rfl rfl) _ _ (Tropic.spot_intro q5 q11 1 q7 41 rfl rfl) _ _ (Tropic.spot_intro q5 q11 2 q6 41 rfl rfl) (Tropic.Op.subRow q5 q6 q7)
     have q13 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q5 q11 3 _ 41 rfl rfl) _ _ (Tropic.spot_intro q5 q11 0 (q6 - q7) 41 rfl rfl) _ _ (Tropic.spot_intro q5 q11 4 q8 41 rfl rfl) (@Tropic.Op.subRow q5 q8 _)
     have q14 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q12) _ q13
     have q15 := Tropic.spot_intro q5 q11 7 (x.val i - y.val i) 41 rfl rfl
     have q16 := Tropic.Lin.radd _ _ _ _ q15 _ _ (Tropic.spot_intro q5 q11 8 (y.val i) 41 rfl rfl) _ _ (Tropic.spot_intro q5 q11 9 (x.val i) 41 rfl rfl) (Tropic.Op.subRow q5 (x.val i) (y.val i))
     have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q11 _ (@Tropic.Lin.radd q5 q11 q10 _ (@Tropic.spot_intro q5 q11 5 q10 41 rfl rfl) q9 _ (@Tropic.spot_intro q5 q11 6 q9 41 rfl rfl) q8 _
       (Tropic.spot_intro q5 q11 4 q8 41 rfl rfl) (@Tropic.Op.subRow q5 q8 q9))) _ q16
     have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q11 _ (@Tropic.Lin.radd q5 q11 _ _ (@Tropic.spot_intro q5 q11 10 _ 41 rfl rfl) _ _ q15 _ _ (@Tropic.spot_intro q5 q11 11 _ 41 rfl rfl) (@Tropic.Op.subRow q5 _ _))) _
       (@Tropic.Lin.radd q5 q11 _ _ (@Tropic.spot_intro q5 q11 12 _ 41 rfl rfl) b _ (@Tropic.spot_intro q5 q11 13 b 41 rfl rfl) _ _ (@Tropic.spot_intro q5 q11 11 _ 41 rfl rfl) (@Tropic.Op.subRow q5 _ b))
     have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q11 _ (@Tropic.Lin.radd q5 q11 _ _ (@Tropic.spot_intro q5 q11 14 _ 41 rfl rfl) q6 _ (Tropic.spot_intro q5 q11 2 q6 41 rfl rfl) _ _ (Tropic.spot_intro q5 q11 9
       (x.val i) 41 rfl rfl) (@Tropic.Op.subRow q5 _ q6))) _ (@Tropic.Lin.rzPlus q5 q11 _ (@Tropic.Lin.radd q5 q11 _ _ (@Tropic.spot_intro q5 q11 15 _ 41 rfl rfl) q7 _ (Tropic.spot_intro q5 q11 1 q7 41 rfl rfl) _ _
       (Tropic.spot_intro q5 q11 8 (y.val i) 41 rfl rfl) (@Tropic.Op.subRow q5 _ q7)) _ (@Tropic.Lin.radd q5 q11 _ _ (@Tropic.spot_intro q5 q11 16 _ 41 rfl rfl) q9 _ (@Tropic.spot_intro q5 q11 6 q9 41 rfl rfl) b _
       (@Tropic.spot_intro q5 q11 13 b 41 rfl rfl) (@Tropic.Op.subRow q5 b q9)))
     have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q14 _ q17) _ (Tropic.Lin.rzPlus _ _ _ q18 _ q19)
     have q22 := Tropic.Lin.rzPlus _ _ _ q12 _ (@Tropic.Lin.rzNeg q5 q11 _ (@Tropic.Lin.radd q5 q11 _ _ (@Tropic.spot_intro q5 q11 17 _ 41 rfl rfl) _ _ (Tropic.spot_intro q5 q11 0 (q6 - q7) 41 rfl rfl) _ _
       (@Tropic.spot_intro q5 q11 18 _ 41 rfl rfl) (@Tropic.Op.negRow q5 _)))
     have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q11 _ (@Tropic.Lin.radd q5 q11 q10 _ (Tropic.spot_intro q5 q11 5 q10 41 rfl rfl) q9 _ (@Tropic.spot_intro q5 q11 6 q9 41 rfl rfl) q8 _ (Tropic.spot_intro q5 q11 4 q8 41 rfl rfl)
       (@Tropic.Op.subRow q5 q8 q9))) _ (@Tropic.Lin.rzNeg q5 q11 _ q16)
     have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q11 _ _ (@Tropic.spot_intro q5 q11 19 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q5 q11 17 _ 41 rfl rfl) q8 _ (Tropic.spot_intro q5 q11 4 q8 41 rfl rfl)
       (@Tropic.Op.subRow q5 q8 _)) _ q23
     have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q11 _ (@Tropic.Lin.radd q5 q11 _ _ (@Tropic.spot_intro q5 q11 21 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q5 q11 20 _ 41 rfl rfl) _ _ (@Tropic.spot_intro q5 q11 11 _ 41 rfl rfl)
       (@Tropic.Op.subRow q5 _ _))) _ (@Tropic.Lin.radd q5 q11 _ _ (@Tropic.spot_intro q5 q11 12 _ 41 rfl rfl) b _ (@Tropic.spot_intro q5 q11 13 b 41 rfl rfl) _ _ (@Tropic.spot_intro q5 q11 11 _ 41 rfl rfl) (@Tropic.Op.subRow q5 _ b))
     have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q11 _ _ (@Tropic.spot_intro q5 q11 20 _ 41 rfl rfl) _ _ q15 _ _ (@Tropic.spot_intro q5 q11 18 _ 41 rfl rfl) (@Tropic.Op.negRow q5 _)) _ q25
     have q27 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q11 16 (b - q9) 41 rfl rfl) _ _ (Tropic.spot_intro q5 q11 6 q9 41 rfl rfl) _ _ (Tropic.spot_intro q5 q11 13 b 41 rfl rfl) (Tropic.Op.subRow q5 b q9)
     have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q11 _ (@Tropic.Lin.radd q5 q11 _ _ (@Tropic.spot_intro q5 q11 15 _ 41 rfl rfl) q7 _ (Tropic.spot_intro q5 q11 1 q7 41 rfl rfl) _ _ (Tropic.spot_intro q5 q11 8
       (y.val i) 41 rfl rfl) (@Tropic.Op.subRow q5 _ q7))) _ q27
     have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q11 _ _ (@Tropic.spot_intro q5 q11 14 _ 41 rfl rfl) q6 _ (Tropic.spot_intro q5 q11 2 q6 41 rfl rfl) _ _ (Tropic.spot_intro q5 q11 9 (x.val i) 41 rfl rfl)
       (@Tropic.Op.subRow q5 _ q6)) _ q28
     have q30 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q22 _ q24) _ (Tropic.Lin.rzPlus _ _ _ q26 _ q29)
     have q31 := Tropic.spot_intro q5 q11 19 (Tropic.Op.sub q5 q8 (Tropic.Op.neg q5 (q6 - q7))) 41 rfl rfl
     have q33 := Tropic.Lin.ofGood _ _ true q10 false _ _ (@Tropic.spot_intro q5 q11 21 _ 41 rfl rfl) (@Tropic.Op.maxY q5 _ _)
     have q36 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 |x.val i - y.val i| b)) (Tropic.Op.leSub q5 (|x.val i - y.val i|) b) (h i)
     have q37 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (@Tropic.spot_intro q5 q11 12 _ 41 rfl rfl) q36
     have q39 := Tropic.spot_intro q5 q11 22 (Tropic.Step.one q5) 41 rfl rfl
     let q41 := Scale.R.val q3
     have q55 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) (Tropic.Step.one q5) (y.val i - q7)) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) (@mod G κ C V F Y y i))
     have q80 := Tropic.Lin.ofGood _ _ true q10 false _ _ (@Tropic.spot_intro q5 q11 10 _ 41 rfl rfl) (@Tropic.Op.maxX q5 _ _)
     have q95 := fun (q1 : ¬q3 ≤ Scale.res G b) => have q44 := (fun (q40 : Tropic.Good q5 false false q10) => have q42 := (@Iff.mpr (q41 ≤ q9) (Tropic.Good q5 true true q10) (Tropic.Op.leSub q5 q8 q9) (Tropic.Step.of_zero _ _ true q40) :);
       (q1 (Iff.mpr (@RTrop.le G q3 (Scale.res G b)) q42) :) :); have q51 := (fun (q47 : q41 = q9) => have q48 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q8 q9) q47) :); have q49 := (@Iff.mpr (q41 ≤ q9)
       (Tropic.Good q5 true true q10) (Tropic.Op.leSub q5 q8 q9) q48 :); (q1 (Iff.mpr (@RTrop.le G q3 (Scale.res G b)) q49) :) :); have q52 := (Tropic.Op.impApp _ _ (@Scale.R.gap G q3 (Scale.res G b)) (Iff.mpr (@Iff.refl _) q51) :);
       have q54 := (fun (q46 : ¬Tropic.Cmp q5 (Scale.v G) (Tropic.Step.one q5) q10) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 (q41 - q9)) (@Iff.refl _) q52 (@Iff.mpr _ _ (@Iff.refl _) q46) :); have q56 := (Tropic.Mag.weak _ _ _ _ _ _ q39 _ _
       (Tropic.spot_intro q5 q11 5 q10 41 rfl rfl) (Classical.byContradiction q54) (Tropic.Step.cmp_z _ _ _ _ q55) (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q59 := (fun (q38 : Tropic.Promo q5 true q10 (x.val i - q6)) =>
       have q45 := (Tropic.Step.cmp_link _ (Tropic.Step.two q5) _ _ (@Tropic.Step.promo_cmp q5 q10 _ _ q38) q44 :); have q57 := (Tropic.Mag.plus _ _ _ _ q56 _ (@Tropic.Mag.weak q5 q11 _ _ q10 _
       (Tropic.spot_intro q5 q11 5 q10 41 rfl rfl) _ _ (@Tropic.spot_intro q5 q11 14 _ 41 rfl rfl) (@Tropic.Step.promo_cmp q5 q10 _ _ q38) q44 (@Tropic.Mag.twoMark q5 _)) :); have q58 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (@Tropic.spot_intro q5 q11 14 _ 41 rfl rfl) _ _ q39 (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) (@mod G κ C V F X x i))) q45 _ q57 (@Tropic.checked q5 q11 _ 41 rfl rfl) :);
       (Tropic.Mag.finish _ _ q58 :) :); have q60 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q5 q11 14 _ 41 rfl rfl) q59 :); have q61 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 12))) q37
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 14))) q60 :); have q64 := (fun (q62 : Tropic.Promo q5 false q10 (y.val i - q7)) => have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 q11 15 _ 41 rfl rfl) _ _ q39 q55
       (@Tropic.Step.cmp_link q5 _ q10 _ (@Tropic.Step.promo_cmp q5 q10 _ _ q62) q44) _ (@Tropic.Mag.plus q5 q11 _ _ q56 _ (@Tropic.Mag.weak q5 q11 _ _ q10 _ (Tropic.spot_intro q5 q11 5 q10 41 rfl rfl) _ _
       (@Tropic.spot_intro q5 q11 15 _ 41 rfl rfl) (@Tropic.Step.promo_cmp q5 q10 _ _ q62) q44 (@Tropic.Mag.twoMark q5 _))) (@Tropic.checked q5 q11 _ 41 rfl rfl) :); (Tropic.Mag.finish _ _ q63 :) :);
       have q65 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q5 q11 15 _ 41 rfl rfl) q64 :); have q69 := (fun (q66 : Tropic.Promo q5 true q10 (b - q9)) => have q67 := (Tropic.Step.cmp_link _ (Tropic.Step.two q5) _ _
       (Tropic.Step.promo_cmp _ _ _ _ q66) q44 :); have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q11 16 (b - q9) 41 rfl rfl) _ _ q39 (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G b) m)) q67 _
       (@Tropic.Mag.plus q5 q11 _ _ q56 _ (@Tropic.Mag.weak q5 q11 _ _ q10 _ (Tropic.spot_intro q5 q11 5 q10 41 rfl rfl) _ _ (Tropic.spot_intro q5 q11 16 (b - q9) 41 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q66) q44
       (@Tropic.Mag.twoMark q5 _))) (@Tropic.checked q5 q11 _ 41 rfl rfl) :); (Tropic.Mag.finish _ _ q68 :) :); have q70 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q11 16 (b - q9) 41 rfl rfl) q69 :);
       have q71 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 41 15)) q65 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 16))) q70 :); have q75 := (fun (q73 : Tropic.Good q5 true true q10) => q1 (@Iff.mpr _ _ (@RTrop.le G q3
       (Scale.res G b)) (@Iff.mpr _ _ (Tropic.Op.leSub q5 q8 q9) q73)) :); have q77 := (fun (q21 : ¬Tropic.Good q5 false false (Tropic.Op.sub q5 q8 (q6 - q7))) => have q32 := (Tropic.Step.of_zero _ (Tropic.Op.sub q5 q8 (Tropic.Op.neg q5
       (q6 - q7))) true (@Tropic.Op.maxComp q5 _ _ q21) :); have q34 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 19))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q31 q32) (Tropic.Pack.spot (Nat.pow 41 21)) q33 :);
       have q35 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q30) _ q34 :); have q72 := (Tropic.Lin.plus _ _ _ _ _ q35 _ (Tropic.Lin.plus _ _ _ _ _ q61 _ q71) :); (Tropic.Lin.finish q5 q11 true q10 true (Tropic.Pack.spot
       (Nat.pow 41 5)) (Tropic.spot_intro q5 q11 5 q10 41 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 0))
       (Tropic.Pack.spot (Nat.pow 41 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 17)) (Tropic.Pack.spot (Nat.pow 41 0))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 41 18)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 19)) (Tropic.Pack.spot (Nat.pow 41 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 4))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 5)) (Tropic.Pack.spot (Nat.pow 41 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 4))))) (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 7)) (Tropic.Pack.spot (Nat.pow 41 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 9)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 41 20)) (Tropic.Pack.spot (Nat.pow 41 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 18)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 21))
       (Tropic.Pack.spot (Nat.pow 41 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 12)) (Tropic.Pack.spot (Nat.pow 41 13))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 41 11)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 14)) (Tropic.Pack.spot (Nat.pow 41 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 9))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 15)) (Tropic.Pack.spot (Nat.pow 41 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 8))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 41 16)) (Tropic.Pack.spot (Nat.pow 41 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 13)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 19))) (Tropic.Pack.spot
       (Nat.pow 41 21)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 14)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 15))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 16)))))) q72 0 (@Tropic.checked q5 q11 _ 41 rfl rfl) q75 :) :); have q78 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q77) :);
       have q79 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _ (@Tropic.spot_intro q5 q11 3 _ 41 rfl rfl) q78 :); have q81 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 3))) q79 (Tropic.Pack.spot
       (Nat.pow 41 10)) q80 :); have q82 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q20) _ q81 :); have q85 := (fun (q83 : Tropic.Promo q5 false q10 (x.val i - q6)) => have q84 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (@Tropic.spot_intro q5 q11 14 _ 41 rfl rfl) _ _ q39 (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) (@mod G κ C V F X x i))) (@Tropic.Step.cmp_link q5 _ q10 _ (@Tropic.Step.promo_cmp q5 q10 _ _ q83) q44) _
       (@Tropic.Mag.plus q5 q11 _ _ q56 _ (@Tropic.Mag.weak q5 q11 _ _ q10 _ (Tropic.spot_intro q5 q11 5 q10 41 rfl rfl) _ _ (@Tropic.spot_intro q5 q11 14 _ 41 rfl rfl) (@Tropic.Step.promo_cmp q5 q10 _ _ q83) q44
       (@Tropic.Mag.twoMark q5 _))) (@Tropic.checked q5 q11 _ 41 rfl rfl) :); (Tropic.Mag.finish _ _ q84 :) :); have q86 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q5 q11 14 _ 41 rfl rfl) q85 :);
       have q87 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 12))) q37 (Tropic.Pack.spot (Nat.pow 41 14)) q86 :); have q90 := (fun (q88 : Tropic.Promo q5 true q10 (y.val i - q7)) =>
       have q89 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 q11 15 _ 41 rfl rfl) _ _ q39 q55 (@Tropic.Step.cmp_link q5 _ q10 _ (@Tropic.Step.promo_cmp q5 q10 _ _ q88) q44) _ (@Tropic.Mag.plus q5 q11 _ _ q56 _
       (@Tropic.Mag.weak q5 q11 _ _ q10 _ (Tropic.spot_intro q5 q11 5 q10 41 rfl rfl) _ _ (@Tropic.spot_intro q5 q11 15 _ 41 rfl rfl) (@Tropic.Step.promo_cmp q5 q10 _ _ q88) q44 (@Tropic.Mag.twoMark q5 _)))
       (@Tropic.checked q5 q11 _ 41 rfl rfl) :); (Tropic.Mag.finish _ _ q89 :) :); have q91 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q5 q11 15 _ 41 rfl rfl) q90 :); have q92 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 41 15))) q91 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 16))) q70 :); have q93 := (Tropic.Lin.plus _ _ _ _ _ q82 _ (Tropic.Lin.plus _ _ _ _ _ q87 _ q92) :);
       (Tropic.Lin.finish q5 q11 true q10 true (Tropic.Pack.spot (Nat.pow 41 5)) (@Tropic.spot_intro _ _ 5 _ 41 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 0)) (Tropic.Pack.spot (Nat.pow 41 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 3))
          (Tropic.Pack.spot (Nat.pow 41 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 5)) (Tropic.Pack.spot (Nat.pow 41 6)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 7)) (Tropic.Pack.spot (Nat.pow 41 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 9))))))
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 10)) (Tropic.Pack.spot (Nat.pow 41 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 11)))))
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 12)) (Tropic.Pack.spot (Nat.pow 41 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 14)) (Tropic.Pack.spot (Nat.pow 41 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 41 15)) (Tropic.Pack.spot (Nat.pow 41 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 16)) (Tropic.Pack.spot (Nat.pow 41 6))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 41 13)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 3))) (Tropic.Pack.spot (Nat.pow 41 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 41 12))) (Tropic.Pack.spot (Nat.pow 41 14))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 16)))))) q93 0
          (@Tropic.checked q5 q11 _ 41 rfl rfl) q75 :)
     exact Classical.byContradiction q95)
  exact sq_le_sq.mpr (p.trans (le_abs_self _))

end Frame.Code

theorem Flag.zfloor_bound (X : V.Flag) :
    X.zfloor.d X ^ 2 ≤ V.dim := by
  obtain ⟨F,x,_⟩ := X.ordered_frame
  have h (i) : |x.zfloor.val i - x.val i| ≤ 1 := by
    rw [x.val_zfloor]
    generalize x.val i = t; (suffices q0 : ∀ (x11 : ℝ), @LE.le ℝ _ (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ (Int.cast ⌊x11⌋ - x11)) 1 from (by
                                set_option backward.isDefEq.respectTransparency false in
                                let q4 := hintCast (hfloor t) - t
                                have q5 := @internal_abs ℝ Real.linearOrder Real.instAddGroup q4
                                have q13 := fun (q6 : ShelfModel.Stage) => have q11 := (fun (q7 : ShelfModel.Sample → ℝ) (q8 : NSA.Rep q6 q4 q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q4 _ q7
                                  (@Transfer.Prog.models_empty q6) q8 :); have q10 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ (fixed ℝ) _ q9 (@Transfer.tr_std q6 Type ℝ) :); (Transfer.doneBase q6 _ q10 :) :);
                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 Type ℝ) q11 :)
                                have q14 := @instSubHy._proof_1 ℝ Real.instSub (hintCast (hfloor t)) t
                                have q30 := fun (q1 : ShelfModel.Stage) => have q28 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : NSA.Rep q1 t q2) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ t _ q2
                                  (@Transfer.Prog.models_empty q1) q3 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (hfloor._proof_1 t) _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hfloor t) _ (fun i =>
                                  ⌊q2 i⌋) (@Transfer.Prog.models_empty q1) q16 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast (hfloor t)) _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ =>
                                  ℝ) (fixed ℝ) _ (hintCast (hfloor t)) _ (fun i => Int.cast ⌊q2 i⌋) (@Transfer.Prog.models_empty q1) q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ t _ q2 q19 q3 :);
                                  have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q4 _ (fun i => Int.cast ⌊q2 i⌋ - q2 i) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q14 _ q20) :);
                                  have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q13) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (|q4|) _ (fun i => |Int.cast ⌊q2 i⌋ - q2 i|)
                                  (@Transfer.Prog.models_empty q1) (Transfer.rep_rewrite _ _ _ q5 _ _ q22) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) q23 (@Transfer.tr_std q1 ℝ 1) :);
                                  have q25 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q24 :); have q27 := (Transfer.finish _ _ q25 (fun (q26 : ShelfModel.Sample) => q0 (q2 q26)) :); (Transfer.doneBase q1 _ q27 :) :);
                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q28 :)
                                exact Transfer.doneClose _ _ q30); clear t; intro t)
    rw [abs_le]
    constructor <;> linarith only [Int.floor_le t,Int.lt_floor_add_one t]
  simpa using x.zfloor.d_sq_bound x 1 G.mod_one h

end OAI.NumberTheory.RankCircuits.HX.Obj
