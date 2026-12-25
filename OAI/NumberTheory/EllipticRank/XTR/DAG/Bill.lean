-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.RankCircuits.Tally.NSA
public import OAI.NumberTheory.EllipticRank.XTR.DAG.Tight
public import OAI.NumberTheory.EllipticRank.XTR.DAG.Step

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096
variable {G H D : Scale} {κ : HX.Sig G} {C : HX G κ} {κ₂ : HX.Sig H} {E : HX H κ₂}
variable {V : E.Obj} {O : C.Obj} (v : Vertical D V O)

open Tally

private theorem delta {I : NSA.Obj} [H.Small I] (i : I) (x : H.R)
    [DecidableEq I] : Scale.sum (fun j => if j = i then x else 0) = x := by
  have h := H.small_hFinite I
  have e := Scale.sum_approx (f := fun j => if j = i then x else 0)
    (g := fun j => if j = i then x.val else 0) (by (set_option backward.isDefEq.respectTransparency false in
                                                    rename_i qi1
                                                    have q6 := NSA.instAllLegalEl (GermKit.U.standard (Type _))
                                                    exact fun (q1 : Probe) => have q11 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El I) (q5 : Plot q4) => have q7 := (Plot.app
                                                      (legal_internal_eq q2) (@legal_auto _ _ _ q6 I q2) :); have q8 := (Plot.app (Plot.app q7 q5) (@legal_auto _ _ _ (NSA.instAllLegalEl I) i q2) :); have q9 := (@legal_auto _ _ _
                                                      (NSA.instAllLegalEl (fixed ℝ)) (Scale.R.val x) q2 :); have q10 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℝ)) 0 q2 :); (plot_ite q8 q9 q10 :) :);
                                                      (@plot_fun q1 (fun i => NSA.Obj.El I) (fun i x => NSA.Obj.El (fixed ℝ)) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn I) (fun i x =>
                                                         instLawElInternalSpaceDyn (fixed ℝ)) (fun i_1 j => if j = i then Scale.R.val x else 0) q11 :)))
    (fun j => by split <;> (first
                            | (set_option backward.isDefEq.respectTransparency false in
                               have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                               let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                               have q4 := Tropic.Op.subRow q3 (Scale.R.val x) (Scale.R.val x)
                               have q5 := Tropic.spot_intro q3 ({ base := 5, env := Tropic.fork q3 0 (fun h => Scale.R.val x - Scale.R.val x) fun h => Scale.R.val x }) 0 (Scale.R.val x - Scale.R.val x) 5 rfl rfl
                               have q6 := Tropic.spot_intro q3 ({ base := 5, env := Tropic.fork q3 0 (fun h => Scale.R.val x - Scale.R.val x) fun h => Scale.R.val x }) 1 (Scale.R.val x) 5 rfl rfl
                               have q7 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q6 q4)
                               have q8 := Tropic.Lin.ofZero _ _ false (Scale.R.val x - Scale.R.val x) _ q7
                               let q10 := Tropic.Step.one q3
                               have q14 := fun (q12 : Tropic.Good q3 false false q10) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q12)
                               have q17 := fun (q1 : ¬AlmostEq (Scale.v H) (Scale.R.val x) (Scale.R.val x)) => have q11 := (fun (q9 : ¬Tropic.Cmp q3 (Scale.v H) q10 (Scale.R.val x - Scale.R.val x)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q9) :);
                                 have q15 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q11) q14 :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 0 _ 5 rfl rfl) _ q8 0 (@Tropic.checked q3 _ _ 5 rfl rfl) q15 :)
                               exact Classical.byContradiction q17)
                            | (set_option backward.isDefEq.respectTransparency false in
                               have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                               let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                               have q4 := Tropic.Op.subRow q3 (Tropic.Step.zero q3) (Tropic.Step.zero q3)
                               have q5 := Tropic.spot_intro q3 (@Tropic.Basis.mk q3 (nat_lit 5) (@Tropic.fork q3 (nat_lit 0) (fun (x13 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ 0
                                 (@Scale.R.val H 0)) (fun h => Tropic.Step.zero q3))) 0 (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ 0 (@Scale.R.val H 0)) 5 rfl rfl
                               have q6 := Tropic.spot_intro q3 (@Tropic.Basis.mk q3 (nat_lit 5) (@Tropic.fork q3 (nat_lit 0) (fun (x13 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ 0
                                 (@Scale.R.val H 0)) (fun h => Tropic.Step.zero q3))) 1 (Tropic.Step.zero q3) 5 rfl rfl
                               have q7 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q6 q4)
                               have q8 := Tropic.Lin.ofZero _ _ false (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ 0 (@Scale.R.val H 0)) _ q7
                               let q10 := Tropic.Step.one q3
                               have q14 := fun (q12 : Tropic.Good q3 false false q10) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q12)
                               have q17 := fun (q1 : @Not (@AlmostEq (NSA.Obj.El (fixed ℝ)) _ _ (Scale.v H) 0 (@Scale.R.val H 0))) => have q11 := (fun (q9 : @Not (@Tropic.Cmp q3 (Scale.v H) q10 (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El
                                 (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ 0 (@Scale.R.val H 0)))) => q1 (@Iff.mpr _ _ (@Iff.refl _) q9) :); have q15 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q11) q14 :);
                                 (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 0 _ 5 rfl rfl) _ q8 0 (@Tropic.checked q3 _ _ 5 rfl rfl) q15 :)
                               exact Classical.byContradiction q17)))
  have l : hsum (fun j => if j = i then x.val else 0) = x.val := by
    generalize x.val = a
    -- decidable instance
    (suffices q0 : ∀ {x10 : Type u_1}, ∀ (x11 : Finite x10), ∀ (x12 : x10), ∀ (x13 : ℝ), @Eq ℝ (@FMeasure.eval x10 (@FMeasure.count x10 (@Finset.univ x10 (@Fintype.ofFinite x10 (HFinset.univ._proof_1 ⟨⟨PUnit.unit, x10⟩, x11⟩)))) (fun
       (j : x10) => @ite ℝ (j = x12) (Classical.propDecidable (j = x12)) x13 0)) x13 from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        let q12 := HMeasure.count (HFinset.univ I)
        let q13 := opackOn (HFinset.pred (HMeasure.supp q12)) fun j => if j = i then a else 0
        have q48 := fun (q1 : ShelfModel.Stage) => have q46 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q4 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
          (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q45 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q43 := (fun (q7 : Reidx q5.stage)
          (q8 : (i : ShelfModel.Sample) → q2 (q5.run (q7.run i))) (q9 : Rep q7.stage i q8) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q5.run (q7.run i)))
          (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q5) q7) :); have q16 := (@Transfer.Prog.models_assumeProof q7.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => Finite ρ.2) _ (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) h (fun i => ⟨PUnit.unit, q2 (q5.run (q7.run i))⟩) (fun (q15 : ShelfModel.Sample) => q6 (q7.run q15)) q14 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _
          (@HFinset.univ._proof_2 _ h) _ q16 :); have q18 := (@Transfer.Prog.models_push q7.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ => Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard
          (Type u_1)) Transfer.Prog.empty I) (HFinset.univ I) (fun i => ⟨PUnit.unit, q2 (q5.run (q7.run i))⟩) (fun (x25 : ShelfModel.Sample) => @Finset.univ (q2 (q5.run (q7.run x25))) (Fintype.ofFinite (q2 (q5.run
          (q7.run x25))))) q14 q17 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.count._proof_1 I (HFinset.univ I)) _ q18 :); have q20 := (@Transfer.Prog.models_push q7.stage ((_ : PUnit.{1}) × Type u_1) (fun ρ =>
          FMeasure ρ.2) (HMeasure I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) q12 (fun i => ⟨PUnit.unit, q2 (q5.run (q7.run i))⟩) (fun (x27 : ShelfModel.Sample) =>
          @FMeasure.count (q2 (q5.run (q7.run x27))) (@Finset.univ (q2 (q5.run (q7.run x27))) (Fintype.ofFinite (q2 (q5.run (q7.run x27)))))) q14 q19 :); have q41 := (fun (q10 : ShelfModel.Sample → ℝ) (q11 : Rep q7.stage a q10) =>
          have q33 := (fun (q21 : NSA.Obj.El I) (q22 : Reidx q7.stage) (q23 : (i : ShelfModel.Sample) → q2 (q5.run (q7.run (q22.run i)))) (q24 : Rep q22.stage q21 q23) => have q25 := (@ite_internal (fixed ℝ) (q21 = i) (qi1 q21 i) a 0 :);
          have q26 := (@icond._proof_1 (fixed ℝ) (truthData (q21 = i)) a 0 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) (@Transfer.Prog.models_empty q22.stage)
          (@Transfer.tr_std q22.stage Type ℝ) :); have q28 := (Transfer.tr_eq _ _ _ _ _ _ q24 (Rep.reidx q9 q22) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (truthData (q21 = i)) _ (fun i => q23 i = q8
          (q22.run i)) q27 (Transfer.rep_truthData _ _ q28) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) (fixed ℝ) _ a _ (fun i => q10 (q22.run i)) q29 (Rep.reidx q11 q22) :); have q31 := (Transfer.Prog.models_push _
          (fun ρ => ρ.1.1.2) (fixed ℝ) _ 0 _ (fun i => 0) q30 (@Transfer.tr_std q22.stage ℝ 0) :); (Transfer.rep_rewrite _ _ _ q25 _ _ (Transfer.Prog.rep_read _ _ _ _ _ q26 _ q31) :) :); have q34 := (opackOn_rep _ _ (fun j =>
          if j = i then a else 0) _ _ (fun (x31 : ShelfModel.Sample) => fun (j : q2 (q5.run (q7.run x31))) => @ite ℝ (j = q8 x31) (Classical.propDecidable (j = q8 x31)) (q10 x31) 0) (Rep.reidx (Rep.reidx q3 q5) q7)
          (@Transfer.tr_std q7.stage Type ℝ) q33 (HFinset.pred (HMeasure.supp q12)) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr I (fixed ℝ)) _ q13 _ (fun (x31 : ShelfModel.Sample) => fun (j : q2 (q5.run
          (q7.run x31))) => @ite ℝ (j = q8 x31) (Classical.propDecidable (j = q8 x31)) (q10 x31) 0) q20 q34 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.eval._proof_1 I q12 q13) _ q35 :); have q37 := (Transfer.tr_eq _ _
          (hsum fun j => if j = i then a else 0) _ _ _ q36 q11 :); have q39 := (fun (q38 : ShelfModel.Sample) => q0 (q6 (q7.run q38)) (q8 q38) (q10 q38) :); (Transfer.doneBase q7.stage _ (Transfer.finish _ _ q37 q39) :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage Type ℝ) q41 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q5) q43 :) :); (Transfer.dischargeProof _ _ _ h _ q4 q45 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q46 :)
        exact Transfer.doneClose _ _ q48); rename_i qc1 qc0; clear I qc1 i qc0 h e a; intro I h i a)
    classical
    let := Fintype.ofFinite I
    simp
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := Scale.sum fun j => if j = i then x else 0
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Scale.R.val q2
   let q7 := Tropic.Op.sub q5 q6 (Scale.R.val x)
   have q8 := Tropic.Op.subRow q5 (hsum fun j => if j = i then Scale.R.val x else 0) q6
   have q9 := Tropic.spot_intro q5 ({ base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h_1 => (hsum fun j => if j = i then Scale.R.val x else 0) - q6) (Tropic.fork q5 1 (fun h => Tropic.Step.one q5) fun h => q7)) (Tropic.fork q5 4
     (Tropic.fork q5 3 (fun h => Scale.R.val x) fun h => q6) (Tropic.fork q5 5 (fun h_1 => hsum fun j => if j = i then Scale.R.val x else 0) fun h_1 => Tropic.Op.sub q5 (hsum fun j => if j = i then Scale.R.val x else 0)
     (Scale.R.val x))) }) 0 ((hsum fun j => if j = i then Scale.R.val x else 0) - q6) 13 rfl rfl
   have q10 := Tropic.spot_intro q5 ({ base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h_1 => (hsum fun j => if j = i then Scale.R.val x else 0) - q6) (Tropic.fork q5 1 (fun h => Tropic.Step.one q5) fun h => q7))
                                         (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => Scale.R.val x) fun h => q6) (Tropic.fork q5 5 (fun h_1 => hsum fun j => if j = i then Scale.R.val x else 0) fun h_1 => Tropic.Op.sub q5 (hsum fun j =>
     if j = i then Scale.R.val x else 0) (Scale.R.val x))) }) 4 q6 13 rfl rfl
   have q11 := Tropic.spot_intro q5 ({ base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h_1 => (hsum fun j => if j = i then Scale.R.val x else 0) - q6) (Tropic.fork q5 1 (fun h => Tropic.Step.one q5) fun h => q7))
                                         (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => Scale.R.val x) fun h => q6) (Tropic.fork q5 5 (fun h_1 => hsum fun j => if j = i then Scale.R.val x else 0) fun h_1 => Tropic.Op.sub q5 (hsum fun j =>
     if j = i then Scale.R.val x else 0) (Scale.R.val x))) }) 5 (hsum fun j => if j = i then Scale.R.val x else 0) 13 rfl rfl
   have q12 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 6 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 3 _ 13 rfl rfl) _ _ q11 (@Tropic.Op.subRow q5 _ _))
   have q13 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q9 _ _ q10 _ _ q11 q8) _ q12
   have q14 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 _ q7 _ (@Tropic.spot_intro q5 _ 2 q7 13 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 3 _ 13 rfl rfl) q6 _ (@Tropic.spot_intro q5 _ 4 q6 13 rfl rfl) (@Tropic.Op.subRow q5 q6 _)) _ q13
   have q15 := Tropic.spot_intro q5 ({ base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h_1 => (hsum fun j => if j = i then Scale.R.val x else 0) - q6) (Tropic.fork q5 1 (fun h => Tropic.Step.one q5) fun h => q7))
                                         (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => Scale.R.val x) fun h => q6) (Tropic.fork q5 5 (fun h_1 => hsum fun j => if j = i then Scale.R.val x else 0) fun h_1 => Tropic.Op.sub q5 (hsum fun j =>
     if j = i then Scale.R.val x else 0) (Scale.R.val x))) }) 6 (Tropic.Op.sub q5 (hsum fun j => if j = i then Scale.R.val x else 0) (Scale.R.val x)) 13 rfl rfl
   have q16 := Tropic.Op.eqSub q5 (hsum fun j => if j = i then Scale.R.val x else 0) (Scale.R.val x)
   have q17 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 (hsum fun j => if j = i then Scale.R.val x else 0) (Scale.R.val x))) q16 l
   have q32 := Tropic.spot_intro q5 ({ base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h_1 => (hsum fun j => if j = i then Scale.R.val x else 0) - q6) (Tropic.fork q5 1 (fun h => Tropic.Step.one q5) fun h => q7))
                                         (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => Scale.R.val x) fun h => q6) (Tropic.fork q5 5 (fun h_1 => hsum fun j => if j = i then Scale.R.val x else 0) fun h_1 => Tropic.Op.sub q5 (hsum fun j =>
     if j = i then Scale.R.val x else 0) (Scale.R.val x))) }) 1 (Tropic.Step.one q5) 13 rfl rfl
   have q33 := Tropic.spot_intro q5 ({ base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h_1 => (hsum fun j => if j = i then Scale.R.val x else 0) - q6) (Tropic.fork q5 1 (fun h => Tropic.Step.one q5) fun h => q7))
                                         (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => Scale.R.val x) fun h => q6) (Tropic.fork q5 5 (fun h_1 => hsum fun j => if j = i then Scale.R.val x else 0) fun h_1 => Tropic.Op.sub q5 (hsum fun j =>
     if j = i then Scale.R.val x else 0) (Scale.R.val x))) }) 2 q7 13 rfl rfl
   have q34 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v H) (Tropic.Step.one q5) ((hsum fun j => if j = i then Scale.R.val x else 0) - q6)) (@Iff.refl _) e
   have q37 := Tropic.checked q5 ({ base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h_1 => (hsum fun j => if j = i then Scale.R.val x else 0) - q6) (Tropic.fork q5 1 (fun h => Tropic.Step.one q5) fun h => q7)) (Tropic.fork q5 4
     (Tropic.fork q5 3 (fun h => Scale.R.val x) fun h => q6) (Tropic.fork q5 5 (fun h_1 => hsum fun j => if j = i then Scale.R.val x else 0) fun h_1 => Tropic.Op.sub q5 (hsum fun j => if j = i then Scale.R.val x else 0) (Scale.R.val x))) })
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))) 13 rfl rfl
   have q39 := fun (q1 : ¬q2 = x) => have q22 := (fun (q20 : Tropic.Good q5 false false q7) => q1 (@Iff.mpr _ _ (@RTrop.eq H q2 x) (@Iff.mpr _ _ (@Tropic.Op.eqSub q5 q6 _) q20)) :); have q24 := (fun (q3 : ¬Tropic.Cmp q5
     (Tropic.Step.two q5) q7 ((hsum fun j => if j = i then Scale.R.val x else 0) - q6)) => have q18 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q9 q3)
     (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q15 q17) :); have q19 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q7 _ q14) _ q18 :); (Tropic.Lin.finish q5
     ({ base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h_1 => (hsum fun j => if j = i then Scale.R.val x else 0) - q6) (Tropic.fork q5 1 (fun h => Tropic.Step.one q5) fun h => q7)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h =>
     Scale.R.val x) fun h => q6) (Tropic.fork q5 5 (fun h_1 => hsum fun j => if j = i then Scale.R.val x else 0) fun h_1 => Tropic.Op.sub q5 (hsum fun j => if j = i then Scale.R.val x else 0) (Scale.R.val x))) }) false q7 false
     (Tropic.Pack.spot (Nat.pow 13 2)) (@Tropic.spot_intro q5 _ 2 q7 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))
     (Tropic.Pack.spot (Nat.pow 13 6)))) q19 0 (@Tropic.checked q5 _ _ 13 rfl rfl) q22 :) :); have q25 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q24) q22 :); have q28 := (fun (q27 : q6 = Scale.R.val x) => q1 (@Iff.mpr _ _
     (@RTrop.eq H q2 x) q27) :); have q29 := (Tropic.Op.impApp _ _ (@Scale.R.gap H q2 x) (Iff.mpr (@Iff.refl _) q28) :); have q31 := (fun (q26 : ¬Tropic.Cmp q5 (Scale.v H) (Tropic.Step.one q5) q7) => @Iff.mp _ (¬¬Grow (Scale.v H) 1
     (q6 - Scale.R.val x)) (@Iff.refl _) q29 (@Iff.mpr _ _ (@Iff.refl _) q26) :); have q35 := (Tropic.Mag.weak _ _ _ _ _ _ q32 _ _ q33 (Classical.byContradiction q31) (Tropic.Step.cmp_z _ _ _ _ q34) (Tropic.Mag.rootMark q5 (Scale.v H)) :);
     have q36 := (Tropic.Mag.plus _ _ _ _ q35 _ (@Tropic.Mag.weak q5 _ _ _ q7 _ q33 _ _ q9 (Classical.byContradiction q24) q22 (@Tropic.Mag.twoMark q5 _)) :); have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _ q9 _ _ q32 q34 q25 _ q36 q37 :);
     (Tropic.Mag.finish _ _ q38 :)
   exact Classical.byContradiction q39)

variable {N : ℤˢ} (cap : FitsZ G N)

/-- Total toll through level i in 1..N. -/
def bill (x : ℤˢ → V.Sector) (i : ℤˢ) : H.R :=
  letI := (cap.mono v.fine).seg
  Scale.sum fun j : ZSeg 0 N =>
    if 0 < ZSeg.val j ∧ ZSeg.val j ≤ i then v.toll (x (ZSeg.val j)) else 0

set_option maxRecDepth 100000 in
theorem legal_bill : Legal (@bill G H D κ C κ₂ E V O v) := by unfold bill; (set_option backward.isDefEq.respectTransparency false in
                                                                                     let q6 := internalSpace Dyn
                                                                                     let q15 := Space.hom q6 (Space.prod E.zoneSpace E.zoneSpace)
                                                                                     have q20 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℤ)))
                                                                                     let q54 := Space.witness q6
                                                                                     have q62 := fun {q59 : NSA.Obj.El (fixed ℤ)} (q60 : FitsZ G q59) => FitsZ.seg (FitsZ.mono q60 (@fine G H κ C κ₂ E D V O v))
                                                                                     let q65 := Space.hom q6 q54
                                                                                     let q68 := Space.hom q15 q65
                                                                                     exact fun (q1 : Probe) => have q70 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El (fixed ℤ))
                                                                                       (q5 : Plot q4) => have q67 := (fun (q7 : Probe) (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : ∀ (j : NSA.Obj.El q7.obj), FitsZ G (q4 (ieval q8 j)))
                                                                                       (q10 : Plot q9) => have q64 := (fun (q11 : Probe) (q12 : NSA.Obj.El (Arr q11.obj q7.obj)) (q13 : NSA.Obj.El q11.obj → NSA.Obj.El (fixed ℤ) → Sector V)
                                                                                       (q14 : Plot q13) => have q58 := (fun (q16 : Probe) (q17 : NSA.Obj.El (Arr q16.obj q11.obj)) (q18 : NSA.Obj.El q16.obj → NSA.Obj.El (fixed ℤ))
                                                                                       (q19 : Plot q18) => have q21 := (@legal_auto _ _ _ q20 (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty 0) q16 :);
                                                                                       have q22 := (Plot.app (@legal_ieval_const q16.obj q11.obj q17 q16) (plot_id q16) :); have q23 := (Plot.app
                                                                                       (@legal_ieval_const q11.obj q7.obj q12 q16) q22 :); have q24 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q16) q23 :);
                                                                                       have q25 := (Transfer.Prog.plot_push _ (fun ρ => ℤ) q21 (Plot.app (Plot.asLegal q5 q16) q24) :); have q26 := (Transfer.Prog.plot_readType _ (fun ρ =>
                                                                                       ↥(Finset.Icc ρ.1.2 ρ.2)) q25 :); have q27 := (@Plot.app _ _ _ _ _ _ _ _ (@Scale.legal_sum H q16) (fun i => ZSeg 0 (q4 (ieval q8 (ieval q12
                                                                                       (ieval q17 i))))) q26 :); have q30 := (fun (q28 : NSA.Obj.El q16.obj) => have q29 := (FitsZ.mono (q9 (ieval q12 (ieval q17 q28)))
                                                                                       (@fine G H κ C κ₂ E D V O v) :); (FitsZ.seg q29 :) :); have q31 := (@Plot.app _ _ _ _ _ _ _ _ q27 q30 (@plot_proof q16 _ q30) :); have q56 := (fun
                                                                                       (q32 : Probe) (q33 : NSA.Obj.El (Arr q32.obj q16.obj)) (q34 : (j : NSA.Obj.El q32.obj) → NSA.Obj.El (ZSeg 0 (q4 (ieval q8 (ieval q12 (ieval q17
                                                                                       (ieval q33 j))))))) (q35 : Plot q34) => have q36 := (@legal_auto _ _ _ q20 (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ)
                                                                                       (fixed ℤ) Transfer.Prog.empty 0) q32 :); have q39 := (fun (q37 : NSA.Obj.El q32.obj) => @ZSeg.val._proof_1 0 (q4 (ieval q8 (ieval q12 (ieval q17
                                                                                       (ieval q33 q37))))) (q34 q37) :); have q40 := (Plot.app (@legal_ieval_const q32.obj q16.obj q33 q32) (plot_id q32) :); have q41 := (Plot.app
                                                                                       (@legal_ieval_const q16.obj q11.obj q17 q32) q40 :); have q42 := (Plot.app (@legal_ieval_const q11.obj q7.obj q12 q32) q41 :); have q43 := (Plot.app
                                                                                       (@legal_ieval_const q7.obj q2.obj q8 q32) q42 :); have q44 := (Transfer.Prog.plot_push _ (fun ρ => ℤ) q36 (Plot.app (Plot.asLegal q5 q32) q43) :);
                                                                                       have q45 := (Transfer.Prog.plot_push _ (fun ρ => ↥(Finset.Icc ρ.1.2 ρ.2)) q44 q35 :); have q46 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℤ) _ _
                                                                                       (fun i => ZSeg.val (q34 i)) q36 (@Transfer.Prog.plot_read _ _ _ _ _ _ q39 q45) :); have q47 := (Transfer.Prog.plot_readProp _ (fun ρ =>
                                                                                       ρ.1.2 < ρ.2) q46 :); have q48 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q32 :);
                                                                                       have q49 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℤ) _ _ (fun i => ZSeg.val (q34 i)) q48 (@Transfer.Prog.plot_read _ _ _ _ _ _ q39 q45) :);
                                                                                       have q50 := (Transfer.Prog.plot_push _ (fun ρ => ℤ) q49 (Plot.app (Plot.asLegal q19 q32) q40) :); have q51 := (Transfer.Prog.plot_readProp _ (fun ρ =>
                                                                                       ρ.1.2 ≤ ρ.2) q50 :); have q52 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.asLegal q14 q32) q41) (fun i => ZSeg.val (q34 i))
                                                                                       (@Transfer.Prog.plot_read _ _ _ _ _ _ q39 q45) :); have q53 := (Plot.app (@legal_toll G H D κ C κ₂ E V O v q32) q52 :); (@plot_ite q32 (fun i =>
                                                                                       Scale.R H) q54 _ (fun i => 0 < ZSeg.val (q34 i) ∧ ZSeg.val (q34 i) ≤ q18 (ieval q33 i)) (fun i => instDecidableAnd) (fun i => toll v (q13 (ieval q17
                                                                                       (ieval q33 i)) (ZSeg.val (q34 i)))) (fun i => 0) (Plot.app (Plot.app (legal_and q32) q47) q51) q53 (@legal_auto _ _ _
                                                                                       (Scale.instAllLegalR H) 0 q32) :) :); have q57 := (@plot_fun q16 (fun i => NSA.Obj.El (ZSeg 0 (q4 (ieval q8 (ieval q12 (ieval q17 i)))))) (fun i x =>
                                                                                       Scale.R H) q6 q54 (fun i => instLawElInternalSpaceDyn (ZSeg 0 (q4 (ieval q8 (ieval q12 (ieval q17 i)))))) (fun i x =>
                                                                                       Scale.instLawRWitnessInternalSpaceDyn H) (fun i j => if 0 < ZSeg.val j ∧ ZSeg.val j ≤ q18 i then toll v (q13 (ieval q17 i) (ZSeg.val j)) else 0) q56 :);
                                                                                       (Plot.app q31 q57 :) :); (@plot_fun q11 (fun i => NSA.Obj.El (fixed ℤ)) (fun i x => Scale.R H) q6 q54 (fun i => instLawElInternalSpaceDyn (fixed ℤ))
                                                                                       (fun i x => Scale.instLawRWitnessInternalSpaceDyn H) (fun (i : NSA.Obj.El q11.obj) => fun (x31 : NSA.Obj.El (fixed ℤ)) => @Scale.sum (ZSeg 0 (q4
                                                                                       (ieval q8 (ieval q12 i)))) H (q62 (q9 (ieval q12 i))) (fun j => if 0 < ZSeg.val j ∧ ZSeg.val j ≤ x31 then toll v (q13 i (ZSeg.val j)) else 0)) q58 :) :);
                                                                                       (@plot_fun q7 (fun i => NSA.Obj.El (fixed ℤ) → Sector V) (fun i x => NSA.Obj.El (fixed ℤ) → Scale.R H) q15 q65 (fun i => instLawForallHom) (fun i x =>
                                                                                       instLawForallHom) (fun (i : NSA.Obj.El q7.obj) => fun (x : NSA.Obj.El (fixed ℤ) → Sector V) => fun (x29 : NSA.Obj.El (fixed ℤ)) => @Scale.sum (ZSeg 0 (q4
                                                                                       (ieval q8 i))) H (q62 (q9 i)) (fun j => if 0 < ZSeg.val j ∧ ZSeg.val j ≤ x29 then toll v (x (ZSeg.val j)) else 0)) q64 :) :); (@plot_fun q2 (fun i =>
                                                                                       FitsZ G (q4 i)) (fun i x => (NSA.Obj.El (fixed ℤ) → Sector V) → NSA.Obj.El (fixed ℤ) → Scale.R H) (trivialSpace Unit) q68 (fun i =>
                                                                                       instLawTrivialSpaceUnit (FitsZ G (q4 i))) (fun i x => instLawForallHom) (fun (i : NSA.Obj.El q2.obj) => fun (cap : FitsZ G (q4 i)) => fun (x : NSA.Obj.El
                                                                                       (fixed ℤ) → Sector V) => fun (x27 : NSA.Obj.El (fixed ℤ)) => @Scale.sum (ZSeg 0 (q4 i)) H (q62 cap) (fun j =>
                                                                                       if 0 < ZSeg.val j ∧ ZSeg.val j ≤ x27 then toll v (x (ZSeg.val j)) else 0)) q67 :) :);
                                                                                       (@plot_fun q1 (fun i => NSA.Obj.El (fixed ℤ)) (fun i x => FitsZ G x → (NSA.Obj.El (fixed ℤ) → Sector V) → NSA.Obj.El (fixed ℤ) → Scale.R H) q6 (Space.hom
                                                                                          (trivialSpace Unit) q68) (fun i => instLawElInternalSpaceDyn (fixed ℤ)) (fun i x => instLawForallHom) (fun (i : NSA.Obj.El q1.obj) =>
                                                                                          fun {N : NSA.Obj.El (fixed ℤ)} => fun (cap : FitsZ G N) => fun (x : NSA.Obj.El (fixed ℤ) → Sector V) => fun (x24 : NSA.Obj.El (fixed ℤ)) => @Scale.sum
                                                                                          (ZSeg 0 N) H (q62 cap) (fun j => if 0 < ZSeg.val j ∧ ZSeg.val j ≤ x24 then toll v (x (ZSeg.val j)) else 0)) q70 :))

variable {x : ℤˢ → V.Sector} (lx : Legal x)
include lx

theorem bill_zero : v.bill cap x 0 = 0 := by
  have := (cap.mono v.fine).seg
  unfold bill; (suffices q0 : ∀ (i : NSA.Obj.El (ZSeg 0 N)), (if 0 < ZSeg.val i ∧ ZSeg.val i ≤ 0 then toll v (x (ZSeg.val i)) else 0) = 0 from (by
                   set_option backward.isDefEq.respectTransparency false in
                   let q3 := ZSeg 0 N
                   have q5 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℤ)))
                   have q9 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × ℤ) × ℤ)))
                   have q21 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q3) (q4 : Plot q2) => have q6 := (@legal_auto _ _ _ q5 (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty 0) q1 :); have q8 := (fun
                     (q7 : NSA.Obj.El q1.obj) => @ZSeg.val._proof_1 0 N (q2 q7) :); have q10 := (@legal_auto _ _ _ q9 (Transfer.Prog.push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ)
                     (fixed ℤ) Transfer.Prog.empty 0) N) q1 :); have q11 := (Transfer.Prog.plot_push _ (fun ρ => ↥(Finset.Icc ρ.1.2 ρ.2)) q10 q4 :); have q12 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℤ) _ _ (fun i => ZSeg.val (q2 i)) q6
                     (@Transfer.Prog.plot_read _ _ _ _ _ _ q8 q11) :); have q13 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.2 < ρ.2) q12 :); have q14 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed
                     (Option Unit))) Transfer.Prog.empty q1 :); have q15 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℤ) _ _ (fun i => ZSeg.val (q2 i)) q14 (@Transfer.Prog.plot_read _ _ _ _ _ _ q8 q11) :); have q16 := (@legal_auto _ _ _
                     (NSA.instAllLegalEl (fixed ℤ)) 0 q1 :); have q17 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push _ (fun ρ => ℤ) q15 q16) :); have q18 := (@Plot.app _ _ _ _ _ _ _ _ (lx q1) (fun i =>
                     ZSeg.val (q2 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q8 q11) :); have q19 := (Plot.app (@legal_toll G H D κ C κ₂ E V O v q1) q18 :);
                     (@plot_ite q1 (fun i => Scale.R H) (Space.witness (internalSpace Dyn)) _ (fun i => 0 < ZSeg.val (q2 i) ∧ ZSeg.val (q2 i) ≤ 0) (fun i => instDecidableAnd) (fun i => toll v (x (ZSeg.val (q2 i)))) (fun i => 0) (Plot.app
                        (Plot.app (legal_and q1) q13) q17) q19 (@legal_auto _ _ _ (Scale.instAllLegalR H) 0 q1) :)
                   have q22 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R H) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn H) (fun i =>
                     if 0 < ZSeg.val i ∧ ZSeg.val i ≤ 0 then toll v (x (ZSeg.val i)) else 0) q21
                   have q23 := FitsZ.seg (FitsZ.mono cap (@fine G H κ C κ₂ E D V O v))
                   have q24 := @Scale.small_hFinite _ _ q23
                   let q25 := HFinset.univ q3
                   have q26 := @testable_sub _ (HFinset.pred q25) (@Scale.Small.testable _ _ this)
                   have q27 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q26
                   have q28 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ q23)
                   have q29 := @Sums.self (Scale.R H) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval (HMeasure.count q25)) (fun i => if 0 < ZSeg.val i ∧ ZSeg.val i ≤ 0 then toll v (x (ZSeg.val i)) else 0) q22
                   have q30 := @Sums.zero (Scale.R H) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval (HMeasure.count q25))
                   have q31 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q27 q28 _ (@instSupportCount q3 q25)
                   have q32 := @Scale.instIsStrictOrderedRingR H
                   exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq Scale.sum false) _ _ _ _ q29 q30 True.intro q0)); intro j; exact if_neg (fun h => not_lt_of_ge h.2 h.1)

theorem bill_nonneg (i) : 0 ≤ v.bill cap x i := by
  have := (cap.mono v.fine).seg
  unfold bill; (suffices q0 : ∀ (i_1 : NSA.Obj.El (ZSeg 0 N)), 0 ≤ if 0 < ZSeg.val i_1 ∧ ZSeg.val i_1 ≤ i then toll v (x (ZSeg.val i_1)) else 0 from (by
                   set_option backward.isDefEq.respectTransparency false in
                   let q1 := ZSeg 0 N
                   have q2 := FitsZ.seg (FitsZ.mono cap (@fine G H κ C κ₂ E D V O v))
                   have q3 := @Scale.small_hFinite _ _ q2
                   let q4 := HFinset.univ q1
                   have q5 := @testable_sub _ (HFinset.pred q4) (@Scale.Small.testable _ _ this)
                   have q6 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q5
                   have q7 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ q2)
                   have q8 := @Sums.zero (Scale.R H) Scale.instFieldR (NSA.Obj.El q1) Scale.sum (instSummatorRElReval (HMeasure.count q4))
                   have q12 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℤ)))
                   have q16 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × ℤ) × ℤ)))
                   have q28 := fun (q9 : Probe) (q10 : NSA.Obj.El q9.obj → NSA.Obj.El q1) (q11 : Plot q10) => have q13 := (@legal_auto _ _ _ q12 (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty 0) q9 :);
                     have q15 := (fun (q14 : NSA.Obj.El q9.obj) => @ZSeg.val._proof_1 0 N (q10 q14) :); have q17 := (@legal_auto _ _ _ q16 (Transfer.Prog.push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (fixed ℤ)
                     (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty 0) N) q9 :); have q18 := (Transfer.Prog.plot_push _ (fun ρ => ↥(Finset.Icc ρ.1.2 ρ.2)) q17 q11 :); have q19 := (@Transfer.Prog.plot_push _ _
                     (fun ρ => ℤ) _ _ (fun i => ZSeg.val (q10 i)) q13 (@Transfer.Prog.plot_read _ _ _ _ _ _ q15 q18) :); have q20 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.2 < ρ.2) q19 :); have q21 := (@legal_auto _ _ _
                     (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q9 :); have q22 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℤ) _ _ (fun i => ZSeg.val (q10 i)) q21 (@Transfer.Prog.plot_read _ _ _ _ _ _ q15 q18) :);
                     have q23 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℤ)) i q9 :); have q24 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push _ (fun ρ => ℤ) q22 q23) :);
                     have q25 := (@Plot.app _ _ _ _ _ _ _ _ (lx q9) (fun i => ZSeg.val (q10 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q15 q18) :); have q26 := (Plot.app (@legal_toll G H D κ C κ₂ E V O v q9) q25 :);
                     (@plot_ite q9 (fun i => Scale.R H) (Space.witness (internalSpace Dyn)) _ (fun i_1 => 0 < ZSeg.val (q10 i_1) ∧ ZSeg.val (q10 i_1) ≤ i) (fun i_1 => instDecidableAnd) (fun i => toll v (x (ZSeg.val (q10 i)))) (fun i => 0)
                        (Plot.app (Plot.app (legal_and q9) q20) q24) q26 (@legal_auto _ _ _ (Scale.instAllLegalR H) 0 q9) :)
                   have q29 := @legal_fun (NSA.Obj.El q1) (fun x => Scale.R H) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q1) (fun x => Scale.instLawRWitnessInternalSpaceDyn H) (fun i_1 =>
                     if 0 < ZSeg.val i_1 ∧ ZSeg.val i_1 ≤ i then toll v (x (ZSeg.val i_1)) else 0) q28
                   have q30 := @Sums.self (Scale.R H) Scale.instFieldR (NSA.Obj.El q1) Scale.sum (instSummatorRElReval (HMeasure.count q4)) (fun i_1 => if 0 < ZSeg.val i_1 ∧ ZSeg.val i_1 ≤ i then toll v (x (ZSeg.val i_1)) else 0) q29
                   have q31 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q6 q7 _ (@instSupportCount q1 q4)
                   have q32 := @Scale.instIsStrictOrderedRingR H
                   exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe Scale.sum false) _ _ _ _ q8 q30 True.intro q0)); intro; split; exact v.toll_nonneg _; exact le_rfl

theorem bill_mono : Monotone (v.bill cap x) := by
  have := (cap.mono v.fine).seg
  intro i j hij; unfold bill; (suffices q0 : ∀ (i_1 : NSA.Obj.El (ZSeg 0 N)), (if 0 < ZSeg.val i_1 ∧ ZSeg.val i_1 ≤ i then toll v (x (ZSeg.val i_1)) else 0) ≤ if 0 < ZSeg.val i_1 ∧ ZSeg.val i_1 ≤ j then toll v (x (ZSeg.val i_1)) else 0 from
                                 (by
                                  set_option backward.isDefEq.respectTransparency false in
                                  let q3 := ZSeg 0 N
                                  have q5 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℤ)))
                                  let q6 := Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty 0
                                  have q9 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × ℤ) × ℤ)))
                                  let q10 := Transfer.Prog.push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (fixed ℤ) q6 N
                                  have q21 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q3) (q4 : Plot q2) => have q8 := (fun (q7 : NSA.Obj.El q1.obj) => @ZSeg.val._proof_1 0 N (q2 q7) :); have q11 := (Transfer.Prog.plot_push _
                                    (fun ρ => ↥(Finset.Icc ρ.1.2 ρ.2)) (@legal_auto _ _ _ q9 q10 q1) q4 :); have q12 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℤ) _ _ (fun i => ZSeg.val (q2 i)) (@legal_auto _ _ _ q5 q6 q1)
                                    (@Transfer.Prog.plot_read _ _ _ _ _ _ q8 q11) :); have q13 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.2 < ρ.2) q12 :); have q14 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed
                                    (Option Unit))) Transfer.Prog.empty q1 :); have q15 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℤ) _ _ (fun i => ZSeg.val (q2 i)) q14 (@Transfer.Prog.plot_read _ _ _ _ _ _ q8 q11) :);
                                    have q16 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℤ)) i q1 :); have q17 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push _ (fun ρ => ℤ) q15 q16) :);
                                    have q18 := (@Plot.app _ _ _ _ _ _ _ _ (lx q1) (fun i => ZSeg.val (q2 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q8 q11) :); have q19 := (Plot.app (@legal_toll G H D κ C κ₂ E V O v q1) q18 :);
                                    (@plot_ite q1 (fun i => Scale.R H) (Space.witness (internalSpace Dyn)) _ (fun i_1 => 0 < ZSeg.val (q2 i_1) ∧ ZSeg.val (q2 i_1) ≤ i) (fun i_1 => instDecidableAnd) (fun i => toll v (x (ZSeg.val (q2 i))))
                                       (fun i => 0) (Plot.app (Plot.app (legal_and q1) q13) q17) q19 (@legal_auto _ _ _ (Scale.instAllLegalR H) 0 q1) :)
                                  have q22 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R H) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn H)
                                    (fun i_1 => if 0 < ZSeg.val i_1 ∧ ZSeg.val i_1 ≤ i then toll v (x (ZSeg.val i_1)) else 0) q21
                                  have q23 := FitsZ.seg (FitsZ.mono cap (@fine G H κ C κ₂ E D V O v))
                                  have q24 := @Scale.small_hFinite _ _ q23
                                  let q25 := HFinset.univ q3
                                  have q26 := @testable_sub _ (HFinset.pred q25) (@Scale.Small.testable _ _ this)
                                  have q27 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q26
                                  have q28 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ q23)
                                  have q29 := @Sums.self (Scale.R H) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval (HMeasure.count q25)) (fun i_1 => if 0 < ZSeg.val i_1 ∧ ZSeg.val i_1 ≤ i then toll v (x
                                    (ZSeg.val i_1)) else 0) q22
                                  have q45 := fun (q30 : Probe) (q31 : NSA.Obj.El q30.obj → NSA.Obj.El q3) (q32 : Plot q31) => have q34 := (fun (q33 : NSA.Obj.El q30.obj) => @ZSeg.val._proof_1 0 N (q31 q33) :);
                                    have q35 := (Transfer.Prog.plot_push _ (fun ρ => ↥(Finset.Icc ρ.1.2 ρ.2)) (@legal_auto _ _ _ q9 q10 q30) q32 :); have q36 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℤ) _ _ (fun i => ZSeg.val (q31 i))
                                    (@legal_auto _ _ _ q5 q6 q30) (@Transfer.Prog.plot_read _ _ _ _ _ _ q34 q35) :); have q37 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.2 < ρ.2) q36 :); have q38 := (@legal_auto _ _ _
                                    (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q30 :); have q39 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℤ) _ _ (fun i => ZSeg.val (q31 i)) q38
                                    (@Transfer.Prog.plot_read _ _ _ _ _ _ q34 q35) :); have q40 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℤ)) j q30 :); have q41 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2)
                                    (Transfer.Prog.plot_push _ (fun ρ => ℤ) q39 q40) :); have q42 := (@Plot.app _ _ _ _ _ _ _ _ (lx q30) (fun i => ZSeg.val (q31 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q34 q35) :); have q43 := (Plot.app
                                    (@legal_toll G H D κ C κ₂ E V O v q30) q42 :); (@plot_ite q30 (fun i => Scale.R H) (Space.witness (internalSpace Dyn)) _ (fun i => 0 < ZSeg.val (q31 i) ∧ ZSeg.val (q31 i) ≤ j) (fun i => instDecidableAnd)
                                                                                      (fun i => toll v (x (ZSeg.val (q31 i)))) (fun i => 0) (Plot.app (Plot.app (legal_and q30) q37) q41) q43 (@legal_auto _ _ _
                                    (Scale.instAllLegalR H) 0 q30) :)
                                  have q46 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R H) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn H)
                                    (fun i => if 0 < ZSeg.val i ∧ ZSeg.val i ≤ j then toll v (x (ZSeg.val i)) else 0) q45
                                  have q47 := @Sums.self (Scale.R H) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval (HMeasure.count q25)) (fun i => if 0 < ZSeg.val i ∧ ZSeg.val i ≤ j then toll v (x
                                    (ZSeg.val i)) else 0) q46
                                  have q48 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q27 q28 _ (@instSupportCount q3 q25)
                                  have q49 := @Scale.instIsStrictOrderedRingR H
                                  exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe Scale.sum false) _ _ _ _ q29 q47 True.intro q0)); intro k
  split
  · next h => rw [if_pos ⟨h.1,h.2.trans hij⟩]
  · split; exact v.toll_nonneg _; exact le_rfl

theorem bill_step {i} (hi : 0 ≤ i) (ni : i < N) :
    v.bill cap x (i+1) = v.bill cap x i + v.toll (x (i+1)) := by
  classical
  have := (cap.mono v.fine).seg
  have e : 0 < i+1 := add_pos_of_nonneg_of_pos hi zero_lt_one
  let j := ZSeg.mk (i+1) e.le (show i+1 ≤ N by (suffices q0 : ∀ {x20 : ℤ}, ∀ {x21 : ℤ}, (x20 < x21) → @LE.le ℤ _ (@HAdd.hAdd ℤ ℤ ℤ _ x20 (@OfNat.ofNat ℤ (nat_lit 1) One.toOfNat1)) x21 from (by
                                                   set_option backward.isDefEq.respectTransparency false in
                                                   have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → ℤ) (q3 : Rep q1 i q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ i _ q2
                                                     (@Transfer.Prog.models_empty q1) q3 :); have q20 := (fun (q4 : ShelfModel.Sample → ℤ) (q5 : Rep q1 N q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℤ)
                                                     (fixed ℤ) _ N _ q4 q6 q5 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :); have q19 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2
                                                     (q9.run i) < q4 (q9.run i)) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ i _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :);
                                                     have q12 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ 1 _ (fun i => 1) q11 (@Transfer.tr_std q9.stage ℤ 1) :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _
                                                     (@instAddHy._proof_1 ℤ Int.instAdd i 1) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (i + 1) _ (fun i => q2 (q9.run i) + 1)
                                                     (@Transfer.Prog.models_empty q9.stage) q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ N _ (fun i => q4 (q9.run i)) q14 (Rep.reidx q5 q9) :);
                                                     have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q15 :); have q18 := (Transfer.finish _ _ q16 (fun (q17 : ShelfModel.Sample) => q0 (q10 q17)) :);
                                                     (Transfer.doneBase q9.stage _ q18 :) :); (Transfer.dischargeProof _ _ _ ni _ q8 q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q20 :) :);
                                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q22 :)
                                                   exact Transfer.doneClose _ _ q24); clear N cap bill_step i hi ni this e; intro i N ni); omega)
  have ej : ZSeg.val j = i+1 := by simp [j]
  rw [← delta j (v.toll _)]
  unfold bill; (suffices q0 : ∀ (i_1 : NSA.Obj.El (ZSeg 0 N)), (if 0 < ZSeg.val i_1 ∧ ZSeg.val i_1 ≤ i + 1 then toll v (x (ZSeg.val i_1)) else 0) = (if 0 < ZSeg.val i_1 ∧ ZSeg.val i_1 ≤ i then toll v (x
                  (ZSeg.val i_1)) else 0) + if i_1 = j then toll v (x (i + 1)) else 0 from (by
                   set_option backward.isDefEq.respectTransparency false in
                   let q3 := ZSeg 0 N
                   have q5 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℤ)))
                   let q6 := Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty 0
                   have q9 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × ℤ) × ℤ)))
                   let q10 := Transfer.Prog.push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (fixed ℤ) q6 N
                   let q20 : (Space.{1}) := Space.witness (internalSpace Dyn)
                   have q22 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q3) (q4 : Plot q2) => have q8 := (fun (q7 : NSA.Obj.El q1.obj) => @ZSeg.val._proof_1 0 N (q2 q7) :); have q11 := (Transfer.Prog.plot_push _ (fun ρ =>
                     ↥(Finset.Icc ρ.1.2 ρ.2)) (@legal_auto _ _ _ q9 q10 q1) q4 :); have q12 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℤ) _ _ (fun i => ZSeg.val (q2 i)) (@legal_auto _ _ _ q5 q6 q1)
                     (@Transfer.Prog.plot_read _ _ _ _ _ _ q8 q11) :); have q13 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.2 < ρ.2) q12 :); have q14 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed
                     (Option Unit))) Transfer.Prog.empty q1 :); have q15 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℤ) _ _ (fun i => ZSeg.val (q2 i)) q14 (@Transfer.Prog.plot_read _ _ _ _ _ _ q8 q11) :); have q16 := (@legal_auto _ _ _
                     (NSA.instAllLegalEl (fixed ℤ)) (i + 1) q1 :); have q17 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push _ (fun ρ => ℤ) q15 q16) :); have q18 := (@Plot.app _ _ _ _ _ _ _ _ (lx q1)
                     (fun i => ZSeg.val (q2 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q8 q11) :); have q19 := (Plot.app (@legal_toll G H D κ C κ₂ E V O v q1) q18 :);
                     (@plot_ite q1 (fun i => Scale.R H) q20 _ (fun i_1 => 0 < ZSeg.val (q2 i_1) ∧ ZSeg.val (q2 i_1) ≤ i + 1) (fun i_1 => instDecidableAnd) (fun i => toll v (x (ZSeg.val (q2 i)))) (fun i => 0) (Plot.app (Plot.app
                        (legal_and q1) q13) q17) q19 (@legal_auto _ _ _ (Scale.instAllLegalR H) 0 q1) :)
                   have q23 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R H) (internalSpace Dyn) q20 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn H) (fun i_1 =>
                     if 0 < ZSeg.val i_1 ∧ ZSeg.val i_1 ≤ i + 1 then toll v (x (ZSeg.val i_1)) else 0) q22
                   have q24 := FitsZ.seg (FitsZ.mono cap (@fine G H κ C κ₂ E D V O v))
                   have q25 := @Scale.small_hFinite _ _ q24
                   let q26 := HFinset.univ q3
                   let q27 := HMeasure.count q26
                   have q28 := @testable_sub _ (HFinset.pred q26) (@Scale.Small.testable _ _ this)
                   have q29 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q28
                   have q30 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ q24)
                   have q31 := @Sums.self (Scale.R H) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval q27) (fun i_1 => if 0 < ZSeg.val i_1 ∧ ZSeg.val i_1 ≤ i + 1 then toll v (x (ZSeg.val i_1)) else 0) q23
                   have q47 := fun (q32 : Probe) (q33 : NSA.Obj.El q32.obj → NSA.Obj.El q3) (q34 : Plot q33) => have q36 := (fun (q35 : NSA.Obj.El q32.obj) => @ZSeg.val._proof_1 0 N (q33 q35) :); have q37 := (Transfer.Prog.plot_push _
                     (fun ρ => ↥(Finset.Icc ρ.1.2 ρ.2)) (@legal_auto _ _ _ q9 q10 q32) q34 :); have q38 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℤ) _ _ (fun i => ZSeg.val (q33 i)) (@legal_auto _ _ _ q5 q6 q32)
                     (@Transfer.Prog.plot_read _ _ _ _ _ _ q36 q37) :); have q39 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.2 < ρ.2) q38 :); have q40 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed
                     (Option Unit))) Transfer.Prog.empty q32 :); have q41 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℤ) _ _ (fun i => ZSeg.val (q33 i)) q40 (@Transfer.Prog.plot_read _ _ _ _ _ _ q36 q37) :); have q42 := (@legal_auto _ _ _
                     (NSA.instAllLegalEl (fixed ℤ)) i q32 :); have q43 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push _ (fun ρ => ℤ) q41 q42) :); have q44 := (@Plot.app _ _ _ _ _ _ _ _ (lx q32) (fun i =>
                     ZSeg.val (q33 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q36 q37) :); have q45 := (Plot.app (@legal_toll G H D κ C κ₂ E V O v q32) q44 :);
                     (@plot_ite q32 (fun i => Scale.R H) q20 _ (fun i_1 => 0 < ZSeg.val (q33 i_1) ∧ ZSeg.val (q33 i_1) ≤ i) (fun i_1 => instDecidableAnd) (fun i => toll v (x (ZSeg.val (q33 i)))) (fun i => 0) (Plot.app (Plot.app
                        (legal_and q32) q39) q43) q45 (@legal_auto _ _ _ (Scale.instAllLegalR H) 0 q32) :)
                   have q48 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R H) (internalSpace Dyn) q20 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn H) (fun i_1 =>
                     if 0 < ZSeg.val i_1 ∧ ZSeg.val i_1 ≤ i then toll v (x (ZSeg.val i_1)) else 0) q47
                   have q49 := @Sums.self (Scale.R H) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval q27) (fun i_1 => if 0 < ZSeg.val i_1 ∧ ZSeg.val i_1 ≤ i then toll v (x (ZSeg.val i_1)) else 0) q48
                   have q58 := fun (q50 : Probe) (q51 : NSA.Obj.El q50.obj → NSA.Obj.El q3) (q52 : Plot q51) => have q53 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) q3 q50 :); have q54 := (Plot.app (Plot.app
                     (@legal_internal_eq.{0} q50) q53) q52 :); have q55 := (Plot.app q54 (@legal_auto _ _ _ (NSA.instAllLegalEl q3) j q50) :); have q56 := (@legal_auto _ _ _ (Scale.instAllLegalR H) (toll v (x (i + 1))) q50 :);
                     (plot_ite q55 q56 (@legal_auto _ _ _ (Scale.instAllLegalR H) 0 q50) :)
                   have q59 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R H) (internalSpace Dyn) q20 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn H) (fun i_1 => if i_1 = j then toll v (x
                     (i + 1)) else 0) q58
                   have q60 := @Sums.self (Scale.R H) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval q27) (fun i_1 => if i_1 = j then toll v (x (i + 1)) else 0) q59
                   have q61 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q29 q30 _ (@instSupportCount q3 q26)
                   have q62 := @Scale.instIsStrictOrderedRingR H
                   exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq Scale.sum false) _ _ _ _ q31 (Sums.add _ q49 q60) True.intro q0)); intro k
  by_cases h : k = j
  · subst k; simp [ej,e,not_le.mpr (show i < i+1 by linarith)]
  · have nz := ZSeg.val_injective.ne h
    rw [ej] at nz
    have : ZSeg.val k ≤ i+1 ↔ ZSeg.val k ≤ i := by (suffices q0 : ∀ {x26 : ℤ}, ∀ (x27 : @Subtype ℤ (fun (x27 : ℤ) => @Membership.mem ℤ (Finset ℤ) _ (@Finset.Icc ℤ _ _ (@OfNat.ofNat ℤ (nat_lit 0) Zero.toOfNat0) x26) x27)), ∀ {x28 : ℤ}, (@Not
                                                      (@Eq ℤ x27.val (@HAdd.hAdd ℤ ℤ ℤ _ x28 (@OfNat.ofNat ℤ (nat_lit 1) One.toOfNat1)))) → @Iff (@LE.le ℤ _ x27.val (@HAdd.hAdd ℤ ℤ ℤ _ x28 (@OfNat.ofNat ℤ (nat_lit 1) One.toOfNat1)))
                                                      (x27.val ≤ x28) from (by
                                                       set_option backward.isDefEq.respectTransparency false in
                                                       let q12 := Transfer.Prog.push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty 0) N
                                                       have q39 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1)
                                                         (@Transfer.tr_std q1 ℤ 0) :); have q37 := (fun (q2 : ShelfModel.Sample → ℤ) (q3 : Rep q1 N q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ N _ q2 q4 q3 :);
                                                         have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ↥(Finset.Icc ρ.1.2 ρ.2)) _ _ q5 :); have q36 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → ↥(Finset.Icc 0 (q2
                                                         (q7.run i)))) (q9 : Rep q7.stage k q8) => have q13 := (@Transfer.Prog.models_push q7.stage ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ↥(Finset.Icc ρ.1.2 ρ.2)) (ZSeg 0 N) q12 k
                                                         (fun i => ⟨⟨PUnit.unit, 0⟩, q2 (q7.run i)⟩) q8 (@Transfer.Prog.models_push _ _ _ _ _ N _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _)
                                                         (@Transfer.tr_std _ ℤ _)) (@Rep.reidx q1 _ _ N q2 q3 q7)) q9 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@ZSeg.val._proof_1 0 N k) _ q13 :); have q34 := (fun
                                                         (q10 : ShelfModel.Sample → ℤ) (q11 : Rep q7.stage i q10) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ i _ q10 (@Transfer.Prog.models_empty q7.stage) q11 :);
                                                         have q16 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ 1 _ (fun i => 1) q15 (@Transfer.tr_std q7.stage ℤ 1) :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _
                                                         (@instAddHy._proof_1 ℤ Int.instAdd i 1) _ q16 :); have q18 := (Transfer.tr_not _ _ (Transfer.tr_eq _ _ (ZSeg.val k) _ _ _ q14 q17) :); have q33 := (fun (q19 : Reidx q7.stage)
                                                         (q20 : ∀ (i : ShelfModel.Sample), ¬(q8 (q19.run i)).val = q10 (q19.run i) + 1) => have q21 := (@Transfer.Prog.models_push q19.stage ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ =>
                                                         ↥(Finset.Icc ρ.1.2 ρ.2)) (ZSeg 0 N) q12 k (fun i => ⟨⟨PUnit.unit, 0⟩, q2 (q7.run (q19.run i))⟩) (fun i => q8 (q19.run i)) (@Transfer.Prog.models_push _ _ _ _ _ N _ _
                                                         (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q19.stage) (@Transfer.tr_std _ ℤ _)) (@Rep.reidx _ _ _ N _ (@Rep.reidx q1 _ _ N q2 q3 q7) q19))
                                                         (@Rep.reidx _ _ _ k q8 q9 q19) :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@ZSeg.val._proof_1 0 N k) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _
                                                         (ZSeg.val k) _ (fun i => (q8 (q19.run i)).val) (@Transfer.Prog.models_empty q19.stage) q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ i _ (fun i => q10
                                                         (q19.run i)) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx q11 q19) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ 1 _ (fun i => 1) q24
                                                         (@Transfer.tr_std q19.stage ℤ 1) :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℤ Int.instAdd i 1) _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ =>
                                                         ℤ) (fixed ℤ) _ (i + 1) _ (fun i => q10 (q19.run i) + 1) q23 q26 :); have q28 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q27 :);
                                                         have q29 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ i _ (fun i => q10 (q19.run i)) q23 (Rep.reidx q11 q19) :); have q30 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                                         ρ.1.2 ≤ ρ.2) _ _ q29 :); have q32 := (Transfer.finish _ _ (Transfer.tr_iff _ _ _ _ q28 q30) (fun (q31 : ShelfModel.Sample) => q0 _ (q20 q31)) :);
                                                         (Transfer.doneBase q19.stage _ q32 :) :); (Transfer.dischargeProof _ _ _ nz _ q18 q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage Type ℤ) q34 :) :);
                                                         (Transfer.discharge _ _ (ZSeg 0 N) _ _ q6 q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q37 :)
                                                       exact Transfer.doneClose _ _ q39); clear N cap bill_step i hi ni this e j ej k h nz; intro N k i nz); omega
    simp [h,this]

end OAI.NumberTheory.RankCircuits.XTR.Vertical
