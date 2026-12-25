-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.RSumMore

/-! Uniform residue average notation for Activation and beyond. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v

variable {g : Scale} {I : Obj.{u}} [HFinite I] [Nonempty I]

/-- Residue uniform average. -/
abbrev ravg (f : I → g.R) : g.R := rexpect (HDist.unif I) f

set_option maxRecDepth 100000 in
theorem legal_ravg :
    Legal (fun (I : Obj.{u}) [Testable I] => @ravg g I) := by unfold ravg; (set_option backward.isDefEq.respectTransparency false in
                                                                            let q10 := trivialSpace Unit
                                                                            let q23 := Space.witness (internalSpace Dyn)
                                                                            let q24 := Space.hom (internalSpace Dyn) q23
                                                                            let q65 := Space.hom q24 q23
                                                                            let q68 := Space.hom q10 q65
                                                                            let q71 := Space.hom q10 q68
                                                                            exact fun (q1 : Probe) => have q73 := (fun (q2 : Probe) (q3 : Obj.El (Arr q2.obj q1.obj)) (q4 : Obj.El.{3} (Probe.obj q2) → Obj.{u}) (q5 : Plot q4) =>
                                                                              have q70 := (fun (q6 : Probe) (q7 : Obj.El (Arr q6.obj q2.obj)) (q8 : ∀ (j : Obj.El q6.obj), Testable (q4 (ieval q7 j))) (q9 : Plot q8) => have q67 := (fun
                                                                              (q11 : Probe) (q12 : Obj.El (Arr q11.obj q6.obj)) (q13 : ∀ (j : Obj.El q11.obj), HFinite (q4 (ieval q7 (ieval q12 j)))) (q14 : Plot q13) => have q64 := (fun
                                                                              (q15 : Probe) (q16 : Obj.El (Arr q15.obj q11.obj)) (q17 : ∀ (j : Obj.El q15.obj), Nonempty (Obj.El (q4 (ieval q7 (ieval q12 (ieval q16 j)))))) (q18 : Plot q17) =>
                                                                              have q62 := (fun (q19 : Probe) (q20 : Obj.El (Arr q19.obj q15.obj)) (q21 : (j : Obj.El q19.obj) → Obj.El (q4 (ieval q7 (ieval q12 (ieval q16
                                                                              (ieval q20 j))))) → Scale.R g) (q22 : Plot q21) => have q29 := (fun (q25 : Obj.El q19.obj) => have q26 := (q13 (ieval q16 (ieval q20 q25)) :); have q27 := (q17
                                                                              (ieval q20 q25) :); (@HMeasure.slim_of_testable _ (HDist.measure (HDist.unif (q4 (ieval q7 (ieval q12 (ieval q16 (ieval q20 q25))))))) (q8 (ieval q12 (ieval q16
                                                                              (ieval q20 q25)))) :) :); have q34 := (fun (q30 : Obj.El q19.obj) => have q31 := (q13 (ieval q16 (ieval q20 q30)) :); have q32 := (q17 (ieval q20 q30) :);
                                                                              (@instModMassMeasure (q4 (ieval q7 (ieval q12 (ieval q16 (ieval q20 q30))))) g (HDist.unif (q4 (ieval q7 (ieval q12 (ieval q16 (ieval q20 q30)))))) :) :);
                                                                              have q35 := (Plot.app (@legal_ieval_const q19.obj q15.obj q20 q19) (plot_id q19) :); have q36 := (Plot.app (@legal_ieval_const q15.obj q11.obj q16 q19) q35 :);
                                                                              have q37 := (Plot.app (@legal_ieval_const q11.obj q6.obj q12 q19) q36 :); have q38 := (Plot.app (@legal_ieval_const q6.obj q2.obj q7 q19) q37 :); have q43 := (fun
                                                                              (q39 : Obj.El q19.obj) => have q40 := (q13 (ieval q16 (ieval q20 q39)) :); have q41 := (q17 (ieval q20 q39) :); (@HDist.measure._proof_1 (q4 (ieval q7 (ieval q12
                                                                              (ieval q16 (ieval q20 q39))))) (HDist.unif (q4 (ieval q7 (ieval q12 (ieval q16 (ieval q20 q39)))))) :) :); have q44 := (@legal_auto _ _ _ (instAllLegalEl (fixed
                                                                              (Option Unit))) Transfer.Prog.empty q19 :); have q45 := (Transfer.Prog.plot_push _ (fun ρ => Type u) q44 (Plot.app (Plot.asLegal q5 q19) q38) :); have q48 := (fun
                                                                              (q46 : Obj.El q19.obj) => have q47 := (@HDist.unif._proof_1 _ (q13 (ieval q16 (ieval q20 q46))) (q17 (ieval q20 q46)) :); (HDist.uniform._proof_2 _ q47 :) :);
                                                                              have q51 := (fun (q49 : Obj.El q19.obj) => @HDist.unif._proof_1 _ (q13 (ieval q16 (ieval q20 q49))) (q17 (ieval q20 q49)) :); have q54 := (fun
                                                                              (q52 : Obj.El q19.obj) => @HFinset.univ._proof_2 _ (q13 (ieval q16 (ieval q20 q52))) :); have q56 := (fun (q55 : Obj.El q19.obj) => q13 (ieval q16
                                                                              (ieval q20 q55)) :); have q57 := (@Transfer.Prog.plot_assumeProof _ _ (fun ρ => Finite ρ.2) _ _ q56 q45 :); have q58 := (@Transfer.Prog.plot_push _ _ (fun ρ =>
                                                                              Finset ρ.2) _ _ (fun i => HFinset.univ (q4 (ieval q7 (ieval q12 (ieval q16 (ieval q20 i)))))) q45 (@Transfer.Prog.plot_read _ _ _ _ _ _ q54 q57) :);
                                                                              have q59 := (@Transfer.Prog.plot_assumeProof _ _ (fun ρ => ∃ i, i ∈ ρ.2) _ _ q51 q58 :); have q60 := (@Transfer.Prog.plot_push _ _ (fun ρ => FProb ρ.2) _ _
                                                                              (fun i => HDist.unif (q4 (ieval q7 (ieval q12 (ieval q16 (ieval q20 i)))))) q45 (@Transfer.Prog.plot_read _ _ _ _ _ _ q48 q59) :); (@plot_reval _ _ _ _ q29 _ q34
                                                                              (Plot.app (Plot.asLegal q5 q19) q38) (@Transfer.Prog.plot_read _ _ _ _ _ _ q43 q60) q22 :) :); (@plot_fun q15 (fun i => Obj.El (q4 (ieval q7 (ieval q12
                                                                              (ieval q16 i)))) → Scale.R g) (fun i x => Scale.R g) q24 q23 (fun i => instLawForallHom) (fun i x => Scale.instLawRWitnessInternalSpaceDyn g) (fun i f => rexpect
                                                                              (HDist.unif (q4 (ieval q7 (ieval q12 (ieval q16 i))))) f) q62 :) :); (@plot_fun q11 (fun i => Nonempty (Obj.El (q4 (ieval q7 (ieval q12 i))))) (fun i x => (Obj.El
                                                                              (q4 (ieval q7 (ieval q12 i))) → Scale.R g) → Scale.R g) q10 q65 (fun i => instLawTrivialSpaceUnit (Nonempty (Obj.El (q4 (ieval q7 (ieval q12 i)))))) (fun i x =>
                                                                              instLawForallHom) (fun i [Nonempty (Obj.El (q4 (ieval q7 (ieval q12 i))))] f => rexpect (HDist.unif (q4 (ieval q7 (ieval q12 i)))) f) q64 :) :); (@plot_fun q6
                                                                              (fun i => HFinite (q4 (ieval q7 i))) (fun i x => [Nonempty (Obj.El (q4 (ieval q7 i)))] → (Obj.El (q4 (ieval q7 i)) → Scale.R g) → Scale.R g) q10 q68 (fun i =>
                                                                              instLawTrivialSpaceUnit (HFinite (q4 (ieval q7 i)))) (fun i x => instLawForallHom) (fun i [HFinite (q4 (ieval q7 i))] [Nonempty (Obj.El (q4 (ieval q7 i)))] f =>
                                                                              rexpect (HDist.unif (q4 (ieval q7 i))) f) q67 :) :); (@plot_fun q2 (fun i => Testable (q4 i)) (fun i x => [HFinite (q4 i)] → [Nonempty (Obj.El (q4 i))] → (Obj.El
                                                                              (q4 i) → Scale.R g) → Scale.R g) q10 q71 (fun i => instLawTrivialSpaceUnit (Testable (q4 i))) (fun i x => instLawForallHom) (fun i [Testable (q4 i)] [HFinite
                                                                              (q4 i)] [Nonempty (Obj.El (q4 i))] f => rexpect (HDist.unif (q4 i)) f) q70 :) :);
                                                                              (@plot_fun q1 (fun i => Obj) (fun i x => [Testable x] → [HFinite x] → [Nonempty (Obj.El x)] → (Obj.El x → Scale.R g) → Scale.R g) (internalSpace Dyn)
                                                                                 (Space.hom q10 q71) (fun i => instLawElInternalSpaceDyn (GermKit.U.standard (Type u))) (fun i x => instLawForallHom)
                                                                                 (fun i I [Testable I] [HFinite I] [Nonempty (Obj.El I)] f => rexpect (HDist.unif I) f) q73 :))

variable [Testable I] {f h : I → g.R}

@[simp] theorem ravg_const (a : g.R) : ravg (fun _ : I => a) = a :=
  rexpect_const ..

theorem ravg_add (lf : Legal f) (lh : Legal h) :
    ravg (fun i => f i + h i) = ravg f + ravg h :=
  reval_add _ lf lh

theorem ravg_sub (lf : Legal f) (lh : Legal h) :
    ravg (fun i => f i - h i) = ravg f - ravg h :=
  reval_sub _ lf lh

theorem ravg_mul (a : g.R) (lf : Legal f) :
    ravg (fun i => a * f i) = a * ravg f :=
  reval_mul _ _ lf

theorem ravg_mono (lf : Legal f) (lh : Legal h) (p : ∀ i, f i ≤ h i) :
    ravg f ≤ ravg h :=
  reval_mono _ lf lh p


theorem ravg_lt [g.Small I] (lf : Legal f) (lh : Legal h) (p : ∀ i, f i ≤ h i)
    (e : ∃ i, f i < h i) :
    ravg f < ravg h := by
  rw [ravg,ravg,rexpect_unif lf,rexpect_unif lh]
  have fin : HFinite I := inferInstance
  have ne : Nonempty I := inferInstance
  have b : 1 ≤ (hcard I : ℝˢ) := by
    (suffices q0 : ∀ {x15 : Type u}, (Finite x15) → (Nonempty x15) → @LE.le ℝ _ 1 (Nat.cast (Nat.card x15)) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q4 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
          (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q21 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q19 := (fun (q7 : Reidx q5.stage)
          (q8 : ∀ (i : ShelfModel.Sample), Nonempty (q2 (q5.run (q7.run i)))) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q7.stage) (@Transfer.tr_std q7.stage ℝ 1) :);
          have q10 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q5.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q5) q7) :);
          have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 I) _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard I) _ (fun i => Nat.card (q2 (q5.run (q7.run i))))
          (@Transfer.Prog.models_empty q7.stage) q11 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hcard I)) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast
          (hcard I)) _ (fun i => Nat.cast (Nat.card (q2 (q5.run (q7.run i))))) q9 q13 :); have q15 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q14 :); have q17 := (fun (q16 : ShelfModel.Sample) => q0 (q6 (q7.run q16))
          (q8 q16) :); (Transfer.doneBase q7.stage _ (Transfer.finish _ _ q15 q17) :) :); (Transfer.dischargeProof _ _ _ ne _ (Transfer.tr_nonempty _ _ (Rep.reidx q3 q5)) q19 :) :); (Transfer.dischargeProof _ _ _ fin _ q4 q21 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q22 :)
        exact Transfer.doneClose _ _ q24); rename_i qc3 qc2 qc1 qc0; clear I qc3 qc2 qc1 f h ravg_lt qc0 lf lh p e fin ne; intro I fin ne)
    exact_mod_cast Nat.card_pos (α:=I)
  refine div_lt_div_of_pos_right (Scale.sum_lt lf lh p e) ?_
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := Scale.res g (hnatCast (hcard I))
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Tropic.Step.one q5
   have q7 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => hnatCast (hcard I) - Scale.R.val q2) fun h => q6) (Tropic.fork q5 2 (fun h => Tropic.Op.sub q5 q6 (hnatCast (hcard I))) (Tropic.fork q5 3
     (fun h => hnatCast (hcard I)) fun h => Scale.R.val q2)) }) 2 (Tropic.Op.sub q5 q6 (hnatCast (hcard I))) 11 rfl rfl
   have q8 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => hnatCast (hcard I) - Scale.R.val q2) fun h => q6) (Tropic.fork q5 2 (fun h => Tropic.Op.sub q5 q6 (hnatCast (hcard I))) (Tropic.fork q5 3
     (fun h => hnatCast (hcard I)) fun h => Scale.R.val q2)) }) 3 (hnatCast (hcard I)) 11 rfl rfl
   have q9 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => hnatCast (hcard I) - Scale.R.val q2) fun h => q6) (Tropic.fork q5 2 (fun h => Tropic.Op.sub q5 q6 (hnatCast (hcard I))) (Tropic.fork q5 3
     (fun h => hnatCast (hcard I)) fun h => Scale.R.val q2)) }) 1 q6 11 rfl rfl
   have q10 := Tropic.Lin.radd _ _ _ _ q7 _ _ q8 _ _ q9 (Tropic.Op.subRow q5 q6 (hnatCast (hcard I)))
   have q11 := Tropic.Op.subRow q5 (hnatCast (hcard I)) (Scale.R.val q2)
   have q12 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q5 _ 0 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 4 _ 11 rfl rfl) _ _ q8 q11
   have q13 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzPlus _ _ _ q10 _ q12)
   have q17 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => hnatCast (hcard I) - Scale.R.val q2) fun h => q6) (Tropic.fork q5 2 (fun h => Tropic.Op.sub q5 q6 (hnatCast (hcard I))) (Tropic.fork q5 3
     (fun h => hnatCast (hcard I)) fun h => Scale.R.val q2)) }) 4 (Scale.R.val q2) 11 rfl rfl
   have q20 := @Iff.mp (@LE.le (Hy ℝ) _ 1 (hnatCast (hcard I))) (Tropic.Good q5 true true (Tropic.Op.sub q5 q6 (hnatCast (hcard I)))) (Tropic.Op.leSub q5 q6 (hnatCast (hcard I))) b
   have q21 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => hnatCast (hcard I) - Scale.R.val q2) fun h => q6) (Tropic.fork q5 2 (fun h => Tropic.Op.sub q5 q6 (hnatCast (hcard I))) (Tropic.fork q5 3
     (fun h => hnatCast (hcard I)) fun h => Scale.R.val q2)) }) 0 (hnatCast (hcard I) - Scale.R.val q2) 11 rfl rfl
   have q26 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v g) q6 (hnatCast (hcard I) - Scale.R.val q2)) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx g _) (@Scale.small_mod g I qi1))
   have q29 := Tropic.checked q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => hnatCast (hcard I) - Scale.R.val q2) fun h => q6) (Tropic.fork q5 2 (fun h => Tropic.Op.sub q5 q6 (hnatCast (hcard I))) (Tropic.fork q5 3
     (fun h => hnatCast (hcard I)) fun h => Scale.R.val q2)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) 11 rfl rfl
   have q31 := fun (q1 : ¬0 < q2) => have q16 := (fun (q14 : ¬Tropic.Good q5 true true (Scale.R.val q2)) => q1 (@Iff.mpr _ _ (@RTrop.lt g _ q2) (@Iff.mpr _ _ (@Tropic.Op.ltNot q5 _ _) q14)) :);
     have q18 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q17 (Classical.byContradiction q16) :); have q19 := (Tropic.Lin.plus _ _ _ _ _ q13 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) q18 :); have q24 := (fun
     (q3 : ¬Tropic.Promo q5 true q6 (hnatCast (hcard I) - Scale.R.val q2)) => have q22 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q7 q20) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q21 q3) :); (Tropic.Lin.finish q5
     ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => hnatCast (hcard I) - Scale.R.val q2) fun h => q6) (Tropic.fork q5 2 (fun h => Tropic.Op.sub q5 q6 (hnatCast (hcard I))) (Tropic.fork q5 3 (fun h => hnatCast (hcard I))
     fun h => Scale.R.val q2)) }) true q6 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q5 _ 1 q6 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))))
     (Tropic.Lin.plus _ _ _ _ _ q19 _ q22) 0 (@Tropic.checked q5 _ _ 11 rfl rfl) (Tropic.Step.pos_one q5) :) :); have q25 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q24) :); have q27 := (Tropic.Step.cmp_link _
     (Tropic.Step.two q5) _ _ q25 (Tropic.Step.cmp_z _ _ _ _ q26) :); have q28 := (Tropic.Mag.weak _ _ _ (Tropic.Step.two q5) _ _ q9 _ _ q21 q25 (Tropic.Step.cmp_z _ _ _ _ q26) (Tropic.Mag.twoMark q5 (Scale.v g)) :);
     have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _ q21 _ _ q9 q26 q27 _ q28 q29 :); (Tropic.Mag.finish _ _ q30 :)
   exact Classical.byContradiction q31)

variable {J : Obj.{v}} [HFinite J] [Nonempty J] [Testable J]

private theorem sameProb {ι : Type*} {p q : FProb ι} (h : ∀ f, p.eval f = q.eval f) : p = q := by
  cases p; cases q; congr; exact FMeasure.ext (funext h)

theorem ravg_reindex (k : I → J) (lk : Legal k) (bij : Function.Bijective k)
    {f : J → g.R} (lf : Legal f) :
    ravg (fun i => f (k i)) = ravg f := by
  unfold ravg
  rw [← rexpect_map _ lk lf]
  congr 1
  obtain ⟨k,rfl⟩ := lk.internal
  unfold Function.Bijective Function.Injective Function.Surjective at bij
  (suffices q0 : ∀ {x18 : Type u}, ∀ {x19 : Type v}, ∀ (x20 : x18 → x19), ((∀ ⦃a₁ a₂ : x18⦄, x20 a₁ = x20 a₂ → a₁ = a₂) ∧ ∀ (b : x19), ∃ a, x20 a = b) → ∀ [x22 : Finite x18], ∀ (capture : @Exists x18 (fun (i : x18) => @Membership.mem x18
     (Finset x18) _ (@Finset.univ x18 (@Fintype.ofFinite x18 (HFinset.univ._proof_1 ⟨⟨PUnit.unit, x18⟩, x22⟩))) i)), ∀ [x24 : Finite x19], ∀ (x25 : @Exists x19 (fun (i : x19) => @Membership.mem x19 (Finset x19) _ (@Finset.univ x19
     (@Fintype.ofFinite x19 (HFinset.univ._proof_1 ⟨⟨PUnit.unit, x19⟩, x24⟩))) i)), @Eq (FProb x19) (@FProb.map x18 x19 (@FProb.uniform x18 (@Finset.univ x18 (@Fintype.ofFinite x18 (HFinset.univ._proof_1 ⟨⟨PUnit.unit, x18⟩, x22⟩)))
     (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type u) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type u) (fun ρ => Finset ρ.2) (⟨PUnit.unit, x18⟩) (@Finset.univ x18 (@Fintype.ofFinite x18
     (HFinset.univ._proof_1 ⟨⟨PUnit.unit, x18⟩, x22⟩)))) capture))) (fun x => x20 x)) (@FProb.uniform x19 (@Finset.univ x19 (@Fintype.ofFinite x19 (HFinset.univ._proof_1 ⟨⟨PUnit.unit, x19⟩, x24⟩))) (@HDist.uniform._proof_1 (@Subtype.mk
     ((ρ : (_ : PUnit.{1}) × Type v) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type v) (fun ρ => Finset ρ.2) (⟨PUnit.unit, x19⟩) (@Finset.univ x19 (@Fintype.ofFinite x19 (HFinset.univ._proof_1
     ⟨⟨PUnit.unit, x19⟩, x24⟩)))) x25))) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 _ qi3 qi4 _
      let q62 := Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I
      let q85 := Transfer.Prog.push PUnit.{1} (fun ρ => Type v) (GermKit.U.standard (Type v)) Transfer.Prog.empty J
      have q98 := HDist.uniform._proof_2 _ (@HDist.unif._proof_1 _ qi1 qi2)
      have q123 := HDist.uniform._proof_2 _ (@HDist.unif._proof_1 _ qi3 qi4)
      have q150 := fun (q1 : ShelfModel.Stage) => have q148 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q146 := (fun (q4 : ShelfModel.Sample → Type v) (q5 : Rep q1 J q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ q4 q6 q5 :);
        have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q145 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q2 (q9.run i) → q4 (q9.run i)) (q11 : Rep q9.stage k q10) => have q31 := (fun
        (q12 : Obj.El I) (q13 : Reidx q9.stage) (q14 : (i : ShelfModel.Sample) → q2 (q9.run (q13.run i))) (q15 : Rep q13.stage q12 q14) => have q29 := (fun (q16 : Obj.El I) (q17 : Reidx q13.stage) (q18 : (i : ShelfModel.Sample) → q2 (q9.run
        (q13.run (q17.run i)))) (q19 : Rep q17.stage q16 q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q9.run (q13.run (q17.run i))))
        (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q13) q17) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q4 (q9.run (q13.run
        (q17.run i)))) q20 (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q13) q17) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I J) _ k _ (fun i => q10 (q13.run (q17.run i))) q21 (@Rep.reidx _ _ _ k _
        (@Rep.reidx _ _ _ k q10 q11 q13) q17) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q12 _ (fun i => q14 (q17.run i)) q22 (Rep.reidx q15 q17) :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 I J k q12) _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q16 _ q18 q22 q19 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I J k q16) _ q25 :);
        have q27 := (Transfer.tr_eq _ _ (ieval k q12) (ieval k q16) _ _ q24 q26 :); have q28 := (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx q15 q17) q19 :); (Transfer.tr_arrow _ _ _ _ q27 q28 :) :); (Transfer.tr_all _ _ (fun ⦃a₂⦄ =>
        ieval k q12 = ieval k a₂ → q12 = a₂) (fun i ⦃a₂⦄ => q10 (q13.run i) (q14 i) = q10 (q13.run i) a₂ → q14 i = a₂) (Rep.reidx (Rep.reidx q3 q9) q13) q29 :) :); have q32 := (Transfer.tr_all _ _ (fun ⦃a₁⦄ =>
        ∀ ⦃a₂ : Obj.El I⦄, ieval k a₁ = ieval k a₂ → a₁ = a₂) (fun i ⦃a₁⦄ => ∀ ⦃a₂ : q2 (q9.run i)⦄, q10 i a₁ = q10 i a₂ → a₁ = a₂) (Rep.reidx q3 q9) q31 :); have q49 := (fun (q33 : Obj.El J) (q34 : Reidx q9.stage)
        (q35 : (i : ShelfModel.Sample) → q4 (q9.run (q34.run i))) (q36 : Rep q34.stage q33 q35) => have q47 := (fun (q37 : Obj.El I) (q38 : Reidx q34.stage) (q39 : (i : ShelfModel.Sample) → q2 (q9.run (q34.run (q38.run i))))
        (q40 : Rep q38.stage q37 q39) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q9.run (q34.run (q38.run i)))) (@Transfer.Prog.models_empty q38.stage) (Rep.reidx
        (Rep.reidx (Rep.reidx q3 q9) q34) q38) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q4 (q9.run (q34.run (q38.run i)))) q41 (Rep.reidx (Rep.reidx
        (Rep.reidx q5 q9) q34) q38) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I J) _ k _ (fun i => q10 (q34.run (q38.run i))) q42 (Rep.reidx (Rep.reidx q11 q34) q38) :);
        have q44 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q37 _ q39 q43 q40 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I J k q37) _ q44 :); (Transfer.tr_eq _ _ (ieval k q37) _ _ _ q45
        (Rep.reidx q36 q38) :) :); (Transfer.tr_ex _ _ (fun a => ieval k a = q33) (fun i a => q10 (q34.run i) a = q35 i) (Rep.reidx (Rep.reidx q3 q9) q34) q47 :) :); have q50 := (Transfer.tr_all _ _ (fun b => ∃ a, ieval k a = b) (fun i b =>
        ∃ a, q10 i a = b) (Rep.reidx q5 q9) q49 :); have q143 := (fun (q51 : Reidx q9.stage) (q52 : ∀ (i : ShelfModel.Sample), (∀ ⦃a₁ a₂ : q2 (q9.run (q51.run i))⦄, q10 (q51.run i) a₁ = q10 (q51.run i) a₂ → a₁ = a₂) ∧ ∀ (b : q4 (q9.run
        (q51.run i))), ∃ a, q10 (q51.run i) a = b) => have q53 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx _ _ _ I _ (Rep.reidx q3 q9) q51))) :); have q142 := (fun (q54 : Reidx q51.stage) (q55 : ∀ (i : ShelfModel.Sample), Finite (q2 (q9.run (q51.run (q54.run i))))) => have q70 := (fun (q56 : Obj.El I) (q57 : Reidx q54.stage)
        (q58 : (i : ShelfModel.Sample) → q2 (q9.run (q51.run (q54.run (q57.run i))))) (q59 : Rep q57.stage q56 q58) => have q61 := (fun (q60 : ShelfModel.Sample) => q55 (q57.run q60) :);
        have q63 := (@Transfer.Prog.models_assumeProof q57.stage ((_ : PUnit.{1}) × Type u) (fun ρ => Finite ρ.2) _ q62 qi1 (fun i => ⟨PUnit.unit, q2 (q9.run (q51.run (q54.run (q57.run i))))⟩) q61 (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ I _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q51) q54) q57)) :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.univ._proof_2 _ qi1) _ q63 :);
        have q65 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q51) q54) q57 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q9.run (q51.run (q54.run (q57.run i)))))
        (@Transfer.Prog.models_empty q57.stage) q65 :); have q67 := (@Transfer.Prog.models_push q57.stage ((_ : PUnit.{1}) × Type u) (fun ρ => Finset ρ.2) (HFinset I) q62 (HFinset.univ I) (fun i => ⟨PUnit.unit, q2 (q9.run (q51.run (q54.run
        (q57.run i))))⟩) (fun (i : ShelfModel.Sample) => @Finset.univ (q2 (q9.run (q51.run (q54.run (q57.run i))))) (Fintype.ofFinite (q2 (q9.run (q51.run (q54.run (q57.run i))))))) q66 q64 :); have q68 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.2) I _ q56 _ q58 q67 q59 :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q68 :) :); have q71 := (@Transfer.tr_ex q54.stage I (fun i => q2 (q9.run (q51.run (q54.run i)))) (fun i => i ∈ HFinset.univ I) (fun
        (i : ShelfModel.Sample) => fun (x42 : q2 (q9.run (q51.run (q54.run i)))) => @Membership.mem (q2 (q9.run (q51.run (q54.run i)))) (Finset (q2 (q9.run (q51.run (q54.run i))))) _ (@Finset.univ (q2 (q9.run (q51.run (q54.run i))))
        (Fintype.ofFinite (q2 (q9.run (q51.run (q54.run i)))))) x42) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q51) q54) q70 :); have q140 := (fun (q72 : Reidx q54.stage) (q73 : ∀ (i : ShelfModel.Sample), @Exists (q2 (q9.run (q51.run (q54.run
        (q72.run i))))) (fun (x44 : q2 (q9.run (q51.run (q54.run (q72.run i))))) => @Membership.mem (q2 (q9.run (q51.run (q54.run (q72.run i))))) (Finset (q2 (q9.run (q51.run (q54.run (q72.run i)))))) _ (@Finset.univ (q2 (q9.run (q51.run
        (q54.run (q72.run i))))) (Fintype.ofFinite (q2 (q9.run (q51.run (q54.run (q72.run i))))))) x44)) => have q74 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q51) q54) q72 :); have q75 := (Transfer.Prog.models_push _ (fun ρ =>
        Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q4 (q9.run (q51.run (q54.run (q72.run i))))) (@Transfer.Prog.models_empty q72.stage) q74 :); have q76 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q75 :);
        have q138 := (fun (q77 : Reidx q72.stage) (q78 : ∀ (i : ShelfModel.Sample), Finite (q4 (q9.run (q51.run (q54.run (q72.run (q77.run i))))))) => have q92 := (fun (q79 : Obj.El J) (q80 : Reidx q77.stage)
        (q81 : (i : ShelfModel.Sample) → q4 (q9.run (q51.run (q54.run (q72.run (q77.run (q80.run i))))))) (q82 : Rep q80.stage q79 q81) => have q84 := (fun (q83 : ShelfModel.Sample) => q78 (q80.run q83) :);
        have q86 := (@Transfer.Prog.models_assumeProof q80.stage ((_ : PUnit.{1}) × Type v) (fun ρ => Finite ρ.2) _ q85 qi3 (fun i => ⟨PUnit.unit, q4 (q9.run (q51.run (q54.run (q72.run (q77.run (q80.run i))))))⟩) q84
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ J _ (@Rep.reidx _ _ _ J _ q74 q77) q80)) :); have q87 := (Transfer.Prog.rep_read _ _ _ _ _
        (@HFinset.univ._proof_2 _ qi3) _ q86 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q4 (q9.run (q51.run (q54.run (q72.run (q77.run (q80.run i)))))))
        (@Transfer.Prog.models_empty q80.stage) (@Rep.reidx _ _ _ J _ (@Rep.reidx _ _ _ J _ q74 q77) q80) :); have q89 := (@Transfer.Prog.models_push q80.stage ((_ : PUnit.{1}) × Type v) (fun ρ => Finset ρ.2) (HFinset J) q85
        (HFinset.univ J) (fun i => ⟨PUnit.unit, q4 (q9.run (q51.run (q54.run (q72.run (q77.run (q80.run i))))))⟩) (fun (i : ShelfModel.Sample) => @Finset.univ (q4 (q9.run (q51.run (q54.run (q72.run (q77.run (q80.run i)))))))
        (Fintype.ofFinite (q4 (q9.run (q51.run (q54.run (q72.run (q77.run (q80.run i))))))))) q88 q87 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) J _ q79 _ q81 q89 q82 :); (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.2 ∈ ρ.1.2) _ _ q90 :) :); have q93 := (@Transfer.tr_ex q77.stage J (fun i => q4 (q9.run (q51.run (q54.run (q72.run (q77.run i)))))) (fun i => i ∈ HFinset.univ J) (fun (i : ShelfModel.Sample) => fun (x52 : q4 (q9.run (q51.run
        (q54.run (q72.run (q77.run i)))))) => @Membership.mem (q4 (q9.run (q51.run (q54.run (q72.run (q77.run i)))))) (Finset (q4 (q9.run (q51.run (q54.run (q72.run (q77.run i))))))) _ (@Finset.univ (q4 (q9.run (q51.run (q54.run (q72.run
        (q77.run i)))))) (Fintype.ofFinite (q4 (q9.run (q51.run (q54.run (q72.run (q77.run i)))))))) x52) (@Rep.reidx _ _ _ J _ q74 q77) q92 :); have q115 := (Rep.reidx (@Rep.reidx _ _ _ k _ (@Rep.reidx _ _ _ k _
        (@Rep.reidx _ _ _ k q10 q11 q51) q54) q72) q77 :); have q136 := (fun (q94 : Reidx q77.stage) (q95 : ∀ (i : ShelfModel.Sample), @Exists (q4 (q9.run (q51.run (q54.run (q72.run (q77.run (q94.run i))))))) (fun (x54 : q4 (q9.run (q51.run
        (q54.run (q72.run (q77.run (q94.run i))))))) => @Membership.mem (q4 (q9.run (q51.run (q54.run (q72.run (q77.run (q94.run i))))))) (Finset (q4 (q9.run (q51.run (q54.run (q72.run (q77.run (q94.run i)))))))) _ (@Finset.univ (q4 (q9.run
        (q51.run (q54.run (q72.run (q77.run (q94.run i))))))) (Fintype.ofFinite (q4 (q9.run (q51.run (q54.run (q72.run (q77.run (q94.run i))))))))) x54)) => have q96 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard
        (Type u)) _ I _ (fun i => q2 (q9.run (q51.run (q54.run (q72.run (q77.run (q94.run i))))))) (@Transfer.Prog.models_empty q94.stage) (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q9) q51) q54) q72) q77) q94) :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q4 (q9.run (q51.run (q54.run (q72.run (q77.run (q94.run i))))))) q96
        (@Rep.reidx _ _ _ J _ (@Rep.reidx _ _ _ J _ q74 q77) q94) :); have q100 := (fun (q99 : ShelfModel.Sample) => q73 (q77.run (q94.run q99)) :); have q102 := (fun (q101 : ShelfModel.Sample) => q55 (q72.run (q77.run (q94.run q101))) :);
        have q103 := (@Transfer.Prog.models_assumeProof q94.stage ((_ : PUnit.{1}) × Type u) (fun ρ => Finite ρ.2) _ q62 qi1 (fun i => ⟨PUnit.unit, q2 (q9.run (q51.run (q54.run (q72.run (q77.run (q94.run i))))))⟩) q102 q96 :);
        have q104 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.univ._proof_2 _ qi1) _ q103 :); have q105 := (@Transfer.Prog.models_push q94.stage ((_ : PUnit.{1}) × Type u) (fun ρ => Finset ρ.2) (HFinset I) q62 (HFinset.univ I) (fun i =>
        ⟨PUnit.unit, q2 (q9.run (q51.run (q54.run (q72.run (q77.run (q94.run i))))))⟩) (fun (i : ShelfModel.Sample) => @Finset.univ (q2 (q9.run (q51.run (q54.run (q72.run (q77.run (q94.run i))))))) (Fintype.ofFinite (q2 (q9.run (q51.run
        (q54.run (q72.run (q77.run (q94.run i))))))))) q96 q104 :); have q106 := (@Transfer.Prog.models_assumeProof q94.stage ((ρ : (_ : PUnit.{1}) × Type u) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (∃ i, i ∈ HFinset.univ I)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Finset ρ.2) (HFinset I) q62 (HFinset.univ I)) (@HDist.unif._proof_1 _ qi1 qi2) (fun (i : ShelfModel.Sample) => @Sigma.mk ((_ : PUnit.{1}) × Type u) (fun ρ => Finset ρ.2)
        (⟨PUnit.unit, q2 (q9.run (q51.run (q54.run (q72.run (q77.run (q94.run i))))))⟩) (@Finset.univ (q2 (q9.run (q51.run (q54.run (q72.run (q77.run (q94.run i))))))) (Fintype.ofFinite (q2 (q9.run (q51.run (q54.run (q72.run (q77.run
        (q94.run i)))))))))) q100 q105 :); have q107 := (@Transfer.Prog.models_push q94.stage ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => FProb ρ.1.2) (HDist I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Type v)
        (GermKit.U.standard (Type v)) q62 J) (HDist.unif I) (fun i => ⟨⟨PUnit.unit, q2 (q9.run (q51.run (q54.run (q72.run (q77.run (q94.run i))))))⟩, q4 (q9.run (q51.run (q54.run (q72.run (q77.run (q94.run i))))))⟩) (fun
        (i : ShelfModel.Sample) => @FProb.uniform (q2 (q9.run (q51.run (q54.run (q72.run (q77.run (q94.run i))))))) (@Finset.univ (q2 (q9.run (q51.run (q54.run (q72.run (q77.run (q94.run i))))))) (Fintype.ofFinite (q2 (q9.run (q51.run
        (q54.run (q72.run (q77.run (q94.run i))))))))) (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type u) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type u) (fun ρ => Finset ρ.2) (⟨PUnit.unit, q2
        (q9.run (q51.run (q54.run (q72.run (q77.run (q94.run i))))))⟩) (@Finset.univ (q2 (q9.run (q51.run (q54.run (q72.run (q77.run (q94.run i))))))) (Fintype.ofFinite (q2 (q9.run (q51.run (q54.run (q72.run (q77.run (q94.run i))))))))))
        (q73 (q77.run (q94.run i)))))) q97 (Transfer.Prog.rep_read _ _ _ _ _ q98 _ q106) :); have q119 := (fun (q108 : Obj.El I) (q109 : Reidx q94.stage) (q110 : (i : ShelfModel.Sample) → q2 (q9.run (q51.run (q54.run (q72.run (q77.run
        (q94.run (q109.run i)))))))) (q111 : Rep q109.stage q108 q110) => have q112 := (Rep.reidx (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q51) q54) q72) q77) q94) q109 :);
        have q113 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q9.run (q51.run (q54.run (q72.run (q77.run (q94.run (q109.run i)))))))) (@Transfer.Prog.models_empty q109.stage) q112 :);
        have q114 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q4 (q9.run (q51.run (q54.run (q72.run (q77.run (q94.run (q109.run i)))))))) q113 (@Rep.reidx _ _ _ J _ (@Rep.reidx _ _ _ J _
        (@Rep.reidx _ _ _ J _ q74 q77) q94) q109) :); have q116 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I J) _ k _ (fun i => q10 (q51.run (q54.run (q72.run (q77.run (q94.run (q109.run i))))))) q114 (Rep.reidx
        (Rep.reidx q115 q94) q109) :); have q117 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q108 _ q110 q116 q111 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I J k q108) _ q117 :) :); have q120 := (opack_rep _ _
        (ieval k) _ _ (fun i x => q10 (q51.run (q54.run (q72.run (q77.run (q94.run i))))) x) (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q51) q54) q72) q77) q94)
        (@Rep.reidx _ _ _ J _ (@Rep.reidx _ _ _ J _ q74 q77) q94) q119 :); have q121 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ρ.1.2) (Arr I J) _ (opack (ieval k)) _ (fun i x => q10 (q51.run (q54.run (q72.run (q77.run
        (q94.run i))))) x) q107 q120 :); have q122 := (Transfer.Prog.rep_read _ _ _ _ _ (@HDist.map._proof_1 I J (HDist.unif I) (ieval k)) _ q121 :); have q125 := (fun (q124 : ShelfModel.Sample) => q78 (q94.run q124) :);
        have q126 := (@Transfer.Prog.models_assumeProof q94.stage ((_ : PUnit.{1}) × Type v) (fun ρ => Finite ρ.2) _ q85 qi3 (fun i => ⟨PUnit.unit, q4 (q9.run (q51.run (q54.run (q72.run (q77.run (q94.run i))))))⟩) q125
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty q94.stage) (@Rep.reidx _ _ _ J _ (@Rep.reidx _ _ _ J _ q74 q77) q94)) :); have q127 := (Transfer.Prog.rep_read _ _ _ _ _
        (@HFinset.univ._proof_2 _ qi3) _ q126 :); have q128 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q4 (q9.run (q51.run (q54.run (q72.run (q77.run (q94.run i)))))))
        (@Transfer.Prog.models_empty q94.stage) (@Rep.reidx _ _ _ J _ (@Rep.reidx _ _ _ J _ q74 q77) q94) :); have q129 := (@Transfer.Prog.models_push q94.stage ((_ : PUnit.{1}) × Type v) (fun ρ => Finset ρ.2) (HFinset J) q85
        (HFinset.univ J) (fun i => ⟨PUnit.unit, q4 (q9.run (q51.run (q54.run (q72.run (q77.run (q94.run i))))))⟩) (fun (i : ShelfModel.Sample) => @Finset.univ (q4 (q9.run (q51.run (q54.run (q72.run (q77.run (q94.run i)))))))
        (Fintype.ofFinite (q4 (q9.run (q51.run (q54.run (q72.run (q77.run (q94.run i))))))))) q128 q127 :); have q130 := (@Transfer.Prog.models_assumeProof q94.stage ((ρ : (_ : PUnit.{1}) × Type v) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2)
        (∃ i, i ∈ HFinset.univ J) (Transfer.Prog.push ((_ : PUnit.{1}) × Type v) (fun ρ => Finset ρ.2) (HFinset J) q85 (HFinset.univ J)) (@HDist.unif._proof_1 _ qi3 qi4) (fun (i : ShelfModel.Sample) => @Sigma.mk ((_ : PUnit.{1}) × Type v)
        (fun ρ => Finset ρ.2) (⟨PUnit.unit, q4 (q9.run (q51.run (q54.run (q72.run (q77.run (q94.run i))))))⟩) (@Finset.univ (q4 (q9.run (q51.run (q54.run (q72.run (q77.run (q94.run i))))))) (Fintype.ofFinite (q4 (q9.run (q51.run (q54.run
        (q72.run (q77.run (q94.run i)))))))))) q95 q129 :); have q131 := (Transfer.tr_eq _ _ (HDist.map (HDist.unif I) (ieval k)) (HDist.unif J) _ _ q122 (Transfer.Prog.rep_read _ _ _ _ _ q123 _ q130) :); have q134 := (fun
        (q132 : ShelfModel.Sample) => @q0 _ _ _ (q52 (q54.run (q72.run (q77.run (q94.run q132))))) (q55 (q72.run (q77.run (q94.run q132)))) (q73 (q77.run (q94.run q132))) (q78 (q94.run q132)) (q95 q132) :); (Transfer.doneBase q94.stage _
        (Transfer.finish _ _ q131 q134) :) :); (Transfer.dischargeProof _ _ _ (id (@HDist.unif._proof_1 _ qi3 qi4)) _ q93 q136 :) :); (Transfer.dischargeProof _ _ _ qi3 _ (Transfer.tr_fact (IsHFinite J) _ q76) q138 :) :);
        (Transfer.dischargeProof _ _ _ (id (@HDist.unif._proof_1 _ qi1 qi2)) _ q71 q140 :) :); (Transfer.dischargeProof _ _ _ qi1 _ q53 q142 :) :); (Transfer.dischargeProof _ _ _ bij _ (Transfer.tr_and _ _ _ _ q32 q50) q143 :) :);
        (Transfer.discharge _ _ (Arr I J) _ _ q8 q145 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (v + 1)) (Type v)) q146 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q148 :)
      exact Transfer.doneClose _ _ q150); rename_i qc5 qc4 qc3 qc2 qc1 qc0; clear I qc5 qc4 qc3 J qc2 qc1 qc0 ravg_reindex f lf k lk bij; intro I J k bij _ capture _ capture)

  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  let e := Equiv.ofBijective k bij
  refine sameProb fun f => ?_
  simp only [FProb.map,FMeasure.eval_map,FProb.eval_uniform,Finset.card_univ]
  rw [Fintype.card_congr e]
  congr 1
  exact e.sum_comp f

theorem ravg_prod [Nonempty (I ×ᵢ J)] [Testable (I ×ᵢ J)]
    {f : (I ×ᵢ J) → g.R} (lf : Legal f) :
    ravg f = ravg fun i => ravg fun j => f (ipair i j) := by
  unfold ravg
  rw [← rexpect_prod _ _ lf]
  congr 1
  (suffices q0 : ∀ {x14 : Type u}, ∀ {x15 : Type v}, ∀ (capture : Finite (x14 × x15)), ∀ (x17 : @Exists (x14 × x15) (fun (i : x14 × x15) => @Membership.mem (x14 × x15) (Finset (x14 × x15)) _ (@Finset.univ (x14 × x15) (@Fintype.ofFinite
     (x14 × x15) (HFinset.univ._proof_1 ⟨⟨PUnit.unit, x14 × x15⟩, capture⟩))) i)), ∀ [x18 : Finite x14], ∀ (x19 : @Exists x14 (fun (i : x14) => @Membership.mem x14 (Finset x14) _ (@Finset.univ x14 (@Fintype.ofFinite x14
     (HFinset.univ._proof_1 ⟨⟨PUnit.unit, x14⟩, x18⟩))) i)), ∀ [x20 : Finite x15], ∀ (x21 : @Exists x15 (fun (i : x15) => @Membership.mem x15 (Finset x15) _ (@Finset.univ x15 (@Fintype.ofFinite x15 (HFinset.univ._proof_1
     ⟨⟨PUnit.unit, x15⟩, x20⟩))) i)), @Eq (FProb (x14 × x15)) (@FProb.uniform (x14 × x15) (@Finset.univ (x14 × x15) (@Fintype.ofFinite (x14 × x15) (HFinset.univ._proof_1 ⟨⟨PUnit.unit, x14 × x15⟩, capture⟩))) (@HDist.uniform._proof_1
     (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type (max u v)) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type (max u v)) (fun ρ => Finset ρ.2) (⟨PUnit.unit, x14 × x15⟩) (@Finset.univ (x14 × x15) (@Fintype.ofFinite
     (x14 × x15) (HFinset.univ._proof_1 ⟨⟨PUnit.unit, x14 × x15⟩, capture⟩)))) x17))) (@FProb.prod x14 x15 (@FProb.uniform x14 (@Finset.univ x14 (@Fintype.ofFinite x14 (HFinset.univ._proof_1 ⟨⟨PUnit.unit, x14⟩, x18⟩)))
     (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type u) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type u) (fun ρ => Finset ρ.2) (⟨PUnit.unit, x14⟩) (@Finset.univ x14 (@Fintype.ofFinite x14
     (HFinset.univ._proof_1 ⟨⟨PUnit.unit, x14⟩, x18⟩)))) x19))) (@FProb.uniform x15 (@Finset.univ x15 (@Fintype.ofFinite x15 (HFinset.univ._proof_1 ⟨⟨PUnit.unit, x15⟩, x20⟩))) (@HDist.uniform._proof_1 (@Subtype.mk
     ((ρ : (_ : PUnit.{1}) × Type v) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type v) (fun ρ => Finset ρ.2) (⟨PUnit.unit, x15⟩) (@Finset.univ x15 (@Fintype.ofFinite x15 (HFinset.univ._proof_1
     ⟨⟨PUnit.unit, x15⟩, x20⟩)))) x21)))) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 _ qi3 qi4 _ qi5 _
      let q6 := ProdObj I J
      have q14 := @HDist.unif._proof_1 _ (@instHFiniteProdObj _ _ qi1 qi3) qi5
      have q26 := @HFinset.univ._proof_2 _ (@instHFiniteProdObj _ _ qi1 qi3)
      let q29 := Transfer.Prog.push PUnit.{1} (fun ρ => Type (max u v)) (GermKit.U.standard (Type (max u v))) Transfer.Prog.empty q6
      have q31 := @instHFiniteProdObj _ _ qi1 qi3
      let q48 := Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I
      let q71 := Transfer.Prog.push PUnit.{1} (fun ρ => Type v) (GermKit.U.standard (Type v)) Transfer.Prog.empty J
      have q96 := @HDist.prod._proof_1 I J (HDist.unif I) (HDist.unif J)
      have q97 := HDist.uniform._proof_2 _ (@HDist.unif._proof_1 _ qi1 qi2)
      have q107 := HDist.uniform._proof_2 _ (@HDist.unif._proof_1 _ qi3 qi4)
      have q137 := fun (q1 : ShelfModel.Stage) => have q135 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 I q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q133 := (fun (q4 : ShelfModel.Sample → Type v) (q5 : Rep q1 J q4) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ q4 q7 q5 :);
        have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type (max u v)) (GermKit.U.standard (Type (max u v))) _ q6 _ (fun i => q2 i × q4 i)
        (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q10 :); have q131 := (fun (q12 : Reidx q1) (q13 : ∀ (i : ShelfModel.Sample), Finite (q2 (q12.run i) × q4 (q12.run i))) =>
        have q15 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q3 q12) :); have q16 := (Transfer.Prog.models_push _
        (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q4 (q12.run i)) q15 (Rep.reidx q5 q12) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q16 :); have q35 := (fun (q18 : Obj.El q6)
        (q19 : Reidx q12.stage) (q20 : (i : ShelfModel.Sample) → q2 (q12.run (q19.run i)) × q4 (q12.run (q19.run i))) (q21 : Rep q19.stage q18 q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard
        (Type u)) _ I _ (fun i => q2 (q12.run (q19.run i))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx q3 q12) q19) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _
        (fun i => q4 (q12.run (q19.run i))) q22 (Rep.reidx (Rep.reidx q5 q12) q19) :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type (max u v))
        (GermKit.U.standard (Type (max u v))) _ q6 _ (fun i => q2 (q12.run (q19.run i)) × q4 (q12.run (q19.run i))) (@Transfer.Prog.models_empty q19.stage) q24 :); have q28 := (fun (q27 : ShelfModel.Sample) => q13 (q19.run q27) :);
        have q30 := (@Transfer.Prog.models_assumeProof q19.stage ((_ : PUnit.{1}) × Type (max u v)) (fun ρ => Finite ρ.2) _ q29 (@instHFiniteProdObj _ _ qi1 qi3) (fun i => ⟨PUnit.unit, q2 (q12.run (q19.run i)) × q4 (q12.run
        (q19.run i))⟩) q28 q25 :); have q32 := (@Transfer.Prog.models_push q19.stage ((_ : PUnit.{1}) × Type (max u v)) (fun ρ => Finset ρ.2) (HFinset q6) q29 (HFinset.univ q6) (fun i => ⟨PUnit.unit, q2 (q12.run (q19.run i)) × q4 (q12.run
        (q19.run i))⟩) (fun (i : ShelfModel.Sample) => @Finset.univ (q2 (q12.run (q19.run i)) × q4 (q12.run (q19.run i))) (Fintype.ofFinite (q2 (q12.run (q19.run i)) × q4 (q12.run (q19.run i))))) q25
        (Transfer.Prog.rep_read _ _ _ _ _ q26 _ q30) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q6 _ q18 _ q20 q32 q21 :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q33 :) :);
        have q36 := (@Transfer.tr_ex q12.stage q6 (fun i => q2 (q12.run i) × q4 (q12.run i)) (fun i => i ∈ HFinset.univ q6) (fun (i : ShelfModel.Sample) => fun (x37 : q2 (q12.run i) × q4 (q12.run i)) => @Membership.mem (q2 (q12.run i) × q4
        (q12.run i)) (Finset (q2 (q12.run i) × q4 (q12.run i))) _ (@Finset.univ (q2 (q12.run i) × q4 (q12.run i)) (Fintype.ofFinite (q2 (q12.run i) × q4 (q12.run i)))) x37) q17 q35 :); have q129 := (fun (q37 : Reidx q12.stage)
        (q38 : ∀ (i : ShelfModel.Sample), @Exists (q2 (q12.run (q37.run i)) × q4 (q12.run (q37.run i))) (fun (x39 : q2 (q12.run (q37.run i)) × q4 (q12.run (q37.run i))) => @Membership.mem (q2 (q12.run (q37.run i)) × q4 (q12.run
        (q37.run i))) (Finset (q2 (q12.run (q37.run i)) × q4 (q12.run (q37.run i)))) _ (@Finset.univ (q2 (q12.run (q37.run i)) × q4 (q12.run (q37.run i))) (Fintype.ofFinite (q2 (q12.run (q37.run i)) × q4 (q12.run (q37.run i))))) x39)) =>
        have q39 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ I _ (Rep.reidx q3 q12) q37))) :);
        have q128 := (fun (q40 : Reidx q37.stage) (q41 : ∀ (i : ShelfModel.Sample), Finite (q2 (q12.run (q37.run (q40.run i))))) => have q56 := (fun (q42 : Obj.El I) (q43 : Reidx q40.stage) (q44 : (i : ShelfModel.Sample) → q2 (q12.run
        (q37.run (q40.run (q43.run i))))) (q45 : Rep q43.stage q42 q44) => have q47 := (fun (q46 : ShelfModel.Sample) => q41 (q43.run q46) :); have q49 := (@Transfer.Prog.models_assumeProof q43.stage ((_ : PUnit.{1}) × Type u) (fun ρ =>
        Finite ρ.2) _ q48 qi1 (fun i => ⟨PUnit.unit, q2 (q12.run (q37.run (q40.run (q43.run i))))⟩) q47 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ I _ (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q12) q37) q40) q43)) :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.univ._proof_2 _ qi1) _ q49 :); have q51 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q12) q37) q40) q43 :);
        have q52 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q12.run (q37.run (q40.run (q43.run i))))) (@Transfer.Prog.models_empty q43.stage) q51 :);
        have q53 := (@Transfer.Prog.models_push q43.stage ((_ : PUnit.{1}) × Type u) (fun ρ => Finset ρ.2) (HFinset I) q48 (HFinset.univ I) (fun i => ⟨PUnit.unit, q2 (q12.run (q37.run (q40.run (q43.run i))))⟩) (fun
        (i : ShelfModel.Sample) => @Finset.univ (q2 (q12.run (q37.run (q40.run (q43.run i))))) (Fintype.ofFinite (q2 (q12.run (q37.run (q40.run (q43.run i))))))) q52 q50 :); have q54 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2) I _ q42 _ q44 q53 q45 :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q54 :) :); have q57 := (@Transfer.tr_ex q40.stage I (fun i => q2 (q12.run (q37.run (q40.run i)))) (fun i => i ∈ HFinset.univ I) (fun
        (i : ShelfModel.Sample) => fun (x45 : q2 (q12.run (q37.run (q40.run i)))) => @Membership.mem (q2 (q12.run (q37.run (q40.run i)))) (Finset (q2 (q12.run (q37.run (q40.run i))))) _ (@Finset.univ (q2 (q12.run (q37.run (q40.run i))))
        (Fintype.ofFinite (q2 (q12.run (q37.run (q40.run i)))))) x45) (Rep.reidx (Rep.reidx (Rep.reidx q3 q12) q37) q40) q56 :); have q126 := (fun (q58 : Reidx q40.stage) (q59 : ∀ (i : ShelfModel.Sample), @Exists (q2 (q12.run (q37.run
        (q40.run (q58.run i))))) (fun (x47 : q2 (q12.run (q37.run (q40.run (q58.run i))))) => @Membership.mem (q2 (q12.run (q37.run (q40.run (q58.run i))))) (Finset (q2 (q12.run (q37.run (q40.run (q58.run i)))))) _ (@Finset.univ (q2
        (q12.run (q37.run (q40.run (q58.run i))))) (Fintype.ofFinite (q2 (q12.run (q37.run (q40.run (q58.run i))))))) x47)) => have q60 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q12) q37) q40) q58 :);
        have q61 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q4 (q12.run (q37.run (q40.run (q58.run i))))) (@Transfer.Prog.models_empty q58.stage) q60 :);
        have q62 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q61 :); have q124 := (fun (q63 : Reidx q58.stage) (q64 : ∀ (i : ShelfModel.Sample), Finite (q4 (q12.run (q37.run (q40.run (q58.run (q63.run i))))))) =>
        have q78 := (fun (q65 : Obj.El J) (q66 : Reidx q63.stage) (q67 : (i : ShelfModel.Sample) → q4 (q12.run (q37.run (q40.run (q58.run (q63.run (q66.run i))))))) (q68 : Rep q66.stage q65 q67) => have q70 := (fun
        (q69 : ShelfModel.Sample) => q64 (q66.run q69) :); have q72 := (@Transfer.Prog.models_assumeProof q66.stage ((_ : PUnit.{1}) × Type v) (fun ρ => Finite ρ.2) _ q71 qi3 (fun i => ⟨PUnit.unit, q4 (q12.run (q37.run (q40.run (q58.run
        (q63.run (q66.run i))))))⟩) q70 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ J _ (@Rep.reidx _ _ _ J _ q60 q63) q66)) :); have q73 := (Transfer.Prog.rep_read _ _ _ _ _
        (@HFinset.univ._proof_2 _ qi3) _ q72 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q4 (q12.run (q37.run (q40.run (q58.run (q63.run (q66.run i)))))))
        (@Transfer.Prog.models_empty q66.stage) (@Rep.reidx _ _ _ J _ (@Rep.reidx _ _ _ J _ q60 q63) q66) :); have q75 := (@Transfer.Prog.models_push q66.stage ((_ : PUnit.{1}) × Type v) (fun ρ => Finset ρ.2) (HFinset J) q71
        (HFinset.univ J) (fun i => ⟨PUnit.unit, q4 (q12.run (q37.run (q40.run (q58.run (q63.run (q66.run i))))))⟩) (fun (i : ShelfModel.Sample) => @Finset.univ (q4 (q12.run (q37.run (q40.run (q58.run (q63.run (q66.run i)))))))
        (Fintype.ofFinite (q4 (q12.run (q37.run (q40.run (q58.run (q63.run (q66.run i))))))))) q74 q73 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) J _ q65 _ q67 q75 q68 :); (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.2 ∈ ρ.1.2) _ _ q76 :) :); have q79 := (@Transfer.tr_ex q63.stage J (fun i => q4 (q12.run (q37.run (q40.run (q58.run (q63.run i)))))) (fun i => i ∈ HFinset.univ J) (fun (i : ShelfModel.Sample) => fun (x55 : q4 (q12.run (q37.run
        (q40.run (q58.run (q63.run i)))))) => @Membership.mem (q4 (q12.run (q37.run (q40.run (q58.run (q63.run i)))))) (Finset (q4 (q12.run (q37.run (q40.run (q58.run (q63.run i))))))) _ (@Finset.univ (q4 (q12.run (q37.run (q40.run (q58.run
        (q63.run i)))))) (Fintype.ofFinite (q4 (q12.run (q37.run (q40.run (q58.run (q63.run i)))))))) x55) (@Rep.reidx _ _ _ J _ q60 q63) q78 :);
        have q122 : (∀ (q80 : Reidx q63.stage), (∀ (i : ShelfModel.Sample), @Exists (q4 (q12.run (q37.run (q40.run (q58.run (q63.run (q80.run i))))))) (fun (x57 : q4 (q12.run (q37.run (q40.run (q58.run (q63.run (q80.run i))))))) =>
          @Membership.mem (q4 (q12.run (q37.run (q40.run (q58.run (q63.run (q80.run i))))))) (Finset (q4 (q12.run (q37.run (q40.run (q58.run (q63.run (q80.run i)))))))) _ (@Finset.univ (q4 (q12.run (q37.run (q40.run (q58.run (q63.run
          (q80.run i))))))) (Fintype.ofFinite (q4 (q12.run (q37.run (q40.run (q58.run (q63.run (q80.run i))))))))) x57)) → Transfer.Need q80.stage ShelfModel.Stage.first (HDist.unif q6 = HDist.prod (HDist.unif I) (HDist.unif J))) := (fun
        (q80 : Reidx q63.stage) (q81 : ∀ (i : ShelfModel.Sample), @Exists (q4 (q12.run (q37.run (q40.run (q58.run (q63.run (q80.run i))))))) (fun (x57 : q4 (q12.run (q37.run (q40.run (q58.run (q63.run (q80.run i))))))) => @Membership.mem
        (q4 (q12.run (q37.run (q40.run (q58.run (q63.run (q80.run i))))))) (Finset (q4 (q12.run (q37.run (q40.run (q58.run (q63.run (q80.run i)))))))) _ (@Finset.univ (q4 (q12.run (q37.run (q40.run (q58.run (q63.run (q80.run i)))))))
        (Fintype.ofFinite (q4 (q12.run (q37.run (q40.run (q58.run (q63.run (q80.run i))))))))) x57)) => have q83 := (fun (q82 : ShelfModel.Sample) => q38 (q40.run (q58.run (q63.run (q80.run q82)))) :); let q84 := (q80.stage :);
        have q85 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ I _ (fun i => q2 (q12.run (q37.run (q40.run (q58.run (q63.run (q80.run i))))))) (@Transfer.Prog.models_empty q84) (@Rep.reidx _ _ _ I _
        (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q12) q37) q40) q58) q63) q80) :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q4 (q12.run
        (q37.run (q40.run (q58.run (q63.run (q80.run i))))))) q85 (@Rep.reidx _ _ _ J _ (@Rep.reidx _ _ _ J _ q60 q63) q80) :); have q87 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q86 :);
        have q88 := (Transfer.Prog.models_push _ (fun ρ => Type (max u v)) (GermKit.U.standard (Type (max u v))) _ q6 _ (fun i => q2 (q12.run (q37.run (q40.run (q58.run (q63.run (q80.run i)))))) × q4 (q12.run (q37.run (q40.run (q58.run
        (q63.run (q80.run i))))))) (@Transfer.Prog.models_empty q84) q87 :); have q91 := (fun (q89 : ShelfModel.Sample) => q13 (q37.run (q40.run (q58.run (q63.run (q80.run q89))))) :); have q92 := (@Transfer.Prog.models_assumeProof q84
        ((_ : PUnit.{1}) × Type (max u v)) (fun ρ => Finite ρ.2) _ q29 q31 (fun i => ⟨PUnit.unit, q2 (q12.run (q37.run (q40.run (q58.run (q63.run (q80.run i)))))) × q4 (q12.run (q37.run (q40.run (q58.run (q63.run
        (q80.run i))))))⟩) q91 q88 :); have q93 := (@Transfer.Prog.models_push q84 ((_ : PUnit.{1}) × Type (max u v)) (fun ρ => Finset ρ.2) (HFinset q6) q29 (HFinset.univ q6) (fun i => ⟨PUnit.unit, q2 (q12.run (q37.run (q40.run (q58.run
        (q63.run (q80.run i)))))) × q4 (q12.run (q37.run (q40.run (q58.run (q63.run (q80.run i))))))⟩) (fun (i : ShelfModel.Sample) => @Finset.univ (q2 (q12.run (q37.run (q40.run (q58.run (q63.run (q80.run i)))))) × q4 (q12.run (q37.run
        (q40.run (q58.run (q63.run (q80.run i))))))) (Fintype.ofFinite (q2 (q12.run (q37.run (q40.run (q58.run (q63.run (q80.run i)))))) × q4 (q12.run (q37.run (q40.run (q58.run (q63.run (q80.run i))))))))) q88
        (Transfer.Prog.rep_read _ _ _ _ _ q26 _ q92) :); have q94 := (@Transfer.Prog.models_assumeProof q84 ((ρ : (_ : PUnit.{1}) × Type (max u v)) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (∃ i, i ∈ HFinset.univ q6) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type (max u v)) (fun ρ => Finset ρ.2) (HFinset q6) q29 (HFinset.univ q6)) q14 (fun (i : ShelfModel.Sample) => @Sigma.mk ((_ : PUnit.{1}) × Type (max u v)) (fun ρ => Finset ρ.2) (⟨PUnit.unit, q2 (q12.run (q37.run
        (q40.run (q58.run (q63.run (q80.run i)))))) × q4 (q12.run (q37.run (q40.run (q58.run (q63.run (q80.run i))))))⟩) (@Finset.univ (q2 (q12.run (q37.run (q40.run (q58.run (q63.run (q80.run i)))))) × q4 (q12.run (q37.run (q40.run
        (q58.run (q63.run (q80.run i))))))) (Fintype.ofFinite (q2 (q12.run (q37.run (q40.run (q58.run (q63.run (q80.run i)))))) × q4 (q12.run (q37.run (q40.run (q58.run (q63.run (q80.run i)))))))))) q83 q93 :);
        have q95 := (Transfer.Prog.rep_read _ _ _ _ _ (HDist.uniform._proof_2 _ q14) _ q94 :); have q99 := (fun (q98 : ShelfModel.Sample) => q59 (q63.run (q80.run q98)) :); have q101 := (fun (q100 : ShelfModel.Sample) => q41 (q58.run
        (q63.run (q80.run q100))) :); have q102 := (@Transfer.Prog.models_assumeProof q84 ((_ : PUnit.{1}) × Type u) (fun ρ => Finite ρ.2) _ q48 qi1 (fun i => ⟨PUnit.unit, q2 (q12.run (q37.run (q40.run (q58.run (q63.run
        (q80.run i))))))⟩) q101 q85 :); have q103 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.univ._proof_2 _ qi1) _ q102 :); have q104 := (@Transfer.Prog.models_push q84 ((_ : PUnit.{1}) × Type u) (fun ρ => Finset ρ.2) (HFinset I) q48
        (HFinset.univ I) (fun i => ⟨PUnit.unit, q2 (q12.run (q37.run (q40.run (q58.run (q63.run (q80.run i))))))⟩) (fun (i : ShelfModel.Sample) => @Finset.univ (q2 (q12.run (q37.run (q40.run (q58.run (q63.run (q80.run i)))))))
        (Fintype.ofFinite (q2 (q12.run (q37.run (q40.run (q58.run (q63.run (q80.run i))))))))) q85 q103 :); have q105 := (@Transfer.Prog.models_assumeProof q84 ((ρ : (_ : PUnit.{1}) × Type u) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2)
        (∃ i, i ∈ HFinset.univ I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => Finset ρ.2) (HFinset I) q48 (HFinset.univ I)) (@HDist.unif._proof_1 _ qi1 qi2) (fun (i : ShelfModel.Sample) => @Sigma.mk ((_ : PUnit.{1}) × Type u)
        (fun ρ => Finset ρ.2) (⟨PUnit.unit, q2 (q12.run (q37.run (q40.run (q58.run (q63.run (q80.run i))))))⟩) (@Finset.univ (q2 (q12.run (q37.run (q40.run (q58.run (q63.run (q80.run i))))))) (Fintype.ofFinite (q2 (q12.run (q37.run (q40.run
        (q58.run (q63.run (q80.run i)))))))))) q99 q104 :); have q106 := (@Transfer.Prog.models_push q84 ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => FProb ρ.1.2) (HDist I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ =>
        Type v) (GermKit.U.standard (Type v)) q48 J) (HDist.unif I) (fun i => ⟨⟨PUnit.unit, q2 (q12.run (q37.run (q40.run (q58.run (q63.run (q80.run i))))))⟩, q4 (q12.run (q37.run (q40.run (q58.run (q63.run (q80.run i))))))⟩) (fun
        (i : ShelfModel.Sample) => @FProb.uniform (q2 (q12.run (q37.run (q40.run (q58.run (q63.run (q80.run i))))))) (@Finset.univ (q2 (q12.run (q37.run (q40.run (q58.run (q63.run (q80.run i))))))) (Fintype.ofFinite (q2 (q12.run (q37.run
        (q40.run (q58.run (q63.run (q80.run i))))))))) (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type u) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type u) (fun ρ => Finset ρ.2) (⟨PUnit.unit, q2
        (q12.run (q37.run (q40.run (q58.run (q63.run (q80.run i))))))⟩) (@Finset.univ (q2 (q12.run (q37.run (q40.run (q58.run (q63.run (q80.run i))))))) (Fintype.ofFinite (q2 (q12.run (q37.run (q40.run (q58.run (q63.run (q80.run i))))))))))
        (q59 (q63.run (q80.run i)))))) q86 (Transfer.Prog.rep_read _ _ _ _ _ q97 _ q105) :); have q109 := (fun (q108 : ShelfModel.Sample) => q64 (q80.run q108) :); have q110 := (@Transfer.Prog.models_assumeProof q84
        ((_ : PUnit.{1}) × Type v) (fun ρ => Finite ρ.2) _ q71 qi3 (fun i => ⟨PUnit.unit, q4 (q12.run (q37.run (q40.run (q58.run (q63.run (q80.run i))))))⟩) q109 (@Transfer.Prog.models_push q84 (PUnit.{1}) _ _ _ J _ _
        (@Transfer.Prog.models_empty q84) (@Rep.reidx _ _ _ J _ (@Rep.reidx _ _ _ J _ q60 q63) q80)) :); have q111 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.univ._proof_2 _ qi3) _ q110 :); have q112 := (Transfer.Prog.models_push _
        (fun ρ => Type v) (GermKit.U.standard (Type v)) _ J _ (fun i => q4 (q12.run (q37.run (q40.run (q58.run (q63.run (q80.run i))))))) (@Transfer.Prog.models_empty q84) (@Rep.reidx _ _ _ J _ (@Rep.reidx _ _ _ J _ q60 q63) q80) :);
        have q113 := (@Transfer.Prog.models_push q84 ((_ : PUnit.{1}) × Type v) (fun ρ => Finset ρ.2) (HFinset J) q71 (HFinset.univ J) (fun i => ⟨PUnit.unit, q4 (q12.run (q37.run (q40.run (q58.run (q63.run (q80.run i))))))⟩) (fun
        (i : ShelfModel.Sample) => @Finset.univ (q4 (q12.run (q37.run (q40.run (q58.run (q63.run (q80.run i))))))) (Fintype.ofFinite (q4 (q12.run (q37.run (q40.run (q58.run (q63.run (q80.run i))))))))) q112 q111 :);
        have q114 := (@Transfer.Prog.models_assumeProof q84 ((ρ : (_ : PUnit.{1}) × Type v) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (∃ i, i ∈ HFinset.univ J) (Transfer.Prog.push ((_ : PUnit.{1}) × Type v) (fun ρ => Finset ρ.2) (HFinset J) q71
        (HFinset.univ J)) (@HDist.unif._proof_1 _ qi3 qi4) (fun (i : ShelfModel.Sample) => @Sigma.mk ((_ : PUnit.{1}) × Type v) (fun ρ => Finset ρ.2) (⟨PUnit.unit, q4 (q12.run (q37.run (q40.run (q58.run (q63.run (q80.run i))))))⟩)
        (@Finset.univ (q4 (q12.run (q37.run (q40.run (q58.run (q63.run (q80.run i))))))) (Fintype.ofFinite (q4 (q12.run (q37.run (q40.run (q58.run (q63.run (q80.run i)))))))))) q81 q113 :); have q115 := (@Transfer.Prog.models_push q84
        ((ρ : (_ : (_ : PUnit.{1}) × Type u) × Type v) × FProb ρ.1.2) (fun ρ => FProb ρ.1.2) (HDist J) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => FProb ρ.1.2) (HDist I) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type u) (fun ρ => Type v) (GermKit.U.standard (Type v)) q48 J) (HDist.unif I)) (HDist.unif J) (fun (i : ShelfModel.Sample) => @Sigma.mk ((_ : (_ : PUnit.{1}) × Type u) × Type v) (fun ρ => FProb ρ.1.2)
        (⟨⟨PUnit.unit, q2 (q12.run (q37.run (q40.run (q58.run (q63.run (q80.run i))))))⟩, q4 (q12.run (q37.run (q40.run (q58.run (q63.run (q80.run i))))))⟩) (@FProb.uniform (q2 (q12.run (q37.run (q40.run (q58.run (q63.run (q80.run i)))))))
        (@Finset.univ (q2 (q12.run (q37.run (q40.run (q58.run (q63.run (q80.run i))))))) (Fintype.ofFinite (q2 (q12.run (q37.run (q40.run (q58.run (q63.run (q80.run i))))))))) (@HDist.uniform._proof_1 (@Subtype.mk
        ((ρ : (_ : PUnit.{1}) × Type u) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type u) (fun ρ => Finset ρ.2) (⟨PUnit.unit, q2 (q12.run (q37.run (q40.run (q58.run (q63.run (q80.run i))))))⟩) (@Finset.univ (q2
        (q12.run (q37.run (q40.run (q58.run (q63.run (q80.run i))))))) (Fintype.ofFinite (q2 (q12.run (q37.run (q40.run (q58.run (q63.run (q80.run i)))))))))) (q59 (q63.run (q80.run i))))))) (fun (i : ShelfModel.Sample) => @FProb.uniform
        (q4 (q12.run (q37.run (q40.run (q58.run (q63.run (q80.run i))))))) (@Finset.univ (q4 (q12.run (q37.run (q40.run (q58.run (q63.run (q80.run i))))))) (Fintype.ofFinite (q4 (q12.run (q37.run (q40.run (q58.run (q63.run
        (q80.run i))))))))) (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type v) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type v) (fun ρ => Finset ρ.2) (⟨PUnit.unit, q4 (q12.run (q37.run (q40.run
        (q58.run (q63.run (q80.run i))))))⟩) (@Finset.univ (q4 (q12.run (q37.run (q40.run (q58.run (q63.run (q80.run i))))))) (Fintype.ofFinite (q4 (q12.run (q37.run (q40.run (q58.run (q63.run (q80.run i)))))))))) (q81 i)))) q106
        (Transfer.Prog.rep_read _ _ _ _ _ q107 _ q114) :); have q116 := (Transfer.tr_eq _ _ (HDist.unif q6) (HDist.prod (HDist.unif I) (HDist.unif J)) _ _ q95 (Transfer.Prog.rep_read _ _ _ _ _ q96 _ q115) :);
        have q120 : (∀ (q117 : ShelfModel.Sample), @Eq (FProb (q2 (q12.run (q37.run (q40.run (q58.run (q63.run (q80.run q117)))))) × q4 (q12.run (q37.run (q40.run (q58.run (q63.run (q80.run q117)))))))) (@FProb.uniform (q2 (q12.run (q37.run
          (q40.run (q58.run (q63.run (q80.run q117)))))) × q4 (q12.run (q37.run (q40.run (q58.run (q63.run (q80.run q117))))))) (@Finset.univ (q2 (q12.run (q37.run (q40.run (q58.run (q63.run (q80.run q117)))))) × q4 (q12.run (q37.run
          (q40.run (q58.run (q63.run (q80.run q117))))))) (Fintype.ofFinite (q2 (q12.run (q37.run (q40.run (q58.run (q63.run (q80.run q117)))))) × q4 (q12.run (q37.run (q40.run (q58.run (q63.run (q80.run q117)))))))))
          (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type (max u v)) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type (max u v)) (fun ρ => Finset ρ.2) (⟨PUnit.unit, q2 (q12.run (q37.run (q40.run
          (q58.run (q63.run (q80.run q117)))))) × q4 (q12.run (q37.run (q40.run (q58.run (q63.run (q80.run q117))))))⟩) (@Finset.univ (q2 (q12.run (q37.run (q40.run (q58.run (q63.run (q80.run q117)))))) × q4 (q12.run (q37.run (q40.run
          (q58.run (q63.run (q80.run q117))))))) (Fintype.ofFinite (q2 (q12.run (q37.run (q40.run (q58.run (q63.run (q80.run q117)))))) × q4 (q12.run (q37.run (q40.run (q58.run (q63.run (q80.run q117)))))))))) (q38 (q40.run (q58.run
          (q63.run (q80.run q117)))))))) (@FProb.prod (q2 (q12.run (q37.run (q40.run (q58.run (q63.run (q80.run q117))))))) (q4 (q12.run (q37.run (q40.run (q58.run (q63.run (q80.run q117))))))) (@FProb.uniform (q2 (q12.run (q37.run (q40.run
          (q58.run (q63.run (q80.run q117))))))) (@Finset.univ (q2 (q12.run (q37.run (q40.run (q58.run (q63.run (q80.run q117))))))) (Fintype.ofFinite (q2 (q12.run (q37.run (q40.run (q58.run (q63.run (q80.run q117)))))))))
          (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type u) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type u) (fun ρ => Finset ρ.2) (⟨PUnit.unit, q2 (q12.run (q37.run (q40.run (q58.run (q63.run
          (q80.run q117))))))⟩) (@Finset.univ (q2 (q12.run (q37.run (q40.run (q58.run (q63.run (q80.run q117))))))) (Fintype.ofFinite (q2 (q12.run (q37.run (q40.run (q58.run (q63.run (q80.run q117)))))))))) (q59 (q63.run (q80.run q117))))))
          (@FProb.uniform (q4 (q12.run (q37.run (q40.run (q58.run (q63.run (q80.run q117))))))) (@Finset.univ (q4 (q12.run (q37.run (q40.run (q58.run (q63.run (q80.run q117))))))) (Fintype.ofFinite (q4 (q12.run (q37.run (q40.run (q58.run
          (q63.run (q80.run q117))))))))) (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type v) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type v) (fun ρ => Finset ρ.2) (⟨PUnit.unit, q4 (q12.run
          (q37.run (q40.run (q58.run (q63.run (q80.run q117))))))⟩) (@Finset.univ (q4 (q12.run (q37.run (q40.run (q58.run (q63.run (q80.run q117))))))) (Fintype.ofFinite (q4 (q12.run (q37.run (q40.run (q58.run (q63.run
          (q80.run q117)))))))))) (q81 q117)))))) := (fun (q117 : ShelfModel.Sample) => let q118 := (q58.run (q63.run (q80.run q117)) :); (@q0 _ _ (q13 (q37.run (q40.run q118))) (q38 (q40.run q118)) (q41 q118) (q59 (q63.run (q80.run q117)))
        (q64 (q80.run q117)) (q81 q117) :) :); (Transfer.doneBase q84 _ (Transfer.finish _ _ q116 q120) :) :); (Transfer.dischargeProof _ _ _ (id (@HDist.unif._proof_1 _ qi3 qi4)) _ q79 q122 :) :); (Transfer.dischargeProof _ _ _ qi3 _
        (Transfer.tr_fact (IsHFinite J) _ q62) q124 :) :); (Transfer.dischargeProof _ _ _ (id (@HDist.unif._proof_1 _ qi1 qi2)) _ q57 q126 :) :); (Transfer.dischargeProof _ _ _ qi1 _ q39 q128 :) :); (Transfer.dischargeProof _ _ _
        (id q14) _ q36 q129 :) :); (Transfer.dischargeProof _ _ _ (id (@instHFiniteProdObj _ _ qi1 qi3)) _ (Transfer.tr_fact (IsHFinite q6) _ q11) q131 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (v + 1))
        (Type v)) q133 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q135 :)
      exact Transfer.doneClose _ _ q137); rename_i qc7 qc6 qc5 qc4 qc3 qc2 qc1 qc0; clear I qc7 qc6 qc5 J qc4 qc3 qc2 ravg_prod qc1 qc0 f lf; intro I J capture capture _ capture _ capture)
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  refine sameProb fun f => ?_
  simp only [FProb.prod,FMeasure.eval_prod,FProb.eval_uniform]

  have p : Fintype.ofFinite (I × J) = (inferInstance : Fintype (I × J)) := Subsingleton.elim _ _
  rw [p]
  simp [Fintype.sum_prod_type, div_eq_mul_inv, ← Finset.sum_mul]
  ring

end OAI.NumberTheory.RankCircuits.NSA
