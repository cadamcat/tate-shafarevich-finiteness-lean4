-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.RankCircuits.Rich.Tactic

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.NSA
universe u v w

open Growth HMeasure

variable {G : Scale}

/-- Mask off the complement arbitrarily. -/
theorem reval_support_congr {A : Obj} (μ : HMeasure A) [G.ModMass μ]
    {f g : A → G.R} (e : ∀ i ∈ supp μ, f i = g i) :
    reval μ f = reval μ g := by
  let val (p : (A → ℝˢ) → Prop) :=
    open Classical in if h : ∃ x, p x then G.res (heval μ h.choose) else 0
  exact congrArg val (by
    funext x; congr! 1; exact (forall_congr' fun i => forall_congr' fun h => by rw [e i h]))

namespace Mask
open Classical

variable {I : Obj.{u}} {D : I → Obj.{v}} {μ : ∀ i, HMeasure (D i)}
    [∀ i, G.ModMass (μ i)] [∀ i, SlimSupport (μ i)] {f : ∀ i, D i → G.R}

def OverPetit (f : ∀ i, D i → G.R)
    (P : ∀ J : Obj.{max u v}, (J → G.R) → Prop) :=
  ∀ (J : Obj.{max u v}) (r : J → I), IsInternal r →
    ∀ k : ∀ j, D (r j), Petit k → P J (fun j => f (r j) (k j))

theorem reduce (hd : Petit D) (hm : Petit μ) {P}
    (hf : OverPetit f P)
    (split : ∀ J : Obj.{max u v}, RichRules.DifRule (fun _ : J => G.R) (fun K _ => P K))
    (z : ∀ K, P K (fun _ => 0)) :
    ∃ g, UnderBox D g P ∧
      (fun i => reval (μ i) (f i)) = (fun i => reval (μ i) (g i)) := by
  refine ⟨fun i k => if h : k ∈ HFinset.pred (supp (μ i)) then
    f i (ival (isub k h)) else 0, ?_, funext fun i => reval_support_congr _ (fun k h => ?_)⟩
  · intro J r hr k hk
    refine split J _ _ _ (by (set_option backward.isDefEq.respectTransparency false in
                              have q3 := fun (q1 : Obj.El J) => @ieval._proof_1 (D (r q1)) (fixed Prop) (HFinset.pred (supp (μ (r q1)))) (k q1)
                              have q4 := @isInternal_const J (fixed (Option Unit)) Transfer.Prog.empty
                              have q7 := @HEq.refl (GermKit.U (Type (v + 1))) (GermKit.U.standard (Type v))
                              have q8 := OnKernel.all (fun (q5 : Obj.El J) (q6 : Obj.El J) => q7)
                              have q9 := RichMeta.internal_push _ (fun ρ => Type v) q4 (Petit.boxed (Petit.pull hd _ hr) q8)
                              have q10 := @isInternal_const J (GermKit.U.standard Type) (fixed Prop)
                              have q11 := RichMeta.internal_push _ (fun ρ => Type) q9 (IsInternal.boxed q10)
                              have q14 := fun (q12 : Obj.El J) => @HFinset.pred._proof_1 (D (r q12)) (supp (μ (r q12)))
                              have q16 := fun (q15 : Obj.El J) => @supp._proof_1 (D (r q15)) (μ (r q15))
                              have q21 := fun (q17 : Obj.El J) (q18 : Obj.El J) (q19 : D (r q17) ≍ D (r q18)) => @Eq.ndrec _ (D (r q17)) (fun I' => HMeasure (D (r q17)) ≍ HMeasure I') (@HEq.refl Obj (HMeasure (D (r q17)))) (D (r q18))
                                (eq_of_heq q19)
                              have q22 := RichMeta.Knot.plug (OnKernel.all q21) (Petit.knotted (Petit.pull hd _ hr))
                              have q23 := RichMeta.internal_push _ (fun ρ => FMeasure ρ.2) q9 (Petit.boxed (Petit.pull hm _ hr) q22)
                              have q24 := @RichMeta.internal_push _ _ (fun ρ => Finset ρ.2) _ _ (fun i => supp (μ (r i))) q9 (@RichMeta.boxed_read _ _ _ _ _ _ q16 q23)
                              have q25 := @RichMeta.internal_push _ _ (fun ρ => ρ.1.2 → ρ.2) _ _ (fun i => HFinset.pred (supp (μ (r i)))) q11 (@RichMeta.boxed_read _ _ _ _ _ _ q14 q24)
                              have q26 := RichMeta.internal_push _ (fun ρ => ρ.1.1.2) q25 hk
                              have q27 := @Boxed.internal _ _ (fun i => ieval (HFinset.pred (supp (μ (r i)))) (k i)) (@RichMeta.boxed_read _ _ _ _ _ _ q3 q26)
                              exact RichMeta.predicate_truth q27)) ?_ (fun _ _ _ _ => z _)
    intro K s hs h
    refine hf K (fun j => r (s j)) (by (set_option backward.isDefEq.respectTransparency false in
                                        exact IsInternal.comp hr hs)) _ ?_
    have inst : ∀ j, Testable (SupportObj (μ (r (s j)))) := fun _ => SlimSupport.test
    (set_option backward.isDefEq.respectTransparency false in
     have q19 := fun (q1 : Obj.El K) (q2 : Obj.El K) (q3 : D (r (s q1)) ≍ D (r (s q2))) (q4 : HFinset.pred (supp (μ (r (s q1)))) ≍ HFinset.pred (supp (μ (r (s q2))))) => have q6 := (h q1 :); have q7 := (h q2 :); fun (q5 : isub (k
       (s q1)) q6 ≍ isub (k (s q2)) q7) => have q17 := (fun (q8 : Obj.El (IPred (D (r (s q1))))) (q9 : Obj.El (IPred (D (r (s q1))))) (q10 : q8 ≍ q9) => have q15 := (fun (q11 : Obj.El (ISub q8)) (q12 : Obj.El (ISub q8)) (q13 : q11 ≍ q12) =>
       @Eq.ndrec (Obj.El (ISub q8)) q11 (fun x' => ival q11 ≍ ival x') (@HEq.refl (Obj.El (D (r (s q1)))) (ival q11)) q12 (eq_of_heq q13) :); (@Eq.ndrec _ _ (fun p' => ∀ (x : Obj.El (ISub q8)) (x' : Obj.El
       (ISub p')), x ≍ x' → ival x ≍ ival x') q15 _ (eq_of_heq q10) :) :); (@Eq.ndrec Obj (D (r (s q1))) (fun A' => ∀ (p : Obj.El (IPred (D (r (s q1))))) (p' : Obj.El (IPred A')), p ≍ p' → ∀ (x : Obj.El (ISub p)) (x' : Obj.El
                                                                              (ISub p')), x ≍ x' → ival x ≍ ival x') q17 (D (r (s q2))) (eq_of_heq q3) (HFinset.pred (supp (μ (r (s q1))))) (HFinset.pred (supp (μ (r (s q2))))) q4 (isub (k
                                                                              (s q1)) q6) (isub (k (s q2)) q7) q5 :)
     have q20 := @OnKernel.all K (fun i j => D (r (s i)) ≍ D (r (s j)) → HFinset.pred (supp (μ (r (s i)))) ≍ HFinset.pred (supp (μ (r (s j)))) → isub (k (s i)) (h i) ≍ isub (k (s j)) (h j) → ival (isub (k (s i)) (h i)) ≍ ival (isub (k
       (s j)) (h j))) q19
     have q21 := Petit.knotted (Petit.pull hd _ (IsInternal.comp hr hs))
     have q33 := fun (q22 : Obj.El K) (q23 : Obj.El K) (q24 : D (r (s q22)) ≍ D (r (s q23))) (q25 : supp (μ (r (s q22))) ≍ supp (μ (r (s q23)))) => have q31 := (fun (q26 : Obj.El (HFinset (D (r (s q22))))) (q27 : Obj.El (HFinset (D (r
       (s q22))))) (q28 : q26 ≍ q27) => have q29 := (@HEq.refl (Obj.El (IPred (D (r (s q22))))) (HFinset.pred q26) :); (@Eq.ndrec (Obj.El (HFinset (D (r (s q22))))) q26 (fun s' => HFinset.pred q26 ≍ HFinset.pred s') q29 q27
       (eq_of_heq q28) :) :); (@Eq.ndrec Obj (D (r (s q22))) (fun I' => ∀ (s_1 : Obj.El (HFinset (D (r (s q22))))) (s' : Obj.El (HFinset I')), s_1 ≍ s' → HFinset.pred s_1 ≍ HFinset.pred s') q31 (D (r (s q23))) (eq_of_heq q24) (supp (μ (r
                                 (s q22)))) (supp (μ (r (s q23)))) q25 :)
     have q45 := fun (q34 : Obj.El K) (q35 : Obj.El K) (q36 : D (r (s q34)) ≍ D (r (s q35))) (q37 : μ (r (s q34)) ≍ μ (r (s q35))) => have q43 := (fun (q38 : Obj.El (HMeasure (D (r (s q34))))) (q39 : Obj.El (HMeasure (D (r (s q34)))))
       (q40 : q38 ≍ q39) => have q41 := (@HEq.refl (Obj.El (HFinset (D (r (s q34))))) (supp q38) :); (@Eq.ndrec (Obj.El (HMeasure (D (r (s q34))))) q38 (fun μ' => supp q38 ≍ supp μ') q41 q39 (eq_of_heq q40) :) :);
       (@Eq.ndrec Obj (D (r (s q34))) (fun I' => ∀ (μ : Obj.El (HMeasure (D (r (s q34))))) (μ' : Obj.El (HMeasure I')), μ ≍ μ' → supp μ ≍ supp μ') q43 (D (r (s q35))) (eq_of_heq q36) (μ (r (s q34))) (μ (r (s q35))) q37 :)
     have q46 := Petit.knotted (Petit.pull hm _ (IsInternal.comp hr hs))
     have q47 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q45) q21) q46
     have q48 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q33) q21) q47
     have q49 := RichMeta.Knot.plug (RichMeta.Knot.plug q20 q21) q48
     have q51 := @isInternal_const K (fixed (Option Unit)) Transfer.Prog.empty
     have q54 := @HEq.refl (GermKit.U (Type (v + 1))) (GermKit.U.standard (Type v))
     have q55 := OnKernel.all (fun (q52 : Obj.El K) (q53 : Obj.El K) => q54)
     have q56 := Petit.boxed (Petit.pull hd _ (IsInternal.comp hr hs)) q55
     have q57 := RichMeta.internal_push _ (fun ρ => Type v) q51 q56
     have q60 := fun (q58 : Obj.El K) => @HFinset.pred._proof_1 (D (r (s q58))) (supp (μ (r (s q58))))
     have q62 := fun (q61 : Obj.El K) => @supp._proof_1 (D (r (s q61))) (μ (r (s q61)))
     have q67 := fun (q63 : Obj.El K) (q64 : Obj.El K) (q65 : D (r (s q63)) ≍ D (r (s q64))) => @Eq.ndrec _ (D (r (s q63))) (fun I' => HMeasure (D (r (s q63))) ≍ HMeasure I') (@HEq.refl Obj (HMeasure (D (r (s q63))))) (D (r (s q64)))
       (eq_of_heq q65)
     have q68 := Petit.boxed (Petit.pull hm _ (IsInternal.comp hr hs)) (RichMeta.Knot.plug (OnKernel.all q67) q21)
     have q69 := RichMeta.internal_push _ (fun ρ => FMeasure ρ.2) q57 q68
     have q70 := @RichMeta.internal_push _ _ (fun ρ => Finset ρ.2) _ _ (fun i => supp (μ (r (s i)))) q57 (@RichMeta.boxed_read _ _ _ _ _ _ q62 q69)
     have q71 := @RichMeta.internal_push _ _ (fun ρ => ρ.2 → Prop) _ _ (fun i => HFinset.pred (supp (μ (r (s i))))) q57 (@RichMeta.boxed_read _ _ _ _ _ _ q60 q70)
     have q72 := RichMeta.internal_push _ (fun ρ => ρ.1.2) q71 (Boxed.pull hk hs)
     have q73 := @RichMeta.internal_assumeProof _ _ (fun ρ => ρ.1.2 ρ.2) _ _ h q72
     have q74 := @RichMeta.boxed_read _ _ _ _ _ _ (fun (q50 : Obj.El K) => isub._proof_2 _ (h q50)) q73
     have q85 := fun (q75 : Obj.El K) (q76 : Obj.El K) (q77 : D (r (s q75)) ≍ D (r (s q76))) (q78 : HFinset.pred (supp (μ (r (s q75)))) ≍ HFinset.pred (supp (μ (r (s q76))))) => have q83 := (fun (q79 : Obj.El (IPred (D (r (s q75)))))
       (q80 : Obj.El (IPred (D (r (s q75))))) (q81 : q79 ≍ q80) => @Eq.ndrec (Obj.El (IPred (D (r (s q75))))) q79 (fun p' => ISub q79 ≍ ISub p') (@HEq.refl Obj (ISub q79)) q80 (eq_of_heq q81) :);
       (@Eq.ndrec Obj (D (r (s q75))) (fun A' => ∀ (p : Obj.El (IPred (D (r (s q75))))) (p' : Obj.El (IPred A')), p ≍ p' → ISub p ≍ ISub p') q83 (D (r (s q76))) (eq_of_heq q77) (HFinset.pred (supp (μ (r (s q75))))) (HFinset.pred (supp (μ (r
          (s q76))))) q78 :)
     have q86 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q85) q21) q48
     have q87 := @Boxed.petit _ _ inst (fun i => isub (k (s i)) (h i)) q74 q86
     have q118 := fun (q88 : Probe) => have q116 := (fun (q89 : Probe) (q90 : Obj.El (Arr q89.obj q88.obj)) (q91 : Obj.El q89.obj → Obj.El K) (q92 : Plot q91) => have q96 := (fun (q93 : Obj.El q89.obj) => have q94 := (h (q91 q93) :);
       (@ival._proof_1 (D (r (s (q91 q93)))) (HFinset.pred (supp (μ (r (s (q91 q93)))))) (isub (k (s (q91 q93))) q94) :) :); have q97 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q89 :);
       have q98 := (Plot.app (IsInternal.legal hr q89) (Plot.app (IsInternal.legal hs q89) q92) :); have q99 := (Transfer.Prog.plot_push _ (fun ρ => Type v) q97 (Plot.app (Petit.legal hd q89) q98) :); have q102 := (fun
       (q100 : Obj.El q89.obj) => @HFinset.pred._proof_1 (D (r (s (q91 q100)))) (supp (μ (r (s (q91 q100))))) :); have q105 := (fun (q103 : Obj.El q89.obj) => @supp._proof_1 (D (r (s (q91 q103)))) (μ (r (s (q91 q103)))) :);
       have q106 := (Transfer.Prog.plot_push _ (fun ρ => FMeasure ρ.2) q99 (Plot.app (Petit.legal hm q89) q98) :); have q107 := (@Transfer.Prog.plot_push _ _ (fun ρ => Finset ρ.2) _ _ (fun i => supp (μ (r (s (q91 i))))) q99
       (@Transfer.Prog.plot_read _ _ _ _ _ _ q105 q106) :); have q108 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.2 → Prop) _ _ (fun i => HFinset.pred (supp (μ (r (s (q91 i)))))) q99 (@Transfer.Prog.plot_read _ _ _ _ _ _ q102 q107) :);
       have q110 := (fun (q109 : Obj.El q89.obj) => isub._proof_2 _ (h (q91 q109)) :); have q112 := (Plot.app (Boxed.legal hk q89) (Plot.app (IsInternal.legal hs q89) q92) :); have q113 := (Transfer.Prog.plot_push _ (fun ρ =>
       ρ.1.2) q108 q112 :); have q114 := (@Transfer.Prog.plot_assumeProof _ _ (fun ρ => ρ.1.2 ρ.2) _ _ (fun (q111 : Obj.El q89.obj) => h (q91 q111)) q113 :); have q115 := (@Transfer.Prog.plot_push _ _ (fun ρ => Subtype ρ.2) _ _ (fun i =>
       isub (k (s (q91 i))) (h (q91 i))) q108 (@Transfer.Prog.plot_read _ _ _ _ _ _ q110 q114) :); (@Transfer.Prog.plot_read _ _ _ _ _ _ q96 q115 :) :);
       (@plot_fun q88 (fun i => Obj.El K) (fun i x => Obj.El (D (r (s x)))) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn K) (fun i x => instLawElInternalSpaceDyn (D (r (s x)))) (fun i i_1 => ival (isub (k
          (s i_1)) (h i_1))) q116 :)
     exact Petit.of_knotted (RichMeta.Knot.plug q49 (Petit.knotted q87)) q118)
  · simp only [dif_pos (show k ∈ HFinset.pred (supp (μ i)) by (suffices q0 : ∀ (capture : Type v) (capture_1 : FMeasure capture), ∀ k ∈ FMeasure.supp capture_1, k ∈ FMeasure.supp capture_1 from (by
                                                                  set_option backward.isDefEq.respectTransparency false in
                                                                  let q17 := HFinset.pred (supp (μ i))
                                                                  have q38 := fun (q1 : ShelfModel.Stage) => have q36 := (fun (q2 : ShelfModel.Sample → Type v) (q3 : Rep q1 (D i) q2) => have q34 := (fun (q4 : Reidx q1)
                                                                    (q5 : (i : ShelfModel.Sample) → FMeasure (q2 (q4.run i))) (q6 : Rep q4.stage (μ i) q5) => have q32 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → q2 (q4.run
                                                                    (q7.run i))) (q9 : Rep q7.stage k q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ (D i) _ (fun i => q2 (q4.run
                                                                    (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@supp._proof_1 (D i) (μ i)) _
                                                                    (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q10 (@Rep.reidx _ _ _ _ q5 q6 q7)) :); have q12 := (@Transfer.Prog.models_push q7.stage ((_ : PUnit.{1}) × Type v) (fun ρ =>
                                                                    Finset ρ.2) (HFinset (D i)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type v) (GermKit.U.standard (Type v)) Transfer.Prog.empty (D i)) (supp (μ i)) (fun i => ⟨PUnit.unit, q2
                                                                    (q4.run (q7.run i))⟩) (fun i => FMeasure.supp (q5 (q7.run i))) q10 q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) (D i) _ k _ q8 q12 q9 :);
                                                                    have q14 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q13 :); have q31 := (fun (q15 : Reidx q7.stage) (q16 : ∀ (i : ShelfModel.Sample), q8
                                                                    (q15.run i) ∈ FMeasure.supp (q5 (q7.run (q15.run i)))) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ (D i) _ (fun i => q2
                                                                    (q4.run (q7.run (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q15) :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                    (@supp._proof_1 (D i) (μ i)) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q18 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q5 q6 q7) q15)) :);
                                                                    have q20 := (@Transfer.Prog.models_push q15.stage ((_ : PUnit.{1}) × Type v) (fun ρ => Finset ρ.2) (HFinset (D i)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type v)
                                                                    (GermKit.U.standard (Type v)) Transfer.Prog.empty (D i)) (supp (μ i)) (fun i => ⟨PUnit.unit, q2 (q4.run (q7.run (q15.run i)))⟩) (fun i => FMeasure.supp (q5 (q7.run
                                                                    (q15.run i)))) q18 q19 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.pred._proof_1 (D i) (supp (μ i))) _ q20 :); have q22 := (Transfer.Prog.models_push _
                                                                    (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q18 (@Transfer.tr_std q15.stage Type Prop) :); have q23 := (@Transfer.Prog.models_push q15.stage
                                                                    ((_ : (_ : PUnit.{1}) × Type v) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (D i) (fixed Prop)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type v) (fun ρ => Type)
                                                                    (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type v) (GermKit.U.standard (Type v)) Transfer.Prog.empty (D i)) (fixed Prop)) q17 (fun i =>
                                                                    ⟨⟨PUnit.unit, q2 (q4.run (q7.run (q15.run i)))⟩, Prop⟩) (fun i i_1 => i_1 ∈ FMeasure.supp (q5 (q7.run (q15.run i)))) q22 q21 :); have q24 := (Transfer.Prog.models_push _
                                                                    (fun ρ => ρ.1.1.2) (D i) _ k _ (fun i => q8 (q15.run i)) q23 (Rep.reidx q9 q15) :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (D i)
                                                                    (fixed Prop) q17 k) _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval q17 k) _ (fun i => q8 (q15.run i) ∈ FMeasure.supp (q5 (q7.run
                                                                    (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) q25 :); have q27 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q26 :); have q29 := (fun
                                                                    (q28 : ShelfModel.Sample) => q0 _ _ _ (q16 q28) :); (Transfer.doneBase q15.stage _ (Transfer.finish (k ∈ q17) _ q27 q29) :) :);
                                                                    (Transfer.dischargeProof _ _ _ h _ q14 q31 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q4) q32 :) :); (Transfer.discharge _ _ (HMeasure (D i)) _ _
                                                                    (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q34 :) :);
                                                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (v + 1)) (Type v)) q36 :)
                                                                  exact Transfer.doneClose _ _ q38); clear k h; intro capture capture k h); exact h),ival_isub]

theorem reval_reward (hd : Petit D) (hm : Petit μ)
    (hf : OverPetit f (fun _ => Reward)) :
    Reward (fun i => reval (μ i) (f i)) := by
  obtain ⟨g,h,e⟩ := reduce hd hm hf (fun _ => Reward.difRule) (by (set_option backward.isDefEq.respectTransparency false in
                                                                   exact fun (q1 : Obj) => TwoWay.reward (@TwoWay.const G q1 0)))
  rw [e]
  exact RichRules.reval_reward (by (set_option backward.isDefEq.respectTransparency false in
                                    have q3 := @HEq.refl (GermKit.U (Type (v + 1))) (GermKit.U.standard (Type v))
                                    have q4 := OnKernel.all (fun (q1 : Obj.El I) (q2 : Obj.El I) => q3)
                                    exact Boxed.internal (Petit.boxed hd q4))) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                    have q5 := fun (q1 : Obj.El I) (q2 : Obj.El I) (q3 : D q1 ≍ D q2) => @Eq.ndrec _ (D q1) (fun I' => HMeasure (D q1) ≍ HMeasure I') (@HEq.refl Obj (HMeasure
                                                                                      (D q1))) (D q2) (eq_of_heq q3)
                                                                                    have q6 := RichMeta.Knot.plug (OnKernel.all q5) (Petit.knotted hd)
                                                                                    exact Petit.boxed hm q6)) h

theorem reval_global (hd : Petit D) (hm : Petit μ)
    (hf : OverPetit f (fun _ => Global)) :
    Global (fun i => reval (μ i) (f i)) := by
  obtain ⟨g,h,e⟩ := reduce hd hm hf (fun _ => Global.difRule) (by (set_option backward.isDefEq.respectTransparency false in
                                                                   exact fun (q1 : Obj) => @Global.const G q1 0))
  rw [e]
  exact RichRules.reval_global (by (set_option backward.isDefEq.respectTransparency false in
                                    have q3 := @HEq.refl (GermKit.U (Type (v + 1))) (GermKit.U.standard (Type v))
                                    have q4 := OnKernel.all (fun (q1 : Obj.El I) (q2 : Obj.El I) => q3)
                                    exact Boxed.internal (Petit.boxed hd q4))) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                    have q5 := fun (q1 : Obj.El I) (q2 : Obj.El I) (q3 : D q1 ≍ D q2) => @Eq.ndrec _ (D q1) (fun I' => HMeasure (D q1) ≍ HMeasure I') (@HEq.refl Obj (HMeasure
                                                                                      (D q1))) (D q2) (eq_of_heq q3)
                                                                                    have q6 := RichMeta.Knot.plug (OnKernel.all q5) (Petit.knotted hd)
                                                                                    exact Petit.boxed hm q6)) h

theorem reval_penalty (hd : Petit D) (hm : Petit μ)
    (hf : OverPetit f (fun _ => Penalty)) :
    Penalty (fun i => reval (μ i) (f i)) := by
  obtain ⟨g,h,e⟩ := reduce hd hm hf (fun _ => Penalty.difRule) (by (set_option backward.isDefEq.respectTransparency false in
                                                                    exact fun (q1 : Obj) => TwoWay.penalty (@TwoWay.const G q1 0)))
  rw [e]
  exact RichRules.reval_penalty (by (set_option backward.isDefEq.respectTransparency false in
                                     have q3 := @HEq.refl (GermKit.U (Type (v + 1))) (GermKit.U.standard (Type v))
                                     have q4 := OnKernel.all (fun (q1 : Obj.El I) (q2 : Obj.El I) => q3)
                                     exact Boxed.internal (Petit.boxed hd q4))) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                     have q5 := fun (q1 : Obj.El I) (q2 : Obj.El I) (q3 : D q1 ≍ D q2) => @Eq.ndrec _ (D q1) (fun I' => HMeasure (D q1) ≍ HMeasure I') (@HEq.refl Obj (HMeasure
                                                                                       (D q1))) (D q2) (eq_of_heq q3)
                                                                                     have q6 := RichMeta.Knot.plug (OnKernel.all q5) (Petit.knotted hd)
                                                                                     exact Petit.boxed hm q6)) h

theorem reval_twoway (hd : Petit D) (hm : Petit μ)
    (hf : OverPetit f (fun _ => TwoWay)) :
    TwoWay (fun i => reval (μ i) (f i)) := by
  obtain ⟨g,h,e⟩ := reduce hd hm hf (fun _ => TwoWay.difRule) (by (set_option backward.isDefEq.respectTransparency false in
                                                                   exact fun (q1 : Obj) => @TwoWay.const G q1 0))
  rw [e]
  exact RichRules.reval_twoway (by (set_option backward.isDefEq.respectTransparency false in
                                    have q3 := @HEq.refl (GermKit.U (Type (v + 1))) (GermKit.U.standard (Type v))
                                    have q4 := OnKernel.all (fun (q1 : Obj.El I) (q2 : Obj.El I) => q3)
                                    exact Boxed.internal (Petit.boxed hd q4))) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                    have q5 := fun (q1 : Obj.El I) (q2 : Obj.El I) (q3 : D q1 ≍ D q2) => @Eq.ndrec _ (D q1) (fun I' => HMeasure (D q1) ≍ HMeasure I') (@HEq.refl Obj (HMeasure
                                                                                      (D q1))) (D q2) (eq_of_heq q3)
                                                                                    have q6 := RichMeta.Knot.plug (OnKernel.all q5) (Petit.knotted hd)
                                                                                    exact Petit.boxed hm q6)) h

end Mask
end OAI.NumberTheory.RankCircuits.NSA
