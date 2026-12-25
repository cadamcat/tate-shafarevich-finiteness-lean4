-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Pack.Switch

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA HX Growth

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {X : C.Obj} {S : Obj.{0}}

def density [HIdx S] (c : Swatch S) : ℝˢ :=
  @Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype (delta% ρ.2)) × ((delta% (delta% ρ.1).2) → Bool)) (fun ρ => ℝ) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype (delta% ρ.2)) × ((delta% (delta% ρ.1).2) → Bool)) =>
    @HDiv.hDiv ℝ ℝ ℝ _ (@Finset.sum (delta% (delta% (delta% ρ.1).1).2) ℝ _ (@Finset.univ (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2)) (fun s => if (delta% ρ.2) s = true then 1 else 0)) (@Nat.cast ℝ _ (@Fintype.card
    (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2)))) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Fintype (delta% ρ.2)) (fun ρ => (delta% (delta% ρ.1).2) → Bool) (Swatch S) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
    (fun ρ => Fintype (delta% ρ.2)) (FintObj S) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) idxFin) c) (fixed ℝ) (by
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1
       have q22 := fun (q1 : ShelfModel.Stage) => have q20 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q18 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fintype (q2 (q4.run i))) (q6 : Rep q4.stage
         (I := FintObj S) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q4.run i))) idxFin q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run i))
         (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Bool) _ (fun i => Bool) q7 (@Transfer.tr_std q4.stage Type Bool) :);
         have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q17 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → q2 (q4.run (q10.run i)) → Bool) (q12 : Rep q10.stage c q11) =>
         have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :);
         have q14 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2) (FintObj S) _ idxFin _ (fun i => q5 (q10.run i)) q13 (Rep.reidx q6 q10) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Bool)
         (Swatch S) _ c _ q11 q14 q12 :); have q16 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × (ρ.1.2 → Bool)) => @HDiv.hDiv ℝ ℝ ℝ _ (@Finset.sum ρ.1.1.2 ℝ _
         (@Finset.univ ρ.1.1.2 ρ.1.2) (fun s => if ρ.2 s = true then 1 else 0)) (@Nat.cast ℝ _ (@Fintype.card ρ.1.1.2 ρ.1.2))) _ (fixed ℝ) _ q15 (@Transfer.tr_std q10.stage Type ℝ) :); (Transfer.doneBase q10.stage _ q16 :) :);
         (Transfer.discharge _ _ (Swatch S) _ _ q9 q17 :) :); (Transfer.discharge _ _ (FintObj S) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ S _ q2
         (@Transfer.Prog.models_empty q1) q3)) q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q20 :)
       exact Transfer.doneClose _ _ q22))

lemma density_hexpect [HIdx S] [Nonempty S] (c : Swatch S) :
    hexpect (HDist.unif S) (fun s => if c s = std true then (1:ℝˢ) else 0) =
      density c := by
  (suffices q0 : ∀ {x5 : Type}, ∀ (capture : Finite x5), ∀ (x7 : @Exists x5 (fun (i : x5) => @Membership.mem x5 (Finset x5) _ (@Finset.univ x5 (@Fintype.ofFinite x5 (HFinset.univ._proof_1
     ⟨⟨PUnit.unit, x5⟩, capture⟩))) i)), ∀ (x8 : x5 → Bool), ∀ (x9 : Fintype x5), @Eq ℝ (@FMeasure.eval x5 (@FProb.toFMeasure x5 (@FProb.uniform x5 (@Finset.univ x5 (@Fintype.ofFinite x5 (HFinset.univ._proof_1 ⟨⟨PUnit.unit, x5⟩, capture⟩)))
     (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, x5⟩) (@Finset.univ x5 (@Fintype.ofFinite x5
     (HFinset.univ._proof_1 ⟨⟨PUnit.unit, x5⟩, capture⟩)))) x7)))) (fun (s : x5) => @ite ℝ (x8 s = true) (Classical.propDecidable (x8 s = true)) 1 0)) ((∑ s, if x8 s = true then 1 else 0) / Nat.cast (Fintype.card x5)) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2
      have q7 := @HDist.unif._proof_1 _ (@instHFiniteOfHIdx S qi1) qi2
      have q13 := @HFinset.univ._proof_2 _ (@instHFiniteOfHIdx S qi1)
      let q15 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S
      have q17 := @instHFiniteOfHIdx S qi1
      let q34 := HDist.measure (HDist.unif S)
      let q35 : (NSA.Obj.El (Arr S (fixed ℝ))) := opackOn (HFinset.pred (HMeasure.supp q34)) fun s => if ieval c s = std true then 1 else 0
      have q92 := fun (q70 : ShelfModel.Stage) => have q90 := (fun (q71 : ShelfModel.Sample → Type) (q72 : Rep q70 S q71) => have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q71
        (@Transfer.Prog.models_empty q70) q72 :); have q74 := (Transfer.Prog.rep_readType _ (fun ρ => Fintype ρ.2) _ _ q73 :); have q89 := (fun (q75 : Reidx q70) (q76 : (i : ShelfModel.Sample) → Fintype (q71 (q75.run i)))
        (q77 : Rep q75.stage (I := FintObj S) (α := fun (i : ShelfModel.Sample) => Fintype (q71 (q75.run i))) idxFin q76) => have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q71 (q75.run i))
        (@Transfer.Prog.models_empty q75.stage) (Rep.reidx q72 q75) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Bool) _ (fun i => Bool) q78 (@Transfer.tr_std q75.stage Type Bool) :);
        have q80 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q79 :); have q88 := (fun (q81 : Reidx q75.stage) (q82 : (i : ShelfModel.Sample) → q71 (q75.run (q81.run i)) → Bool) (q83 : Rep q81.stage c q82) =>
        have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q71 (q75.run (q81.run i))) (@Transfer.Prog.models_empty q81.stage) (Rep.reidx (Rep.reidx q72 q75) q81) :);
        have q85 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2) (FintObj S) _ idxFin _ (fun i => q76 (q81.run i)) q84 (Rep.reidx q77 q81) :); have q86 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Bool)
        (Swatch S) _ c _ q82 q85 q83 :); have q87 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × (ρ.1.2 → Bool)) => @HDiv.hDiv ℝ ℝ ℝ _ (@Finset.sum ρ.1.1.2 ℝ _ (@Finset.univ ρ.1.1.2 ρ.1.2)
        (fun s => if ρ.2 s = true then 1 else 0)) (@Nat.cast ℝ _ (@Fintype.card ρ.1.1.2 ρ.1.2))) _ (fixed ℝ) _ q86 (@Transfer.tr_std q81.stage Type ℝ) :); (Transfer.doneBase q81.stage _ q87 :) :); (Transfer.discharge _ _
        (Swatch S) _ _ q80 q88 :) :); (Transfer.discharge _ _ (FintObj S) _ _ q74 q89 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q70 (Type 1) Type) q90 :)
      have q107 := fun (q1 : ShelfModel.Stage) => have q105 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.tr_fact (IsHFinite S) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ S _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q103 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q21 := (fun (q8 : NSA.Obj.El S) (q9 : Reidx q5.stage)
        (q10 : (i : ShelfModel.Sample) → q2 (q5.run (q9.run i))) (q11 : Rep q9.stage q8 q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q5.run (q9.run i)))
        (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q3 q5) q9) :); have q16 := (@Transfer.Prog.models_assumeProof q9.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _ q15 (@instHFiniteOfHIdx S qi1) (fun i =>
        ⟨PUnit.unit, q2 (q5.run (q9.run i))⟩) (fun (q14 : ShelfModel.Sample) => q6 (q9.run q14)) q12 :); have q18 := (@Transfer.Prog.models_push q9.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset S) q15 (HFinset.univ S)
        (fun i => ⟨PUnit.unit, q2 (q5.run (q9.run i))⟩) (fun (i : ShelfModel.Sample) => @Finset.univ (q2 (q5.run (q9.run i))) (Fintype.ofFinite (q2 (q5.run (q9.run i))))) q12 (Transfer.Prog.rep_read _ _ _ _ _ q13 _ q16) :);
        have q19 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) S _ q8 _ q10 q18 q11 :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q19 :) :); have q22 := (@Transfer.tr_ex q5.stage S (fun i => q2 (q5.run i)) (fun i =>
        i ∈ HFinset.univ S) (fun (i : ShelfModel.Sample) => fun (x18 : q2 (q5.run i)) => @Membership.mem (q2 (q5.run i)) (Finset (q2 (q5.run i))) _ (@Finset.univ (q2 (q5.run i)) (Fintype.ofFinite (q2 (q5.run i)))) x18)
        (Rep.reidx q3 q5) q21 :); have q102 := (fun (q23 : Reidx q5.stage) (q24 : ∀ (i : ShelfModel.Sample), @Exists (q2 (q5.run (q23.run i))) (fun (x20 : q2 (q5.run (q23.run i))) => @Membership.mem (q2 (q5.run (q23.run i))) (Finset (q2
        (q5.run (q23.run i)))) _ (@Finset.univ (q2 (q5.run (q23.run i))) (Fintype.ofFinite (q2 (q5.run (q23.run i))))) x20)) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q5.run
        (q23.run i))) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx (Rep.reidx q3 q5) q23) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Bool) _ (fun i => Bool) q25
        (@Transfer.tr_std q23.stage Type Bool) :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q26 :); have q101 := (fun (q28 : Reidx q23.stage) (q29 : (i : ShelfModel.Sample) → q2 (q5.run (q23.run
        (q28.run i))) → Bool) (q30 : Rep q28.stage c q29) => have q99 := (fun (q31 : Reidx q28.stage) (q32 : (i : ShelfModel.Sample) → Fintype (q2 (q5.run (q23.run (q28.run (q31.run i)))))) (q33 : Rep q31.stage (I := FintObj S) (α := fun
        (i : ShelfModel.Sample) => Fintype (q2 (q5.run (q23.run (q28.run (q31.run i)))))) idxFin q32) => have q37 := (fun (q36 : ShelfModel.Sample) => q24 (q28.run (q31.run q36)) :); have q39 := (fun (q38 : ShelfModel.Sample) => q6 (q23.run
        (q28.run (q31.run q38))) :); have q40 := (@Transfer.Prog.models_assumeProof q31.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _ q15 q17 (fun i => ⟨PUnit.unit, q2 (q5.run (q23.run (q28.run (q31.run i))))⟩) q39
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ S _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ S _ (@Rep.reidx _ _ _ S _ (Rep.reidx (Rep.reidx q3 q5) q23) q28) q31)) :); have q41 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q5) q23) q28) q31 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q5.run (q23.run (q28.run (q31.run i))))) (@Transfer.Prog.models_empty q31.stage) q41 :);
        have q43 := (@Transfer.Prog.models_push q31.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset S) q15 (HFinset.univ S) (fun i => ⟨PUnit.unit, q2 (q5.run (q23.run (q28.run (q31.run i))))⟩) (fun (i : ShelfModel.Sample) =>
        @Finset.univ (q2 (q5.run (q23.run (q28.run (q31.run i))))) (Fintype.ofFinite (q2 (q5.run (q23.run (q28.run (q31.run i))))))) q42 (Transfer.Prog.rep_read _ _ _ _ _ q13 _ q40) :);
        have q44 := (@Transfer.Prog.models_assumeProof q31.stage ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (∃ i, i ∈ HFinset.univ S) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2)
        (HFinset S) q15 (HFinset.univ S)) q7 (fun (i : ShelfModel.Sample) => @Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, q2 (q5.run (q23.run (q28.run (q31.run i))))⟩) (@Finset.univ (q2 (q5.run (q23.run (q28.run
        (q31.run i))))) (Fintype.ofFinite (q2 (q5.run (q23.run (q28.run (q31.run i)))))))) q37 q43 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (HDist.uniform._proof_2 _ q7) _ q44 :); have q46 := (@Transfer.Prog.models_push q31.stage
        ((_ : PUnit.{1}) × Type) (fun ρ => FProb ρ.2) (HDist S) q15 (HDist.unif S) (fun i => ⟨PUnit.unit, q2 (q5.run (q23.run (q28.run (q31.run i))))⟩) (fun (i : ShelfModel.Sample) => @FProb.uniform (q2 (q5.run (q23.run (q28.run
        (q31.run i))))) (@Finset.univ (q2 (q5.run (q23.run (q28.run (q31.run i))))) (Fintype.ofFinite (q2 (q5.run (q23.run (q28.run (q31.run i))))))) (@HDist.uniform._proof_1 (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2)
        (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, q2 (q5.run (q23.run (q28.run (q31.run i))))⟩) (@Finset.univ (q2 (q5.run (q23.run (q28.run (q31.run i))))) (Fintype.ofFinite (q2 (q5.run
        (q23.run (q28.run (q31.run i)))))))) (q24 (q28.run (q31.run i)))))) q42 q45 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (@HDist.measure._proof_1 S (HDist.unif S)) _ q46 :); have q48 := (@Transfer.Prog.models_push q31.stage
        ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2) (HMeasure S) q15 q34 (fun i => ⟨PUnit.unit, q2 (q5.run (q23.run (q28.run (q31.run i))))⟩) (fun (i : ShelfModel.Sample) => @FProb.toFMeasure (q2 (q5.run (q23.run (q28.run
        (q31.run i))))) (@FProb.uniform (q2 (q5.run (q23.run (q28.run (q31.run i))))) (@Finset.univ (q2 (q5.run (q23.run (q28.run (q31.run i))))) (Fintype.ofFinite (q2 (q5.run (q23.run (q28.run (q31.run i))))))) (@HDist.uniform._proof_1
        (@Subtype.mk ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ∃ i, i ∈ ρ.2) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, q2 (q5.run (q23.run (q28.run (q31.run i))))⟩) (@Finset.univ (q2 (q5.run
        (q23.run (q28.run (q31.run i))))) (Fintype.ofFinite (q2 (q5.run (q23.run (q28.run (q31.run i)))))))) (q24 (q28.run (q31.run i))))))) q42 q47 :); have q66 := (fun (q49 : NSA.Obj.El S) (q50 : Reidx q31.stage)
        (q51 : (i : ShelfModel.Sample) → q2 (q5.run (q23.run (q28.run (q31.run (q50.run i)))))) (q52 : Rep q50.stage q49 q51) => have q53 := (@ite_internal (fixed ℝ) (ieval c q49 = std true) (LinearOrder.toDecidableEq (ieval c q49)
        (std true)) 1 0 :); have q54 := (@icond._proof_1 (fixed ℝ) (truthData (ieval c q49 = std true)) 1 0 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ)
        (@Transfer.Prog.models_empty q50.stage) (@Transfer.tr_std q50.stage Type ℝ) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q5.run (q23.run (q28.run (q31.run
        (q50.run i)))))) (@Transfer.Prog.models_empty q50.stage) (@Rep.reidx _ _ _ S _ q41 q50) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Bool) _ (fun i => Bool) q56
        (@Transfer.tr_std q50.stage Type Bool) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr S (fixed Bool)) _ c _ (fun i => q29 (q31.run (q50.run i))) q57 (Rep.reidx (@Rep.reidx _ _ _ c q29 q30 q31) q50) :);
        have q59 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ q49 _ q51 q58 q52 :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 S (fixed Bool) c q49) _ q59 :); have q61 := (Transfer.tr_eq _ _
        (ieval c q49) _ _ _ q60 (@Transfer.tr_std q50.stage Bool true) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (truthData (ieval c q49 = std true)) _ (fun i => q29 (q31.run (q50.run i))
        (q51 i) = true) q55 (Transfer.rep_truthData _ _ q61) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) (fixed ℝ) _ 1 _ (fun i => 1) q62 (@Transfer.tr_std q50.stage ℝ 1) :); have q64 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.1.2) (fixed ℝ) _ 0 _ (fun i => 0) q63 (@Transfer.tr_std q50.stage ℝ 0) :); (Transfer.rep_rewrite _ _ _ q53 _ _ (Transfer.Prog.rep_read _ _ _ _ _ q54 _ q64) :) :); have q67 := (opackOn_rep _ _ (fun s =>
        if ieval c s = std true then 1 else 0) _ _ (fun (i : ShelfModel.Sample) => fun (s : q2 (q5.run (q23.run (q28.run (q31.run i))))) => @ite ℝ (q29 (q31.run i) s = true) (Classical.propDecidable (q29 (q31.run i) s = true)) 1 0) q41
        (@Transfer.tr_std q31.stage Type ℝ) q66 (HFinset.pred (HMeasure.supp q34)) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr S (fixed ℝ)) _ q35 _ (fun (i : ShelfModel.Sample) => fun (s : q2 (q5.run (q23.run
        (q28.run (q31.run i))))) => @ite ℝ (q29 (q31.run i) s = true) (Classical.propDecidable (q29 (q31.run i) s = true)) 1 0) q48 q67 :); have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.eval._proof_1 S q34 q35) _ q68 :);
        have q93 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q92) _ (@Transfer.Prog.models_push _ _ _ _ _ c _ _ (@Transfer.Prog.models_push _ _ _ _ q15 _ _ q32 q42 q33) (@Rep.reidx _ _ _ c q29 q30 q31)) :);
        have q94 := (Transfer.tr_eq _ _ (hexpect (HDist.unif S) fun s => if ieval c s = std true then 1 else 0) (density c) _ _ q69 q93 :); have q97 := (fun (q95 : ShelfModel.Sample) => q0 (q6 (q23.run (q28.run (q31.run q95)))) (q24
        (q28.run (q31.run q95))) (q29 (q31.run q95)) (q32 q95) :); (Transfer.doneBase q31.stage _ (Transfer.finish _ _ q94 q97) :) :); (Transfer.discharge _ _ (FintObj S) _ _ (@Transfer.Prog.rep_readType _ _ _ q15 _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ S _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ S _ (Rep.reidx (Rep.reidx q3 q5) q23) q28))) q99 :) :); (Transfer.discharge _ _ (Swatch S) _ _ q27 q101 :) :);
        (Transfer.dischargeProof _ _ _ (id q7) _ q22 q102 :) :); (Transfer.dischargeProof _ _ _ (id (@instHFiniteOfHIdx S qi1)) _ q4 q103 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q105 :)
      exact Transfer.doneClose _ _ q107); rename_i qc1 qc0; clear S density_hexpect qc1 qc0 c; intro S capture capture c capture); rw [FProb.eval_uniform]
  unfold Fintype.card
  congr!

lemma density_rexpect_mul [Testable S] [HIdx S] [Nonempty S] (c : Swatch S) (x : G.R) :
    rexpect (HDist.unif S) (fun s => if c s = std true then x else 0) =
      x * G.res (density c) := by
  let y (s : S) := if c s = std true then (1:ℝˢ) else 0
  let z (s : S) := if c s = std true then (1:G.R) else 0
  have e : rexpect (HDist.unif S) z = G.res (density c) := by
    have p : z = (fun s => G.res (y s)) := by funext s; unfold z y; split <;> simp
    rw [p, rexpect, reval_res (G:=G) (HDist.measure (HDist.unif S)) (g:=y)
      (by unfold y; exact fun I => plot_fun fun J r x a => plot_ite (Plot.app (Plot.app (Plot.app (legal_internal_eq J) (legal_auto (fixed Bool) J)) (Plot.app (legal_ieval_const c J) ‹Plot x›)) (legal_auto (std true) J)) (legal_auto 1 J)
            (legal_auto 0 J)) (by
                               intro s; unfold y; split <;> (first
                                                             | (set_option backward.isDefEq.respectTransparency false in
                                                                have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                let q4 := Tropic.Step.one q3
                                                                let q5 : (Tropic.Basis q3) := { base := 3, env := fun h => q4 }
                                                                have q7 := fun (q1 : ¬Scale.Mod G 1) => have q6 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) q1
                                                                  (Tropic.Step.cmp_z q3 (Scale.v G) q4 q4 q1) _ (Tropic.Mag.zero q3 q5 (Scale.v G)) (@Tropic.checked q3 q5 _ 3 rfl rfl) :); (Tropic.Mag.finish _ _ q6 :)
                                                                exact Classical.byContradiction q7)
                                                             | (set_option backward.isDefEq.respectTransparency false in
                                                                have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                have q4 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q3)
                                                                have q6 := fun (q1 : ¬Scale.Mod G 0) => Tropic.Step.cmp_z q3 (Scale.v G) (Tropic.Step.zero q3) (Tropic.Step.one q3) q1 q4
                                                                exact Classical.byContradiction q6)))]
    exact congrArg _ (density_hexpect c)
  rw [← e, rexpect, rexpect, ← reval_mul (HDist.measure (HDist.unif S)) (f:=z) x (by unfold z; exact fun I => plot_fun fun J r x a => plot_ite (Plot.app (Plot.app (Plot.app (legal_internal_eq J) (legal_auto (fixed Bool) J)) (Plot.app
                                                                                       (legal_ieval_const c J) ‹Plot x›)) (legal_auto (std true) J)) (legal_auto 1 J) (legal_auto 0 J))]
  apply congrArg; funext s; unfold z; split <;> simp

lemma end_rank_zero : Hom.rank (0 : X.End) = 0 := by
  have h : Hom.range (0 : X.End) = ⊥ := by
    ext; rw [Hom.mem_range]; simp [eq_comm]
  rw [Hom.rank,h,Obj.Sub.dim_bot]

lemma end_rank_one : Hom.rank (1 : X.End) = X.dim :=
  (1 : X.Aut).injective.rank

namespace Board.Covers
variable [HIdx S] {b : Board S X} {ok} (h : b.Covers ok)
include h

lemma image_mask_le {P : zMat S} (hp : ok P)
    {c d : Swatch S} (hf : Fits P c d) :
    (b.seat P).image (b.mask c).range ≤ (b.mask d).range := by
  rw [Hom.image_le_iff]
  intro x hx
  obtain ⟨y,rfl⟩ := Hom.mem_range.mp hx
  rw [← Hom.mul_apply, h.slide_mask hp hf, Hom.mul_apply]
  exact Hom.apply_mem_range ..

lemma range_mask_le {c d : Swatch S} (hle : ∀ i, c i = std true → d i = std true) :
    (b.mask c).range ≤ (b.mask d).range := by
  rw [← h.mask_mul_of_le hle, Obj.Sub.le_iff]
  intro x hx
  obtain ⟨y,rfl⟩ := Hom.mem_range.mp hx
  rw [Hom.mul_apply]
  exact Hom.apply_mem_range ..

lemma rank_mask [Testable S] [Nonempty S] (hl : G.Mod (hlog (hcard S))) (c : Swatch S) :
    (b.mask c).rank = X.dim * G.res (density c) := by
  have t := h.pack_sub hl (U := fun c => (b.mask c).range) (by (rename_i p4_1 p4_2 p4_3; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Hom.legal_range J) (legal_auto X J)) (legal_auto X J)) (Plot.app (Plot.app
    (Plot.app (Plot.app (Plot.app (legal_mask J) (legal_auto X J)) (legal_auto S J)) (legal_auto p4_1 J)) (legal_auto b J)) ‹Plot x›)))
    (fun _ _ _ hp => h.image_mask_le (h.cheap (by rw [hp]; (set_option backward.isDefEq.respectTransparency false in
                                                            have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                            have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                            let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                            have q6 := fun (q1 : @Not (@Grow (NSA.Obj.El (fixed ℝ)) _ _ 2 0 1)) => Tropic.Step.cmp_z _ (Tropic.Step.two q4) (Tropic.Step.zero q4) (Tropic.Step.one q4) q1 rfl
                                                            exact Classical.byContradiction q6)))) c
  rw [Hom.rank,t, ← density_rexpect_mul]
  apply congrArg; funext s
  rw [← Hom.rank]
  obtain e|e : c s = std true ∨ c s = std false := by (suffices q0 : ∀ {S : Type} (c : S → Bool) (s : S), c s = true ∨ c s = false from (by
                                                          set_option backward.isDefEq.respectTransparency false in
                                                          have q29 := fun (q1 : ShelfModel.Stage) => have q27 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                            (GermKit.U.standard Type) _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Bool) _
                                                            (fun i => Bool) q4 (@Transfer.tr_std q1 Type Bool) :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q26 := (fun (q7 : Reidx q1)
                                                            (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → Bool) (q9 : Rep q7.stage c q8) => have q24 := (fun (q10 : Reidx q7.stage) (q11 : (i : ShelfModel.Sample) → q2 (q7.run (q10.run i)))
                                                            (q12 : Rep q10.stage s q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run (q10.run i)))
                                                            (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q7) q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Bool) _
                                                            (fun i => Bool) q13 (@Transfer.tr_std q10.stage Type Bool) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr S (fixed Bool)) _ c _ (fun i => q8
                                                            (q10.run i)) q14 (Rep.reidx q9 q10) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) S _ s _ q11 q15 q12 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _
                                                            (@ieval._proof_1 S (fixed Bool) c s) _ q16 :); have q18 := (Transfer.tr_eq _ _ (ieval c s) _ _ _ q17 (@Transfer.tr_std q10.stage Bool true) :); have q19 := (Transfer.tr_eq _ _
                                                            (ieval c s) _ _ _ q17 (@Transfer.tr_std q10.stage Bool false) :); have q22 := (fun (q20 : ShelfModel.Sample) => @q0 (q2 (q7.run (q10.run q20))) (q8 (q10.run q20)) (q11 q20) :);
                                                            have q23 := (Transfer.finish _ _ (Transfer.tr_or _ _ _ _ q18 q19) q22 :); (Transfer.doneBase q10.stage _ q23 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q7) q24 :) :);
                                                            (Transfer.discharge _ _ (Swatch S) _ _ q6 q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q27 :)
                                                          exact Transfer.doneClose _ _ q29); rename_i qc2 qc1 qc0; clear S qc2 b ok h rank_mask qc1 qc0 hl c t s; intro S c s); simp
  · rw [if_pos e,e,h.mask_true,end_rank_one]
  · rw [e,if_neg (by (suffices q0 : ¬false = true from (by
                         set_option backward.isDefEq.respectTransparency false in
                         have q1 := @Transfer.tr_std ShelfModel.Stage.first Bool false
                         have q2 := @Transfer.tr_std ShelfModel.Stage.first Bool true
                         have q3 := Transfer.tr_not _ _ (Transfer.tr_eq _ _ _ _ _ _ q1 q2)
                         exact Transfer.finish _ _ q3 (fun (q4 : ShelfModel.Sample) => q0))); decide),h.mask_false,end_rank_zero]

end Board.Covers

def lastRows (m k : ℕˢ) : Swatch (HFin m) :=
  Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin (delta% (delta% ρ.1).2) → Bool) (fun ρ i => decide ((delta% (delta% ρ.1).2) - (delta% ρ.2) ≤ i.val)) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ)
    (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty m) k) (Swatch (HFin m)) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q17 := fun (q1 : ShelfModel.Stage) => have q15 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 m q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q2 (@Transfer.Prog.models_empty q1) q3 :);
         have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q6 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin m) _ (fun i => Fin (q2 i)) (@Transfer.Prog.models_empty q1) q8 :);
         have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Bool) _ (fun i => Bool) q9 (@Transfer.tr_std q1 Type Bool) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q10 :);
         have q13 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 k q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q4 q6 q5 :); have q12 := (@Transfer.Prog.fits q1 ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ =>
         Fin ρ.1.2 → Bool) (fun ρ i => decide (ρ.1.2 - ρ.2 ≤ i.val)) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty m) k) (Swatch (HFin m)) (fun i =>
         ⟨⟨PUnit.unit, q2 i⟩, q4 i⟩) q7 q11 :); (Transfer.doneBase q1 _ q12 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q13 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q15 :)
       exact Transfer.doneClose _ _ q17))

lemma density_lastRows {m k : ℕˢ} (h : k ≤ m) :
    density (lastRows m k) = (k:ℝˢ) / m := by
  (suffices q0 : ∀ {x4 : ℕ}, ∀ {x5 : ℕ}, (x4 ≤ x5) → @Eq ℝ (@HDiv.hDiv ℝ ℝ ℝ _ (@Finset.sum (Fin x5) ℝ _ (@Finset.univ (Fin x5) inferInstance) (fun s => if (fun i => decide (x5 - x4 ≤ i.val)) s = true then 1 else 0)) (@Nat.cast ℝ _
     (@Fintype.card (Fin x5) inferInstance))) (Nat.cast x4 / Nat.cast x5) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q33 := fun (q11 : ShelfModel.Stage) => have q31 := (fun (q12 : ShelfModel.Sample → Type) (q13 : Rep q11 (HFin m) q12) => have q29 := (fun (q14 : Reidx q11) (q15 : (i : ShelfModel.Sample) → Fintype (q12 (q14.run i)))
        (q16 : Rep q14.stage (I := FintObj (HFin m)) (α := fun (i : ShelfModel.Sample) => Fintype (q12 (q14.run i))) idxFin q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin m) _ (fun i =>
        q12 (q14.run i)) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q13 q14) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Bool) _ (fun i => Bool) q17
        (@Transfer.tr_std q14.stage Type Bool) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q18 :); have q27 := (fun (q20 : Reidx q14.stage) (q21 : (i : ShelfModel.Sample) → q12 (q14.run (q20.run i)) → Bool)
        (q22 : Rep q20.stage (lastRows m k) q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin m) _ (fun i => q12 (q14.run (q20.run i))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx
        (Rep.reidx q13 q14) q20) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2) (FintObj (HFin m)) _ idxFin _ (fun i => q15 (q20.run i)) q23 (Rep.reidx q16 q20) :); have q25 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → Bool) (Swatch (HFin m)) _ (lastRows m k) _ q21 q24 q22 :); have q26 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × (ρ.1.2 → Bool)) => @HDiv.hDiv ℝ ℝ ℝ _
        (@Finset.sum ρ.1.1.2 ℝ _ (@Finset.univ ρ.1.1.2 ρ.1.2) (fun s => if ρ.2 s = true then 1 else 0)) (@Nat.cast ℝ _ (@Fintype.card ρ.1.1.2 ρ.1.2))) _ (fixed ℝ) _ q25 (@Transfer.tr_std q20.stage Type ℝ) :);
        (Transfer.doneBase q20.stage _ q26 :) :); (Transfer.discharge _ _ (Swatch (HFin m)) _ _ q19 q27 :) :); (Transfer.discharge _ _ (FintObj (HFin m)) _ _ (@Transfer.Prog.rep_readType q11 _ _ _ _ (@Transfer.Prog.models_push q11
        (PUnit.{1}) _ _ _ _ _ q12 (@Transfer.Prog.models_empty q11) q13)) q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 (Type 1) Type) q31 :)
      have q55 := fun (q39 : ShelfModel.Stage) => have q53 := (fun (q40 : ShelfModel.Sample → ℕ) (q41 : Rep q39 m q40) => have q44 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q40 (@Transfer.Prog.models_empty q39) q41 :);
        have q46 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q44 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin m) _ (fun i => Fin (q40 i))
        (@Transfer.Prog.models_empty q39) q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Bool) _ (fun i => Bool) q47 (@Transfer.tr_std q39 Type Bool) :);
        have q49 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q48 :); have q51 := (fun (q42 : ShelfModel.Sample → ℕ) (q43 : Rep q39 k q42) => have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ k _ q42 q44 q43 :); have q50 := (@Transfer.Prog.fits q39 ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin ρ.1.2 → Bool) (fun ρ i => decide (ρ.1.2 - ρ.2 ≤ i.val)) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ)
        (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty m) k) (Swatch (HFin m)) (fun i => ⟨⟨PUnit.unit, q40 i⟩, q42 i⟩) q45 q49 :); (Transfer.doneBase q39 _ q50 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q39 Type ℕ) q51 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q39 Type ℕ) q53 :)
      have q60 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (hnatCast k) (hnatCast m)
      have q74 := fun (q1 : ShelfModel.Stage) => have q72 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 k q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q70 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 m q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q4 q6 q5 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q7 :);
        have q69 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) ≤ q4 (q9.run i)) => have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q4 (q9.run i))
        (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q5 q9) :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin m) _
        (fun i => Fin (q4 (q9.run i))) (@Transfer.Prog.models_empty q9.stage) q35 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (instHIdxHFin._proof_1 m) _ q34 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2) (FintObj
        (HFin m)) _ idxFin _ (fun i => inferInstance) q36 q37 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q2 (q9.run i)) q34 (Rep.reidx q3 q9) :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q55) _ q56 :); have q58 := (@Transfer.Prog.models_push q9.stage ((ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) (fun ρ => ρ.1.2 → Bool) (Swatch (HFin m)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
        Fintype ρ.2) (FintObj (HFin m)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (HFin m)) idxFin) (lastRows m k) (fun i => ⟨⟨PUnit.unit, Fin (q4 (q9.run i))⟩, inferInstance⟩) (fun i i_1 =>
        decide (q4 (q9.run i) - q2 (q9.run i) ≤ i_1.val)) q38 q57 :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q33) _ q58 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q2
        (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast k) _ q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ (hnatCast k) _ (fun i => Nat.cast (q2 (q9.run i))) (@Transfer.Prog.models_empty q9.stage) q62 :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast m) _ q34 :);
        have q65 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast m) _ (fun i => Nat.cast (q4 (q9.run i))) q63 q64 :); have q66 := (Transfer.tr_eq _ _ (density (lastRows m k)) _ _ _ q59
        (Transfer.Prog.rep_read _ _ _ _ _ q60 _ q65) :); have q68 := (Transfer.finish _ _ q66 (fun (q67 : ShelfModel.Sample) => q0 (q10 q67)) :); (Transfer.doneBase q9.stage _ q68 :) :); (Transfer.dischargeProof _ _ _ h _ q8 q69 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q70 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q72 :)
      exact Transfer.doneClose _ _ q74); clear m k h; intro k m h)
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le' h
  simp only [Nat.add_sub_cancel, decide_eq_true_eq,Fintype.card_fin]
  rw [Fin.sum_univ_add]
  simp [show ∀ i : Fin a, ¬ a ≤ i.val from fun i => i.isLt.not_ge]

lemma density_toggle [HIdx S] [Nonempty S] (c : Swatch S) :
    density (toggle c) = 1 - density c := by
  have h : Nonempty S := inferInstance
  (suffices q0 : ∀ {x6 : Type}, (Nonempty x6) → ∀ (capture : Fintype x6), ∀ (x9 : x6 → Bool), @Eq ℝ ((∑ s, if (fun s => !x9 s) s = true then 1 else 0) / Nat.cast (Fintype.card x6)) (1 - (∑ s, if x9 s = true then 1 else 0) / Nat.cast
     (Fintype.card x6)) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 _
      have q36 := fun (q15 : ShelfModel.Stage) => have q34 := (fun (q16 : ShelfModel.Sample → Type) (q17 : Rep q15 S q16) => have q32 := (fun (q18 : Reidx q15) (q19 : (i : ShelfModel.Sample) → Fintype (q16 (q18.run i))) (q20 : Rep q18.stage
        (I := FintObj S) (α := fun (i : ShelfModel.Sample) => Fintype (q16 (q18.run i))) idxFin q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q16 (q18.run i))
        (@Transfer.Prog.models_empty q18.stage) (Rep.reidx q17 q18) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Bool) _ (fun i => Bool) q21 (@Transfer.tr_std q18.stage Type Bool) :);
        have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q22 :); have q31 := (fun (q24 : Reidx q18.stage) (q25 : (i : ShelfModel.Sample) → q16 (q18.run (q24.run i)) → Bool) (q26 : Rep q24.stage (toggle c) q25) =>
        have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q16 (q18.run (q24.run i))) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx q17 q18) q24) :);
        have q28 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2) (FintObj S) _ idxFin _ (fun i => q19 (q24.run i)) q27 (Rep.reidx q20 q24) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Bool) (Swatch S) _
        (toggle c) _ q25 q28 q26 :); have q30 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × (ρ.1.2 → Bool)) => @HDiv.hDiv ℝ ℝ ℝ _ (@Finset.sum ρ.1.1.2 ℝ _ (@Finset.univ ρ.1.1.2 ρ.1.2)
        (fun s => if ρ.2 s = true then 1 else 0)) (@Nat.cast ℝ _ (@Fintype.card ρ.1.1.2 ρ.1.2))) _ (fixed ℝ) _ q29 (@Transfer.tr_std q24.stage Type ℝ) :); (Transfer.doneBase q24.stage _ q30 :) :); (Transfer.discharge _ _
        (Swatch S) _ _ q23 q31 :) :); (Transfer.discharge _ _ (FintObj S) _ _ (@Transfer.Prog.rep_readType q15 _ _ _ _ (@Transfer.Prog.models_push q15 (PUnit.{1}) _ _ _ S _ q16 (@Transfer.Prog.models_empty q15) q17)) q32 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15 (Type 1) Type) q34 :)
      have q64 := fun (q43 : ShelfModel.Stage) => have q62 := (fun (q44 : ShelfModel.Sample → Type) (q45 : Rep q43 S q44) => have q60 := (fun (q46 : Reidx q43) (q47 : (i : ShelfModel.Sample) → Fintype (q44 (q46.run i))) (q48 : Rep q46.stage
        (I := FintObj S) (α := fun (i : ShelfModel.Sample) => Fintype (q44 (q46.run i))) idxFin q47) => have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q44 (q46.run i))
        (@Transfer.Prog.models_empty q46.stage) (Rep.reidx q45 q46) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Bool) _ (fun i => Bool) q49 (@Transfer.tr_std q46.stage Type Bool) :);
        have q51 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q50 :); have q59 := (fun (q52 : Reidx q46.stage) (q53 : (i : ShelfModel.Sample) → q44 (q46.run (q52.run i)) → Bool) (q54 : Rep q52.stage c q53) =>
        have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q44 (q46.run (q52.run i))) (@Transfer.Prog.models_empty q52.stage) (Rep.reidx (Rep.reidx q45 q46) q52) :);
        have q56 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2) (FintObj S) _ idxFin _ (fun i => q47 (q52.run i)) q55 (Rep.reidx q48 q52) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Bool)
        (Swatch S) _ c _ q53 q56 q54 :); have q58 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × (ρ.1.2 → Bool)) => @HDiv.hDiv ℝ ℝ ℝ _ (@Finset.sum ρ.1.1.2 ℝ _ (@Finset.univ ρ.1.1.2 ρ.1.2)
        (fun s => if ρ.2 s = true then 1 else 0)) (@Nat.cast ℝ _ (@Fintype.card ρ.1.1.2 ρ.1.2))) _ (fixed ℝ) _ q57 (@Transfer.tr_std q52.stage Type ℝ) :); (Transfer.doneBase q52.stage _ q58 :) :); (Transfer.discharge _ _
        (Swatch S) _ _ q51 q59 :) :); (Transfer.discharge _ _ (FintObj S) _ _ (@Transfer.Prog.rep_readType q43 _ _ _ _ (@Transfer.Prog.models_push q43 (PUnit.{1}) _ _ _ S _ q44 (@Transfer.Prog.models_empty q43) q45)) q60 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q43 (Type 1) Type) q62 :)
      have q80 := fun (q1 : ShelfModel.Stage) => have q78 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q76 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), Nonempty (q2 (q4.run i))) => have q74 := (fun
        (q6 : Reidx q4.stage) (q7 : (i : ShelfModel.Sample) → Fintype (q2 (q4.run (q6.run i)))) (q8 : Rep q6.stage (I := FintObj S) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q4.run (q6.run i)))) idxFin q7) =>
        have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q6.run i))) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx (Rep.reidx q3 q4) q6) :);
        have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Bool) _ (fun i => Bool) q9 (@Transfer.tr_std q6.stage Type Bool) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q10 :); have q73 := (fun (q12 : Reidx q6.stage) (q13 : (i : ShelfModel.Sample) → q2 (q4.run (q6.run (q12.run i))) → Bool) (q14 : Rep q12.stage c q13) => have q37 := (Transfer.Prog.rep_read _ _ _ _ _
        (@toggle._proof_1 S c) _ (@Transfer.Prog.models_push _ _ _ _ _ c _ q13 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ S _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ S _ (Rep.reidx (Rep.reidx q3 q4) q6) q12)) q14) :);
        have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q6.run (q12.run i)))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q12) :);
        have q39 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2) (FintObj S) _ idxFin _ (fun i => q7 (q12.run i)) q38 (Rep.reidx q8 q12) :); have q40 := (@Transfer.Prog.models_push q12.stage
        ((ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) (fun ρ => ρ.1.2 → Bool) (Swatch S) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Fintype ρ.2) (FintObj S) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty S) idxFin) (toggle c) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q6.run (q12.run i)))⟩, q7 (q12.run i)⟩) (fun i s => !q13 i s) q39 q37 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q36) _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q12.stage) (@Transfer.tr_std q12.stage ℝ 1) :);
        have q65 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q64) _ (@Transfer.Prog.models_push _ _ _ _ _ c _ q13 q39 q14) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (density c) _ (fun i =>
        (∑ s, if q13 i s = true then 1 else 0) / Nat.cast (Fintype.card (q2 (q4.run (q6.run (q12.run i)))))) q42 q65 :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℝ Real.instSub 1 (density c)) _ q66 :);
        have q68 := (Transfer.tr_eq _ _ (density (toggle c)) _ _ _ q41 q67 :); have q71 := (fun (q69 : ShelfModel.Sample) => q0 (q5 (q6.run (q12.run q69))) (q7 (q12.run q69)) (q13 q69) :); (Transfer.doneBase q12.stage _
        (Transfer.finish _ _ q68 q71) :) :); (Transfer.discharge _ _ (Swatch S) _ _ q11 q73 :) :); (Transfer.discharge _ _ (FintObj S) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ S _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ S q2 q3 q4))) q74 :) :); (Transfer.dischargeProof _ _ _ h _ (Transfer.tr_nonempty _ _ q3) q76 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q78 :)
      exact Transfer.doneClose _ _ q80); rename_i qc1 qc0; clear S density_toggle qc1 qc0 c h; intro S h capture c)
  rw [eq_sub_iff_add_eq, ← add_div, ← Finset.sum_add_distrib,
    div_eq_one_iff_eq (by positivity)]
  calc
    _ = ∑ _s : S, (1:ℝ) := Finset.sum_congr rfl fun s _ => by
      by_cases e : c s = true <;> simp [e]
    _ = _ := by simp

end OAI.NumberTheory.RankCircuits.Pas
