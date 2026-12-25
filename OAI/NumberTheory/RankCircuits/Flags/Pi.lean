-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.Flags.Pair
public import OAI.NumberTheory.RankCircuits.HX.DimPi

/-!
# Hyperproducts of flags
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits
open NSA Growth
set_option synthInstance.maxSize 4096

namespace NSA.Grain
variable {G : Scale} {κ : HX.Sig G} {I : Obj.{0}} [G.Small I]

def gatherPoints (s : I → Grain G) : HFinset ℝˢ :=
  have := G.small_hFinite I
  (@Transfer.Prog.read ((ρ : { ρ : (_ : PUnit.{1}) × Type // Finite (delta% ρ.2) }) × ((delta% ρ.1).2 → Finset ℝ)) (fun ρ => Finset ℝ) (fun (ρ : (ρ : { ρ : (_ : PUnit.{1}) × Type // Finite (delta% ρ.2) }) × ((delta% ρ.1).2 → Finset ℝ)) =>
    @Finset.biUnion (delta% (delta% (delta% ρ.1).1).2) ℝ _ (@Finset.univ (delta% (delta% (delta% ρ.1).1).2) (@Fintype.ofFinite (delta% (delta% (delta% ρ.1).1).2) (((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       have q1 := @Subtype.property ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) hpb0.fst
       exact HFinset.univ._proof_1 (⟨⟨PUnit.unit, hpb0.fst.val.snd⟩, q1⟩)))) : ∀ (ρ : (ρ : { ρ : (_ : PUnit.{1}) × Type // Finite (delta% ρ.2) }) × ((delta% ρ.1).2 → Finset ℝ)), @Finite ((delta% (delta% (@Subtype.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finite (delta% ρ.2)) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit (delta% (delta% (delta% ρ.1).1).2)) (delta% ρ.1).2).1).2))) ρ))) (delta% ρ.2)) (Transfer.Prog.push { ρ : (_ : PUnit.{1}) × Type // Finite (delta% ρ.2) } (fun (ρ : { ρ : (_ : PUnit.{1}) × Type // Finite (delta% ρ.2) }) => (delta% ρ.1).2 → Finset ℝ) (Arr I (HFinset (fixed ℝ))) (Transfer.Prog.assumeProof ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Finite (delta% ρ.2)) (HFinite I) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) this) (opack fun (i : Obj.El I) => (s i).points)) (HFinset (fixed ℝ)) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q4 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
         (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q21 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type)
         (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFinset (fixed ℝ)) _
         (fun i => Finset ℝ) q7 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q5.stage) (@Transfer.tr_std _ Type ℝ))) :); have q9 := (Transfer.Prog.rep_readType _
         (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q19 := (fun (q10 : Reidx q5.stage) (q11 : (i : ShelfModel.Sample) → q2 (q5.run (q10.run i)) → Finset ℝ) (q12 : Rep q10.stage (opack fun i => (s i).points) q11) => have q14 := (fun
         (q13 : ShelfModel.Sample) => q6 (q10.run q13) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx
         (Rep.reidx q3 q5) q10) :); have q16 := (@Transfer.Prog.models_assumeProof q10.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _ (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
         (GermKit.U.standard Type) Transfer.Prog.empty I) this (fun i => ⟨PUnit.unit, q2 (q5.run (q10.run i))⟩) q14 q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Finset ℝ) (Arr I (HFinset (fixed ℝ))) _ (opack fun i =>
         (s i).points) _ q11 q16 q12 :); have q18 := (Transfer.Prog.fits _ (fun ρ => Finset ℝ) (fun (ρ : (ρ : { ρ : (_ : PUnit.{1}) × Type // Finite ρ.2 }) × (ρ.1.2 → Finset ℝ)) => @Finset.biUnion ρ.1.1.2 ℝ _ (@Finset.univ ρ.1.1.2
         (@Fintype.ofFinite ρ.1.1.2 (HFinset.univ._proof_1 ⟨⟨PUnit.unit, ρ.1.1.2⟩, ρ.1.2⟩))) ρ.2) _ (HFinset (fixed ℝ)) _ q17 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
         (@Transfer.Prog.models_empty q10.stage) (@Transfer.tr_std _ Type ℝ))) :); (Transfer.doneBase q10.stage _ q18 :) :); (Transfer.discharge _ _ (Arr I (HFinset (fixed ℝ))) _ _ q9 q19 :) :);
         (Transfer.dischargeProof _ _ _ this _ q4 q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q22 :)
       exact Transfer.doneClose _ _ q24)))

theorem mem_gatherPoints {s : I → Grain G} (l : Legal s) {x : ℝˢ} :
    x ∈ gatherPoints s ↔ ∃ i, x ∈ s i := by
  let f := opack fun i => (s i).points
  have e : ∀ i, f i = (s i).points := fun i => opack_apply (by exact fun I_1 => plot_fun fun J r x a => Plot.app (legal_points J) (Plot.app (l J) a)) i
  change _ ↔ ∃ i, x ∈ (s i).points
  simp only [← e]
  have := G.small_hFinite I
  (suffices q0 : ∀ {x10 : Type}, ∀ (capture : Finite x10), ∀ (x12 : x10 → Finset ℝ), ∀ {x13 : ℝ}, @Iff (@Membership.mem ℝ (Finset ℝ) _ (@Finset.biUnion x10 ℝ _ (@Finset.univ x10 (@Fintype.ofFinite x10 (gatherPoints._proof_1
     ⟨⟨⟨PUnit.unit, x10⟩, capture⟩, x12⟩))) x12) x13) (∃ i, x13 ∈ x12 i) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      have q40 := fun (q16 : ShelfModel.Stage) => have q38 := (fun (q17 : ShelfModel.Sample → Type) (q18 : Rep q16 I q17) => have q19 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q16 _ _ _ _
        (@Transfer.Prog.models_push q16 (PUnit.{1}) _ _ _ I _ q17 (@Transfer.Prog.models_empty q16) q18)) :); have q36 := (fun (q20 : Reidx q16) (q21 : ∀ (i : ShelfModel.Sample), Finite (q17 (q20.run i))) =>
        have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q17 (q20.run i)) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx q18 q20) :); have q23 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) (GermKit.U.standard Type) _ (HFinset (fixed ℝ)) _ (fun i => Finset ℝ) q22 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q20.stage)
        (@Transfer.tr_std _ Type ℝ))) :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q23 :); have q34 := (fun (q25 : Reidx q20.stage) (q26 : (i : ShelfModel.Sample) → q17 (q20.run (q25.run i)) → Finset ℝ)
        (q27 : Rep q25.stage (opack fun i => (s i).points) q26) => have q29 := (fun (q28 : ShelfModel.Sample) => q21 (q25.run q28) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q17
        (q20.run (q25.run i))) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx q18 q20) q25) :); have q31 := (@Transfer.Prog.models_assumeProof q25.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (@Scale.small_hFinite _ _ qi1) (fun i => ⟨PUnit.unit, q17 (q20.run (q25.run i))⟩) q29 q30 :); have q32 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.2 → Finset ℝ) (Arr I (HFinset (fixed ℝ))) _ (opack fun i => (s i).points) _ q26 q31 q27 :); have q33 := (Transfer.Prog.fits _ (fun ρ => Finset ℝ) (fun
        (ρ : (ρ : { ρ : (_ : PUnit.{1}) × Type // Finite ρ.2 }) × (ρ.1.2 → Finset ℝ)) => @Finset.biUnion ρ.1.1.2 ℝ _ (@Finset.univ ρ.1.1.2 (@Fintype.ofFinite ρ.1.1.2 (HFinset.univ._proof_1 ⟨⟨PUnit.unit, ρ.1.1.2⟩, ρ.1.2⟩))) ρ.2) _ (HFinset
        (fixed ℝ)) _ q32 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q25.stage) (@Transfer.tr_std _ Type ℝ))) :); (Transfer.doneBase q25.stage _ q33 :) :);
        (Transfer.discharge _ _ (Arr I (HFinset (fixed ℝ))) _ _ q24 q34 :) :); (Transfer.dischargeProof _ _ _ (@Scale.small_hFinite _ _ qi1) _ q19 q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 (Type 1) Type) q38 :)
      have q76 := fun (q1 : ShelfModel.Stage) => have q74 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q4 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q72 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFinset (fixed ℝ)) _
        (fun i => Finset ℝ) q7 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q5.stage) (@Transfer.tr_std _ Type ℝ))) :); have q9 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q70 := (fun (q10 : Reidx q5.stage) (q11 : (i : ShelfModel.Sample) → q2 (q5.run (q10.run i)) → Finset ℝ) (q12 : Rep q10.stage (opack fun i => (s i).points) q11) =>
        have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) (@Transfer.Prog.models_empty q10.stage) (@Transfer.tr_std q10.stage Type ℝ) :); have q42 := (fun
        (q41 : ShelfModel.Sample) => q6 (q10.run q41) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx
        (Rep.reidx q3 q5) q10) :); have q44 := (@Transfer.Prog.models_assumeProof q10.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _ (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I)
        (@Scale.small_hFinite _ _ qi1) (fun i => ⟨PUnit.unit, q2 (q5.run (q10.run i))⟩) q42 q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Finset ℝ) (Arr I (HFinset (fixed ℝ))) _ (opack fun i =>
        (s i).points) _ q11 q44 q12 :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q40) _ q45 :); have q47 := (@Transfer.Prog.models_push q10.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset
        (fixed ℝ)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)) (gatherPoints s) (fun i => ⟨PUnit.unit, ℝ⟩) (fun (i : ShelfModel.Sample) => @Finset.biUnion (q2 (q5.run
        (q10.run i))) ℝ _ (@Finset.univ (q2 (q5.run (q10.run i))) (Fintype.ofFinite (q2 (q5.run (q10.run i))))) (q11 i)) q15 q46 :); have q68 := (fun (q13 : ShelfModel.Sample → ℝ) (q14 : Rep q10.stage x q13) =>
        have q48 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) (fixed ℝ) _ x _ q13 q47 q14 :); have q49 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q48 :); have q63 := (fun (q50 : Obj.El I) (q51 : Reidx q10.stage)
        (q52 : (i : ShelfModel.Sample) → q2 (q5.run (q10.run (q51.run i)))) (q53 : Rep q51.stage q50 q52) => have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ)
        (@Transfer.Prog.models_empty q51.stage) (@Transfer.tr_std q51.stage Type ℝ) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run (q10.run (q51.run i))))
        (@Transfer.Prog.models_empty q51.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q10) q51) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFinset (fixed ℝ)) _ (fun i => Finset ℝ) q55
        (@Transfer.Prog.rep_readType _ _ _ _ _ q54) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (HFinset (fixed ℝ))) _ f _ (fun i => q11 (q51.run i)) q56 (Rep.reidx q12 q51) :);
        have q58 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q50 _ q52 q57 q53 :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (HFinset (fixed ℝ)) f q50) _ q58 :);
        have q60 := (@Transfer.Prog.models_push q51.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset (fixed ℝ)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ))
        (ieval f q50) (fun i => ⟨PUnit.unit, ℝ⟩) (fun i => q11 (q51.run i) (q52 i)) q54 q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) (fixed ℝ) _ x _ (fun i => q13 (q51.run i)) q60 (Rep.reidx q14 q51) :);
        (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q61 :) :); have q64 := (@Transfer.tr_ex q10.stage I (fun i => q2 (q5.run (q10.run i))) (fun i => x ∈ ieval f i) (fun i i_1 => q13 i ∈ q11 i i_1) (Rep.reidx
        (Rep.reidx q3 q5) q10) q63 :); have q66 := (fun (q65 : ShelfModel.Sample) => @q0 _ (q6 (q10.run q65)) (q11 q65) (q13 q65) :); have q67 := (Transfer.finish _ _ (Transfer.tr_iff _ _ _ _ q49 q64) q66 :);
        (Transfer.doneBase q10.stage _ q67 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10.stage Type ℝ) q68 :) :); (Transfer.discharge _ _ (Arr I (HFinset (fixed ℝ))) _ _ q9 q70 :) :); (Transfer.dischargeProof _ _ _ (id
        (@Scale.small_hFinite _ _ qi1)) _ q4 q72 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q74 :)
      exact Transfer.doneClose _ _ q76); rename_i qc0; clear I qc0 mem_gatherPoints s l x f e this; intro I capture capture x); simp

theorem gatherLight {s : I → Grain G} (l : Legal s) : G.Light (gatherPoints s) := by
  have := G.small_hFinite I
  let f := opack fun i => (s i).points
  have e : ∀ i, f i = (s i).points := fun i => opack_apply (by exact fun I_1 => plot_fun fun J r x a => Plot.app (legal_points J) (Plot.app (l J) a)) i
  constructor
  have m : G.Mod (hsum fun i => HFinset.card (f i)) := by
    exact heval_mod.{0} _ (by exact fun I_1 => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℝ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J)
      (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ℕ) (fun ρ => Finset.card ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ =>
      Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)) J) (Plot.app (legal_ieval_const f J) a))))) (fun i _ => by rw [e]; exact (s i).light.1)
  have k : (HFinset.card (gatherPoints s) : ℝˢ) ≤ hsum (fun i => HFinset.card (f i)) := by
    (suffices q0 : ∀ {x10 : Type}, ∀ (capture : Finite x10), ∀ (x12 : x10 → Finset ℝ), ∀ (x13 : Finite x10), @LE.le ℝ _ (@Nat.cast ℝ _ (@Finset.card ℝ (@Finset.biUnion x10 ℝ _ (@Finset.univ x10 (@Fintype.ofFinite x10 (gatherPoints._proof_1
       ⟨⟨⟨PUnit.unit, x10⟩, capture⟩, x12⟩))) x12))) (@FMeasure.eval x10 (@FMeasure.count x10 (@Finset.univ x10 (@Fintype.ofFinite x10 (HFinset.univ._proof_1 ⟨⟨PUnit.unit, x10⟩, x13⟩)))) (fun i => Nat.cast (Finset.card (x12 i)))) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        let q4 := GermKit.U.standard Type
        let q9 := fixed ℝ
        let q10 := HFinset q9
        let q16 := Arr I q10
        let q17 := opack fun i => (s i).points
        let q21 := gatherPoints s
        have q22 := @hnatCast._proof_1 ℝ Real.instNatCast (HFinset.card q21)
        have q47 := fun (q24 : ShelfModel.Stage) => have q45 := (fun (q25 : ShelfModel.Sample → Type) (q26 : Rep q24 I q25) => have q27 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q24 _ _ _ _
          (@Transfer.Prog.models_push q24 (PUnit.{1}) _ q4 _ I _ q25 (@Transfer.Prog.models_empty q24) q26)) :); have q43 := (fun (q28 : Reidx q24) (q29 : ∀ (i : ShelfModel.Sample), Finite (q25 (q28.run i))) =>
          have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q25 (q28.run i)) (@Transfer.Prog.models_empty q28.stage) (Rep.reidx q26 q28) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q10 _
          (fun i => Finset ℝ) q30 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q9 _ _ (@Transfer.Prog.models_empty q28.stage) (@Transfer.tr_std _ Type ℝ))) :);
          have q32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q31 :); have q42 := (fun (q33 : Reidx q28.stage) (q34 : (i : ShelfModel.Sample) → q25 (q28.run (q33.run i)) → Finset ℝ) (q35 : Rep q33.stage q17 q34) =>
          have q37 := (fun (q36 : ShelfModel.Sample) => q29 (q33.run q36) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q25 (q28.run (q33.run i))) (@Transfer.Prog.models_empty q33.stage) (Rep.reidx
          (Rep.reidx q26 q28) q33) :); have q39 := (@Transfer.Prog.models_assumeProof q33.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _ (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I)
          (@Scale.small_hFinite _ _ qi1) (fun i => ⟨PUnit.unit, q25 (q28.run (q33.run i))⟩) q37 q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Finset ℝ) q16 _ q17 _ q34 q39 q35 :); have q41 := (Transfer.Prog.fits _
          (fun ρ => Finset ℝ) (fun (ρ : (ρ : { ρ : (_ : PUnit.{1}) × Type // Finite ρ.2 }) × (ρ.1.2 → Finset ℝ)) => @Finset.biUnion ρ.1.1.2 ℝ _ (@Finset.univ ρ.1.1.2 (@Fintype.ofFinite ρ.1.1.2 (HFinset.univ._proof_1
          ⟨⟨PUnit.unit, ρ.1.1.2⟩, ρ.1.2⟩))) ρ.2) _ q10 _ q40 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q9 _ _ (@Transfer.Prog.models_empty q33.stage) (@Transfer.tr_std _ Type ℝ))) :);
          (Transfer.doneBase q33.stage _ q41 :) :); (Transfer.discharge _ _ q16 _ _ q32 q42 :) :); (Transfer.dischargeProof _ _ _ (@Scale.small_hFinite _ _ qi1) _ q27 q43 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24 (Type 1) Type) q45 :)
        let q58 := HMeasure.count (HFinset.univ I)
        let q59 : (Obj.El (Arr I q9)) := opackOn (HFinset.pred (HMeasure.supp q58)) fun i => hnatCast (HFinset.card (ieval f i))
        have q97 := fun (q1 : ShelfModel.Stage) => have q95 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q5 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
          (PUnit.{1}) _ q4 _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q93 := (fun (q6 : Reidx q1) (q7 : ∀ (i : ShelfModel.Sample), Finite (q2 (q6.run i))) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _
          (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q10 _ (fun i => Finset ℝ) q8 (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q6.stage) (@Transfer.tr_std _ Type ℝ))) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q92 := (fun
          (q13 : Reidx q6.stage) (q14 : (i : ShelfModel.Sample) → q2 (q6.run (q13.run i)) → Finset ℝ) (q15 : Rep q13.stage q17 q14) => have q18 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ I _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ I _ (Rep.reidx q3 q6) q13))) :); have q91 := (fun (q19 : Reidx q13.stage) (q20 : ∀ (i : ShelfModel.Sample), Finite (q2
          (q6.run (q13.run (q19.run i))))) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q9 _ (fun i => ℝ) (@Transfer.Prog.models_empty q19.stage) (@Transfer.tr_std q19.stage Type ℝ) :); have q49 := (fun
          (q48 : ShelfModel.Sample) => q7 (q13.run (q19.run q48)) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q6.run (q13.run (q19.run i)))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx
          (Rep.reidx (Rep.reidx q3 q6) q13) q19) :); have q51 := (@Transfer.Prog.models_assumeProof q19.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _ (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I)
          (@Scale.small_hFinite _ _ qi1) (fun i => ⟨PUnit.unit, q2 (q6.run (q13.run (q19.run i)))⟩) q49 q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Finset ℝ) q16 _ q17 _ (fun i => q14 (q19.run i)) q51
          (Rep.reidx q15 q19) :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q47) _ q52 :); have q54 := (@Transfer.Prog.models_push q19.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) q10
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q9) q21 (fun i => ⟨PUnit.unit, ℝ⟩) (fun (i : ShelfModel.Sample) => @Finset.biUnion (q2 (q6.run (q13.run (q19.run i)))) ℝ _ (@Finset.univ (q2 (q6.run (q13.run
          (q19.run i)))) (Fintype.ofFinite (q2 (q6.run (q13.run (q19.run i)))))) (q14 (q19.run i))) q23 q53 :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 q9 q21) _ q54 :); have q56 := (Transfer.Prog.models_push _
          (fun ρ => ℕ) (fixed ℕ) _ (HFinset.card q21) _ (fun (i : ShelfModel.Sample) => @Finset.card ℝ (@Finset.biUnion (q2 (q6.run (q13.run (q19.run i)))) ℝ _ (@Finset.univ (q2 (q6.run (q13.run (q19.run i)))) (Fintype.ofFinite (q2 (q6.run
          (q13.run (q19.run i)))))) (q14 (q19.run i)))) (@Transfer.Prog.models_empty q19.stage) q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ (hnatCast (HFinset.card q21)) _ (fun (i : ShelfModel.Sample) => @Nat.cast ℝ _
          (@Finset.card ℝ (@Finset.biUnion (q2 (q6.run (q13.run (q19.run i)))) ℝ _ (@Finset.univ (q2 (q6.run (q13.run (q19.run i)))) (Fintype.ofFinite (q2 (q6.run (q13.run (q19.run i)))))) (q14 (q19.run i)))))
          (@Transfer.Prog.models_empty q19.stage) (Transfer.Prog.rep_read _ _ _ _ _ q22 _ q56) :); have q60 := (@Transfer.Prog.models_assumeProof q19.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) this (fun i => ⟨PUnit.unit, q2 (q6.run (q13.run (q19.run i)))⟩) q20 q50 :); have q61 := (Transfer.Prog.rep_read _ _ _ _ _
          (@HFinset.univ._proof_2 _ this) _ q60 :); have q62 := (@Transfer.Prog.models_push q19.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I)
          (HFinset.univ I) (fun i => ⟨PUnit.unit, q2 (q6.run (q13.run (q19.run i)))⟩) (fun (i : ShelfModel.Sample) => @Finset.univ (q2 (q6.run (q13.run (q19.run i)))) (Fintype.ofFinite (q2 (q6.run (q13.run (q19.run i)))))) q50 q61 :);
          have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.count._proof_1 I (HFinset.univ I)) _ q62 :); have q64 := (@Transfer.Prog.models_push q19.stage ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2) (HMeasure I)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) q58 (fun i => ⟨PUnit.unit, q2 (q6.run (q13.run (q19.run i)))⟩) (fun (i : ShelfModel.Sample) => @FMeasure.count (q2 (q6.run (q13.run (q19.run i))))
          (@Finset.univ (q2 (q6.run (q13.run (q19.run i)))) (Fintype.ofFinite (q2 (q6.run (q13.run (q19.run i))))))) q50 q63 :); have q81 := (fun (q65 : Obj.El I) (q66 : Reidx q19.stage) (q67 : (i : ShelfModel.Sample) → q2 (q6.run (q13.run
          (q19.run (q66.run i))))) (q68 : Rep q66.stage q65 q67) => have q69 := (@hnatCast._proof_1 ℝ Real.instNatCast (HFinset.card (ieval f q65)) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q9 _ (fun i => ℝ)
          (@Transfer.Prog.models_empty q66.stage) (@Transfer.tr_std q66.stage Type ℝ) :); have q71 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q13) q19) q66 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _
          (fun i => q2 (q6.run (q13.run (q19.run (q66.run i))))) (@Transfer.Prog.models_empty q66.stage) q71 :); have q73 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q70 :); have q74 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q4 _ q10 _ (fun i => Finset ℝ) q72 q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q16 _ f _ (fun i => q14 (q19.run (q66.run i))) q74 (Rep.reidx (Rep.reidx q15 q19) q66) :);
          have q76 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q65 _ q67 q75 q68 :); have q77 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q10 f q65) _ q76 :); have q78 := (@Transfer.Prog.models_push q66.stage
          ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q9) (ieval f q65) (fun i => ⟨PUnit.unit, ℝ⟩) (fun i => q14 (q19.run (q66.run i)) (q67 i)) q70 q77 :);
          have q79 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 q9 (ieval f q65)) _ q78 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HFinset.card (ieval f q65)) _ (fun i => Finset.card (q14 (q19.run
          (q66.run i)) (q67 i))) (@Transfer.Prog.models_empty q66.stage) q79 :); (Transfer.Prog.rep_read _ _ _ _ _ q69 _ q80 :) :); have q82 := (opackOn_rep _ _ (fun i => hnatCast (HFinset.card (ieval f i))) _ _ (fun i i_1 => Nat.cast
          (Finset.card (q14 (q19.run i) i_1))) (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q13) q19) (@Transfer.tr_std q19.stage Type ℝ) q81 (HFinset.pred (HMeasure.supp q58)) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ)
          (Arr I q9) _ q59 _ (fun i i_1 => Nat.cast (Finset.card (q14 (q19.run i) i_1))) q64 q82 :); have q84 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.eval._proof_1 I q58 q59) _ q83 :); have q85 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) q9 _ (hsum fun i => hnatCast (HFinset.card (ieval f i))) _ (fun (i : ShelfModel.Sample) => @FMeasure.eval (q2 (q6.run (q13.run (q19.run i)))) (@FMeasure.count (q2 (q6.run (q13.run (q19.run i)))) (@Finset.univ (q2
          (q6.run (q13.run (q19.run i)))) (Fintype.ofFinite (q2 (q6.run (q13.run (q19.run i))))))) (fun i_1 => Nat.cast (Finset.card (q14 (q19.run i) i_1)))) q57 q84 :); have q86 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 ≤ ρ.2) _ _ q85 :); have q89 := (fun (q87 : ShelfModel.Sample) => q0 (q7 (q13.run (q19.run q87))) (q14 (q19.run q87)) (q20 q87) :); (Transfer.doneBase q19.stage _ (Transfer.finish _ _ q86 q89) :) :);
          (Transfer.dischargeProof _ _ _ this _ q18 q91 :) :); (Transfer.discharge _ _ q16 _ _ q12 q92 :) :); (Transfer.dischargeProof _ _ _ (id (@Scale.small_hFinite _ _ qi1)) _ q5 q93 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q95 :)
        exact Transfer.doneClose _ _ q97); rename_i qc0; clear I qc0 gatherLight s l this f e m; intro I capture capture this)
    rw [FMeasure.eval_count]
    exact_mod_cast Finset.card_biUnion_le
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 : (Hy ℝ) := hnatCast (HFinset.card (gatherPoints s))
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Tropic.Step.one q5
   have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
   let q10 := hsum fun i => hnatCast (HFinset.card (ieval f i))
   let q11 := Tropic.Op.sub q5 q2 q10
   let q12 : (Tropic.Basis q5) := { base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => q10) fun h => q11) }
   have q14 := @Iff.mp _ (Tropic.Good q5 true true q11) (Tropic.Op.leSub q5 q2 q10) k
   have q15 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q5 q12 3 q11 7 rfl rfl) q14
   have q27 := Tropic.checked q5 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
   have q29 := fun (q1 : ¬Scale.Mod G q2) => have q20 := (fun (q18 : Tropic.Good q5 true true q2) => have q19 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (HFinset.card (gatherPoints s))) q18 :); (Tropic.Step.cmp_z q5
     (Scale.v G) q2 q6 q1 q19 :) :); have q22 := (fun (q9 : ¬Tropic.Promo q5 true q2 q10) => have q13 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q12 2 q10 7 rfl rfl) q9 :); have q16 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) q13 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) q15 :); have q17 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q2 _ (@Tropic.Lin.radd q5 _ _ _
     (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl) q10 _ (@Tropic.spot_intro q5 _ 2 q10 7 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (@Tropic.Op.subRow q5 q2 q10))) _ q16 :); (Tropic.Lin.finish q5 q12 true q2 true (Tropic.Pack.spot
     (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q17 0 (@Tropic.checked q5 q12 _ 7 rfl rfl) q20 :) :); have q23 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q22) :); have q24 := (Tropic.Step.cmp_link _ (Tropic.Step.two q5) _ _ q23 (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :); have q25 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q5 q12 2 q10 7 rfl rfl) _ _ (Tropic.spot_intro q5 q12 0 q6 7 rfl rfl) m q24 (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q26 := (Tropic.Mag.weak _ _ _ (Tropic.Step.two q5) _ _
     (Tropic.spot_intro q5 q12 1 q2 7 rfl rfl) _ _ (Tropic.spot_intro q5 q12 2 q10 7 rfl rfl) q23 (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q5 q12 0 q6 7 rfl rfl) _ _ (Tropic.spot_intro q5 q12 1 q2 7 rfl rfl) q1 q8 _ (Tropic.Mag.plus _ _ _ _ q25 _ q26) q27 :); (Tropic.Mag.finish _ _ q28 :)
   exact Classical.byContradiction q29)

def gather (s : I → Grain G) (l : Legal s) : Grain G :=
  have := gatherLight l
  ⟨gatherPoints s ∪ {0}, inferInstance,
    ⟨0,HFinset.mem_union.mpr (.inr (by simp))⟩,
    fun {x} h => by
      rcases HFinset.mem_union.mp h with h|h
      · obtain ⟨i,k⟩ := (mem_gatherPoints l).mp h
        exact (s i).mod k
      · rw [HFinset.mem_singleton.mp h]; exact G.mod_zero⟩

set_option maxRecDepth 100000 in
theorem legal_gather : Legal (@gather G) := by unfold gather; (set_option backward.isDefEq.respectTransparency false in
                                                                        let q14 := internalSpace Dyn
                                                                        let q20 := fixed ℝ
                                                                        let q22 := HFinset q20
                                                                        let q23 : (Obj.El q22) := {0}
                                                                        have q26 := instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × Type)))
                                                                        let q49 := fun (ρ : { ρ : (_ : PUnit.{1}) × Type // Finite ρ.2 }) => ρ.1.2 → Finset ℝ
                                                                        have q53 := @Subtype.property ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.snd)
                                                                        have q58 := Scale.small_hFinite G
                                                                        have q95 := Eq.trans (propext (@HFinset.mem_singleton q20 0 0)) (@eq_self (Obj.El q20) 0)
                                                                        have q119 := @gatherLight G
                                                                        have q125 := fun {q120 : Obj} [q121 : Scale.Small G q120] (q122 : Obj.El q120 → Grain G) (q123 : Scale.Light G (gatherPoints q122)) =>
                                                                          have q124 := (@Scale.instLightUnionElHFinset _ _ _ _ q123 (@Scale.instLightSingletonElHFinset q20 G 0) :); (@inferInstance _ q124 :)
                                                                        have q130 := fun {q126 : Obj} [q127 : Scale.Small G q126] (q128 : Obj.El q126 → Grain G) => have q129 := (Iff.mpr (@HFinset.mem_union q20 (gatherPoints q128) q23 0)
                                                                          (@Or.inr _ _ (of_eq_true q95)) :); (Exists.intro _ q129 :)
                                                                        have q148 := fun {q131 : Obj} [q132 : Scale.Small G q131] (q133 : Obj.El q131 → Grain G)
                                                                          (q134 : Legal q133) {q135 : Obj.El q20} (q136 : q135 ∈ gatherPoints q133 ∪ q23) => have q141 := (fun (q139 : Obj.El q131) (q140 : q135 ∈ q133 q139) => mod _ q140 :);
                                                                          have q143 := (fun (q137 : q135 ∈ gatherPoints q133) => have q138 := (Iff.mp (@mem_gatherPoints _ _ q132 _ q134 q135) q137 :); (@Exists.casesOn _ _ (fun x =>
                                                                          Scale.Mod G q135) q138 q141 :) :); have q146 := (fun (q144 : q135 ∈ q23) => have q145 := (@congrArg _ Prop _ _ (fun _a => Scale.Mod G _a) (Iff.mp
                                                                          (@HFinset.mem_singleton q20 q135 0) q144) :); (Eq.mpr (id q145) (Scale.mod_zero G) :) :);
                                                                          (@Or.casesOn _ _ (fun x => Scale.Mod G q135) (@Iff.mp _ _ (@HFinset.mem_union q20 _ q23 q135) q136) q143 q146 :)
                                                                        let q153 := Space.hom (Space.hom q14 q14) (Space.hom (trivialSpace Unit) q14)
                                                                        exact fun (q1 : Probe) => have q155 := (fun (q2 : Probe) (q3 : Obj.El (Arr q2.obj q1.obj)) (q4 : Obj.El.{3} (Probe.obj q2) → Obj.{0}) (q5 : Plot q4) =>
                                                                          have q152 := (fun (q6 : Probe) (q7 : Obj.El (Arr q6.obj q2.obj)) (q8 : ∀ (j : Obj.El q6.obj), Scale.Small G (q4 (ieval q7 j))) (q9 : Plot q8) => have q150 := (fun
                                                                          (q10 : Probe) (q11 : Obj.El (Arr q10.obj q6.obj)) (q12 : (j : Obj.El q10.obj) → Obj.El (q4 (ieval q7 (ieval q11 j))) → Grain G) (q13 : Plot q12) => have q118 := (fun
                                                                          (q15 : Probe) (q16 : Obj.El (Arr q15.obj q10.obj)) (q17 : ∀ (j : Obj.El q15.obj), Legal (q12 (ieval q16 j))) (q18 : Plot q17) => have q25 := (fun
                                                                          (q19 : Obj.El q15.obj) => have q21 := (q8 (ieval q11 (ieval q16 q19)) :); (@HFinset.instUnionEl._proof_1 q20 (gatherPoints (q12 (ieval q16 q19))) q23 :) :);
                                                                          have q27 := (@legal_auto _ _ _ q26 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q20) q15 :);
                                                                          have q59 : (∀ (q28 : Obj.El q15.obj), @Transfer.Prog.Fits (Sigma q49) (fun ρ => Finset ℝ) (fun (ρ : Sigma q49) => @Finset.biUnion ρ.fst.val.snd ℝ _
                                                                            (@Finset.univ ρ.fst.val.snd (@Fintype.ofFinite ρ.fst.val.snd (HFinset.univ._proof_1 ⟨⟨PUnit.unit, ρ.fst.val.snd⟩, q53 ρ.fst⟩))) ρ.snd)
                                                                            (Transfer.Prog.push { ρ : (_ : PUnit.{1}) × Type // Finite ρ.snd } q49 (Arr (q4 (ieval q7 (ieval q11 (ieval q16 q28)))) q22) (Transfer.Prog.assumeProof
                                                                            ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Finite ρ.snd) (HFinite (q4 (ieval q7 (ieval q11 (ieval q16 q28))))) (Transfer.Prog.push PUnit.{1} (fun
                                                                            (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty (q4 (ieval q7 (ieval q11 (ieval q16 q28))))) (q58 (q4 (ieval q7 (ieval q11
                                                                            (ieval q16 q28)))))) (opack fun (i : Obj.El (q4 (ieval q7 (ieval q11 (ieval q16 q28))))) => (q12 (ieval q16 q28) i).points)) q22) := (fun (q28 : Obj.El q15.obj) =>
                                                                          let q32 := (q4 (ieval q7 (ieval q11 (ieval q16 q28))) :); have q33 := (@Scale.small_hFinite _ _ (q8 (ieval q11 (ieval q16 q28))) :); let q44 := (Arr q32 q22 :);
                                                                          have q57 := (fun (q29 : ShelfModel.Stage) => have q55 := (fun (q30 : ShelfModel.Sample → Type) (q31 : Rep q29 q32 q30) => have q34 := (Transfer.tr_fact
                                                                          (IsHFinite q32) _ (@Transfer.Prog.tr_readProp q29 _ _ _ _ (@Transfer.Prog.models_push q29 (PUnit.{1}) _ _ _ q32 _ q30 (@Transfer.Prog.models_empty q29) q31)) :);
                                                                          have q54 : (∀ (q35 : Reidx q29), (∀ (i : ShelfModel.Sample), Finite (q30 (q35.run i))) → @Transfer.Need q35.stage ShelfModel.Stage.first (@Transfer.Prog.Fits
                                                                            (Sigma q49) (fun ρ => Finset ℝ) (fun (ρ : Sigma q49) => @Finset.biUnion ρ.fst.val.snd ℝ _ (@Finset.univ ρ.fst.val.snd (@Fintype.ofFinite ρ.fst.val.snd
                                                                            (HFinset.univ._proof_1 ⟨⟨PUnit.unit, ρ.fst.val.snd⟩, q53 ρ.fst⟩))) ρ.snd) (Transfer.Prog.push { ρ : (_ : PUnit.{1}) × Type // Finite ρ.snd } q49 q44
                                                                            (Transfer.Prog.assumeProof ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Finite ρ.snd) (HFinite q32) (Transfer.Prog.push PUnit.{1} (fun
                                                                            (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty q32) q33) (opack fun (i : Obj.El q32) => (q12 (ieval q16 q28) i).points)) q22)) := (fun
                                                                          (q35 : Reidx q29) (q36 : ∀ (i : ShelfModel.Sample), Finite (q30 (q35.run i))) => let q37 := (fun i => q30 (q35.run i) :); have q38 := (Transfer.Prog.models_push _
                                                                          (fun ρ => Type) (GermKit.U.standard Type) _ q32 _ q37 (@Transfer.Prog.models_empty q35.stage) (Rep.reidx q31 q35) :); have q39 := (Transfer.Prog.models_push _
                                                                          (fun ρ => Type) (GermKit.U.standard Type) _ q22 _ (fun i => Finset ℝ) q38 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                                                          (PUnit.{1}) _ _ _ q20 _ _ (@Transfer.Prog.models_empty q35.stage) (@Transfer.tr_std _ Type ℝ))) :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                          ρ.1.2 → ρ.2) _ _ q39 :); have q52 := (fun (q41 : Reidx q35.stage) (q42 : (i : ShelfModel.Sample) → (fun i => q30 (q35.run i)) (q41.run i) → Finset ℝ)
                                                                          (q43 : Rep q41.stage (opack fun i => (q12 (ieval q16 q28) i).points) q42) => have q46 := (fun (q45 : ShelfModel.Sample) => q36 (q41.run q45) :);
                                                                          have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q32 _ (fun i => (fun i => q30 (q35.run i)) (q41.run i))
                                                                          (@Transfer.Prog.models_empty q41.stage) (Rep.reidx (Rep.reidx q31 q35) q41) :); have q48 := (@Transfer.Prog.models_assumeProof q41.stage ((_ : PUnit.{1}) × Type)
                                                                          (fun ρ => Finite ρ.2) _ (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q32) q33 (fun i => ⟨PUnit.unit, (fun i =>
                                                                          (fun i => q30 (q35.run i)) (q41.run i)) i⟩) q46 q47 :); have q50 := (Transfer.Prog.models_push _ q49 q44 _ (opack fun i => (q12
                                                                          (ieval q16 q28) i).points) _ q42 q48 q43 :); have q51 := (Transfer.Prog.fits _ (fun ρ => Finset ℝ) (fun (ρ : Sigma q49) => @Finset.biUnion ρ.1.1.2 ℝ _
                                                                          (@Finset.univ ρ.1.1.2 (@Fintype.ofFinite ρ.1.1.2 (HFinset.univ._proof_1 ⟨⟨PUnit.unit, ρ.1.1.2⟩, ρ.1.2⟩))) ρ.2) _ q22 _ q50 (@Transfer.Prog.rep_readType _ _ _ _ _
                                                                          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q20 _ _ (@Transfer.Prog.models_empty q41.stage) (@Transfer.tr_std _ Type ℝ))) :);
                                                                          (Transfer.doneBase q41.stage _ q51 :) :); (Transfer.discharge _ _ q44 _ _ q40 q52 :) :); (Transfer.dischargeProof _ _ _ q33 _ q34 q54 :) :);
                                                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q29 (Type 1) Type) q55 :) :); (Transfer.doneClose _ _ q57 :) :); have q62 := (fun (q60 : Obj.El q15.obj) =>
                                                                          @Scale.small_hFinite _ _ (q8 (ieval q11 (ieval q16 q60))) :); have q63 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q15 :);
                                                                          have q64 := (Plot.app (@legal_ieval_const q15.obj q10.obj q16 q15) (plot_id q15) :); have q65 := (Plot.app (@legal_ieval_const q10.obj q6.obj q11 q15) q64 :);
                                                                          have q66 := (Plot.app (@legal_ieval_const q6.obj q2.obj q7 q15) q65 :); have q67 := (Transfer.Prog.plot_push _ (fun ρ => Type) q63 (Plot.app
                                                                          (Plot.asLegal q5 q15) q66) :); have q68 := (@Transfer.Prog.plot_assumeProof _ _ (fun ρ => Finite ρ.2) _ _ q62 q67 :); have q71 := (fun (q69 : Obj.El q15.obj) =>
                                                                          @Scale.Small.testable _ _ (q8 (ieval q11 (ieval q16 q69))) :); have q72 := (@legal_auto _ _ _ (instAllLegalEl (GermKit.U.standard Type)) q22 q15 :); have q80 := (fun
                                                                          (q73 : Probe) (q74 : Obj.El (Arr q73.obj q15.obj)) (q75 : (j : Obj.El q73.obj) → Obj.El (q4 (ieval q7 (ieval q11 (ieval q16 (ieval q74 j)))))) (q76 : Plot q75) =>
                                                                          have q77 := (Plot.app (@legal_ieval_const q73.obj q15.obj q74 q73) (plot_id q73) :); have q78 := (Plot.app (@legal_ieval_const q15.obj q10.obj q16 q73) q77 :);
                                                                          have q79 := (Plot.app (Plot.app (Plot.asLegal q13 q73) q78) q76 :); (Plot.app (@legal_points G q73) q79 :) :); have q81 := (@plot_fun q15 (fun i => Obj.El (q4
                                                                          (ieval q7 (ieval q11 (ieval q16 i))))) (fun i x => Obj.El q22) q14 q14 (fun i => instLawElInternalSpaceDyn (q4 (ieval q7 (ieval q11 (ieval q16 i))))) (fun i x =>
                                                                          instLawElInternalSpaceDyn q22) (fun i i_1 => (q12 (ieval q16 i) i_1).points) q80 :); have q82 := (@plot_opack _ _ _ q71 _ (Plot.app
                                                                          (Plot.asLegal q5 q15) q66) q72 q81 :); have q83 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q59 (Transfer.Prog.plot_push _ q49 q68 q82) :);
                                                                          have q84 := (@Transfer.Prog.plot_push _ _ (fun ρ => Finset ρ.2) _ _ (fun i => gatherPoints (q12 (ieval q16 i))) q27 q83 :); have q85 := (Transfer.Prog.plot_push _
                                                                          (fun ρ => Finset ρ.1.2) q84 (@legal_auto _ _ _ (instAllLegalEl q22) q23 q15) :); have q86 := (Plot.app (@legal_mk G q15)
                                                                          (@Transfer.Prog.plot_read _ _ _ _ _ _ q25 q85) :); have q90 := (fun (q87 : Obj.El q15.obj) => have q88 := (@gatherLight _ _ (q8 (ieval q11 (ieval q16 q87))) _
                                                                          (q17 q87) :); have q89 := (@Scale.instLightUnionElHFinset _ _ _ _ q88 (@Scale.instLightSingletonElHFinset q20 G 0) :); (@inferInstance _ q89 :) :);
                                                                          have q91 := (@Plot.app _ _ _ _ _ _ _ _ q86 q90 (@plot_proof q15 _ q90) :); have q97 := (fun (q92 : Obj.El q15.obj) => have q93 := (q8 (ieval q11 (ieval q16 q92)) :);
                                                                          have q94 := (@HFinset.mem_union q20 (gatherPoints (q12 (ieval q16 q92))) q23 0 :); have q96 := (@Or.inr (0 ∈ gatherPoints (q12 (ieval q16 q92))) _
                                                                          (of_eq_true q95) :); (Exists.intro _ (Iff.mpr q94 q96) :) :); have q98 := (@Plot.app _ _ _ _ _ _ _ _ q91 q97 (@plot_proof q15 _ q97) :);
                                                                          have q116 : (∀ (q99 : Obj.El q15.obj) {q100 : Obj.El q20}, q100 ∈ gatherPoints (q12 (ieval q16 q99)) ∪ q23 → Scale.Mod G q100) := (fun
                                                                          (q99 : Obj.El q15.obj) {q100 : Obj.El q20} => let q102 := (ieval q16 q99 :); have q103 := (q8 (ieval q11 q102) :); let q104 := (gatherPoints (q12 q102) :); fun
                                                                          (q101 : q100 ∈ q104 ∪ q23) => have q109 := (fun (q107 : Obj.El (q4 (ieval q7 (ieval q11 q102)))) (q108 : q100 ∈ q12 q102 q107) => mod _ q108 :); have q111 := (fun
                                                                          (q105 : q100 ∈ q104) => have q106 := (Iff.mp (@mem_gatherPoints _ _ q103 _ (q17 q99) q100) q105 :); (@Exists.casesOn _ _ (fun x => Scale.Mod G q100) q106 q109 :) :);
                                                                          have q114 := (fun (q112 : q100 ∈ q23) => have q113 := (@congrArg _ Prop _ _ (fun _a => Scale.Mod G _a) (Iff.mp (@HFinset.mem_singleton q20 q100 0) q112) :); (Eq.mpr
                                                                          (id q113) (Scale.mod_zero G) :) :); (@Or.casesOn _ _ (fun x => Scale.Mod G q100) (@Iff.mp _ _ (@HFinset.mem_union q20 q104 q23 q100) q101) q111 q114 :) :);
                                                                          (@Plot.app _ _ _ _ _ _ _ _ q98 q116 (@plot_proof q15 _ q116) :) :); (@plot_fun q10 (fun i => Legal (q12 i)) (fun i x => Grain G) (trivialSpace Unit) q14 (fun i =>
                                                                          instLawTrivialSpaceUnit (Legal (q12 i))) (fun i x => instLawInternalSpaceDyn) (fun i l => have this := q119 l;
                                                                          { points := gatherPoints (q12 i) ∪ q23, light := q125 (q12 i) this, nonempty := q130 (q12 i), mod := fun {x} h => q148 (q12 i) l h }) q118 :) :); (@plot_fun q6
                                                                          (fun i => Obj.El (q4 (ieval q7 i)) → Grain G) (fun i x => Legal x → Grain G) (Space.hom q14 q14) (Space.hom (trivialSpace Unit) q14) (fun i => instLawForallHom)
                                                                          (fun i x => instLawForallHom) (fun i s l => have this := q119 l;
                                                                          { points := gatherPoints s ∪ q23, light := q125 s this, nonempty := q130 s, mod := fun {x} h => q148 s l h }) q150 :) :); (@plot_fun q2 (fun i => Scale.Small G
                                                                          (q4 i)) (fun i x => (s : Obj.El (q4 i) → Grain G) → Legal s → Grain G) (trivialSpace Unit) q153 (fun i => instLawTrivialSpaceUnit (Scale.Small G (q4 i))) (fun i x =>
                                                                          instLawForallHom) (fun i [Scale.Small G (q4 i)] s l => have this := q119 l;
                                                                          { points := gatherPoints s ∪ q23, light := q125 s this, nonempty := q130 s, mod := fun {x} h => q148 s l h }) q152 :) :);
                                                                          (@plot_fun q1 (fun i => Obj) (fun i x => [Scale.Small G x] → (s : Obj.El x → Grain G) → Legal s → Grain G) (internalSpace Dyn) (Space.hom (trivialSpace Unit) q153)
                                                                             (fun i => instLawElInternalSpaceDyn (GermKit.U.standard Type)) (fun i x => instLawForallHom) (fun i {I} [Scale.Small G I] s l => have this := q119 l;
                                                                             { points := gatherPoints s ∪ q23, light := q125 s this, nonempty := q130 s, mod := fun {x} h => q148 s l h }) q155 :))

theorem subset_gather (s : I → Grain G) (i : I) (l : Legal s) :
    s i ⊆ gather s l :=
  fun _ h => HFinset.mem_union.mpr (.inl ((mem_gatherPoints l).mpr ⟨i,h⟩))

end NSA.Grain
namespace HX.Obj.Flag
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {I : NSA.Obj.{0}} [G.Small I] {A : I → C.Obj}

theorem shared {x : ∀ i, (A i).Flag} (l : Legal x) :
    ∃ s, ∀ i, (x i).On s :=
  let ⟨s,ls,h⟩ := grains l
  ⟨_,fun i => (h i).mono (Grain.subset_gather (l := by exact fun I => ls I) s i)⟩

theorem grained_pi {x : ∀ i, (A i).Flag} {s : Grain G} (h : ∀ i, (x i).On s)
    (l : Legal A) (lx : Legal x) :
    Grained (fun t => Sub.pi (fun i => (x i).cut t)) s where
  le k := Sub.pi_mono (hA := by exact fun I => l I) (hV := by rename_i p4_1 p4_2 p4_3; exact fun I_1 => plot_fun fun J r x_1 a => Plot.app (Plot.app (Plot.app (legal_cut J) (Plot.app (l J) a)) (Plot.app (lx J) a)) (legal_auto p4_3 J))
    (fun i => (h i).le k)
  full k := by rw [funext fun i => (h i).full k,Sub.pi_top (hA := by exact fun I => l I)]
  empty k := by rw [funext fun i => (h i).empty k,Sub.pi_bot]

def pi (x : ∀ i, (A i).Flag) (l : Legal A) (lx : Legal x) :
    (Πₕ i, A i).Flag where
  cut t := Sub.pi fun i => (x i).cut t
  legal := by exact fun I_1 => plot_fun fun J r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Sub.legal_pi J) (legal_auto I J)) (plot_proof fun i => ‹Scale.Small G I›)) (l J)) (plot_fun fun J_1 r x_2 a_1 => Plot.app (Plot.app (Plot.app
    (legal_cut J_1) (Plot.app (l J_1) a_1)) (Plot.app (lx J_1) a_1)) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))
  support := let ⟨_,h⟩ := shared lx; ⟨_,grained_pi h l lx⟩

variable {x y : ∀ i, (A i).Flag} {l : Legal A} {lx : Legal x} {ly : Legal y}

@[simp] theorem cut_pi (t) : (pi x l lx).cut t = Sub.pi fun i => (x i).cut t := rfl

theorem on_pi {s} (h : ∀ i, (x i).On s) : (pi x l lx).On s := grained_pi h l lx

theorem within_pi {a b} (h : ∀ i, (x i).Within a b) : (pi x l lx).Within a b where
  low k := by rw [cut_pi,funext fun i => (h i).low k,Sub.pi_top (hA := by exact fun I => l I)]
  high k := by rw [cut_pi,funext fun i => (h i).high k,Sub.pi_bot]

theorem legal_pi : Legal (@pi G κ C) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → Obj), Plot x → ∀ (x_1 : ∀ (i : NSA.Obj.El ↑I), Scale.Small G (x i)), Plot x_1 → ∀ (x_2 : (i : NSA.Obj.El ↑I) → NSA.Obj.El
    (x i) → HX.Obj C), Plot x_2 → ∀ (x_3 : (i : NSA.Obj.El ↑I) → (i_1 : NSA.Obj.El (x i)) → Flag (x_2 i i_1)), Plot x_3 → ∀ (x_4 : ∀ (i : NSA.Obj.El ↑I), Legal (x_2 i)), Plot x_4 → ∀ (x_5 : ∀ (i : NSA.Obj.El ↑I), Legal
    (x_3 i)), Plot x_5 → Plot fun i => pi (x_3 i) (x_4 i) (x_5 i) from fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => plot_fun fun J_4 r_3 x_4 a_4 => plot_fun
    fun J_5 r_4 x_5 a_5 => h J_5 (fun j => x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 j)))))) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3) r_4) (fun j => x_1 (ieval r_1 (ieval r_2
    (ieval r_3 (ieval r_4 j))))) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a_1 r_1) r_2) r_3) r_4) (fun j => x_2 (ieval r_2 (ieval r_3 (ieval r_4 j)))) (Plot.reindex (Plot.reindex (Plot.reindex a_2 r_2) r_3) r_4) (fun j => x_3
    (ieval r_3 (ieval r_4 j))) (Plot.reindex (Plot.reindex a_3 r_3) r_4) (fun j => x_4 (ieval r_4 j)) (Plot.reindex a_4 r_4) x_5 a_5
  refine fun T J hJ d hd Y hY z hz l hl k hk => (?_ : Plot fun i => pi (z i) (l i) (k i))
  obtain ⟨s,ls,r⟩ := select2 hJ.asLegal (fun t i s => (z t i).On s)
    (fun K _ t _ i _ => grains (x := fun j => z (t j) (i j)) (by exact fun I => plot_fun fun J_1 r x a => Plot.app (Plot.app (Plot.asLegal hz J_1) (Plot.app (‹Legal t› J_1) a)) (Plot.app (‹Legal i› J_1) a)))
  have ps := plot_iff_legal.mpr ls
  refine plot_of (ls := by exact fun I => plot_fun fun J_1 r x a => Plot.app (Plot.app (Plot.app (Plot.app (Grain.legal_gather J_1) (Plot.app (Plot.asLegal hJ J_1) a)) (plot_proof fun i => d (x i))) (Plot.app (Plot.asLegal ps J_1) a))
                             (plot_proof fun i => Plot.legal ps (x i))) (fun t => Grain.gather (s t) (ps.legal t)) (fun t => ?_) ?_
  · exact on_pi fun i => (r t i).mono (Grain.subset_gather _ i (ps.legal t))
  · simp only [show ∀ t, (pi (z t) (l t) (k t)).cut = fun u =>
      Sub.pi fun i => (z t i).cut u from fun _ => rfl]
    exact plot_fun fun J_1 r x a =>
            Plot.app
              (Plot.app
                (Plot.app
                  (Plot.app (Sub.legal_pi J_1)
                    (Plot.app (Plot.asLegal hJ J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))
                  (plot_proof fun i => d (ieval r i)))
                (Plot.app (Plot.asLegal hY J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))
              (plot_fun fun J_2 r_1 x_1 a_1 =>
                Plot.app
                  (Plot.app
                    (Plot.app (legal_cut J_2)
                      (Plot.app
                        (Plot.app (Plot.asLegal hY J_2)
                          (Plot.app (legal_ieval_const r J_2)
                            (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))
                        a_1))
                    (Plot.app
                      (Plot.app (Plot.asLegal hz J_2)
                        (Plot.app (legal_ieval_const r J_2)
                          (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))
                      a_1))
                  (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))

theorem over_pi : (pi x l lx).over (pi y l ly) = Scale.sum fun i => (x i).over (y i) := by
  (suffices q0 : ∀ (t : NSA.Obj.El (fixed ℝ)), @Eq (Scale.R G) (Sub.leak ((pi x l lx).cut t) ((pi y l ly).cut t)) (@reval I G (@HMeasure.count I (@HFinset.univ I (Scale.small_hFinite G I))) (@Scale.instModMassCountOfLight I G
     (@HFinset.univ I (Scale.small_hFinite G I)) Scale.sum._proof_1) (fun i => Sub.leak ((x i).cut t) ((y i).cut t))) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      have q1 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ qi1)
      have q3 := fun (q2 : NSA.Obj.El I) => @over_layer G κ C (A q2) (x q2) (y q2)
      have q4 := @Scale.small_hFinite _ _ qi1
      have q5 := @testable_sub _ (@HFinset.pred I (@HFinset.univ I q4)) (@Scale.Small.testable _ _ qi1)
      have q6 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q5
      have q16 := fun (q7 : Probe) => have q14 := (fun (q8 : Probe) (q9 : NSA.Obj.El (Arr q8.obj q7.obj)) (q10 : NSA.Obj.El q8.obj → NSA.Obj.El I) (q11 : Plot q10) => have q12 := (Plot.app (@legal_overDensity G κ C q8) (Plot.app
        (l q8) q11) :); (Plot.app (Plot.app q12 (Plot.app (lx q8) q11)) (Plot.app (ly q8) q11) :) :);
        (@plot_fun q7 (fun i => NSA.Obj.El I) (fun i x => Piece G) (internalSpace Dyn) Piece.space (fun i => instLawElInternalSpaceDyn I) (fun i x => Piece.instLawSpace) (fun i i_1 => overDensity (x i_1) (y i_1)) q14 :)
      have q17 := Eq.trans (@reval.congr_simp _ _ _ _ rfl q1 _ _ (funext q3)) (Eq.symm (@Piece.integral_mix _ _ _ q1 q6 _ q16))
      have q18 := @over_layer G κ C (Obj.pi fun i => A i) (pi x l lx) (pi y l ly)
      have q19 := congr (@congrArg _ (Scale.R G → Prop) _ _ Eq q18) q17
      have q27 := fun (q20 : NSA.Obj.El (fixed ℝ)) => have q23 := (fun (q21 : NSA.Obj.El I) => @overDensity_val G κ C (A q21) (x q21) (y q21) q20 :); have q24 := (@reval.congr_simp _ _ _ _ rfl q1 _ _ (funext q23) :);
        have q25 := (@overDensity_val G κ C (Obj.pi fun i => A i) (pi x l lx) (pi y l ly) q20 :); have q26 := (@congr _ _ _ _ (@Piece.val G (@Piece.mix G I (@HMeasure.count I (@HFinset.univ I q4)) _ _ (fun i => overDensity (x i)
        (y i)) q16) q20) _ (@congrArg _ (Scale.R G → Prop) _ _ Eq q25) q24 :); (Eq.mpr (id q26) (q0 q20) :)
      have q28 := @Piece.Layer.both G (overDensity (pi x l lx) (pi y l ly)) (@Piece.mix G I (@HMeasure.count I (@HFinset.univ I q4)) _ _ (fun i => overDensity (x i) (y i)) q16) Eq Piece.Layer.instRuleEqR q27
      exact Eq.mpr (id q19) q28); intro t)
  exact of_eq_true
          (Eq.trans
            (congrFun' (f :=
              Eq
                (Sub.leak (X := @Obj.pi _ _ _ I ‹Scale.Small G I› fun i => A i)
                  (cut (@pi _ _ _ _ ‹Scale.Small G I› _ x l lx) t)
                  (cut (@pi _ _ _ _ ‹Scale.Small G I› _ y l ly) t)))
              (g := Eq (@Scale.sum I _ ‹Scale.Small G I› fun i => Sub.leak ((x i).cut t) ((y i).cut t)))
              (congrArg Eq
                (@Sub.leak_pi _ _ _ _ ‹Scale.Small G I› _ (fun i => (x i).cut t) (fun i => (y i).cut t)
                  (id fun I => l I)
                  (id fun I_1 =>
                    plot_fun (α := fun i => NSA.Obj.El I) (β := fun i x => Obj.Sub (A x)) fun J r x_1 a =>
                      Plot.app (α := fun i => NSA.Obj.El (fixed ℝ)) (β := fun i x => Obj.Sub (A (x_1 i)))
                        (Plot.app (α := fun i => Flag (A (x_1 i))) (β := fun i x =>
                          NSA.Obj.El (fixed ℝ) → Obj.Sub (A (x_1 i)))
                          (Plot.app (α := fun i => HX.Obj C) (β := fun i x =>
                            Flag x → NSA.Obj.El (fixed ℝ) → Obj.Sub x) (legal_cut J)
                            (Plot.app (α := fun i => NSA.Obj.El I) (β := fun i x => HX.Obj C) (l J) a))
                          (Plot.app (α := fun i => NSA.Obj.El I) (β := fun i x => Flag (A x)) (lx J) a))
                        (legal_auto t J))
                  (id fun I_1 =>
                    plot_fun (α := fun i => NSA.Obj.El I) (β := fun i x => Obj.Sub (A x)) fun J r x a =>
                      Plot.app (α := fun i => NSA.Obj.El (fixed ℝ)) (β := fun i x_1 => Obj.Sub (A (x i)))
                        (Plot.app (α := fun i => Flag (A (x i))) (β := fun i x_1 =>
                          NSA.Obj.El (fixed ℝ) → Obj.Sub (A (x i)))
                          (Plot.app (α := fun i => HX.Obj C) (β := fun i x =>
                            Flag x → NSA.Obj.El (fixed ℝ) → Obj.Sub x) (legal_cut J)
                            (Plot.app (α := fun i => NSA.Obj.El I) (β := fun i x => HX.Obj C) (l J) a))
                          (Plot.app (α := fun i => NSA.Obj.El I) (β := fun i x => Flag (A x)) (ly J) a))
                        (legal_auto t J))))
              (@reval _ _
                (HMeasure.count (HFinset.univ I (h := @Scale.small_hFinite G I ‹Scale.Small G I›)))
                (@Scale.instModMassCountOfLight _ _
                  (HFinset.univ I (h := @Scale.small_hFinite G I ‹Scale.Small G I›))
                  (@Scale.sum._proof_1 _ _ ‹Scale.Small G I›))
                fun i => Sub.leak ((x i).cut t) ((y i).cut t)))
            (eq_self (@Scale.sum I _ ‹Scale.Small G I› fun i => Sub.leak ((x i).cut t) ((y i).cut t))))

theorem lift_pi (h : (Obj.pi A).Sub → G.R) (f : ∀ i, (A i).Sub → G.R)
    (e : ∀ u : ∀ i, (A i).Sub, Legal u → h (Sub.pi u) = Scale.sum (fun i => f i (u i)))
    (lh : Legal h) (lf : Legal f) :
    (pi x l lx).lift h = Scale.sum fun i => (x i).lift (f i) := by
  (suffices q0 : ∀ (t : NSA.Obj.El (fixed ℝ)), @Eq (Scale.R G) (@HSub.hSub (Scale.R G) (Scale.R G) (Scale.R G) _ (h ((pi x l lx).cut t)) (@h (cut 0 t))) (@reval I G (@HMeasure.count I (@HFinset.univ I (Scale.small_hFinite G I)))
     (@Scale.instModMassCountOfLight I G (@HFinset.univ I (Scale.small_hFinite G I)) Scale.sum._proof_1) (fun i => f i ((x i).cut t) - f i (cut 0 t))) from (by
      rename_i qi1
      set_option backward.isDefEq.respectTransparency false in
      have q2 := lift_layer (pi x l lx) _ (fun (q1 : Probe) => lh q1)
      have q3 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ qi1)
      have q8 := fun (q4 : NSA.Obj.El I) => have q7 := (fun (q5 : Probe) => Plot.app (lf q5) (@legal_auto _ _ _ (NSA.instAllLegalEl I) q4 q5) :); (lift_layer (x q4) _ q7 :)
      have q9 := @Scale.small_hFinite _ _ qi1
      have q10 := @testable_sub _ (@HFinset.pred I (@HFinset.univ I q9)) (@Scale.Small.testable _ _ qi1)
      have q11 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q10
      have q25 := @legal_auto _ _ _ (NSA.instAllLegalEl I)
      have q27 := fun (q12 : Probe) => have q24 := (fun (q13 : Probe) (q14 : NSA.Obj.El (Arr q13.obj q12.obj)) (q15 : NSA.Obj.El q13.obj → NSA.Obj.El I) (q16 : Plot q15) => have q17 := (Plot.app (@legal_density G κ C q13) (Plot.app
        (l q13) q16) :); have q18 := (Plot.app (Plot.app q17 (Plot.app (lx q13) q16)) (Plot.app (lf q13) q16) :); have q22 := (fun (q19 : NSA.Obj.El q13.obj) (q20 : Probe) => have q21 := (@legal_auto _ _ _ (NSA.instAllLegalEl I)
        (q15 q19) q20 :); (Plot.app (lf q20) q21 :) :); (@Plot.app _ _ _ _ _ _ _ _ q18 q22 (@plot_proof _ (fun i => Legal (f (q15 i))) q22) :) :);
        (@plot_fun q12 (fun i => NSA.Obj.El I) (fun i x => Piece G) (internalSpace Dyn) Piece.space (fun i => instLawElInternalSpaceDyn I) (fun i x => Piece.instLawSpace) (fun i i_1 => density (x i_1) (f i_1) fun I_1 => Plot.app (lf I_1)
           (q25 i_1 I_1)) q24 :)
      have q28 := Eq.trans (@reval.congr_simp _ _ _ _ rfl q3 _ _ (funext q8)) (Eq.symm (@Piece.integral_mix _ _ _ q3 q11 _ q27))
      have q29 := congr (@congrArg _ (Scale.R G → Prop) _ _ Eq q2) q28
      have q32 := fun (q31 : Probe) => lh q31
      have q34 := fun (q30 : NSA.Obj.El (fixed ℝ)) => @id (@Piece.Layer.Rule.Goal G Eq _ q30 ((density (pi x l lx) h q32).val q30) (@Piece.val G (@Piece.mix G I (@HMeasure.count I (@HFinset.univ I q9)) _ _ (fun i => density (x i) (f i)
        fun I_1 => Plot.app (lf I_1) (q25 i I_1)) q27) q30)) (q0 q30)
      exact Eq.mpr (id q29) (Piece.Layer.both q34)); intro t)
  simp only [cut_pi,cut_zero]
  rw [reval_sub.{0}, e _ (by exact fun I_1 => plot_fun fun J r x_1 a => Plot.app (Plot.app (Plot.app (legal_cut J) (Plot.app (l J) a)) (Plot.app (lx J) a)) (legal_auto t J))]
  · split
    · rw [← Sub.pi_top l,e _ (by exact fun I_1 => plot_fun fun J r x a => Plot.app (Sub.legal_top J) (Plot.app (l J) a))]
    · rw [← Sub.pi_bot (A:=A),e _ (by exact fun I_1 => plot_fun fun J r x a => Plot.app (Sub.legal_bot J) (Plot.app (l J) a))]
  exacts [fun I_1 => plot_fun fun J r x_1 a => Plot.app (Plot.app (lf J) a) (Plot.app (Plot.app (Plot.app (legal_cut J) (Plot.app (l J) a)) (Plot.app (lx J) a)) (legal_auto t J)), fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app
    (lf J) a) (plot_ite (legal_auto (t ≤ 0) J) (Plot.app (Sub.legal_top J) (Plot.app (l J) a)) (Plot.app (Sub.legal_bot J) (Plot.app (l J) a)))]

theorem tr_pi : (pi x l lx).tr = Scale.sum fun i => (x i).tr :=
  lift_pi (lh := by exact fun I_1 => Plot.app (Sub.legal_dim I_1) (legal_auto (Obj.pi fun i => A i) I_1)) (lf := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Sub.legal_dim J) (Plot.app (l J) a)) _ _ fun u _ => Sub.dim_pi
    (hA := by exact fun I => l I) (hU := by exact fun I_1 => ‹Legal u› I_1) u

theorem moment_pi (u : ∀ i, (A i).Sub) (lu : Legal u) :
    (pi x l lx).moment (Sub.pi u) = Scale.sum fun i => (x i).moment (u i) := by
  unfold moment
  refine lift_pi (lh := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Sub.legal_dim J) (legal_auto (Obj.pi fun i => A i) J)) (Plot.app (Plot.app (Plot.app (Sub.legal_inf J) (legal_auto (Obj.pi fun i => A i) J)) (legal_auto
    (Sub.pi u) J)) a)) (lf := by exact fun I_1 => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => Plot.app (Plot.app (Sub.legal_dim J_1) (Plot.app (l J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1)
                                   (plot_id J_1))))) (Plot.app (Plot.app (Plot.app (Sub.legal_inf J_1) (Plot.app (l J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (Plot.app (lu J_1) (Plot.app
    (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) a_1)) _ _ fun w _ => ?_
  rw [← Sub.pi_inf (hA := by exact fun I => l I) (hU := by exact fun I => lu I) (hV := by exact fun I_1 => ‹Legal w› I_1) (U := u) (V := w)]
  exact Sub.dim_pi (hA := by exact fun I => l I) (hU := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Sub.legal_inf J) (Plot.app (l J) a)) (Plot.app (lu J) a)) (Plot.app (‹Legal w› J) a)) (fun i => u i ⊓ w i)

theorem pair_pi : (pi x l lx).pair (pi y l ly) = Scale.sum fun i => (x i).pair (y i) := by
  unfold pair
  exact lift_pi (lh := by exact fun I_1 => Plot.app (Plot.app (legal_moment I_1) (legal_auto (Obj.pi fun i => A i) I_1)) (legal_auto (pi y l ly) I_1))
    (lf := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (legal_moment J) (Plot.app (l J) a)) (Plot.app (ly J) a)) _ _ fun u h => moment_pi u h

end HX.Obj.Flag
end OAI.NumberTheory.RankCircuits
