-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.ShaFiniteness.Arch.Paint
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import OAI.NumberTheory.RankCircuits.MW.StdFinite
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic

/-!
# Approximation at infinity

Standard lattice rounding approximates Paint by wet rational operators.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits NSA Growth NumberField MW.StdFinite

namespace OAI.NumberTheory.ShaFiniteness.Arch

private lemma round_exists (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] :
    ∃ b, ∀ z : InfinitePlace K → ℂ,
      ∃ a : K, IsIntegral ℤ a ∧ ∀ v, ‖z v - v.embedding a‖ ≤ Real.exp b := by
  classical
  let B := mixedEmbedding.latticeBasis K
  refine ⟨∑ i, ‖B i‖, fun z => ?_⟩
  let x : mixedEmbedding.mixedSpace K := (0, fun v => z v.val)
  obtain ⟨a, ha⟩ := (mixedEmbedding.mem_span_latticeBasis K).mp (ZSpan.floor B x).property
  refine ⟨a,a.property,fun v => ?_⟩
  change mixedEmbedding K a = (ZSpan.floor B x).val at ha
  have h := ZSpan.norm_fract_le B x
  rw [ZSpan.fract_apply, ← ha] at h
  refine LE.le.trans ?_ (h.trans (Real.add_one_le_exp _ |>.trans' (le_add_of_nonneg_right zero_le_one)))
  refine le_trans ?_ (norm_snd_le _)
  exact norm_le_pi_norm (x - mixedEmbedding K a).2 ⟨v, IsTotallyComplex.isComplex v⟩

lemma pack {ι : Type*} [Finite ι] [Nonempty ι] {S : Obj} (f : ι → S) :
    ∃ g : fixed ι ⟶ᵢ S, ∀ i, g (std i) = f i := by

  cases nonempty_fintype ι
  obtain ⟨g,hg⟩ := (legal_fin (h := by intro i; exact fun I => legal_auto ((f ∘ back) i) I) (f ∘ back)).internal
  refine ⟨g,fun i => ?_⟩
  simpa using congrFun hg.symm (std i)


open Paint

variable {D : Script}

private def vb (v : Hy (InfinitePlace D.K)) (f : D.R) : HMatrix D.S D.S ℂ :=
  @Transfer.Prog.read ((_ : (ρ : (_ : PUnit.{1}) × Type) × Matrix (delta% ρ.2) (delta% ρ.2) (MonoidAlgebra D.K Gate)) × InfinitePlace D.K) (fun ρ => Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) ℂ) (fun
    (ρ : (_ : (ρ : (_ : PUnit.{1}) × Type) × Matrix (delta% ρ.2) (delta% ρ.2) (MonoidAlgebra D.K Gate)) × InfinitePlace D.K) => @Matrix.map (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) D.K ℂ (@Matrix.map
    (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) (MonoidAlgebra D.K Gate) D.K (delta% (delta% ρ.1).2) (fun (a : MonoidAlgebra D.K Gate) => @DFunLike.coe (Gate →₀ D.K) Gate (fun x => D.K) _ a.coeff (@OfNat.ofNat Gate
    (nat_lit 1) (@One.toOfNat1 Gate DivisionMonoid.toDivInvOneMonoid.toInvOneClass.toOne)))) (DFunLike.coe (InfinitePlace.embedding (delta% ρ.2)))) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Matrix (delta% ρ.2) (delta% ρ.2)
    (MonoidAlgebra D.K Gate)) (fun ρ => InfinitePlace D.K) (fixed (InfinitePlace D.K)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix (delta% ρ.2) (delta% ρ.2) (MonoidAlgebra D.K Gate)) (opObj D.S D.K Gate)
    (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (delta% D.5)) f) v) (HMatrix D.S D.S ℂ) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q25 := fun (q1 : ShelfModel.Stage) => have q23 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 D.S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
         (MonoidAlgebra D.K Gate)) _ _ q5 :); have q21 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run i)) (q2 (q7.run i)) (MonoidAlgebra D.K Gate)) (q9 : Rep q7.stage f q8) =>
         have q10 := (@Transfer.tr_std q7.stage Type (InfinitePlace D.K) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage)
         (Rep.reidx q3 q7) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) (opObj D.S D.K Gate) _ f _ q8 q13 q9 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type)
         (GermKit.U.standard Type) _ D.S _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q2
         (q7.run i)) q16 (Rep.reidx q3 q7) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℂ) _ _ q17 :); have q20 := (fun (q11 : ShelfModel.Sample → InfinitePlace D.K) (q12 : Rep q7.stage v q11) =>
         have q15 := (Transfer.Prog.models_push _ (fun ρ => InfinitePlace D.K) (fixed (InfinitePlace D.K)) _ v _ q11 q14 q12 :); have q19 := (@Transfer.Prog.fits q7.stage ((_ : (ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2
         (MonoidAlgebra D.K Gate)) × InfinitePlace D.K) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ℂ) (fun ρ => Matrix.map (Matrix.map ρ.1.2 fun a => DFunLike.coe a.coeff 1) (DFunLike.coe (InfinitePlace.embedding ρ.2))) (Transfer.Prog.push
         ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) (fun ρ => InfinitePlace D.K) (fixed (InfinitePlace D.K)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate))
         (opObj D.S D.K Gate) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty D.S) f) v) (HMatrix D.S D.S ℂ) (fun i => ⟨⟨⟨PUnit.unit, q2 (q7.run i)⟩, q8 i⟩, q11 i⟩) q15 q18 :);
         (Transfer.doneBase q7.stage _ q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ q10 q20 :) :); (Transfer.discharge _ _ (opObj D.S D.K Gate) _ _ q6 q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q23 :)
       exact Transfer.doneClose _ _ q25))

lemma Paint.Rate.good {f : D.R} (hp : f.Pure) (hi : f.Integral) {c : ℝ} (hc : 0 ≤ c)
    (h : Rate (wet D f) c) : f.Good D.n ∧ f.cost D.n ≤ c := by
  obtain ⟨x,hb,e⟩ := h.uniform
  refine Op.Bdd.good ?_ hp.supp hi e hc
  have hb' : ∀ v, Lip (vb v f) x := by
    intro v; obtain ⟨v,rfl⟩ := surj v
    convert hb v using 2
    unfold wet; (suffices q0 : ∀ (capture : Type), ∀ {x14 : Matrix capture capture (MonoidAlgebra D.K Gate)}, @Eq (Matrix capture capture ℂ) (@Matrix.map capture capture D.K ℂ (@Matrix.map capture capture (MonoidAlgebra D.K Gate) D.K x14
                   (fun (a : MonoidAlgebra D.K Gate) => @DFunLike.coe (Gate →₀ D.K) Gate (fun x => D.K) _ a.coeff (@OfNat.ofNat Gate (nat_lit 1) (@One.toOfNat1 Gate DivisionMonoid.toDivInvOneMonoid.toInvOneClass.toOne)))) (DFunLike.coe
                   (InfinitePlace.embedding v))) (@Matrix.map capture capture D.K ℂ (@Matrix.map capture capture (MonoidAlgebra D.K Gate) D.K x14 (fun (a : MonoidAlgebra D.K Gate) => @DFunLike.coe (Gate →₀ D.K) Gate (fun x => D.K) _ a.coeff
                   (@OfNat.ofNat Gate (nat_lit 1) (@One.toOfNat1 Gate DivisionMonoid.toDivInvOneMonoid.toInvOneClass.toOne)))) (DFunLike.coe (InfinitePlace.embedding v))) from (by
                    set_option backward.isDefEq.respectTransparency false in
                    have q34 := fun (q10 : ShelfModel.Stage) => have q32 := (fun (q11 : ShelfModel.Sample → Type) (q12 : Rep q10 D.S q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ q11
                      (@Transfer.Prog.models_empty q10) q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ q11 q13 q12 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
                      (MonoidAlgebra D.K Gate)) _ _ q14 :); have q30 := (fun (q16 : Reidx q10) (q17 : (i : ShelfModel.Sample) → Matrix (q11 (q16.run i)) (q11 (q16.run i)) (MonoidAlgebra D.K Gate)) (q18 : Rep q16.stage f q17) =>
                      have q19 := (@Transfer.tr_std q16.stage Type (InfinitePlace D.K) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q11 (q16.run i))
                      (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q12 q16) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) (opObj D.S D.K Gate) _ f _ q17 q22 q18 :);
                      have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q11 (q16.run i)) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q12 q16) :);
                      have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q11 (q16.run i)) q25 (Rep.reidx q12 q16) :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ =>
                      Matrix ρ.1.2 ρ.2 ℂ) _ _ q26 :); have q29 := (fun (q20 : ShelfModel.Sample → InfinitePlace D.K) (q21 : Rep q16.stage (std v) q20) => have q24 := (Transfer.Prog.models_push _ (fun ρ => InfinitePlace D.K) (fixed
                      (InfinitePlace D.K)) _ (std v) _ q20 q23 q21 :); have q28 := (@Transfer.Prog.fits q16.stage ((_ : (ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) × InfinitePlace D.K) (fun ρ =>
                      Matrix ρ.1.1.2 ρ.1.1.2 ℂ) (fun ρ => Matrix.map (Matrix.map ρ.1.2 fun a => DFunLike.coe a.coeff 1) (DFunLike.coe (InfinitePlace.embedding ρ.2))) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2
                      (MonoidAlgebra D.K Gate)) (fun ρ => InfinitePlace D.K) (fixed (InfinitePlace D.K)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) (opObj D.S D.K Gate)
                      (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty D.S) f) (std v)) (HMatrix D.S D.S ℂ) (fun i => ⟨⟨⟨PUnit.unit, q11 (q16.run i)⟩, q17 i⟩, q20 i⟩) q24 q27 :);
                      (Transfer.doneBase q16.stage _ q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ q19 q29 :) :); (Transfer.discharge _ _ (opObj D.S D.K Gate) _ _ q15 q30 :) :);
                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 (Type 1) Type) q32 :)
                    have q47 := fun (q1 : ShelfModel.Stage) => have q45 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 D.S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ q2
                      (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
                      (MonoidAlgebra D.K Gate)) _ _ q5 :); have q43 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run i)) (q2 (q7.run i)) (MonoidAlgebra D.K Gate)) (q9 : Rep q7.stage f q8) =>
                      have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q36 := (Transfer.Prog.models_push _
                      (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) (opObj D.S D.K Gate) _ f _ q8 q35 q9 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => InfinitePlace D.K) (fixed (InfinitePlace D.K)) _ (std v) _ (fun i => v) q36
                      (@Transfer.tr_std q7.stage (InfinitePlace D.K) v) :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q34) _ q37 :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (wet._proof_1 D f v) _ q36 :);
                      have q41 := (fun (q40 : ShelfModel.Sample) => @q0 (q2 (q7.run q40)) (q8 q40) :); have q42 := (Transfer.finish _ _ (Transfer.tr_eq _ _ (vb (std v) f) _ _ _ q38 q39) q41 :); (Transfer.doneBase q7.stage _ q42 :) :);
                      (Transfer.discharge _ _ (opObj D.S D.K Gate) _ _ q6 q43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q45 :)
                    exact Transfer.doneClose _ _ q47); clear f hp hi h hb; intro capture f); rfl
  have hp' := Op.pure_iff.mp hp
  (suffices q0 : ∀ (capture : Type), ∀ {x14 : Matrix capture capture (MonoidAlgebra D.K Gate)}, (∀ (i : capture), ∀ (j : capture), ∀ (g : Gate), (@Not (@Eq Gate g (@OfNat.ofNat Gate (nat_lit 1)
     (@One.toOfNat1 Gate DivisionMonoid.toDivInvOneMonoid.toInvOneClass.toOne)))) → DFunLike.coe (x14 i j).coeff g = 0) → ∀ (x16 : ℝ), (∀ (v : InfinitePlace D.K), ∀ (i : capture), ∀ (j : capture), @LE.le ℝ _ (@norm ℂ _
     (@Matrix.map capture capture D.K ℂ (@Matrix.map capture capture (MonoidAlgebra D.K Gate) D.K x14 (fun (a : MonoidAlgebra D.K Gate) => @DFunLike.coe (Gate →₀ D.K) Gate (fun x => D.K) _ a.coeff (@OfNat.ofNat Gate (nat_lit 1)
     (@One.toOfNat1 Gate DivisionMonoid.toDivInvOneMonoid.toInvOneClass.toOne)))) (DFunLike.coe (InfinitePlace.embedding v)) i j)) (Real.exp x16)) → ∀ (i j : capture) (g : Gate) (v : Arch D.K), ‖DFunLike.coe v (DFunLike.coe
     (x14 i j).coeff g)‖ ≤ Real.exp x16 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q10 := opObj D.S D.K Gate
      have q99 := fun (q1 : ShelfModel.Stage) => have q97 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 D.S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
        (MonoidAlgebra D.K Gate)) _ _ q5 :); have q96 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run i)) (q2 (q7.run i)) (MonoidAlgebra D.K Gate)) (q9 : Rep q7.stage f q8) => have q38 := (fun (q11 : Obj.El D.S)
        (q12 : Reidx q7.stage) (q13 : (i : ShelfModel.Sample) → q2 (q7.run (q12.run i))) (q14 : Rep q12.stage q11 q13) => have q36 := (fun (q15 : Obj.El D.S) (q16 : Reidx q12.stage) (q17 : (i : ShelfModel.Sample) → q2 (q7.run (q12.run
        (q16.run i)))) (q18 : Rep q16.stage q15 q17) => have q34 := (fun (q19 : Hy Gate) (q20 : Reidx q16.stage) (q21 : ShelfModel.Sample → Gate) (q22 : Rep q20.stage q19 q21) => have q23 := (Transfer.tr_eq _ _ _ _ _ _ q22
        (@Transfer.tr_std q20.stage Gate 1) :); have q24 := (@Op.coeff._proof_1 D.S D.K Gate D.field f q11 q15 q19 :); have q25 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q12) q16) q20 :); have q26 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q2 (q7.run (q12.run (q16.run (q20.run i))))) (@Transfer.Prog.models_empty q20.stage) q25 :); have q27 := (Rep.reidx (@Rep.reidx _ q10 _ f _
        (@Rep.reidx _ q10 _ f q8 q9 q12) q16) q20 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) q10 _ f _ (fun i => q8 (q12.run (q16.run (q20.run i)))) q26 q27 :);
        have q29 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) D.S _ q11 _ (fun i => q13 (q16.run (q20.run i))) q28 (Rep.reidx (Rep.reidx q14 q16) q20) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) D.S _ q15 _ (fun i =>
        q17 (q20.run i)) q29 (Rep.reidx q18 q20) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Gate) (fixed Gate) _ q19 _ q21 q30 q22 :); have q32 := (Transfer.tr_eq _ _ (Op.coeff f q11 q15 q19) _ _ _
        (Transfer.Prog.rep_read _ _ _ _ _ q24 _ q31) (@Transfer.tr_std q20.stage D.K 0) :); (Transfer.tr_arrow _ _ _ _ (Transfer.tr_not _ _ q23) q32 :) :); (Transfer.tr_all _ _ (fun g => g ≠ 1 → Op.coeff f q11 q15 g = 0) (fun i g =>
        ¬g = 1 → DFunLike.coe (q8 (q12.run (q16.run i)) (q13 (q16.run i)) (q17 i)).coeff g = 0) (@Transfer.tr_std q16.stage Type Gate) q34 :) :); (Transfer.tr_all _ _ (fun j => ∀ (g : Hy Gate), g ≠ 1 → Op.coeff f q11 j g = 0) (fun i j =>
        ∀ (g : Gate), ¬g = 1 → DFunLike.coe (q8 (q12.run i) (q13 i) j).coeff g = 0) (Rep.reidx (Rep.reidx q3 q7) q12) q36 :) :); have q39 := (Transfer.tr_all _ _ (fun i => ∀ (j : Obj.El D.S) (g : Hy Gate), g ≠ 1 → Op.coeff f i j g = 0)
        (fun i i_1 => ∀ (j : q2 (q7.run i)) (g : Gate), ¬g = 1 → DFunLike.coe (q8 i i_1 j).coeff g = 0) (Rep.reidx q3 q7) q38 :); have q95 := (fun (q40 : Reidx q7.stage) (q41 : ∀ (i : ShelfModel.Sample) (i_1 j : q2 (q7.run (q40.run i)))
        (g : Gate), ¬g = 1 → DFunLike.coe (q8 (q40.run i) i_1 j).coeff g = 0) => have q44 := (@Transfer.tr_std q40.stage Type (InfinitePlace D.K) :); have q93 := (fun (q42 : ShelfModel.Sample → ℝ) (q43 : Rep q40.stage x q42) =>
        have q81 := (fun (q45 : Hy (InfinitePlace D.K)) (q46 : Reidx q40.stage) (q47 : ShelfModel.Sample → InfinitePlace D.K) (q48 : Rep q46.stage q45 q47) => have q49 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ D.S _ (fun i => q2 (q7.run (q40.run (q46.run i)))) (@Transfer.Prog.models_empty q46.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q40) q46) :); have q73 := (fun (q50 : ShelfModel.Stage) =>
        have q71 := (fun (q51 : ShelfModel.Sample → Type) (q52 : Rep q50 D.S q51) => have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ q51 (@Transfer.Prog.models_empty q50) q52 :);
        have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ q51 q53 q52 :); have q55 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra D.K Gate)) _ _ q54 :); have q70 := (fun
        (q56 : Reidx q50) (q57 : (i : ShelfModel.Sample) → Matrix (q51 (q56.run i)) (q51 (q56.run i)) (MonoidAlgebra D.K Gate)) (q58 : Rep q56.stage f q57) => have q59 := (@Transfer.tr_std q56.stage Type (InfinitePlace D.K) :);
        have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q51 (q56.run i)) (@Transfer.Prog.models_empty q56.stage) (Rep.reidx q52 q56) :); have q63 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) q10 _ f _ q57 q62 q58 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q51 (q56.run i)) (@Transfer.Prog.models_empty q56.stage)
        (Rep.reidx q52 q56) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q51 (q56.run i)) q65 (Rep.reidx q52 q56) :); have q67 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Matrix ρ.1.2 ρ.2 ℂ) _ _ q66 :); have q69 := (fun (q60 : ShelfModel.Sample → InfinitePlace D.K) (q61 : Rep q56.stage q45 q60) => have q64 := (Transfer.Prog.models_push _ (fun ρ => InfinitePlace D.K) (fixed
        (InfinitePlace D.K)) _ q45 _ q60 q63 q61 :); have q68 := (@Transfer.Prog.fits q56.stage ((_ : (ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) × InfinitePlace D.K) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ℂ) (fun ρ =>
        Matrix.map (Matrix.map ρ.1.2 fun a => DFunLike.coe a.coeff 1) (DFunLike.coe (InfinitePlace.embedding ρ.2))) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) (fun ρ => InfinitePlace D.K)
        (fixed (InfinitePlace D.K)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty D.S) f) q45)
        (HMatrix D.S D.S ℂ) (fun i => ⟨⟨⟨PUnit.unit, q51 (q56.run i)⟩, q57 i⟩, q60 i⟩) q64 q67 :); (Transfer.doneBase q56.stage _ q68 :) :); (Transfer.dischargeFixed _ _ _ _ _ q59 q69 :) :); (Transfer.discharge _ _ q10 _ _ q55 q70 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q50 (Type 1) Type) q71 :) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q2 (q7.run (q40.run (q46.run i))))
        (@Transfer.Prog.models_empty q46.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q40) q46) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) q10 _ f _ (fun i => q8 (q40.run
        (q46.run i))) q74 (@Rep.reidx _ q10 _ f _ (@Rep.reidx _ q10 _ f q8 q9 q40) q46) :); have q76 := (Transfer.Prog.models_push _ (fun ρ => InfinitePlace D.K) (fixed (InfinitePlace D.K)) _ q45 _ q47 q75 q48 :);
        have q77 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q73) _ q76 :); have q78 := (@Transfer.Prog.models_push q46.stage ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 ℂ) (HMatrix D.S D.S ℂ)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty D.S) (vb q45 f) (fun i => ⟨PUnit.unit, q2 (q7.run (q40.run (q46.run i)))⟩) (fun i => Matrix.map (Matrix.map (q8 (q40.run (q46.run i)))
        fun a => DFunLike.coe a.coeff 1) (DFunLike.coe (InfinitePlace.embedding (q47 i)))) q49 q77 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ (fun i => q42 (q46.run i)) q78 (Rep.reidx q43 q46) :);
        (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i j : ρ.1.1.2), ‖ρ.1.2 i j‖ ≤ Real.exp ρ.2) _ _ q79 :) :); have q82 := (Transfer.tr_all _ _ (fun v => Lip (vb v f) x) (fun i v => ∀ (i_1 j : q2 (q7.run (q40.run i))), ‖Matrix.map (Matrix.map
        (q8 (q40.run i)) fun a => DFunLike.coe a.coeff 1) (DFunLike.coe (InfinitePlace.embedding v)) i_1 j‖ ≤ Real.exp (q42 i)) q44 q81 :); have q92 := (fun (q83 : Reidx q40.stage) (q84 : ∀ (i : ShelfModel.Sample) (v : InfinitePlace D.K)
        (i_1 j : q2 (q7.run (q40.run (q83.run i)))), ‖Matrix.map (Matrix.map (q8 (q40.run (q83.run i))) fun a => DFunLike.coe a.coeff 1) (DFunLike.coe (InfinitePlace.embedding v)) i_1 j‖ ≤ Real.exp (q42 (q83.run i))) =>
        have q85 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q2 (q7.run (q40.run (q83.run i)))) (@Transfer.Prog.models_empty q83.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q40) q83) :);
        have q86 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) q10 _ f _ (fun i => q8 (q40.run (q83.run i))) q85 (@Rep.reidx _ q10 _ f _ (@Rep.reidx _ q10 _ f q8 q9 q40) q83) :);
        have q87 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ (fun i => q42 (q83.run i)) q86 (Rep.reidx q43 q83) :); have q88 := (@Transfer.Prog.tr_readProp q83.stage ((_ : (ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2
        (MonoidAlgebra D.K Gate)) × ℝ) (fun ρ => ∀ (i j : ρ.1.1.2) (g : Gate) (v : Arch D.K), ‖DFunLike.coe v (DFunLike.coe (ρ.1.2 i j).coeff g)‖ ≤ Real.exp ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2
        (MonoidAlgebra D.K Gate)) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty D.S) f) x) (fun i => ⟨⟨⟨PUnit.unit, q2 (q7.run (q40.run (q83.run i)))⟩, q8 (q40.run (q83.run i))⟩, q42 (q83.run i)⟩) q87 :); have q90 := (fun (q89 : ShelfModel.Sample) => q0 _ (q41
        (q83.run q89)) _ (q84 q89) :); (Transfer.doneBase q83.stage _ (Transfer.finish (Op.Bdd f x) _ q88 q90) :) :); (Transfer.dischargeProof _ _ _ hb' _ q82 q92 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q40.stage Type ℝ) q93 :) :); (Transfer.dischargeProof _ _ _ hp' _ q39 q95 :) :); (Transfer.discharge _ _ q10 _ _ q6 q96 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q97 :)
      exact Transfer.doneClose _ _ q99); clear f hp hi h x hb e hb' hp'; intro capture f hp' x hb')
  intro i j g v
  by_cases hg : g = 1
  · subst g
    simpa [InfinitePlace.norm_embedding_eq] using hb' (InfinitePlace.mk v) i j
  · simp [hp' i j g hg, Real.exp_nonneg]

lemma fill [IsTotallyComplex D.K] (M : Paint D) :
    ∃ f : D.R, f.Pure ∧ f.Integral ∧ Rate (M - wet D f) 0 := by
  obtain ⟨b,hb⟩ := round_exists D.K
  obtain ⟨P,hP⟩ := pack M
  obtain ⟨m, hi, h⟩ : ∃ m : HMatrix D.S D.S D.K,
      (Op.ofMatrix m : D.R).Integral ∧ ∀ v, Lip (P v - vb v (Op.ofMatrix m)) (std b) := by
    (suffices q0 : ∀ (capture : Type), ∀ (x9 : InfinitePlace D.K → Matrix capture capture ℂ), @Exists (Matrix capture capture D.K) (fun (m : Matrix capture capture D.K) => @And
       (∀ (i : capture), ∀ (j : capture), ∀ (g : Gate), @IsIntegral ℤ D.K _ _ _ (@DFunLike.coe (Gate →₀ D.K) Gate (fun x => D.K) _ (@MonoidAlgebra.coeff D.K Gate _ (@Matrix.map capture capture D.K (MonoidAlgebra D.K Gate) m
       (@MonoidAlgebra.single D.K Gate _ (@OfNat.ofNat Gate (nat_lit 1) (@One.toOfNat1 Gate DivisionMonoid.toDivInvOneMonoid.toInvOneClass.toOne))) i j)) g)) (∀ (v : InfinitePlace D.K), ∀ (i : capture), ∀ (j : capture), @LE.le ℝ _
       (@norm ℂ _ (@HSub.hSub (Matrix capture capture ℂ) (Matrix capture capture ℂ) (Matrix capture capture ℂ) _ (x9 v) (@Matrix.map capture capture D.K ℂ (@Matrix.map capture capture (MonoidAlgebra D.K Gate) D.K
       (@Matrix.map capture capture D.K (MonoidAlgebra D.K Gate) m (@MonoidAlgebra.single D.K Gate _ (@OfNat.ofNat Gate (nat_lit 1) (@One.toOfNat1 Gate DivisionMonoid.toDivInvOneMonoid.toInvOneClass.toOne)))) (fun
       (a : MonoidAlgebra D.K Gate) => @DFunLike.coe (Gate →₀ D.K) Gate (fun x => D.K) _ a.coeff (@OfNat.ofNat Gate (nat_lit 1) (@One.toOfNat1 Gate DivisionMonoid.toDivInvOneMonoid.toInvOneClass.toOne)))) (DFunLike.coe
       (InfinitePlace.embedding v))) i j)) (Real.exp b))) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := fixed (InfinitePlace D.K)
        let q6 := HMatrix D.S D.S ℂ
        let q15 := Arr q4 q6
        let q26 := opObj D.S D.K Gate
        have q88 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => InfinitePlace D.K) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type
          (InfinitePlace D.K)) :); have q86 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 D.S q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ q2 q7 q3 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℂ) _ _ q8 :); have q10 := (Transfer.Prog.models_push _
          (fun ρ => Type) (GermKit.U.standard Type) _ q6 _ (fun i => Matrix (q2 i) (q2 i) ℂ) q5 q9 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q10 :); have q85 := (fun (q12 : Reidx q1)
          (q13 : (i : ShelfModel.Sample) → InfinitePlace D.K → Matrix (q2 (q12.run i)) (q2 (q12.run i)) ℂ) (q14 : Rep q12.stage P q13) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i =>
          q2 (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q3 q12) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q2 (q12.run i)) q16 (Rep.reidx q3 q12) :);
          have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 D.K) _ _ q17 :); have q80 := (fun (q19 : Obj.El (HMatrix D.S D.S D.K)) (q20 : Reidx q12.stage) (q21 : (i : ShelfModel.Sample) → Matrix (q2 (q12.run (q20.run i)))
          (q2 (q12.run (q20.run i))) D.K) (q22 : Rep q20.stage q19 q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q2 (q12.run (q20.run i)))
          (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx q3 q12) q20) :); have q24 := (@Op.ofMatrix._proof_1 D.S D.K Gate D.field Gate.instGroup q19 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ q24 _
          (@Transfer.Prog.models_push _ _ _ _ _ q19 _ q21 q23 q22) :); have q27 := (@Transfer.Prog.models_push q20.stage ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) q26 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type) (GermKit.U.standard Type) Transfer.Prog.empty D.S) (Op.ofMatrix q19) (fun i => ⟨PUnit.unit, q2 (q12.run (q20.run i))⟩) (fun i => Matrix.map (q21 i) (MonoidAlgebra.single 1)) q23 q25 :);
          have q28 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i j : ρ.1.2) (g : Gate), IsIntegral ℤ (DFunLike.coe (ρ.2 i j).coeff g)) _ _ q27 :); have q29 := (@Transfer.tr_std q20.stage Type (InfinitePlace D.K) :); have q77 := (fun
          (q30 : Obj.El q4) (q31 : Reidx q20.stage) (q32 : ShelfModel.Sample → InfinitePlace D.K) (q33 : Rep q31.stage q30 q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q2
          (q12.run (q20.run (q31.run i)))) (@Transfer.Prog.models_empty q31.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q12) q20) q31) :); have q35 := (@HMatrix.instSubEl._proof_1 D.S D.S ℂ Complex.instSub (ieval P q30) (vb q30
          (Op.ofMatrix q19)) :); have q36 := (@Transfer.tr_std q31.stage Type (InfinitePlace D.K) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => InfinitePlace D.K)
          (@Transfer.Prog.models_empty q31.stage) q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q6 _ (fun i => Matrix (q2 (q12.run (q20.run (q31.run i)))) (q2 (q12.run (q20.run
          (q31.run i)))) ℂ) q37 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q34 (Rep.reidx (Rep.reidx (Rep.reidx q3 q12) q20) q31))) :); have q39 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.2 → ρ.2) q15 _ P _ (fun i => q13 (q20.run (q31.run i))) q38 (Rep.reidx (@Rep.reidx _ q15 _ P q13 q14 q20) q31) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q4 _ q30 _ q32 q39 q33 :);
          have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q4 q6 P q30) _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q2 (q12.run (q20.run (q31.run i)))) q34
          (Rep.reidx (Rep.reidx (Rep.reidx q3 q12) q20) q31) :); have q43 := (@Transfer.Prog.models_push q31.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 ℂ) q6 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
          Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty D.S) D.S) (ieval P q30) (fun i => ⟨⟨PUnit.unit, q2 (q12.run (q20.run (q31.run i)))⟩, q2 (q12.run (q20.run
          (q31.run i)))⟩) (fun i => q13 (q20.run (q31.run i)) (q32 i)) q42 q41 :); have q67 := (fun (q44 : ShelfModel.Stage) => have q65 := (fun (q45 : ShelfModel.Sample → Type) (q46 : Rep q44 D.S q45) =>
          have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ q45 (@Transfer.Prog.models_empty q44) q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ D.S _ q45 q47 q46 :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra D.K Gate)) _ _ q48 :); have q64 := (fun (q50 : Reidx q44)
          (q51 : (i : ShelfModel.Sample) → Matrix (q45 (q50.run i)) (q45 (q50.run i)) (MonoidAlgebra D.K Gate)) (q52 : Rep q50.stage (I := q26) (α := fun (i : ShelfModel.Sample) => Matrix (q45 (q50.run i)) (q45 (q50.run i))
          (MonoidAlgebra D.K Gate)) (Op.ofMatrix q19) q51) => have q53 := (@Transfer.tr_std q50.stage Type (InfinitePlace D.K) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q45
          (q50.run i)) (@Transfer.Prog.models_empty q50.stage) (Rep.reidx q46 q50) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) q26 _ (Op.ofMatrix q19) _ q51 q56 q52 :);
          have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q45 (q50.run i)) (@Transfer.Prog.models_empty q50.stage) (Rep.reidx q46 q50) :); have q60 := (Transfer.Prog.models_push _
          (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q45 (q50.run i)) q59 (Rep.reidx q46 q50) :); have q61 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℂ) _ _ q60 :); have q63 := (fun
          (q54 : ShelfModel.Sample → InfinitePlace D.K) (q55 : Rep q50.stage q30 q54) => have q58 := (Transfer.Prog.models_push _ (fun ρ => InfinitePlace D.K) q4 _ q30 _ q54 q57 q55 :); have q62 := (@Transfer.Prog.fits q50.stage
          ((_ : (ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) × InfinitePlace D.K) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ℂ) (fun ρ => Matrix.map (Matrix.map ρ.1.2 fun a => DFunLike.coe a.coeff 1) (DFunLike.coe
          (InfinitePlace.embedding ρ.2))) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) (fun ρ => InfinitePlace D.K) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2
          (MonoidAlgebra D.K Gate)) q26 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty D.S) (Op.ofMatrix q19)) q30) q6 (fun i => ⟨⟨⟨PUnit.unit, q45 (q50.run i)⟩, q51 i⟩, q54 i⟩) q58 q61 :);
          (Transfer.doneBase q50.stage _ q62 :) :); (Transfer.dischargeFixed _ _ _ _ _ q53 q63 :) :); (Transfer.discharge _ _ q26 _ _ q49 q64 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q44 (Type 1) Type) q65 :) :);
          have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q2 (q12.run (q20.run (q31.run i)))) (@Transfer.Prog.models_empty q31.stage) (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q12) q20) q31) :); have q69 := (Transfer.Prog.rep_read _ _ _ _ _ q24 _ (@Transfer.Prog.models_push _ _ _ _ _ q19 _ _ q34 (@Rep.reidx _ _ _ q19 q21 q22 q31)) :); have q70 := (@Transfer.Prog.models_push q31.stage
          ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) q26 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty D.S) (Op.ofMatrix q19) (fun i => ⟨PUnit.unit, q2 (q12.run
          (q20.run (q31.run i)))⟩) (fun i => Matrix.map (q21 (q31.run i)) (MonoidAlgebra.single 1)) q68 q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => InfinitePlace D.K) q4 _ q30 _ q32 q70 q33 :);
          have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q67) _ q71 :); have q73 := (@Transfer.Prog.models_push q31.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 ℂ) (fun ρ =>
          Matrix ρ.1.1.2 ρ.1.2 ℂ) q6 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 ℂ) q6 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty D.S) D.S) (ieval P q30)) (vb q30 (Op.ofMatrix q19)) (fun i => ⟨⟨⟨PUnit.unit, q2 (q12.run (q20.run (q31.run i)))⟩, q2 (q12.run (q20.run
          (q31.run i)))⟩, q13 (q20.run (q31.run i)) (q32 i)⟩) (fun (i : ShelfModel.Sample) => Matrix.map (Matrix.map (Matrix.map (q21 (q31.run i)) (MonoidAlgebra.single (OfNat.ofNat (nat_lit 1)))) fun (a : MonoidAlgebra D.K Gate) =>
          DFunLike.coe a.coeff (OfNat.ofNat (nat_lit 1))) (DFunLike.coe (InfinitePlace.embedding (q32 i)))) q43 q72 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 ℂ) q6 _ (ieval P q30 - vb q30 (Op.ofMatrix q19)) _
          (fun (i : ShelfModel.Sample) => q13 (q20.run (q31.run i)) (q32 i) - Matrix.map (Matrix.map (Matrix.map (q21 (q31.run i)) (MonoidAlgebra.single (OfNat.ofNat (nat_lit 1)))) fun (a : MonoidAlgebra D.K Gate) => DFunLike.coe a.coeff
          (OfNat.ofNat (nat_lit 1))) (DFunLike.coe (InfinitePlace.embedding (q32 i)))) q34 (Transfer.Prog.rep_read _ _ _ _ _ q35 _ q73) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (std b) _ (fun i => b) q74
          (@Transfer.tr_std q31.stage ℝ b) :); (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i j : ρ.1.1.2), ‖ρ.1.2 i j‖ ≤ Real.exp ρ.2) _ _ q75 :) :); have q78 := (Transfer.tr_all _ _ (fun v => Lip (ieval P v - vb v (Op.ofMatrix q19)) (std b))
          (fun (i : ShelfModel.Sample) (v : InfinitePlace D.K) => ∀ (i_1 j : q2 (q12.run (q20.run i))), ‖(q13 (q20.run i) v - Matrix.map (Matrix.map (Matrix.map (q21 i) (MonoidAlgebra.single (OfNat.ofNat (nat_lit 1)))) fun
          (a : MonoidAlgebra D.K Gate) => DFunLike.coe a.coeff (OfNat.ofNat (nat_lit 1))) (DFunLike.coe (InfinitePlace.embedding v))) i_1 j‖ ≤ Real.exp b) q29 q77 :); (Transfer.tr_and (Op.Integral (G := Gate)
          (Op.ofMatrix q19)) _ _ _ q28 q78 :) :); have q81 := (Transfer.tr_ex (HMatrix D.S D.S D.K) _ (fun (m : Obj.El (HMatrix D.S D.S D.K)) => Op.Integral (G := Gate) (Op.ofMatrix m) ∧ ∀ (v : Obj.El q4), Lip (ieval P v - vb v
          (Op.ofMatrix m)) (std b)) (fun (i : ShelfModel.Sample) (m : Matrix (q2 (q12.run i)) (q2 (q12.run i)) D.K) => (∀ (i_1 j : q2 (q12.run i)) (g : Gate), IsIntegral ℤ (DFunLike.coe (Matrix.map m (MonoidAlgebra.single (OfNat.ofNat
          (nat_lit 1))) i_1 j).coeff g)) ∧ ∀ (v : InfinitePlace D.K) (i_1 j : q2 (q12.run i)), ‖(q13 i v - Matrix.map (Matrix.map (Matrix.map m (MonoidAlgebra.single (OfNat.ofNat (nat_lit 1)))) fun (a : MonoidAlgebra D.K Gate) =>
          DFunLike.coe a.coeff (OfNat.ofNat (nat_lit 1))) (DFunLike.coe (InfinitePlace.embedding v))) i_1 j‖ ≤ Real.exp b) q18 q80 :); have q83 := (fun (q82 : ShelfModel.Sample) => q0 (q2 (q12.run q82)) (q13 q82) :);
          (Transfer.doneBase q12.stage _ (Transfer.finish _ _ q81 q83) :) :); (Transfer.discharge _ _ q15 _ _ q11 q85 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q86 :)
        exact Transfer.doneClose _ _ q88); clear P hP; intro capture P)
    choose m mi me using (fun i j => hb (fun v => P v i j))
    refine ⟨Matrix.of m, ?_, ?_⟩
    · classical
      intro i j g
      simp only [Matrix.map_apply, Matrix.of_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
      split
      · exact mi ..
      · exact isIntegral_zero
    · intro v i j; simpa using me i j v
  refine ⟨_, Op.pure_ofMatrix m, hi, fun v => ⟨_, ?_, Op.st_std_div (Fits.large D.S) b⟩⟩
  rw [Pi.sub_apply, ← hP]
  convert h (std v) using 3
  unfold wet; (suffices q0 : ∀ (capture : Type), ∀ (x13 : Matrix capture capture D.K), @Eq (Matrix capture capture ℂ) (@Matrix.map capture capture D.K ℂ (@Matrix.map capture capture (MonoidAlgebra D.K Gate) D.K
                 (@Matrix.map capture capture D.K (MonoidAlgebra D.K Gate) x13 (@MonoidAlgebra.single D.K Gate _ (@OfNat.ofNat Gate (nat_lit 1) (@One.toOfNat1 Gate DivisionMonoid.toDivInvOneMonoid.toInvOneClass.toOne)))) (fun
                 (a : MonoidAlgebra D.K Gate) => @DFunLike.coe (Gate →₀ D.K) Gate (fun x => D.K) _ a.coeff (@OfNat.ofNat Gate (nat_lit 1) (@One.toOfNat1 Gate DivisionMonoid.toDivInvOneMonoid.toInvOneClass.toOne)))) (DFunLike.coe
                 (InfinitePlace.embedding v))) (@Matrix.map capture capture D.K ℂ (@Matrix.map capture capture (MonoidAlgebra D.K Gate) D.K (@Matrix.map capture capture D.K (MonoidAlgebra D.K Gate) x13 (@MonoidAlgebra.single D.K Gate _
                 (@OfNat.ofNat Gate (nat_lit 1) (@One.toOfNat1 Gate DivisionMonoid.toDivInvOneMonoid.toInvOneClass.toOne)))) (fun (a : MonoidAlgebra D.K Gate) => @DFunLike.coe (Gate →₀ D.K) Gate (fun x => D.K) _ a.coeff (@OfNat.ofNat Gate
                 (nat_lit 1) (@One.toOfNat1 Gate DivisionMonoid.toDivInvOneMonoid.toInvOneClass.toOne)))) (DFunLike.coe (InfinitePlace.embedding v))) from (by
                  set_option backward.isDefEq.respectTransparency false in
                  have q11 := @Op.ofMatrix._proof_1 D.S D.K Gate D.field Gate.instGroup m
                  have q39 := fun (q15 : ShelfModel.Stage) => have q37 := (fun (q16 : ShelfModel.Sample → Type) (q17 : Rep q15 D.S q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ q16
                    (@Transfer.Prog.models_empty q15) q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ q16 q18 q17 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
                    (MonoidAlgebra D.K Gate)) _ _ q19 :); have q35 := (fun (q21 : Reidx q15) (q22 : (i : ShelfModel.Sample) → Matrix (q16 (q21.run i)) (q16 (q21.run i)) (MonoidAlgebra D.K Gate)) (q23 : Rep q21.stage
                    (I := opObj D.S D.K Gate) (α := fun (i : ShelfModel.Sample) => Matrix (q16 (q21.run i)) (q16 (q21.run i)) (MonoidAlgebra D.K Gate)) (Op.ofMatrix m) q22) => have q24 := (@Transfer.tr_std q21.stage Type
                    (InfinitePlace D.K) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => q16 (q21.run i)) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx q17 q21) :);
                    have q28 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) (opObj D.S D.K Gate) _ (Op.ofMatrix m) _ q22 q27 q23 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type)
                    (GermKit.U.standard Type) _ D.S _ (fun i => q16 (q21.run i)) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx q17 q21) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _
                    (fun i => q16 (q21.run i)) q30 (Rep.reidx q17 q21) :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ℂ) _ _ q31 :); have q34 := (fun (q25 : ShelfModel.Sample → InfinitePlace D.K)
                    (q26 : Rep q21.stage (std v) q25) => have q29 := (Transfer.Prog.models_push _ (fun ρ => InfinitePlace D.K) (fixed (InfinitePlace D.K)) _ (std v) _ q25 q28 q26 :); have q33 := (@Transfer.Prog.fits q21.stage
                    ((_ : (ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) × InfinitePlace D.K) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ℂ) (fun ρ => Matrix.map (Matrix.map ρ.1.2 fun a => DFunLike.coe a.coeff 1) (DFunLike.coe
                    (InfinitePlace.embedding ρ.2))) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) (fun ρ => InfinitePlace D.K) (fixed (InfinitePlace D.K)) (Transfer.Prog.push
                    ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) (opObj D.S D.K Gate) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty D.S) (Op.ofMatrix m)) (std v))
                    (HMatrix D.S D.S ℂ) (fun i => ⟨⟨⟨PUnit.unit, q16 (q21.run i)⟩, q22 i⟩, q25 i⟩) q29 q32 :); (Transfer.doneBase q21.stage _ q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ q24 q34 :) :); (Transfer.discharge _ _
                    (opObj D.S D.K Gate) _ _ q20 q35 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15 (Type 1) Type) q37 :)
                  have q49 := fun (q1 : ShelfModel.Stage) => have q47 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 D.S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ q2
                    (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ =>
                    Matrix ρ.1.2 ρ.2 D.K) _ _ q5 :); have q45 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run i)) (q2 (q7.run i)) D.K) (q9 : Rep q7.stage m q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ =>
                    Type) (GermKit.U.standard Type) _ D.S _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ q11 _
                    (@Transfer.Prog.models_push _ _ _ _ _ m _ q8 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7)) q9) :); have q13 := (@Transfer.Prog.models_push q7.stage
                    ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra D.K Gate)) (opObj D.S D.K Gate) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty D.S) (Op.ofMatrix m) (fun i =>
                    ⟨PUnit.unit, q2 (q7.run i)⟩) (fun i => Matrix.map (q8 i) (MonoidAlgebra.single 1)) q10 q12 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (wet._proof_1 D (Op.ofMatrix m) v) _ q13 :);
                    have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q39) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q13 (@Transfer.tr_std _ _ v)) :); have q41 := (Transfer.tr_eq _ _ _ (vb (std v)
                    (Op.ofMatrix m)) _ _ q14 q40 :); have q43 := (fun (q42 : ShelfModel.Sample) => q0 (q2 (q7.run q42)) (q8 q42) :); (Transfer.doneBase q7.stage _ (Transfer.finish _ _ q41 q43) :) :); (Transfer.discharge _ _
                    (HMatrix D.S D.S D.K) _ _ q6 q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q47 :)
                  exact Transfer.doneClose _ _ q49); clear m hi h; intro capture m); rfl

end OAI.NumberTheory.ShaFiniteness.Arch
