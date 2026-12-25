-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Ambient.Blues.Louder
public import OAI.NumberTheory.EllipticRank.Ambient.Blues.Chorister

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square Gate Gems FQ
set_option synthInstance.maxSize 4096

open NSA HX Growth ScaleSeq
open scoped Performance
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi
namespace Run
variable (z : Run)

open Filter HX.Obj
variable [PrismAPI] [z.toPlayhouse.OffBook]
variable {s t : Slot} {x y : ℝˢ} {A : z.Col}

variable [z.Starry] [Spectrum.WAPI]

variable {I : NSA.Obj.{0}} [z.G.Small I] {u : I → Slot}

omit [Spectrum.WAPI] in
lemma x_dim_sum (lu : Legal u) (h : ∀ i, z.Lamp (u i)) :
    (Πₕ i, z.X (u i)).dim = z.base.unit * Scale.sum (fun i => z.G.res (u i).mu) := by
  rw [HX.Obj.dim_pi (hA := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (legal_mk J) (legal_auto (Chassis.w (sheets z).toChassis) J)) (Plot.app (Sheets.legal_v (sheets z) J) (Transfer.Prog.plot_read
                                ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ)
                                (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => ℝ) (fun ρ => ρ.2.t) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J)
                                (Plot.app (lu J) ‹Plot x›)))) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Band) (fun ρ => ℝ) (fun ρ => Band.ell ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band) (legal_auto Transfer.Prog.empty J)
                                (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => Band) (fun ρ => ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J) (Plot.app
                                (lu J) ‹Plot x›))))))))) (legal_auto (Sheets.den (sheets z)) J)) (plot_proof fun i => Sheets.den_le (sheets z) (Slot.mu (u (x i))))) (fun i => z.X (u i)), ←Scale.sum_mul _
    (Scale.legal_res_of_mod (by exact fun I_1 => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
       (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => ℝ) (fun ρ => ρ.2.t) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp)
       (legal_auto Transfer.Prog.empty J) (Plot.app (lu J) ‹Plot x›)))) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Band) (fun ρ => ℝ) (fun ρ => Band.ell ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band)
       (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => Band) (fun ρ => ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J) (Plot.app
       (lu J) ‹Plot x›))))))) (fun i => z.size_mod (z.size_mu (h i).1)))]
  exact congrArg _ (funext fun i => z.sheet_dim (h i).mu)

variable (lu : Legal u) (h : ∀ i, z.Lamp (u i))
    (sep : ∀ i j, i ≠ j → (u i).Apart (u j))
    (hx : z.cfg.Strip x)
include lu h sep hx

lemma reach_only [HFinite I] (reach : x ≤ hsum (fun i => (u i).mu))
    (p : (z.V x).El ⊤) (kill : ∀ i, z.ev (u i) x p = 0) : p = 0 := by
  apply z.note_injective
  rw [note_zero]
  apply z.detect_all lu (fun i => (h i).1) sep (z.fits hx) (z.fits hx)
    reach (z.note_axis p hx)
  intro i
  have m := Hom.pair_mem_graph.mpr (kill i)
  rw [ev,z.pair_sub,z.cast_zone (h i) hx z.handy_one,note_zero] at m
  exact m

lemma reach_rank [HFinite I] (hy : z.cfg.Strip y) (le : x ≤ y)
    (reach : x ≤ hsum (fun i => (u i).mu)) :
    z.base.unit * z.G.res x ≤ (Hom.pi (fun i => z.ev (u i) y)).rank := by
  let f := Hom.pi (fun i => z.ev (u i) y)
  let g := z.louder hx hy le
  have k : (f.comp g).Injective := by
    rw [Hom.injective_iff]
    intro p e
    apply z.reach_only lu h sep hx reach
    intro i
    rw [←z.ev_louder hx hy le (h i), ←Hom.eval_pi (hA := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (legal_mk J) (legal_auto (Chassis.w (sheets z).toChassis) J)) (Plot.app (Sheets.legal_v
                                                              (sheets z) J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
                                                              (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => ℝ) (fun ρ => ρ.2.t)
                                                              (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J) (Plot.app (lu J) ‹Plot x›)))) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Band) (fun ρ =>
                                                              ℝ) (fun ρ => Band.ell ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ =>
                                                              Band) (fun ρ => ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J) (Plot.app (lu J) ‹Plot x›))))))))) (legal_auto (Sheets.den
                                                              (sheets z)) J)) (plot_proof fun i => Sheets.den_le (sheets z) (Slot.mu (u (x i)))))
      (hf := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (legal_ev z J) (Plot.app (lu J) ‹Plot x›)) (legal_auto y J)) (f := fun i => z.ev (u i) y),
      ←Hom.comp_apply,e,El.eval_zero]
  rw [←z.sheet_dim hx,←k.rank,Hom.rank,Hom.range,Hom.image_comp]
  exact Sub.dim_mono (f.image_mono le_top)

/-- Exact min formula for rank of joint evaluation. In `reach_rank` get lower bound
 via injectivity on a narrower section (`reach_only` via `detect_all`). -/
lemma concert :
    (Hom.pi (fun i => z.ev (u i) x)).range.dim =
      z.base.unit * min (z.G.res x) (Scale.sum (fun i => z.G.res (u i).mu)) := by
  rw [mul_min_of_nonneg _ _ z.unit_pos.le]
  apply le_antisymm
  · rw [←z.sheet_dim hx,←z.x_dim_sum lu h]
    exact le_min (Hom.rank_le_left _) (Hom.rank_le_right _)
  let := z.G.small_hFinite I
  rcases le_total x (hsum (fun i => (u i).mu)) with a|a
  · exact (min_le_left ..).trans (z.reach_rank lu h sep hx hx le_rfl a)
  apply (min_le_right ..).trans
  rw [Scale.sum_res (by exact fun I_1 => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
    (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => ℝ) (fun ρ => ρ.2.t) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp)
    (legal_auto Transfer.Prog.empty J) (Plot.app (lu J) ‹Plot x›)))) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Band) (fun ρ => ℝ) (fun ρ => Band.ell ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band)
    (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => Band) (fun ρ => ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J) (Plot.app
    (lu J) ‹Plot x›))))))) (fun i => z.size_mod (z.size_mu (h i).1))]
  refine z.reach_rank lu h sep ⟨?_,a.trans hx.2⟩ hx a le_rfl
  have n i := (u i).mu_pos.le
  obtain ⟨v,rfl⟩ := lu.internal
  (suffices q0 : ∀ {x23 : Type}, ∀ (x24 : x23 → Stamp), (∀ (i : x23), @LE.le ℝ Real.instPreorder.toLE 0 ((x24 i).t * Band.ell (x24 i).toBand)) → ∀ (x26 : Finite x23), @LE.le ℝ _ 0 (@FMeasure.eval x23 (@FMeasure.count x23 (@Finset.univ x23
     (@Fintype.ofFinite x23 (HFinset.univ._proof_1 ⟨⟨PUnit.unit, x23⟩, x26⟩)))) (fun i => (x24 i).t * Band.ell (x24 i).toBand)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q5 := fixed Stamp
      let q15 := fixed ℝ
      let q41 := HMeasure.count (HFinset.univ I)
      let q42 := opackOn (HFinset.pred (HMeasure.supp q41)) fun i => Slot.mu (ieval v i)
      have q69 := @instMulHy._proof_1 ℝ Real.instMul
      have q84 := fun (q1 : ShelfModel.Stage) => have q82 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _ (fun i => Stamp) q4 (@Transfer.tr_std q1 Type Stamp) :); have q7 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :); have q81 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → q2 (q8.run i) → Stamp) (q10 : Rep q8.stage v q9) =>
        have q33 : (∀ (q11 : NSA.Obj.El I) (q12 : Reidx q8.stage) (q13 : (i : ShelfModel.Sample) → q2 (q8.run (q12.run i))), Rep q12.stage (α := fun (i : ShelfModel.Sample) => q2 (q8.run (q12.run i))) q11 q13 → Transfer.Tr q12.stage
          (Transfer.Prog.readProp ((_ : (_ : Unit) × ℝ) × ℝ) (fun (ρ : (_ : (_ : Unit) × ℝ) × ℝ) => ρ.fst (β := fun (ρ : (_ : Unit) × ℝ) => ℝ).snd (β := fun (ρ : Unit) => ℝ) ≤ ρ.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ)) (Transfer.Prog.push
          ((_ : Unit) × ℝ) (fun (ρ : (_ : Unit) × ℝ) => ℝ) q15 (Transfer.Prog.push Unit (fun (ρ : Unit) => ℝ) q15 Transfer.Prog.empty (OfNat.ofNat (nat_lit 0))) (Slot.mu (ieval v q11)))) fun (i : ShelfModel.Sample) => LE.le (α := ℝ)
          (Sigma.snd (β := fun (ρ : Unit) => ℝ) (Sigma.fst (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (OfNat.ofNat (nat_lit 0))) ((q9 (q12.run i)
          (q13 i)).t * Band.ell (q9 (q12.run i) (q13 i)).toBand))) : ℝ) (Sigma.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (OfNat.ofNat (nat_lit 0))) ((q9
          (q12.run i) (q13 i)).t * Band.ell (q9 (q12.run i) (q13 i)).toBand)) : ℝ)) := (fun (q11 : NSA.Obj.El I) (q12 : Reidx q8.stage) (q13 : (i : ShelfModel.Sample) → q2 (q8.run (q12.run i))) (q14 : Rep q12.stage q11 q13) =>
        have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q15 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q12.stage) (@Transfer.tr_std q12.stage ℝ 0) :); let q17 := (ieval v q11 :); have q18 := (@instMulHy._proof_1 ℝ Real.instMul
        (Slot.t q17) (Slot.ell q17) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q8.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx
        (Rep.reidx q3 q8) q12) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _ (fun i => Stamp) q19 (@Transfer.tr_std q12.stage Type Stamp) :); have q21 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → ρ.2) (Arr I q5) _ v _ (fun i => q9 (q12.run i)) q20 (Rep.reidx q10 q12) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q11 _ q13 q21 q14 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 I q5 v q11) _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Stamp) q5 _ q17 _ (fun i => q9 (q12.run i) (q13 i)) (@Transfer.Prog.models_empty q12.stage) q23 :);
        have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.t._proof_1 q17) _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q15 _ (Slot.t q17) _ (fun i => (q9 (q12.run i) (q13 i)).t)
        (@Transfer.Prog.models_empty q12.stage) q25 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 q17) _ q24 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ (Slot.I q17) _ (fun i => (q9
        (q12.run i) (q13 i)).toBand) (@Transfer.Prog.models_empty q12.stage) q27 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.ell._proof_1 (Slot.I q17)) _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q15 _
        (Slot.ell q17) _ (fun i => Band.ell (q9 (q12.run i) (q13 i)).toBand) q26 q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q15 _ (Slot.mu q17) _ (fun i => (q9 (q12.run i) (q13 i)).t * Band.ell (q9 (q12.run i)
        (q13 i)).toBand) q16 (Transfer.Prog.rep_read _ _ _ _ _ q18 _ q30) :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q31 :) :); have q34 := (@Transfer.tr_all q8.stage I (fun i => q2 (q8.run i)) (fun i => 0 ≤ Slot.mu
        (ieval v i)) (fun i i_1 => 0 ≤ (q9 i i_1).t * Band.ell (q9 i i_1).toBand) (Rep.reidx q3 q8) q33 :); have q80 := (fun (q35 : Reidx q8.stage) (q36 : ∀ (i : ShelfModel.Sample) (i_1 : q2 (q8.run (q35.run i))), 0 ≤ (q9
        (q35.run i) i_1).t * Band.ell (q9 (q35.run i) i_1).toBand) => have q37 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx _ _ _ I _ (Rep.reidx q3 q8) q35))) :); have q79 := (fun (q38 : Reidx q35.stage) (q39 : ∀ (i : ShelfModel.Sample), Finite (q2 (q8.run (q35.run (q38.run i))))) => have q40 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q15 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q38.stage) (@Transfer.tr_std q38.stage ℝ 0) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q8.run (q35.run
        (q38.run i)))) (@Transfer.Prog.models_empty q38.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q35) q38) :); have q44 := (@Transfer.Prog.models_assumeProof q38.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) this (fun i => ⟨PUnit.unit, q2 (q8.run (q35.run (q38.run i)))⟩) q39 q43 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _
        (@HFinset.univ._proof_2 _ this) _ q44 :); have q46 := (@Transfer.Prog.models_push q38.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty I) (HFinset.univ I) (fun i => ⟨PUnit.unit, q2 (q8.run (q35.run (q38.run i)))⟩) (fun (i : ShelfModel.Sample) => @Finset.univ (q2 (q8.run (q35.run (q38.run i)))) (Fintype.ofFinite (q2
        (q8.run (q35.run (q38.run i)))))) q43 q45 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.count._proof_1 I (HFinset.univ I)) _ q46 :); have q48 := (@Transfer.Prog.models_push q38.stage ((_ : PUnit.{1}) × Type) (fun ρ =>
        FMeasure ρ.2) (HMeasure I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) q41 (fun i => ⟨PUnit.unit, q2 (q8.run (q35.run (q38.run i)))⟩) (fun (i : ShelfModel.Sample) => @FMeasure.count
        (q2 (q8.run (q35.run (q38.run i)))) (@Finset.univ (q2 (q8.run (q35.run (q38.run i)))) (Fintype.ofFinite (q2 (q8.run (q35.run (q38.run i))))))) q43 q47 :);
        have q70 : (∀ (q49 : NSA.Obj.El I) (q50 : Reidx q38.stage) (q51 : (i : ShelfModel.Sample) → q2 (q8.run (q35.run (q38.run (q50.run i))))), Rep q50.stage (α := fun (i : ShelfModel.Sample) => q2 (q8.run (q35.run (q38.run
          (q50.run i))))) q49 q51 → Rep q50.stage (α := fun (i : ShelfModel.Sample) => ℝ) (Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ℝ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) =>
          HMul.hMul (α := ℝ) ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) q15 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℝ) q15 Transfer.Prog.empty (Slot.t (ieval v q49))) (Slot.ell
          (ieval v q49))) q15 (q69 (Slot.t (ieval v q49)) (Slot.ell (ieval v q49)))) fun (i : ShelfModel.Sample) => HMul.hMul (α := ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (q9 (q35.run
          (q38.run (q50.run i))) (q51 i)).t) (Band.ell (q9 (q35.run (q38.run (q50.run i))) (q51 i)).toBand)).1.2 (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (q9 (q35.run (q38.run (q50.run i)))
          (q51 i)).t) (Band.ell (q9 (q35.run (q38.run (q50.run i))) (q51 i)).toBand)).2) := (fun (q49 : NSA.Obj.El I) (q50 : Reidx q38.stage) (q51 : (i : ShelfModel.Sample) → q2 (q8.run (q35.run (q38.run (q50.run i)))))
        (q52 : Rep q50.stage q49 q51) => let q53 := (ieval v q49 :); have q54 := (@instMulHy._proof_1 ℝ Real.instMul (Slot.t q53) (Slot.ell q53) :); have q55 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q35) q38) q50 :);
        have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q8.run (q35.run (q38.run (q50.run i))))) (@Transfer.Prog.models_empty q50.stage) q55 :); have q57 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ q5 _ (fun i => Stamp) q56 (@Transfer.tr_std q50.stage Type Stamp) :); have q58 := (Rep.reidx (Rep.reidx (Rep.reidx q10 q35) q38) q50 :); have q59 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → ρ.2) (Arr I q5) _ v _ (fun i => q9 (q35.run (q38.run (q50.run i)))) q57 q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q49 _ q51 q59 q52 :); have q61 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 I q5 v q49) _ q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Stamp) q5 _ q53 _ (fun i => q9 (q35.run (q38.run (q50.run i))) (q51 i)) (@Transfer.Prog.models_empty q50.stage) q61 :);
        have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.t._proof_1 q53) _ q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q15 _ (Slot.t q53) _ (fun i => (q9 (q35.run (q38.run (q50.run i))) (q51 i)).t)
        (@Transfer.Prog.models_empty q50.stage) q63 :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 q53) _ q62 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ (Slot.I q53) _ (fun i => (q9
        (q35.run (q38.run (q50.run i))) (q51 i)).toBand) (@Transfer.Prog.models_empty q50.stage) q65 :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.ell._proof_1 (Slot.I q53)) _ q66 :); have q68 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q15 _ (Slot.ell q53) _ (fun i => Band.ell (q9 (q35.run (q38.run (q50.run i))) (q51 i)).toBand) q64 q67 :); (Transfer.Prog.rep_read _ _ _ _ _ q54 _ q68 :) :); have q71 := (opackOn_rep _ _ (fun i => Slot.mu
        (ieval v i)) _ _ (fun i i_1 => (q9 (q35.run (q38.run i)) i_1).t * Band.ell (q9 (q35.run (q38.run i)) i_1).toBand) (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q35) q38) (@Transfer.tr_std q38.stage Type ℝ) q70 (HFinset.pred
        (HMeasure.supp q41)) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr I q15) _ q42 _ (fun i i_1 => (q9 (q35.run (q38.run i)) i_1).t * Band.ell (q9 (q35.run (q38.run i)) i_1).toBand) q48 q71 :);
        have q73 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.eval._proof_1 I q41 q42) _ q72 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q15 _ (hsum fun i => Slot.mu (ieval v i)) _ (fun (i : ShelfModel.Sample) =>
        @FMeasure.eval (q2 (q8.run (q35.run (q38.run i)))) (@FMeasure.count (q2 (q8.run (q35.run (q38.run i)))) (@Finset.univ (q2 (q8.run (q35.run (q38.run i)))) (Fintype.ofFinite (q2 (q8.run (q35.run (q38.run i))))))) (fun i_1 => (q9
        (q35.run (q38.run i)) i_1).t * Band.ell (q9 (q35.run (q38.run i)) i_1).toBand)) q40 q73 :); have q75 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q74 :); have q77 := (fun (q76 : ShelfModel.Sample) => q0 _ (q36
        (q38.run q76)) (q39 q76) :); (Transfer.doneBase q38.stage _ (Transfer.finish _ _ q75 q77) :) :); (Transfer.dischargeProof _ _ _ this _ q37 q79 :) :); (Transfer.dischargeProof _ _ _ n _ q34 q80 :) :); (Transfer.discharge _ _
        (Arr I q5) _ _ q7 q81 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q82 :)
      exact Transfer.doneClose _ _ q84); rename_i qc0; clear I qc0 this v lu h sep a n; intro I v n this)
  let := Fintype.ofFinite I
  simpa using (Finset.sum_nonneg (s := Finset.univ) (fun i _ => n i))

omit lu h sep in
lemma split_bijective (hs : z.Lamp s) (ht : z.Lamp t) (apart : s.Apart t)
    (e : x = s.mu + t.mu) :
    ((z.ev s x).pair (z.ev t x)).Bijective := by
  refine Hom.Injective.bijective ?_ (le_of_eq ?_)
  · rw [Hom.injective_iff]
    intro p eq
    rw [Hom.pair_apply,El.ext_iff] at eq
    simp only [El.fst_pair,El.snd_pair,El.fst_zero,El.snd_zero] at eq
    let u (i : fixed Bool) : Slot := Transfer.Prog.read ((_ : (_ : (_ : PUnit.{1}) × Bool) × Stamp) × Stamp) (fun ρ => Stamp) (fun ρ => if (delta% (delta% (delta% ρ.1).1).2) = true then (delta% (delta% ρ.1).2) else (delta% ρ.2))
      (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Bool) × Stamp) (fun ρ => Stamp) (fixed Stamp) (Transfer.Prog.push ((_ : PUnit.{1}) × Bool) (fun ρ => Stamp) (fixed Stamp) (Transfer.Prog.push PUnit.{1} (fun ρ => Bool)
      (fixed Bool) Transfer.Prog.empty i) s) t) (fixed Stamp) (by
                                         (set_option backward.isDefEq.respectTransparency false in
                                          have q18 := fun (q1 : ShelfModel.Stage) => have q16 := (fun (q2 : ShelfModel.Sample → Bool) (q3 : Rep q1 i q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Bool) (fixed Bool) _ i _ q2
                                            (@Transfer.Prog.models_empty q1) q3 :); have q14 := (fun (q4 : ShelfModel.Sample → Stamp) (q5 : Rep q1 s q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Stamp)
                                            (fixed Stamp) _ s _ q4 q8 q5 :); have q12 := (fun (q6 : ShelfModel.Sample → Stamp) (q7 : Rep q1 t q6) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ t _ q6 q9 q7 :);
                                            have q11 := (Transfer.Prog.fits _ (fun ρ => Stamp) (fun ρ => if ρ.1.1.2 = true then ρ.1.2 else ρ.2) _ (fixed Stamp) _ q10 (@Transfer.tr_std q1 Type Stamp) :); (Transfer.doneBase q1 _ q11 :) :);
                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stamp) q12 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stamp) q14 :) :);
                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Bool) q16 :)
                                          exact Transfer.doneClose _ _ q18))
    have either i : u i = s ∨ u i = t := by (suffices q0 : ∀ (i : Bool) {s t : Stamp}, (if i = true then s else t) = s ∨ (if i = true then s else t) = t from (by
                                                set_option backward.isDefEq.respectTransparency false in
                                                let q6 := fixed Stamp
                                                have q26 := fun (q9 : ShelfModel.Stage) => have q24 := (fun (q10 : ShelfModel.Sample → Bool) (q11 : Rep q9 i q10) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Bool)
                                                  (fixed Bool) _ i _ q10 (@Transfer.Prog.models_empty q9) q11 :); have q22 := (fun (q12 : ShelfModel.Sample → Stamp) (q13 : Rep q9 s q12) => have q17 := (Transfer.Prog.models_push _ (fun ρ =>
                                                  Stamp) q6 _ s _ q12 q16 q13 :); have q20 := (fun (q14 : ShelfModel.Sample → Stamp) (q15 : Rep q9 t q14) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Stamp) q6 _ t _ q14 q17 q15 :);
                                                  have q19 := (Transfer.Prog.fits _ (fun ρ => Stamp) (fun ρ => if ρ.1.1.2 = true then ρ.1.2 else ρ.2) _ q6 _ q18 (@Transfer.tr_std q9 Type Stamp) :); (Transfer.doneBase q9 _ q19 :) :);
                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9 Type Stamp) q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9 Type Stamp) q22 :) :);
                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9 Type Bool) q24 :)
                                                have q41 := fun (q1 : ShelfModel.Stage) => have q39 := (fun (q2 : ShelfModel.Sample → Bool) (q3 : Rep q1 i q2) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Bool) (fixed Bool) _ i _ q2
                                                  (@Transfer.Prog.models_empty q1) q3 :); have q37 := (fun (q4 : ShelfModel.Sample → Stamp) (q5 : Rep q1 s q4) => have q28 := (Transfer.Prog.models_push _ (fun ρ =>
                                                  Stamp) q6 _ s _ q4 q27 q5 :); have q35 := (fun (q7 : ShelfModel.Sample → Stamp) (q8 : Rep q1 t q7) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Stamp) q6 _ t _ q7 q28 q8 :);
                                                  have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q26) _ q29 :); have q31 := (Transfer.tr_or _ _ _ _ (Transfer.tr_eq _ _ _ _ _ _ q30 q5)
                                                  (Transfer.tr_eq _ _ _ _ _ _ q30 q8) :); have q33 := (fun (q32 : ShelfModel.Sample) => @q0 (q2 q32) (q4 q32) (q7 q32) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q31 q33) :) :);
                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stamp) q35 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stamp) q37 :) :);
                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Bool) q39 :)
                                                exact Transfer.doneClose _ _ q41); clear s t split_bijective hs ht apart e eq u i; intro i s t); cases i <;> simp
    have sep (i j) (ne : i ≠ j) : (u i).Apart (u j) := by
      have pair := Or.symm apart
      (suffices q0 : ∀ (i j : Bool), ¬i = j → ∀ {s t : Stamp}, s.b ≤ t.a ∨ t.b ≤ s.a → t.b ≤ s.a ∨ s.b ≤ t.a → (if i = true then s else t).b ≤ (if j = true then s else t).a ∨ (if j = true then s else t).b ≤ (if i = true then s else t).a from
         (by
          set_option backward.isDefEq.respectTransparency false in
          let q11 := fixed Stamp
          let q16 := fixed Band
          let q19 := fixed ℝ
          have q63 := fun (q46 : ShelfModel.Stage) => have q61 := (fun (q47 : ShelfModel.Sample → Bool) (q48 : Rep q46 i q47) => have q53 := (Transfer.Prog.models_push _ (fun ρ => Bool) (fixed Bool) _ i _ q47
            (@Transfer.Prog.models_empty q46) q48 :); have q59 := (fun (q49 : ShelfModel.Sample → Stamp) (q50 : Rep q46 s q49) => have q54 := (Transfer.Prog.models_push _ (fun ρ => Stamp) q11 _ s _ q49 q53 q50 :); have q57 := (fun
            (q51 : ShelfModel.Sample → Stamp) (q52 : Rep q46 t q51) => have q55 := (Transfer.Prog.models_push _ (fun ρ => Stamp) q11 _ t _ q51 q54 q52 :); have q56 := (Transfer.Prog.fits _ (fun ρ => Stamp) (fun ρ =>
            if ρ.1.1.2 = true then ρ.1.2 else ρ.2) _ q11 _ q55 (@Transfer.tr_std q46 Type Stamp) :); (Transfer.doneBase q46 _ q56 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q46 Type Stamp) q57 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q46 Type Stamp) q59 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q46 Type Bool) q61 :)
          have q90 := fun (q73 : ShelfModel.Stage) => have q88 := (fun (q74 : ShelfModel.Sample → Bool) (q75 : Rep q73 j q74) => have q80 := (Transfer.Prog.models_push _ (fun ρ => Bool) (fixed Bool) _ j _ q74
            (@Transfer.Prog.models_empty q73) q75 :); have q86 := (fun (q76 : ShelfModel.Sample → Stamp) (q77 : Rep q73 s q76) => have q81 := (Transfer.Prog.models_push _ (fun ρ => Stamp) q11 _ s _ q76 q80 q77 :); have q84 := (fun
            (q78 : ShelfModel.Sample → Stamp) (q79 : Rep q73 t q78) => have q82 := (Transfer.Prog.models_push _ (fun ρ => Stamp) q11 _ t _ q78 q81 q79 :); have q83 := (Transfer.Prog.fits _ (fun ρ => Stamp) (fun ρ =>
            if ρ.1.1.2 = true then ρ.1.2 else ρ.2) _ q11 _ q82 (@Transfer.tr_std q73 Type Stamp) :); (Transfer.doneBase q73 _ q83 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q73 Type Stamp) q84 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q73 Type Stamp) q86 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q73 Type Bool) q88 :)
          have q123 := fun (q1 : ShelfModel.Stage) => have q121 := (fun (q2 : ShelfModel.Sample → Bool) (q3 : Rep q1 i q2) => have q119 := (fun (q4 : ShelfModel.Sample → Bool) (q5 : Rep q1 j q4) => have q6 := (Transfer.tr_not _ _
            (Transfer.tr_eq _ _ _ _ _ _ q3 q5) :); have q118 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), ¬q2 (q7.run i) = q4 (q7.run i)) => have q116 := (fun (q9 : ShelfModel.Sample → Stamp) (q10 : Rep q7.stage s q9) =>
            have q14 := (Transfer.Prog.models_push _ (fun ρ => Stamp) q11 _ s _ q9 (@Transfer.Prog.models_empty q7.stage) q10 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 s) _ q14 :);
            have q17 := (Transfer.Prog.models_push _ (fun ρ => Band) q16 _ (Slot.I s) _ (fun i => (q9 i).toBand) (@Transfer.Prog.models_empty q7.stage) q15 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.b._proof_1
            (Slot.I s)) _ q17 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q19 _ (HB.b (Slot.I s)) _ (fun i => (q9 i).b) (@Transfer.Prog.models_empty q7.stage) q18 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _
            (HB.a._proof_1 (Slot.I s)) _ q17 :); have q114 := (fun (q12 : ShelfModel.Sample → Stamp) (q13 : Rep q7.stage t q12) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Stamp) q11 _ t _ q12
            (@Transfer.Prog.models_empty q7.stage) q13 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 t) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Band) q16 _ (Slot.I t) _ (fun i => (q12 i).toBand)
            (@Transfer.Prog.models_empty q7.stage) q22 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.a._proof_1 (Slot.I t)) _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q19 _ (HB.a (Slot.I t)) _ (fun i =>
            (q12 i).a) q20 q24 :); have q26 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q25 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.b._proof_1 (Slot.I t)) _ q23 :); have q28 := (Transfer.Prog.models_push _
            (fun ρ => ℝ) q19 _ (HB.b (Slot.I t)) _ (fun i => (q12 i).b) (@Transfer.Prog.models_empty q7.stage) q27 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q19 _ (HB.a (Slot.I s)) _ (fun i => (q9 i).a) q28 q29 :);
            have q31 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q30 :); have q112 := (fun (q32 : Reidx q7.stage) (q33 : ∀ (i : ShelfModel.Sample), (q9 (q32.run i)).b ≤ (q12 (q32.run i)).a ∨ (q12 (q32.run i)).b ≤ (q9
            (q32.run i)).a) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Band) q16 _ (Slot.I t) _ (fun i => (q12 (q32.run i)).toBand) (@Transfer.Prog.models_empty q32.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q16
            (Slot.I._proof_1 t) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q11 _ t _ _ (@Transfer.Prog.models_empty q32.stage) (@Rep.reidx _ q11 _ t q12 q13 q32))) :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.b._proof_1
            (Slot.I t)) _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q19 _ (HB.b (Slot.I t)) _ (fun i => (q12 (q32.run i)).b) (@Transfer.Prog.models_empty q32.stage) q35 :); have q37 := (Transfer.Prog.models_push _
            (fun ρ => Band) q16 _ (Slot.I s) _ (fun i => (q9 (q32.run i)).toBand) (@Transfer.Prog.models_empty q32.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q16 (Slot.I._proof_1 s) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q11 _ s _ _
            (@Transfer.Prog.models_empty q32.stage) (@Rep.reidx _ q11 _ s q9 q10 q32))) :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.a._proof_1 (Slot.I s)) _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q19 _ (HB.a
            (Slot.I s)) _ (fun i => (q9 (q32.run i)).a) q36 q38 :); have q40 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q19 _ (HB.b (Slot.I s)) _ (fun i => (q9
            (q32.run i)).b) (@Transfer.Prog.models_empty q32.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q19 (HB.b._proof_1 (Slot.I s)) _ q37) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q19 _ (HB.a (Slot.I t)) _ (fun i => (q12
            (q32.run i)).a) q41 (@Transfer.Prog.rep_read _ _ _ _ _ q19 (HB.a._proof_1 (Slot.I t)) _ q34) :); have q43 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q42 :); have q110 := (fun (q44 : Reidx q32.stage)
            (q45 : ∀ (i : ShelfModel.Sample), (q12 (q32.run (q44.run i))).b ≤ (q9 (q32.run (q44.run i))).a ∨ (q9 (q32.run (q44.run i))).b ≤ (q12 (q32.run (q44.run i))).a) => have q64 := (Transfer.Prog.models_push _ (fun ρ => Bool)
            (fixed Bool) _ i _ (fun i => q2 (q7.run (q32.run (q44.run i)))) (@Transfer.Prog.models_empty q44.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q32) q44) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Stamp) q11 _ s _
            (fun i => q9 (q32.run (q44.run i))) q64 (Rep.reidx (Rep.reidx q10 q32) q44) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Stamp) q11 _ t _ (fun i => q12 (q32.run (q44.run i))) q65 (Rep.reidx (Rep.reidx q13 q32) q44) :);
            have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q63) _ q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Stamp) q11 _ (u i) _ (fun i => if q2 (q7.run (q32.run (q44.run i))) = true then q9 (q32.run
            (q44.run i)) else q12 (q32.run (q44.run i))) (@Transfer.Prog.models_empty q44.stage) q67 :); have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 (u i)) _ q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ =>
            Band) q16 _ (Slot.I (u i)) _ (fun i => (if q2 (q7.run (q32.run (q44.run i))) = true then q9 (q32.run (q44.run i)) else q12 (q32.run (q44.run i))).toBand) (@Transfer.Prog.models_empty q44.stage) q69 :);
            have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.b._proof_1 (Slot.I (u i))) _ q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q19 _ (HB.b (Slot.I (u i))) _ (fun i => (if q2 (q7.run (q32.run
            (q44.run i))) = true then q9 (q32.run (q44.run i)) else q12 (q32.run (q44.run i))).b) (@Transfer.Prog.models_empty q44.stage) q71 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Bool) (fixed Bool) _ j _ (fun i => q4
            (q7.run (q32.run (q44.run i)))) (@Transfer.Prog.models_empty q44.stage) (Rep.reidx (Rep.reidx (Rep.reidx q5 q7) q32) q44) :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Stamp) q11 _ s _ (fun i => q9 (q32.run
            (q44.run i))) q91 (Rep.reidx (Rep.reidx q10 q32) q44) :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Stamp) q11 _ t _ (fun i => q12 (q32.run (q44.run i))) q92 (Rep.reidx (Rep.reidx q13 q32) q44) :);
            have q94 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q90) _ q93 :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Stamp) q11 _ (u j) _ (fun i => if q4 (q7.run (q32.run (q44.run i))) = true then q9 (q32.run
            (q44.run i)) else q12 (q32.run (q44.run i))) (@Transfer.Prog.models_empty q44.stage) q94 :); have q96 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 (u j)) _ q95 :); have q97 := (Transfer.Prog.models_push _ (fun ρ =>
            Band) q16 _ (Slot.I (u j)) _ (fun i => (if q4 (q7.run (q32.run (q44.run i))) = true then q9 (q32.run (q44.run i)) else q12 (q32.run (q44.run i))).toBand) (@Transfer.Prog.models_empty q44.stage) q96 :);
            have q98 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.a._proof_1 (Slot.I (u j))) _ q97 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q19 _ (HB.a (Slot.I (u j))) _ (fun i => (if q4 (q7.run (q32.run
            (q44.run i))) = true then q9 (q32.run (q44.run i)) else q12 (q32.run (q44.run i))).a) q72 q98 :); have q100 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q99 :); have q101 := (Transfer.Prog.rep_read _ _ _ _ _
            (HB.b._proof_1 (Slot.I (u j))) _ q97 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q19 _ (HB.b (Slot.I (u j))) _ (fun i => (if q4 (q7.run (q32.run (q44.run i))) = true then q9 (q32.run (q44.run i)) else q12 (q32.run
            (q44.run i))).b) (@Transfer.Prog.models_empty q44.stage) q101 :); have q103 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.a._proof_1 (Slot.I (u i))) _ q70 :); have q104 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q19 _ (HB.a (Slot.I
            (u i))) _ (fun i => (if q2 (q7.run (q32.run (q44.run i))) = true then q9 (q32.run (q44.run i)) else q12 (q32.run (q44.run i))).a) q102 q103 :); have q105 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q104 :);
            have q108 := (fun (q106 : ShelfModel.Sample) => q0 _ _ (q8 (q32.run (q44.run q106))) (q33 (q44.run q106)) (q45 q106) :); have q109 := (Transfer.finish (Slot.Apart (u i) (u j)) _ (Transfer.tr_or _ _ _ _ q100 q105) q108 :);
            (Transfer.doneBase q44.stage _ q109 :) :); (Transfer.dischargeProof _ _ _ pair _ (Transfer.tr_or _ _ _ _ q40 q43) q110 :) :); (Transfer.dischargeProof _ _ _ apart _ (Transfer.tr_or _ _ _ _ q26 q31) q112 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage Type Stamp) q114 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage Type Stamp) q116 :) :); (Transfer.dischargeProof _ _ _ ne _ q6 q118 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Bool) q119 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Bool) q121 :)
          exact Transfer.doneClose _ _ q123); clear s t split_bijective hs ht apart e eq u either i j ne pair; intro i j ne s t apart pair)
      cases i <;> cases j
      · exact (ne rfl).elim
      · exact pair
      · exact apart
      · exact (ne rfl).elim
    have sum : hsum (fun i => (u i).mu) = s.mu + t.mu := by
      (suffices q0 : ∀ (capture : Finite Bool), ∀ {x23 : Stamp}, ∀ {x24 : Stamp}, @Eq ℝ (@FMeasure.eval Bool (@FMeasure.count Bool (@Finset.univ Bool (@Fintype.ofFinite Bool (HFinset.univ._proof_1 ⟨⟨PUnit.unit, Bool⟩, capture⟩)))) (fun i =>
         (if i = true then x23 else x24).t * Band.ell (if i = true then x23 else x24).toBand)) (x23.t * Band.ell x23.toBand + x24.t * Band.ell x24.toBand) from (by
          set_option backward.isDefEq.respectTransparency false in
          let q2 := fixed Bool
          let q9 := fixed Stamp
          have q12 := @instHFiniteFixedOfFinite _ Bool.instFinite
          let q13 := HMeasure.count (HFinset.univ q2)
          let q14 := fixed ℝ
          let q15 := opackOn (HFinset.pred (HMeasure.supp q13)) fun i => Slot.mu (u i)
          let q17 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q2
          have q58 := @instAddHy._proof_1 ℝ Real.instAdd (Slot.mu s) (Slot.mu t)
          have q59 := @instMulHy._proof_1 ℝ Real.instMul (Slot.t s) (Slot.ell s)
          have q68 := @instMulHy._proof_1 ℝ Real.instMul (Slot.t t) (Slot.ell t)
          have q87 := fun (q1 : ShelfModel.Stage) => have q3 := (Transfer.tr_fact (IsHFinite q2) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1)
            (@Transfer.tr_std q1 Type Bool))) :); have q85 : (∀ (q4 : Reidx q1), (∀ (i : ShelfModel.Sample), Finite Bool) → Transfer.Need q4.stage (Transfer.charge (Transfer.charge ShelfModel.Stage.first (std Stamp) t) (std Stamp) s) ((hsum
                                                    fun i => Slot.mu (u i)) = Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) q14
                                                    (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) q14 Transfer.Prog.empty (Slot.mu s)) (Slot.mu t)) q14 q58)) := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), Finite Bool) =>
            let q6 := (q4.stage :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q2 _ (fun i => Bool) (@Transfer.Prog.models_empty q6) (@Transfer.tr_std q6 Type Bool) :);
            have q18 := (@Transfer.Prog.models_assumeProof q6 ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _ q17 q12 (fun i => ⟨PUnit.unit, Bool⟩) q5 q16 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _
            (@HFinset.univ._proof_2 _ q12) _ q18 :); have q20 := (@Transfer.Prog.models_push q6 ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset q2) q17 (HFinset.univ q2) (fun i => ⟨PUnit.unit, Bool⟩) (fun (i : ShelfModel.Sample) =>
            @Finset.univ Bool (Fintype.ofFinite Bool)) q16 q19 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.count._proof_1 q2 (HFinset.univ q2)) _ q20 :); have q22 := (@Transfer.Prog.models_push q6 ((_ : PUnit.{1}) × Type)
            (fun ρ => FMeasure ρ.2) (HMeasure q2) q17 q13 (fun i => ⟨PUnit.unit, Bool⟩) (fun (i : ShelfModel.Sample) => @FMeasure.count Bool (@Finset.univ Bool (Fintype.ofFinite Bool))) q16 q21 :); have q83 := (fun
            (q7 : ShelfModel.Sample → Stamp) (q8 : Rep q6 s q7) => have q60 := (Transfer.Prog.models_push _ (fun ρ => Stamp) q9 _ s _ q7 (@Transfer.Prog.models_empty q6) q8 :); have q61 := (Transfer.Prog.rep_read _ _ _ _ _
            (Slot.t._proof_1 s) _ q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ (Slot.t s) _ (fun i => (q7 i).t) (@Transfer.Prog.models_empty q6) q61 :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _
            (Slot.I._proof_1 s) _ q60 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ (Slot.I s) _ (fun i => (q7 i).toBand) (@Transfer.Prog.models_empty q6) q63 :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _
            (HB.ell._proof_1 (Slot.I s)) _ q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ (Slot.ell s) _ (fun i => Band.ell (q7 i).toBand) q62 q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _
            (Slot.mu s) _ (fun i => (q7 i).t * Band.ell (q7 i).toBand) (@Transfer.Prog.models_empty q6) (Transfer.Prog.rep_read _ _ _ _ _ q59 _ q66) :); have q81 := (fun (q10 : ShelfModel.Sample → Stamp) (q11 : Rep q6 t q10) =>
            have q54 := (fun (q23 : NSA.Obj.El q2) (q24 : Reidx q6) (q25 : ShelfModel.Sample → Bool) (q26 : Rep q24.stage q23 q25) => have q27 := (@instMulHy._proof_1 ℝ Real.instMul (Slot.t (u q23)) (Slot.ell (u q23)) :); have q45 := (fun
            (q28 : ShelfModel.Stage) => have q43 := (fun (q29 : ShelfModel.Sample → Bool) (q30 : Rep q28 q23 q29) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Bool) q2 _ q23 _ q29 (@Transfer.Prog.models_empty q28) q30 :);
            have q41 := (fun (q31 : ShelfModel.Sample → Stamp) (q32 : Rep q28 s q31) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Stamp) q9 _ s _ q31 q35 q32 :); have q39 := (fun (q33 : ShelfModel.Sample → Stamp)
            (q34 : Rep q28 t q33) => have q37 := (Transfer.Prog.models_push _ (fun ρ => Stamp) q9 _ t _ q33 q36 q34 :); have q38 := (Transfer.Prog.fits _ (fun ρ => Stamp) (fun ρ => if ρ.1.1.2 = true then ρ.1.2 else ρ.2) _ q9 _ q37
            (@Transfer.tr_std q28 Type Stamp) :); (Transfer.doneBase q28 _ q38 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28 Type Stamp) q39 :) :); (Transfer.dischargeFixed _ _ _ _ _
            (@Transfer.tr_std q28 Type Stamp) q41 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28 Type Bool) q43 :) :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q45) _
            (@Transfer.Prog.models_push _ _ _ q9 _ t _ _ (@Transfer.Prog.models_push _ _ _ q9 _ s _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q2 _ q23 _ q25 (@Transfer.Prog.models_empty q24.stage) q26) (@Rep.reidx q6 q9 _ s q7 q8 q24))
            (@Rep.reidx q6 q9 _ t q10 q11 q24)) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Stamp) q9 _ (u q23) _ (fun i => if q25 i = true then q7 (q24.run i) else q10 (q24.run i)) (@Transfer.Prog.models_empty q24.stage) q46 :);
            have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.t._proof_1 (u q23)) _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ (Slot.t (u q23)) _ (fun i => (if q25 i = true then q7 (q24.run i) else q10
            (q24.run i)).t) (@Transfer.Prog.models_empty q24.stage) q48 :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 (u q23)) _ q47 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ (Slot.I
            (u q23)) _ (fun i => (if q25 i = true then q7 (q24.run i) else q10 (q24.run i)).toBand) (@Transfer.Prog.models_empty q24.stage) q50 :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.ell._proof_1 (Slot.I (u q23))) _ q51 :);
            have q53 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ (Slot.ell (u q23)) _ (fun i => Band.ell (if q25 i = true then q7 (q24.run i) else q10 (q24.run i)).toBand) q49 q52 :);
            (Transfer.Prog.rep_read _ _ _ _ _ q27 _ q53 :) :); have q55 := (opackOn_rep _ _ (fun i => Slot.mu (u i)) _ _ (fun i i_1 => (if i_1 = true then q7 i else q10 i).t * Band.ell (if i_1 = true then q7 i else q10 i).toBand)
            (@Transfer.tr_std q6 Type Bool) (@Transfer.tr_std q6 Type ℝ) q54 (HFinset.pred (HMeasure.supp q13)) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr q2 q14) _ q15 _ (fun i i_1 =>
            (if i_1 = true then q7 i else q10 i).t * Band.ell (if i_1 = true then q7 i else q10 i).toBand) q22 q55 :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.eval._proof_1 q2 q13 q15) _ q56 :);
            have q69 := (Transfer.Prog.models_push _ (fun ρ => Stamp) q9 _ t _ q10 (@Transfer.Prog.models_empty q6) q11 :); have q70 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.t._proof_1 t) _ q69 :); have q71 := (Transfer.Prog.models_push _
            (fun ρ => ℝ) q14 _ (Slot.t t) _ (fun i => (q10 i).t) (@Transfer.Prog.models_empty q6) q70 :); have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 t) _ q69 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Band)
            (fixed Band) _ (Slot.I t) _ (fun i => (q10 i).toBand) (@Transfer.Prog.models_empty q6) q72 :); have q74 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.ell._proof_1 (Slot.I t)) _ q73 :); have q75 := (Transfer.Prog.models_push _
            (fun ρ => ℝ) q14 _ (Slot.ell t) _ (fun i => Band.ell (q10 i).toBand) q71 q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ (Slot.mu t) _ (fun i => (q10 i).t * Band.ell (q10 i).toBand) q67
            (Transfer.Prog.rep_read _ _ _ _ _ q68 _ q75) :); have q77 := (Transfer.tr_eq _ _ (hsum fun i => Slot.mu (u i)) _ _ _ q57 (Transfer.Prog.rep_read _ _ _ _ _ q58 _ q76) :); have q79 := (fun (q78 : ShelfModel.Sample) => @q0 (q5 q78)
            (q7 q78) (q10 q78) :); (Transfer.doneBase q6 _ (Transfer.finish _ _ q77 q79) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 Type Stamp) q81 :) :); (Transfer.dischargeFixed _ _ _ _ _
            (@Transfer.tr_std q6 Type Stamp) q83 :) :); (Transfer.dischargeProof _ _ _ (id (@instHFiniteFixedOfFinite _ Bool.instFinite)) _ q3 q85 :)
          exact Transfer.doneClose _ _ q87); clear s t split_bijective hs ht apart e eq u either sep; intro capture s t)
      have h : ∀ f : Fintype Bool, @Finset.univ _ f = {true,false} := by
        intro f; ext i; cases i <;> simp
      rw [h]; simp
    apply z.reach_only (u := u) (by unfold u; exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : (_ : (_ : PUnit.{1}) × Bool) × Stamp) × Stamp) (fun ρ => Stamp) (fun ρ => if ρ.1.1.2 = true then ρ.1.2 else ρ.2)
                                      (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Bool) × Stamp) (fun ρ => Stamp) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Bool) (fun ρ => Stamp) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Bool)
      (legal_auto Transfer.Prog.empty J) ‹Plot x›) (legal_auto s J)) (legal_auto t J)))
      (fun i => (either i).elim (fun h => h.symm ▸ hs) (fun h => h.symm ▸ ht))
      sep hx (by rw [e,sum])
    intro i
    rcases either i with h|h
    · rw [h]; exact eq.1
    · rw [h]; exact eq.2
  · rw [HX.Obj.dim_prod,z.sheet_dim hs.mu,z.sheet_dim ht.mu,z.sheet_dim hx,e,
      Scale.res_add (z.size_mod (z.size_mu hs.1)) (z.size_mod (z.size_mu ht.1)),mul_add]
