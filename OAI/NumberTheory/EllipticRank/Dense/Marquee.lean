-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.RankCircuits.Lens.LocalNat
public import OAI.NumberTheory.EllipticRank.Dense.Paddle
public import OAI.NumberTheory.EllipticRank.HX.SpellMatrix
public import OAI.NumberTheory.EllipticRank.HX.Lucid
public import OAI.NumberTheory.EllipticRank.Rebase.Sync
public import OAI.NumberTheory.RankCircuits.Rectangle.Routing

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX Obj Dense
set_option synthInstance.maxSize 4096

/-- Grid-and-digits extension of the raw station data. -/
structure Marquee (z : Plates true) where
  roomy : z.roomy = true
  grid : GridAction z.toSheets
  W : ℕˢ
  canopy : Canopy grid W
  hall : z.C.Zone z.w
  top (U) : U ≤ hall
  table (A) : grid.strut (z.table A) = z.track A

namespace Marquee
variable {z : Plates true} (m : Marquee z) {s : Obs z.G} {x y : ℝˢ}

/-- The entire tape. -/
@[implicit_reducible] def hub := m.hall.obj

instance : Whole m.hub where
  den := rfl
  le := m.top

instance : (no_index z.G).Small (HFin m.W) := Scale.small_hFin m.canopy.mod

/-- Sheet lucidity. -/
scoped instance sheetLucid (z : Sheets true) (x) : Lucid (z.V x) := ⟨rfl⟩

def paddle : Paddle z.toParams m.hub where
  act M := m.hub.byMap _ (m.grid.strut M)
  legal := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_byMap J) (legal_auto (hub m) J)) (legal_auto (hub m) J)) (plot_proof fun i => instWholeHub m)) (plot_proof fun i =>
                instWholeHub m)) (Plot.app (m.grid.legal_strut J) a)
  one := by rw [GridMotor.strut_one]; rfl
  add _ _ := by rw [GridMotor.strut_add,byMap_add]
  mul _ _ := by rw [GridMotor.strut_mul,m.hub.byMap_comp m.hub]

@[simp] lemma raw_act (M) (a : m.hub.El s) :
    (m.paddle.act M a).raw = z.C.act (m.grid.strut M) a.raw := by
  exact raw_byMap ..

/-- Physical action of a natural. -/
def wheel (a : ℕˢ) := m.paddle.act (a • 1)
lemma legal_wheel : Legal m.wheel := by unfold wheel; exact fun I => plot_fun fun J r x a => Plot.app ((paddle m).legal J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × StationField) × ℕ) × Matrix
  (ρ.1.1.2 × Arch ρ.1.2.K) (ρ.1.1.2 × Arch ρ.1.2.K) ℤ) (fun ρ => Matrix (ρ.1.1.1.2 × Arch ρ.1.1.2.K) (ρ.1.1.1.2 × Arch ρ.1.1.2.K) ℤ) (fun ρ => ρ.1.2 • ρ.2) (Transfer.Prog.plot_push ((_ : (_ : (_ : PUnit.{1}) × Type) × StationField) × ℕ)
  (fun ρ => Matrix (ρ.1.1.2 × Arch ρ.1.2.K) (ρ.1.1.2 × Arch ρ.1.2.K) ℤ) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × StationField) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => StationField)
  (fixed StationField) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty z.toSettings.12) z.toAmbient.1) J) a) (legal_auto 1 J)))

lemma wheel_nat (a : ℕˢ) : m.paddle.wheel.act a = m.wheel a := Paddle.wheel_nat ..

lemma wheel_mul (a b) : m.wheel (a*b) = (m.wheel a).comp (m.wheel b) := by
  simp [← wheel_nat,hnatCast_mul,Turnstile.mul]

@[simp] lemma wheel_one : m.wheel 1 = Hom.id _ := by simp [← wheel_nat,Turnstile.one]

lemma wheel_comm (a M) : (m.wheel a).comp (m.paddle.act M) = (m.paddle.act M).comp (m.wheel a) := by
  unfold wheel; rw [← Paddle.mul,← Paddle.mul]; congr 1
  have f := z.finite
  (suffices q0 : ∀ (capture : Type), (Finite capture) → ∀ (x8 : StationField), ∀ (x9 : Finite capture), ∀ (x10 : ℕ), ∀ (x11 : Matrix (capture × Arch x8.K) (capture × Arch x8.K) ℤ), @Eq (Matrix (capture × Arch x8.K) (capture × Arch x8.K) ℤ)
     (@HMul.hMul (Matrix (capture × Arch x8.K) (capture × Arch x8.K) ℤ) (Matrix (capture × Arch x8.K) (capture × Arch x8.K) ℤ) (Matrix (capture × Arch x8.K) (capture × Arch x8.K) ℤ) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid
     (capture × Arch x8.K) (capture × Arch x8.K) (capture × Arch x8.K) ℤ (@instFintypeProd capture (Arch x8.K) (@Fintype.ofFinite capture (@Params.instMulElIntGrid._proof_1 (@Sigma.mk
     ((ρ : { ρ : (_ : (_ : PUnit.{1}) × Type) × StationField // Finite ρ.1.2 }) × Matrix (ρ.1.1.2 × Arch ρ.1.2.K) (ρ.1.1.2 × Arch ρ.1.2.K) ℤ) (fun ρ => Matrix (ρ.1.1.1.2 × Arch ρ.1.1.2.K) (ρ.1.1.1.2 × Arch ρ.1.1.2.K) ℤ) (@Sigma.mk
     ({ ρ : (_ : (_ : PUnit.{1}) × Type) × StationField // Finite ρ.1.2 }) (fun ρ => Matrix (ρ.1.1.2 × Arch ρ.1.2.K) (ρ.1.1.2 × Arch ρ.1.2.K) ℤ) (⟨⟨⟨PUnit.unit, capture⟩, x8⟩, x9⟩) (@HSMul.hSMul ℕ (Matrix (capture × Arch x8.K)
     (capture × Arch x8.K) ℤ) (Matrix (capture × Arch x8.K) (capture × Arch x8.K) ℤ) _ x10 (@OfNat.ofNat (Matrix (capture × Arch x8.K) (capture × Arch x8.K) ℤ) (nat_lit 1) (@One.toOfNat1 (Matrix (capture × Arch x8.K)
     (capture × Arch x8.K) ℤ) (@Matrix.one (capture × Arch x8.K) ℤ (fun (x12 : capture × Arch x8.K) => fun (b : capture × Arch x8.K) => @instDecidableEqProd capture (Arch x8.K) (fun a b => Classical.propDecidable (a = b)) (fun a b =>
     Classical.propDecidable (a = b)) x12 b) _ _))))) x11))) (@NumberField.Embeddings.instFintypeRingHom x8.K _ ℂ _ _ (@Params.instMulElIntGrid._proof_2 (@Sigma.mk
     ((ρ : { ρ : (_ : (_ : PUnit.{1}) × Type) × StationField // Finite ρ.1.2 }) × Matrix (ρ.1.1.2 × Arch ρ.1.2.K) (ρ.1.1.2 × Arch ρ.1.2.K) ℤ) (fun ρ => Matrix (ρ.1.1.1.2 × Arch ρ.1.1.2.K) (ρ.1.1.1.2 × Arch ρ.1.1.2.K) ℤ) (@Sigma.mk
     ({ ρ : (_ : (_ : PUnit.{1}) × Type) × StationField // Finite ρ.1.2 }) (fun ρ => Matrix (ρ.1.1.2 × Arch ρ.1.2.K) (ρ.1.1.2 × Arch ρ.1.2.K) ℤ) (⟨⟨⟨PUnit.unit, capture⟩, x8⟩, x9⟩) (@HSMul.hSMul ℕ (Matrix (capture × Arch x8.K)
     (capture × Arch x8.K) ℤ) (Matrix (capture × Arch x8.K) (capture × Arch x8.K) ℤ) _ x10 (@OfNat.ofNat (Matrix (capture × Arch x8.K) (capture × Arch x8.K) ℤ) (nat_lit 1) (@One.toOfNat1 (Matrix (capture × Arch x8.K)
     (capture × Arch x8.K) ℤ) (@Matrix.one (capture × Arch x8.K) ℤ (fun (x12 : capture × Arch x8.K) => fun (b : capture × Arch x8.K) => @instDecidableEqProd capture (Arch x8.K) (fun a b => Classical.propDecidable (a = b)) (fun a b =>
     Classical.propDecidable (a = b)) x12 b) _ _))))) x11)))) _ _) (@HSMul.hSMul ℕ (Matrix (capture × Arch x8.K) (capture × Arch x8.K) ℤ) (Matrix (capture × Arch x8.K) (capture × Arch x8.K) ℤ) _ x10 (@OfNat.ofNat (Matrix
     (capture × Arch x8.K) (capture × Arch x8.K) ℤ) (nat_lit 1) (@One.toOfNat1 (Matrix (capture × Arch x8.K) (capture × Arch x8.K) ℤ) (@Matrix.one (capture × Arch x8.K) ℤ (fun (x12 : capture × Arch x8.K) => fun (b : capture × Arch x8.K) =>
     @instDecidableEqProd capture (Arch x8.K) (fun a b => Classical.propDecidable (a = b)) (fun a b => Classical.propDecidable (a = b)) x12 b) _ _)))) x11) (@HMul.hMul (Matrix (capture × Arch x8.K) (capture × Arch x8.K) ℤ) (Matrix
     (capture × Arch x8.K) (capture × Arch x8.K) ℤ) (Matrix (capture × Arch x8.K) (capture × Arch x8.K) ℤ) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid (capture × Arch x8.K) (capture × Arch x8.K) (capture × Arch x8.K) ℤ
     (@instFintypeProd capture (Arch x8.K) (@Fintype.ofFinite capture (@Params.instMulElIntGrid._proof_1 (@Sigma.mk ((ρ : { ρ : (_ : (_ : PUnit.{1}) × Type) × StationField // Finite ρ.1.2 }) × Matrix (ρ.1.1.2 × Arch ρ.1.2.K)
     (ρ.1.1.2 × Arch ρ.1.2.K) ℤ) (fun ρ => Matrix (ρ.1.1.1.2 × Arch ρ.1.1.2.K) (ρ.1.1.1.2 × Arch ρ.1.1.2.K) ℤ) (⟨⟨⟨⟨PUnit.unit, capture⟩, x8⟩, x9⟩, x11⟩) (@HSMul.hSMul ℕ (Matrix (capture × Arch x8.K) (capture × Arch x8.K) ℤ) (Matrix
     (capture × Arch x8.K) (capture × Arch x8.K) ℤ) _ x10 (@OfNat.ofNat (Matrix (capture × Arch x8.K) (capture × Arch x8.K) ℤ) (nat_lit 1) (@One.toOfNat1 (Matrix (capture × Arch x8.K) (capture × Arch x8.K) ℤ) (@Matrix.one
     (capture × Arch x8.K) ℤ (fun (x12 : capture × Arch x8.K) => fun (b : capture × Arch x8.K) => @instDecidableEqProd capture (Arch x8.K) (fun a b => Classical.propDecidable (a = b)) (fun a b => Classical.propDecidable
     (a = b)) x12 b) _ _))))))) (@NumberField.Embeddings.instFintypeRingHom x8.K _ ℂ _ _ (@Params.instMulElIntGrid._proof_2 (@Sigma.mk ((ρ : { ρ : (_ : (_ : PUnit.{1}) × Type) × StationField // Finite ρ.1.2 }) × Matrix
     (ρ.1.1.2 × Arch ρ.1.2.K) (ρ.1.1.2 × Arch ρ.1.2.K) ℤ) (fun ρ => Matrix (ρ.1.1.1.2 × Arch ρ.1.1.2.K) (ρ.1.1.1.2 × Arch ρ.1.1.2.K) ℤ) (⟨⟨⟨⟨PUnit.unit, capture⟩, x8⟩, x9⟩, x11⟩) (@HSMul.hSMul ℕ (Matrix (capture × Arch x8.K)
     (capture × Arch x8.K) ℤ) (Matrix (capture × Arch x8.K) (capture × Arch x8.K) ℤ) _ x10 (@OfNat.ofNat (Matrix (capture × Arch x8.K) (capture × Arch x8.K) ℤ) (nat_lit 1) (@One.toOfNat1 (Matrix (capture × Arch x8.K)
     (capture × Arch x8.K) ℤ) (@Matrix.one (capture × Arch x8.K) ℤ (fun (x12 : capture × Arch x8.K) => fun (b : capture × Arch x8.K) => @instDecidableEqProd capture (Arch x8.K) (fun a b => Classical.propDecidable (a = b)) (fun a b =>
     Classical.propDecidable (a = b)) x12 b) _ _)))))))) _ _) x11 (@HSMul.hSMul ℕ (Matrix (capture × Arch x8.K) (capture × Arch x8.K) ℤ) (Matrix (capture × Arch x8.K) (capture × Arch x8.K) ℤ) _ x10 (@OfNat.ofNat (Matrix
     (capture × Arch x8.K) (capture × Arch x8.K) ℤ) (nat_lit 1) (@One.toOfNat1 (Matrix (capture × Arch x8.K) (capture × Arch x8.K) ℤ) (@Matrix.one (capture × Arch x8.K) ℤ (fun (x12 : capture × Arch x8.K) => fun (b : capture × Arch x8.K) =>
     @instDecidableEqProd capture (Arch x8.K) (fun a b => Classical.propDecidable (a = b)) (fun a b => Classical.propDecidable (a = b)) x12 b) _ _))))) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := z.toParams
      let q5 := q4.toSettings
      let q6 := q5.L
      let q12 := q4.toAmbient
      let q18 := fun (ρ : (_ : PUnit.{1}) × Type) => StationField
      let q24 := Params.intGrid q4
      let q34 := fun (ρ : { ρ : Sigma q18 // Finite ρ.1.2 }) => Matrix (ρ.1.1.2 × Arch ρ.1.2.K) (ρ.1.1.2 × Arch ρ.1.2.K) ℤ
      have q53 := fun (q1 : ShelfModel.Stage) => have q51 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q6 q2) => have q7 := (Transfer.tr_fact (IsHFinite q6) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ q6 _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q50 := (fun (q8 : Reidx q1) (q9 : ∀ (i : ShelfModel.Sample), Finite (q2 (q8.run i))) => have q13 := (Transfer.tr_fact (IsHFinite q6) _
        (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q6 _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q8))) :); have q48 := (fun (q10 : ShelfModel.Sample → StationField)
        (q11 : Rep q8.stage q12.k q10) => have q46 := (fun (q14 : Reidx q8.stage) (q15 : ∀ (i : ShelfModel.Sample), Finite (q2 (q8.run (q14.run i)))) => have q19 := (Transfer.Prog.models_push _ q18 (fixed StationField) _ q12.k _ (fun i =>
        q10 (q14.run i)) (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q2 q3 q8) q14)) (@Rep.reidx _ _ _ _ q10 q11 q14) :);
        have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix (ρ.1.2 × Arch ρ.2.K) (ρ.1.2 × Arch ρ.2.K) ℤ) _ _ q19 :); have q44 := (fun (q16 : ShelfModel.Sample → ℕ) (q17 : Rep q14.stage a q16) => have q43 := (fun
        (q21 : Reidx q14.stage) (q22 : (i : ShelfModel.Sample) → Matrix (q2 (q8.run (q14.run (q21.run i))) × Arch (q10 (q14.run (q21.run i))).K) (q2 (q8.run (q14.run (q21.run i))) × Arch (q10 (q14.run (q21.run i))).K) ℤ)
        (q23 : Rep q21.stage M q22) => have q26 := (fun (q25 : ShelfModel.Sample) => q15 (q21.run q25) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5.L _ (fun i => q2 (q8.run (q14.run
        (q21.run i)))) (@Transfer.Prog.models_empty q21.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q2 q3 q8) q14) q21) :); have q28 := (Transfer.Prog.models_push _ q18 (fixed StationField) _ q12.k _ (fun i =>
        q10 (q14.run (q21.run i))) q27 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q10 q11 q14) q21) :); have q29 := (@Transfer.Prog.models_assumeProof q21.stage (Sigma q18) (fun ρ => Finite ρ.1.2) _ (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) q18 (fixed StationField) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q6) q12.k) (Params.instMulElRealGrid._proof_4 q4) (fun i => ⟨⟨PUnit.unit, q2 (q8.run
        (q14.run (q21.run i)))⟩, q10 (q14.run (q21.run i))⟩) q26 q28 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (Params.instOneElIntGrid._proof_1 q4) _ q28 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ a _
        (fun i => q16 (q21.run i)) q28 (Rep.reidx q17 q21) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Matrix (ρ.1.1.2 × Arch ρ.1.2.K) (ρ.1.1.2 × Arch ρ.1.2.K) ℤ) q24 _ 1 _ (fun (i : ShelfModel.Sample) => @OfNat.ofNat (Matrix (q2
        (q8.run (q14.run (q21.run i))) × Arch (q10 (q14.run (q21.run i))).K) (q2 (q8.run (q14.run (q21.run i))) × Arch (q10 (q14.run (q21.run i))).K) ℤ) (nat_lit 1) (@One.toOfNat1 (Matrix (q2 (q8.run (q14.run (q21.run i))) × Arch (q10
        (q14.run (q21.run i))).K) (q2 (q8.run (q14.run (q21.run i))) × Arch (q10 (q14.run (q21.run i))).K) ℤ) (@Matrix.one (q2 (q8.run (q14.run (q21.run i))) × Arch (q10 (q14.run (q21.run i))).K) ℤ (fun (x37 : q2 (q8.run (q14.run
        (q21.run i))) × Arch (q10 (q14.run (q21.run i))).K) => fun (b : q2 (q8.run (q14.run (q21.run i))) × Arch (q10 (q14.run (q21.run i))).K) => @instDecidableEqProd (q2 (q8.run (q14.run (q21.run i)))) (Arch (q10 (q14.run (q21.run i))).K)
        (fun a b => Classical.propDecidable (a = b)) (fun a b => Classical.propDecidable (a = b)) x37 b) _ _))) q31 q30 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (Params.instSMulElFixedNatIntGrid._proof_1 q4 a 1) _ q32 :);
        have q35 := (Transfer.Prog.models_push _ q34 q24 _ (a • 1) _ (fun (i : ShelfModel.Sample) => @HSMul.hSMul ℕ (Matrix (q2 (q8.run (q14.run (q21.run i))) × Arch (q10 (q14.run (q21.run i))).K) (q2 (q8.run (q14.run (q21.run i))) × Arch
        (q10 (q14.run (q21.run i))).K) ℤ) (Matrix (q2 (q8.run (q14.run (q21.run i))) × Arch (q10 (q14.run (q21.run i))).K) (q2 (q8.run (q14.run (q21.run i))) × Arch (q10 (q14.run (q21.run i))).K) ℤ) _ (q16 (q21.run i)) (@OfNat.ofNat (Matrix
        (q2 (q8.run (q14.run (q21.run i))) × Arch (q10 (q14.run (q21.run i))).K) (q2 (q8.run (q14.run (q21.run i))) × Arch (q10 (q14.run (q21.run i))).K) ℤ) (nat_lit 1) (@One.toOfNat1 (Matrix (q2 (q8.run (q14.run (q21.run i))) × Arch (q10
        (q14.run (q21.run i))).K) (q2 (q8.run (q14.run (q21.run i))) × Arch (q10 (q14.run (q21.run i))).K) ℤ) (@Matrix.one (q2 (q8.run (q14.run (q21.run i))) × Arch (q10 (q14.run (q21.run i))).K) ℤ (fun (x41 : q2 (q8.run (q14.run
        (q21.run i))) × Arch (q10 (q14.run (q21.run i))).K) => fun (b : q2 (q8.run (q14.run (q21.run i))) × Arch (q10 (q14.run (q21.run i))).K) => @instDecidableEqProd (q2 (q8.run (q14.run (q21.run i)))) (Arch (q10 (q14.run (q21.run i))).K)
        (fun a b => Classical.propDecidable (a = b)) (fun a b => Classical.propDecidable (a = b)) x41 b) _ _)))) q29 q33 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Matrix (ρ.1.1.1.2 × Arch ρ.1.1.2.K)
        (ρ.1.1.1.2 × Arch ρ.1.1.2.K) ℤ) q24 _ M _ q22 q35 q23 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (Params.instMulElIntGrid._proof_3 q4 (a • 1) M) _ q36 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _
        (Params.instMulElIntGrid._proof_3 q4 M (a • 1)) _ (@Transfer.Prog.models_push _ _ _ q24 _ _ _ _ (@Transfer.Prog.models_push _ _ q34 q24 _ M _ q22 q29 q23) q33) :); have q41 := (fun (q39 : ShelfModel.Sample) => q0 _ (q9 (q14.run
        (q21.run q39))) (q10 (q14.run (q21.run q39))) (q15 (q21.run q39)) (q16 (q21.run q39)) (q22 q39) :); have q42 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q37 q38) q41 :); (Transfer.doneBase q21.stage _ q42 :) :);
        (Transfer.discharge _ _ q24 _ _ q20 q43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14.stage Type ℕ) q44 :) :); (Transfer.dischargeProof _ _ _ (id (Params.instMulElRealGrid._proof_4 q4)) _ q13 q46 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8.stage (Type 1) StationField) q48 :) :); (Transfer.dischargeProof _ _ _ f _ q7 q50 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q51 :)
      exact Transfer.doneClose _ _ q53); clear a M f; intro capture f capture capture a M)
  let := @Fintype.ofFinite _ f
  classical
  rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]

lemma killed : m.wheel (base z.n ^ m.W) = 0 := by
  change m.hub.byMap m.hub (m.grid.slide _) = _
  rw [m.canopy.zero,byMap_zero]

/-- Digit shift by `i` places. -/
def move (i : ℕˢ) := m.wheel (base z.n ^ i)
lemma legal_move : Legal m.move := by unfold move; exact fun I => plot_fun fun J r x a => Plot.app (legal_wheel m J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 ^ ρ.2) (Transfer.Prog.plot_push
  ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (base z.n)) J) a))

lemma move_zero : m.move 0 = Hom.id _ := by
  rw [move,show base z.n ^ (0 : ℕˢ) = 1 by (suffices q0 : ∀ (capture : ℕ), (Nat.cast 2 ^ ⌊Nat.cast capture / Real.log 2⌋₊) ^ 0 = 1 from (by
                                               set_option backward.isDefEq.respectTransparency false in
                                               let q4 := z.n
                                               let q5 := base q4
                                               let q6 := logUnit q4
                                               have q20 := fun (q1 : ShelfModel.Stage) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ
                                                 (Nat.cast 2)) :); have q18 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2
                                                 (@Transfer.Prog.models_empty q1) q3 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (logUnit._proof_2 q4) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q6 _
                                                 (fun i => ⌊Nat.cast (q2 i) / Real.log 2⌋₊) q7 q9 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q6) _ q10 :); have q12 := (Transfer.Prog.models_push _
                                                 (fun ρ => ℕ) (fixed ℕ) _ q5 _ (fun i => Nat.cast 2 ^ ⌊Nat.cast (q2 i) / Real.log 2⌋₊) (@Transfer.Prog.models_empty q1) q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                 (fixed ℕ) _ 0 _ (fun i => 0) q12 (@Transfer.tr_std q1 ℕ 0) :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow q5 0) _ q13 :);
                                                 have q15 := (Transfer.tr_eq _ _ _ _ _ _ q14 (@Transfer.tr_std q1 ℕ 1) :); have q17 := (Transfer.finish _ _ q15 (fun (q16 : ShelfModel.Sample) => q0 (q2 q16)) :);
                                                 (Transfer.doneBase q1 _ q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q18 :)
                                               exact Transfer.doneClose _ _ q20); intro capture); simp,wheel_one]

lemma move_add (i j) : m.move (i+j) = (m.move i).comp (m.move j) := by
  unfold move; rw [← wheel_mul]; congr 1
  (suffices q0 : ∀ (capture i j : ℕ), HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) ⌊Nat.cast capture / Real.log (OfNat.ofNat (nat_lit 2))⌋₊ ^ (i + j) = HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) ⌊Nat.cast capture / Real.log (OfNat.ofNat
     (nat_lit 2))⌋₊ ^ i * HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) ⌊Nat.cast capture / Real.log (OfNat.ofNat (nat_lit 2))⌋₊ ^ j from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := z.n
      let q9 := base q4
      let q10 := logUnit q4
      let q22 := q9 ^ i
      let q23 := q9 ^ j
      have q38 := fun (q1 : ShelfModel.Stage) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ (Nat.cast 2)) :); have q36 := (fun
        (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _
        (logUnit._proof_2 q4) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q10 _ (fun i => ⌊Nat.cast (q2 i) / Real.log 2⌋₊) q11 q13 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q10) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ (fun i => Nat.cast 2 ^ ⌊Nat.cast (q2 i) / Real.log 2⌋₊) (@Transfer.Prog.models_empty q1) q15 :);
        have q34 := (fun (q5 : ShelfModel.Sample → ℕ) (q6 : Rep q1 i q5) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instPowHy._proof_1 ℕ ℕ NPow.toPow q9 i) _ (@Transfer.Prog.models_push q1 _ _ _ _ i _ q5 q16 q6) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q22 _ (fun i => (Nat.cast 2 ^ ⌊Nat.cast
        (q2 i) / Real.log 2⌋₊) ^ q5 i) (@Transfer.Prog.models_empty q1) q24 :); have q32 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q1 j q7) => have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ q7 q17 q8 :);
        have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat i j) _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (i + j) _ (fun i => q5 i + q7 i) q16 q19 :);
        have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow q9 (i + j)) _ q20 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow q9 j) _
        (@Transfer.Prog.models_push q1 _ _ _ _ j _ q7 q16 q8) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q23 _ (fun i => (Nat.cast 2 ^ ⌊Nat.cast (q2 i) / Real.log 2⌋₊) ^ q7 i) q25 q26 :);
        have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat q22 q23) _ q27 :); have q30 := (fun (q29 : ShelfModel.Sample) => q0 (q2 q29) (q5 q29) (q7 q29) :); have q31 := (Transfer.finish _ _
        (Transfer.tr_eq _ _ _ _ _ _ q21 q28) q30 :); (Transfer.doneBase q1 _ q31 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q34 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q36 :)
      exact Transfer.doneClose _ _ q38); clear i j; intro capture i j); rw [pow_add]

lemma move_tail {i} (h : m.W ≤ i) : m.move i = 0 := by
  obtain ⟨j,rfl⟩ : ∃ j, i = m.W + j := by (suffices q0 : ∀ (capture : ℕ) {i : ℕ}, capture ≤ i → ∃ j, i = capture + j from (by
                                              set_option backward.isDefEq.respectTransparency false in
                                              have q28 := fun (q1 : ShelfModel.Stage) => have q26 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 m.W q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m.W _ q2
                                                (@Transfer.Prog.models_empty q1) q3 :); have q24 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 i q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q4 q6 q5 :);
                                                have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q7 :); have q23 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) ≤ q4 (q9.run i)) => have q19 := (fun
                                                (q11 : NSA.Obj.El (fixed ℕ)) (q12 : Reidx q9.stage) (q13 : ShelfModel.Sample → ℕ) (q14 : Rep q12.stage q11 q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m.W _
                                                (fun i => q2 (q9.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q9) q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                (fixed ℕ) _ q11 _ q13 q15 q14 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat m.W q11) _ q16 :); (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx
                                                (Rep.reidx q5 q9) q12) q17 :) :); have q20 := (@Transfer.tr_ex q9.stage (fixed ℕ) (fun i => ℕ) (fun j => i = m.W + j) (fun i j => q4 (q9.run i) = q2 (q9.run i) + j)
                                                (@Transfer.tr_std q9.stage Type ℕ) q19 :); have q22 := (Transfer.finish _ _ q20 (fun (q21 : ShelfModel.Sample) => q0 _ (q10 q21)) :); (Transfer.doneBase q9.stage _ q22 :) :);
                                                (Transfer.dischargeProof _ _ _ h _ q8 q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q24 :) :);
                                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q26 :)
                                              exact Transfer.doneClose _ _ q28); clear i h; intro capture i h); exact Nat.exists_eq_add_of_le h
  rw [move_add, show m.move _ = 0 from m.killed]; ext; simp

lemma desc (x) : Descends (z.V x) m.hub (Knobs.id _) :=
  ⟨m.top _, by rw [Lucid.den,Zone.image_bot]; exact bot_le⟩

/-- Inclusion of the section of width `x`. -/
def enter (x) := (m.desc x).hom
lemma legal_enter : Legal m.enter := by unfold enter; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Descends.legal_hom J) (Plot.app (Sheets.legal_V z.toSheets J) a)) (legal_auto (hub m) J)) (Plot.app
                                          (Knobs.Coherent.legal_id J) (Plot.app (legal_wire J) (Plot.app (Sheets.legal_V z.toSheets J) a)))) (plot_proof fun i => desc m (x i))
@[simp] lemma raw_enter (a : (z.V x).El s) : (m.enter x a).raw = a.raw := by
  simp [enter]

lemma enter_inj (x) : (m.enter x).Injective := fun _ _ _ h =>
  El.raw_inj.mp (by simpa only [raw_enter] using congrArg El.raw h)

/-- Insertion of the `i`-th digit (a width-one section). -/
def bar (i : ℕˢ) := (m.move i).comp (m.enter 1)
lemma legal_bar : Legal m.bar := by unfold bar; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_comp J) (legal_auto (Sheets.V z.toSheets 1) J)) (legal_auto (hub m) J)) (legal_auto
                                      (hub m) J)) (Plot.app (legal_move m J) a)) (legal_auto (enter m 1) J)
@[simp] lemma bar_zero : m.bar 0 = m.enter 1 := by ext; simp [bar,move_zero]

lemma bar_last_inj : (m.bar (m.W-1)).Injective := by
  rw [Hom.injective_iff]
  intro x hx
  have : x.raw ∈ₕ (z.v 1).ker (m.grid.slide (base z.n ^ (m.W-1))) := by
    rw [Zone.mem_ker]
    refine ⟨x.raw_num,?_⟩
    simpa [bar,move,wheel] using! congrArg El.raw hx
  rw [m.canopy.last,Zone.mem_bot] at this
  exact El.raw_inj.mp (by simpa)

lemma pos : 0 < m.W := by
  have : (0:ℝˢ) < m.W := by (set_option backward.isDefEq.respectTransparency false in
                             let q2 : (Hy ℝ) := hnatCast m.W
                             have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                             let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                             have q7 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v (Params.d z.toParams)) q2 (Tropic.Step.one q4)) (@Iff.refl _) (Canopy.large (@canopy z m))
                             have q8 := fun (q5 : Tropic.Good q4 true true q2) => have q6 := (Tropic.Step.sign_zero q4 q2 (trop_hnatCast m.W) q5 :); (Tropic.Step.cmp_z _ _ _ _ q7 q6 :)
                             have q9 := @Iff.mpr (0 < q2) (¬Tropic.Good q4 true true q2) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q2) q8
                             exact Classical.byContradiction (fun (q1 : ¬0 < q2) => q1 q9))
  exact_mod_cast this

lemma bar_add (i j) : m.bar (i+j) = (m.move i).comp (m.bar j) := by
  rw [bar,move_add]; ext; simp [bar]

lemma bar_tail {i} (h : m.W ≤ i) : m.bar i = 0 := by ext; simp [bar,m.move_tail h]

lemma bar_killed : (m.bar (m.W-1)).range ≤ (m.move 1).ker := by
  intro s a ha
  obtain ⟨x,rfl⟩ := Hom.mem_range.mp ha
  have p := m.pos
  rw [Hom.mem_ker,← Hom.comp_apply,← bar_add,m.bar_tail (by (suffices q0 : ∀ (capture : ℕ), 0 < capture → capture ≤ 1 + (capture - 1) from (by
                                                                set_option backward.isDefEq.respectTransparency false in
                                                                let q10 := m.W - 1
                                                                have q22 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1)
                                                                  (@Transfer.tr_std q1 ℕ 0) :); have q20 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 m.W q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                  (fixed ℕ) _ m.W _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q5 :); have q19 := (fun (q7 : Reidx q1)
                                                                  (q8 : ∀ (i : ShelfModel.Sample), 0 < q2 (q7.run i)) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m.W _ (fun i => q2 (q7.run i))
                                                                  (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1)
                                                                  (@Transfer.Prog.models_empty q7.stage) (@Transfer.tr_std q7.stage ℕ 1) :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat m.W 1) _
                                                                  (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q9 (@Transfer.tr_std q7.stage ℕ 1)) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q10 _ (fun i => q2
                                                                  (q7.run i) - 1) q11 q12 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat 1 q10) _ q13 :); have q15 := (Transfer.Prog.models_push _
                                                                  (fun ρ => ℕ) (fixed ℕ) _ (1 + q10) _ (fun i => 1 + (q2 (q7.run i) - 1)) q9 q14 :); have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q15 :);
                                                                  have q18 := (Transfer.finish _ _ q16 (fun (q17 : ShelfModel.Sample) => q0 _ (q8 q17)) :); (Transfer.doneBase q7.stage _ q18 :) :);
                                                                  (Transfer.dischargeProof _ _ _ p _ q6 q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q20 :)
                                                                exact Transfer.doneClose _ _ q22); clear p; intro capture p); omega)]
  simp

/-- Lower bound by packing successive shift losses. -/
lemma lower {U : m.hub.Sub} (contains : ∀ i, i < m.W → (m.bar i).range ≤ U) :
    z.G.res m.W * (z.V 1).dim ≤ U.dim := by
  obtain ⟨i,hi,low⟩ := Legal.nat_step
    (F := fun i => - ((m.move i).image U).dim) (by exact fun I => plot_fun fun J r x a => Plot.app (Scale.legal_neg J) (Plot.app (Plot.app (Sub.legal_dim J) (legal_auto (hub m) J)) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J)
      (legal_auto (hub m) J)) (legal_auto (hub m) J)) (Plot.app (legal_move m J) a)) (legal_auto U J)))) m.pos m.canopy.mod
  have sub : (m.bar (m.W-1)).range ≤ (m.move i).image U ⊓ (m.move 1).ker := by
    refine le_inf ?_ m.bar_killed
    obtain ⟨j,hj,e⟩ : ∃ j, j < m.W ∧ m.W-1 = i+j := by
      refine ⟨m.W-1-i,?_⟩
      (suffices q0 : ∀ (i capture : ℕ), i < capture → capture - 1 - i < capture ∧ capture - 1 = i + (capture - 1 - i) from (by
          set_option backward.isDefEq.respectTransparency false in
          let q11 := m.W - 1
          have q29 := fun (q1 : ShelfModel.Stage) => have q27 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 i q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q2 (@Transfer.Prog.models_empty q1) q3 :);
            have q25 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 m.W q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m.W _ q4 q6 q5 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :);
            have q24 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) < q4 (q9.run i)) => have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat m.W 1) _
            (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q9.stage) (@Rep.reidx q1 _ _ m.W q4 q5 q9)) (@Transfer.tr_std _ ℕ _)) :);
            have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q11 _ (fun i => q4 (q9.run i) - 1) (@Transfer.Prog.models_empty q9.stage) q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ (fun i =>
            q2 (q9.run i)) q13 (Rep.reidx q3 q9) :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat q11 i) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q11 - i) _ (fun i => q4
            (q9.run i) - 1 - q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m.W _ (fun i => q4 (q9.run i)) q16 (Rep.reidx q5 q9) :);
            have q18 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q17 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat i (q11 - i)) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _
            (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ i _ _ (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9)) q15) :); have q20 := (Transfer.tr_and _ _ _ _ q18 (Transfer.tr_eq _ _ _ _ _ _ q12 q19) :); have q22 := (fun
            (q21 : ShelfModel.Sample) => q0 _ _ (q10 q21) :); (Transfer.doneBase q9.stage _ (Transfer.finish _ _ q20 q22) :) :); (Transfer.dischargeProof _ _ _ hi _ q8 q24 :) :); (Transfer.dischargeFixed _ _ _ _ _
            (@Transfer.tr_std q1 Type ℕ) q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q27 :)
          exact Transfer.doneClose _ _ q29); clear i hi low; intro i capture hi); omega
    rw [e,bar_add,Hom.range,Hom.image_comp]
    exact Hom.image_mono _ (contains j hj)
  have dim : (z.V 1).dim ≤ - ((m.move (i+1)).image U).dim - -((m.move i).image U).dim := by
    rw [← m.bar_last_inj.rank]
    refine (Sub.dim_mono sub).trans ?_
    rw [add_comm i,move_add,Hom.image_comp]
    linarith only [(m.move 1).dim_inf_ker_add_image ((m.move i).image U)]
  refine (mul_le_mul_of_nonneg_left dim (by (set_option backward.isDefEq.respectTransparency false in
                                             let q2 := z.toSettings
                                             let q3 := q2.G
                                             let q4 := Scale.res q3 (hnatCast m.W)
                                             have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                             let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                             let q7 := Scale.v q3
                                             let q8 := Tropic.Step.one q6
                                             let q9 := Scale.R.val q4
                                             let q10 := hnatCast m.W - q9
                                             have q11 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q8 q10) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx q3 _) (@Canopy.mod _ _ _ (@canopy z m)))
                                             let q13 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val q3 0) q9
                                             let q14 : (Tropic.Basis q6) := { base := 9, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q10) (Tropic.fork q6 1 (fun h => q8) fun h => q13)) (Tropic.fork q6 3 (fun h => q9)
                                               (Tropic.fork q6 4 (fun h => hnatCast m.W) fun h => Tropic.Step.zero q6)) }
                                             have q15 := Tropic.spot_intro q6 q14 4 (hnatCast m.W) 9 rfl rfl
                                             have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q14 0 q10 9 rfl rfl) _ _ (Tropic.spot_intro q6 q14 3 q9 9 rfl rfl) _ _ q15 (Tropic.Op.subRow q6 (hnatCast m.W) q9)
                                             have q17 := Tropic.Lin.ofGood _ _ true q9 false _ _ q15 (trop_hnatCast m.W)
                                             let q29 := Tropic.Step.two q6
                                             have q38 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                             let q39 := q2.bar
                                             have q40 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) q39 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                             have q41 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q39 q8 (And.left q38) (Tropic.Step.cmp_z _ _ _ _ q40)
                                             have q45 := Tropic.Lin.ofZero _ _ false q13 _ (@Tropic.Lin.rzNeg q6 q14 _ (@Tropic.Lin.radd q6 q14 q13 _ (Tropic.spot_intro q6 q14 2 q13 9 rfl rfl) q9 _
                                               (Tropic.spot_intro q6 q14 3 q9 9 rfl rfl) _ _ (@Tropic.spot_intro q6 q14 5 _ 9 rfl rfl) (@Tropic.Op.subRow q6 _ q9)))
                                             have q46 := Tropic.spot_intro q6 q14 5 (Tropic.Step.zero q6) 9 rfl rfl
                                             have q54 := Tropic.checked q6 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))))) 9 rfl rfl
                                             have q56 := fun (q1 : ¬0 ≤ q4) => have q22 := (fun (q21 : Tropic.Good q6 true false q9) => q1 (@Iff.mpr _ _ (@RTrop.le q3 _ q4) q21) :); have q24 := (fun (q12 : ¬Tropic.Promo q6 true q9 q10) =>
                                               have q18 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q14 0 q10 9 rfl rfl) q12 :); have q19 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 9 4)) q17 (Tropic.Pack.swap
                                               (Tropic.Pack.spot (Nat.pow 9 0))) q18 :); have q20 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q16) _ q19 :); (Tropic.Lin.finish q6 q14 true q9 false (Tropic.Pack.spot
                                               (Nat.pow 9 3)) (@Tropic.spot_intro q6 _ 3 q9 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 3)))
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))) q20 0
                                               (@Tropic.checked q6 q14 _ 9 rfl rfl) q22 :) :); have q25 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q24) :); have q28 := (fun (q26 : Tropic.Good q6 false false q9) =>
                                               have q27 := (@Iff.mpr _ (Tropic.Good q6 true false q9) (@RTrop.le q3 0 q4) (Tropic.Step.of_zero q6 q9 false q26) :); (q1 q27 :) :); have q34 := (fun (q31 : @Eq (NSA.Obj.El (fixed ℝ))
                                               (@Scale.R.val q3 0) q9) => have q32 := (Tropic.Step.of_zero q6 q9 false (@Iff.mp _ _ (@Tropic.Op.eqZero q6 q9) q31) :); have q33 := (@Iff.mpr _ (Tropic.Good q6 true false q9)
                                               (@RTrop.le q3 0 q4) q32 :); (q1 q33 :) :); have q35 := (Tropic.Op.impApp _ _ (@Scale.R.gap q3 0 q4) (Iff.mpr (@Iff.refl _) q34) :); have q37 := (fun (q30 : ¬Tropic.Cmp q6 q7 q8 q13) =>
                                               @Iff.mp _ (¬¬Grow q7 1 q13) (@Iff.refl _) q35 (@Iff.mpr _ _ (@Iff.refl _) q30) :); have q42 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q14 1 q8 9 rfl rfl) _ _
                                               (Tropic.spot_intro q6 q14 2 q13 9 rfl rfl) (Classical.byContradiction q37) q41 (Tropic.Mag.rootMark q6 q7) :); have q43 := (Tropic.Mag.weak _ _ _ q29 _ _
                                               (Tropic.spot_intro q6 q14 3 q9 9 rfl rfl) _ _ (Tropic.spot_intro q6 q14 0 q10 9 rfl rfl) q25 q28 (Tropic.Mag.twoMark q6 q7) :); have q49 := (Tropic.Step.cmp_link _ _ _ _
                                               (Classical.byContradiction q37) q41 :); have q51 := (fun (q44 : ¬Tropic.Cmp q6 q29 q13 q9) => have q47 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                               (Tropic.spot_intro q6 q14 3 q9 9 rfl rfl) q44 :); have q48 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Lin.ofGood _ _ false q13 true _ _ q46 rfl)
                                               (Tropic.Pack.spot (Nat.pow 9 3)) q47 :); (Tropic.Lin.finish q6 q14 false q13 true (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.spot_intro q6 q14 2 q13 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                               (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Lin.plus _ _ _ _ _ q45 _ q48) 0 (@Tropic.checked q6 q14 _ 9 rfl rfl) q49 :) :);
                                               have q52 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q14 2 q13 9 rfl rfl) _ _ (Tropic.spot_intro q6 q14 3 q9 9 rfl rfl) (Classical.byContradiction q51) q49
                                               (Tropic.Mag.twoMark q6 q7) :); have q53 := (Tropic.Mag.plus _ _ _ _ q42 _ (Tropic.Mag.plus _ _ _ _ q43 _ q52) :); have q55 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                               (Tropic.spot_intro q6 q14 0 q10 9 rfl rfl) _ _ (Tropic.spot_intro q6 q14 1 q8 9 rfl rfl) q11 (Tropic.Step.cmp_link _ q29 _ _ q25 q28) _ q53 q54 :); (Tropic.Mag.finish _ _ q55 :)
                                             exact Classical.byContradiction q56))).trans (low.trans ?_)
  rw [move_zero,show (Hom.id _).image U = U by ext; simp [Hom.mem_image]]
  linarith only [((m.move m.W).image U).dim_nonneg]

/-- Digit assembly map. -/
def digits : (z.V 1).pow (HFin m.W) ⟶ₕ m.hub :=
  Hom.copi fun i => m.bar (hval i)

def digitSpell : Spell m.digits := by
  have d (i : ℕˢ) := m.hub.descends m.hub (m.grid.slide (base z.n ^ i))
  exact Spell.copi (hA := by exact fun I => plot_fun fun J r x a => legal_auto (Sheets.V z.toSheets 1) J) (hf := by exact fun I => plot_fun fun J r x a => Plot.app (legal_bar m J) (Transfer.Prog.plot_read
    ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty m.W) J) a)))
    (hp := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Spell.legal_comp J) (legal_auto (Sheets.V z.toSheets 1) J)) (legal_auto (hub m) J)) (legal_auto (hub m) J))
                (legal_auto (enter m 1) J)) (Plot.app (Plot.app (Plot.app (Plot.app (Descends.legal_hom J) (legal_auto (hub m) J)) (legal_auto (hub m) J)) (Plot.app (GridMotor.legal_slide m.grid.toGridMotor J) (Transfer.Prog.plot_read
                ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 ^ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty
                (base z.n)) J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ =>
                ℕ) (fixed ℕ) Transfer.Prog.empty m.W) J) a)))))) (plot_proof fun i => d (hval (x i))))) (Plot.app (Plot.app (Plot.app (Plot.app (Spell.legal_ofDesc J) (legal_auto (hub m) J)) (legal_auto (hub m) J)) (Plot.app
                (GridMotor.legal_slide m.grid.toGridMotor J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 ^ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (legal_auto
                (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (base z.n)) J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push
                ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty m.W) J) a)))))) (plot_proof fun i => d (hval (x i))))) (legal_auto (Spell.ofDesc (desc m 1)) J))
    (fun i => (Spell.ofDesc (d (hval i))).comp (Spell.ofDesc (m.desc 1)))

set_option maxHeartbeats 4000000 in
lemma digits_inj : m.digits.Injective := by
  rw [Hom.injective_iff_dim_le_rank,Obj.dim_pi (hA := by exact fun I => plot_fun fun J r x a => legal_auto (Sheets.V z.toSheets 1) J) (fun _ : HFin m.W => z.V 1),
    Scale.sum_const (I := HFin m.W) (z.V 1).dim,hcard_hFin]
  apply m.lower
  intro i hi
  obtain ⟨j,rfl⟩ : ∃ j : HFin m.W, hval j = i := by
    (suffices q0 : ∀ (i capture : ℕ), i < capture → ∃ (j : Fin capture), j.val = i from (by
        set_option backward.isDefEq.respectTransparency false in
        have q29 := fun (q1 : ShelfModel.Stage) => have q27 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 i q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q25 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 m.W q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m.W _ q4 q6 q5 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :);
          have q24 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) < q4 (q9.run i)) => have q19 := (fun (q11 : NSA.Obj.El (HFin m.W)) (q12 : Reidx q9.stage) (q13 : (i : ShelfModel.Sample) → Fin (q4 (q9.run
          (q12.run i)))) (q14 : Rep q12.stage q11 q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m.W _ (fun i => q4 (q9.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx
          (Rep.reidx q5 q9) q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin m.W) _ q11 _ q13 q15 q14 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 m.W q11) _ q16 :); (Transfer.tr_eq _ _
          (hval q11) _ _ _ q17 (Rep.reidx (Rep.reidx q3 q9) q12) :) :); have q20 := (Transfer.tr_ex (HFin m.W) _ (fun j => hval j = i) (fun i j => j.val = q2 (q9.run i)) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ m.W q4 q5 q9))) q19 :); have q22 := (fun (q21 : ShelfModel.Sample) => q0 _ _ (q10 q21) :); (Transfer.doneBase q9.stage _
          (Transfer.finish _ _ q20 q22) :) :); (Transfer.dischargeProof _ _ _ hi _ q8 q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q25 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q27 :)
        exact Transfer.doneClose _ _ q29); clear i hi; intro i capture hi); exact ⟨⟨i,hi⟩,rfl⟩
  rw [digits,Hom.range_copi (hA := by exact fun I => plot_fun fun J r x a => legal_auto (Sheets.V z.toSheets 1) J) (hf := by exact fun I => plot_fun fun J r x a => Plot.app (legal_bar m J) (Transfer.Prog.plot_read
    ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty m.W) J) a)))]
  exact Sub.le_join (fun j => (m.bar (hval j)).range) j

/-- Identification of hub with digits. -/
lemma digits_fill [SectionPage z] : m.digits.Bijective := by
  apply m.digits_inj.bijective
  rw [Lucid.dim m.hub,Obj.dim_pi (hA := by exact fun I => plot_fun fun J r x a => legal_auto (Sheets.V z.toSheets 1) J) (fun _ : HFin m.W => z.V 1),
    Scale.sum_const (I := HFin m.W) (z.V 1).dim,hcard_hFin,z.dim_V_mass (by (set_option backward.isDefEq.respectTransparency false in
                                                                             let q2 := z.toParams
                                                                             have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                             let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                             let q5 := Tropic.Step.one q4
                                                                             have q6 := Tropic.spot_intro q4 ({ base := 3, env := fun h => q5 }) 0 q5 3 rfl rfl
                                                                             have q10 := fun (q8 : ¬Tropic.Good q4 true false q5) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q8)
                                                                             let q13 := q2.toSettings
                                                                             have q14 := @Iff.mp _ (¬Tropic.Cmp q4 (Tropic.Step.two q4) (Scale.v q13.G) q5) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                                                             have q15 := Tropic.Step.cmp_link q4 (Scale.v q13.sharp) (Scale.v q13.G) q5 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q14)
                                                                             have q16 := Tropic.Mag.zero q4 ({ base := 3, env := fun h => q5 }) (Scale.v (Params.d q2))
                                                                             have q17 := Tropic.checked q4 ({ base := 3, env := fun h => q5 }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 3 0)) (Tropic.Pack.swap
                                                                               (Tropic.Pack.spot (Nat.pow 3 0)))) Tropic.Pack.zero) 3 rfl rfl
                                                                             have q19 := fun (q1 : ¬Params.Width q2 1) => have q12 := (fun (q7 : Tropic.Cmp q4 (Scale.v (Params.d q2)) q5 q5) => have q11 := (@And.intro (@LE.le (NSA.Obj.El
                                                                               (fixed ℝ)) _ 0 1) (Scale.Mod (Params.d q2) 1) (Classical.byContradiction q10) q7 :); (q1 q11 :) :);
                                                                               have q18 := (Tropic.Mag.forceOut _ _ _ _ _ _ q6 _ _ q6 q12 q15 _ q16 q17 :); (Tropic.Mag.finish _ _ q18 :)
                                                                             exact Classical.byContradiction q19)),
    Scale.res_one,mul_one]
  exact m.canopy.cap _

/-- Repeat a unit cut on every digit. -/
def spread (U : (z.V 1).Sub) : m.hub.Sub :=
  m.digits.image (U.pow (HFin m.W))

lemma legal_spread : Legal m.spread := by unfold spread; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J) (legal_auto (pow (Sheets.V z.toSheets 1) (HFin m.W)) J)) (legal_auto (hub m) J))
                                            (legal_auto (digits m) J)) (Plot.app (Plot.app (Plot.app (Plot.app (Sub.legal_pow J) (legal_auto (Sheets.V z.toSheets 1) J)) a) (legal_auto (HFin m.W) J)) (plot_proof fun i => instSmallGHFinW m))

lemma spread_mono : Monotone m.spread := fun _ _ h =>
  m.digits.image_mono (by rw [Sub.le_iff]; intro x; rw [Sub.mem_pi (hA := by exact fun I => plot_fun fun J r x a => legal_auto (Sheets.V z.toSheets 1) J)
                            (hU := by rename_i p4_1 p4_2; exact fun I => plot_fun fun J r x a => legal_auto p4_1 J),Sub.mem_pi (hA := by exact fun I => plot_fun fun J r x a => legal_auto (Sheets.V z.toSheets 1) J)
                            (hU := by rename_i p4_1 p4_2; exact fun I => plot_fun fun J r x a => legal_auto p4_2 J)]; exact fun a i => h (a i))

lemma dim_spread (U) : (m.spread U).dim = z.G.res m.W * U.dim := by
  rw [spread,m.digits_inj.dim_image,Sub.dim_pi (hA := by exact fun I => plot_fun fun J r x a => legal_auto (Sheets.V z.toSheets 1) J) (hU := by exact fun I => plot_fun fun J r x a => legal_auto U J) (fun _ : HFin m.W => U),
    Scale.sum_const,hcard_hFin]

lemma height_spread (U : (z.V 1).Sub) (h : z.height U.zone = 0) :
    z.height (m.spread U).zone = 0 := by
  apply le_antisymm _ (z.Q.ht_isWeight.nonneg _)
  rw [spread,← m.digitSpell.hom,Descends.zone_image,Lucid.den]
  simp only [sup_bot_eq]
  refine (z.Q.ht_isWeight.image_le ..).trans ?_
  change z.Q.ht U.zone = 0 at h
  rw [Sub.zone_pi (hA := by exact fun I => plot_fun fun J r x a => legal_auto (Sheets.V z.toSheets 1) J) (hU := by exact fun I => plot_fun fun J r x a => legal_auto U J) (U := fun _ : HFin m.W => U),
    z.Q.ht_isWeight.pi (hW := by exact fun I => plot_fun fun J r x a => legal_auto (Sheets.V z.toSheets 1).wire J) (hU := by exact fun I => plot_fun fun J r x a => legal_auto U.zone J) (fun _ : HFin m.W =>
      U.zone),Scale.sum_const,h,mul_zero]

lemma mem_spread (U) (a : ((z.V 1).pow (HFin m.W)).El ⊤) :
    m.digits a ∈ₕ m.spread U ↔ ∀ i, a.eval i ∈ₕ U := by
  exact of_eq_true
          (Eq.trans
            (congrFun'
              (congrArg Iff
                (Eq.trans (propext Hom.mem_image)
                  (Eq.trans
                    (congrArg Exists
                      (funext fun x =>
                        congr
                          (congrArg And
                            (propext
                              (Sub.mem_pi
                                (id fun I => plot_fun fun J r x a => legal_auto (Sheets.V z.toSheets 1) J)
                                (id fun I => plot_fun fun J r x a => legal_auto U J))))
                          (propext (Hom.Injective.eq_iff (digits_inj m)))))
                    (propext exists_eq_right))))
              (∀ (i : NSA.Obj.El (HFin m.W)), Sub.contains U (El.eval a i)))
            (iff_self (∀ (i : NSA.Obj.El (HFin m.W)), Sub.contains U (El.eval a i))))

lemma spread_join (U) :
    m.spread U = ⋁ₕ i : HFin m.W, (m.bar (hval i)).image U :=
  Hom.image_copi_pi (hA := by exact fun I => plot_fun fun J r x a => legal_auto (Sheets.V z.toSheets 1) J) (hf := by exact fun I => plot_fun fun J r x a => Plot.app (legal_bar m J) (Transfer.Prog.plot_read
    ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty m.W) J) a)))
    (hU := by exact fun I => plot_fun fun J r x a => legal_auto U J) ..

set_option maxHeartbeats 4000000 in
lemma bar_into (U) (i : ℕˢ) : (m.bar i).image U ≤ m.spread U := by
  rcases lt_or_ge i m.W with lt | ge
  · obtain ⟨j,rfl⟩ : ∃ j : HFin m.W, hval j = i := by
      (suffices q0 : ∀ (x6 : ℕ), ∀ (capture : ℕ), (@LT.lt ℕ instDistribLatticeOfLinearOrder.toSemilatticeInf.toLT x6 capture) → ∃ (j : Fin capture), j.val = x6 from (by
          set_option backward.isDefEq.respectTransparency false in
          have q29 := fun (q1 : ShelfModel.Stage) => have q27 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 i q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q2 (@Transfer.Prog.models_empty q1) q3 :);
            have q25 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 m.W q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m.W _ q4 q6 q5 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :);
            have q24 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) < q4 (q9.run i)) => have q19 := (fun (q11 : NSA.Obj.El (HFin m.W)) (q12 : Reidx q9.stage) (q13 : (i : ShelfModel.Sample) → Fin (q4 (q9.run
            (q12.run i)))) (q14 : Rep q12.stage q11 q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m.W _ (fun i => q4 (q9.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx
            (Rep.reidx q5 q9) q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin m.W) _ q11 _ q13 q15 q14 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 m.W q11) _ q16 :); (Transfer.tr_eq _ _
            (hval q11) _ _ _ q17 (Rep.reidx (Rep.reidx q3 q9) q12) :) :); have q20 := (Transfer.tr_ex (HFin m.W) _ (fun j => hval j = i) (fun i j => j.val = q2 (q9.run i)) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
            (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ m.W q4 q5 q9))) q19 :); have q22 := (fun (q21 : ShelfModel.Sample) => q0 _ _ (q10 q21) :); (Transfer.doneBase q9.stage _
            (Transfer.finish _ _ q20 q22) :) :); (Transfer.dischargeProof _ _ _ lt _ q8 q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q25 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q27 :)
          exact Transfer.doneClose _ _ q29); clear i lt; intro i capture lt); exact ⟨⟨i,lt⟩,rfl⟩
    rw [spread_join]
    exact Sub.le_join (fun j => (m.bar (hval j)).image U) j
  · rw [m.bar_tail ge,Hom.image_le_iff]; simp

lemma act_stable (U) (f : m.hub ⟶ₕ m.hub)
    (h : ∀ i, i < m.W → (f.comp (m.bar i)).image U ≤ m.spread U) :
    f.image (m.spread U) ≤ m.spread U := by
  rw [Hom.image_le]
  conv_lhs => rw [spread_join]
  refine Sub.join_le (hU := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J) (legal_auto (Sheets.V z.toSheets 1) J)) (legal_auto (hub m) J)) (Plot.app (legal_bar m J)
                                 (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto
                                 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty m.W) J) a)))) (legal_auto U J)) ?_
  intro i
  rw [← Hom.image_le,← Hom.image_comp]
  exact h _ (Runner.val_lt i)

lemma move_stable (U) (i) : (m.move i).image (m.spread U) ≤ m.spread U :=
  m.act_stable U _ fun _ _ => by rw [← bar_add]; exact m.bar_into ..

end Marquee
end OAI.NumberTheory.RankCircuits.Square
