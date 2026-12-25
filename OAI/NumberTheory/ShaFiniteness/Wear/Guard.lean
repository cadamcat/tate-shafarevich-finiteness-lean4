-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Wear.Sleeve
public import OAI.NumberTheory.ShaFiniteness.Wear.Twist
import OAI.NumberTheory.EllipticRank.Shield.Main

/-!
# Station comparison by upstream Wear
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Init.Play
open Filter OAI.NumberTheory.RankCircuits NSA Growth HX OAI.NumberTheory.RankCircuits.Square

set_option synthInstance.maxSize 4096

open Shield

section
variable {z : Plates true} [Pages z] [HIdx z.L] (t : Deck z)

omit [Pages z] [HIdx z.L] in
private theorem branch_one (x : z.branch) : x * 1 = 1 * x := by (suffices q0 : ∀ (capture : StationField), ∀ (x4 : Type), ∀ (x5 : Finite x4), ∀ (x6 : (@AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _
                                                                   (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩)) (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩))) → Matrix x4 x4 capture.K), @Eq
                                                                   ((@AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩)) (@DivisionRing.toRatAlgebra capture.K _
                                                                   (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩))) → Matrix x4 x4 capture.K) (@HMul.hMul ((@AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _
                                                                   (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩)) (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩))) → Matrix x4 x4 capture.K)
                                                                   ((@AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩)) (@DivisionRing.toRatAlgebra capture.K _
                                                                   (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩))) → Matrix x4 x4 capture.K) ((@AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1
                                                                   ⟨PUnit.unit, capture⟩)) (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩))) → Matrix x4 x4 capture.K) (@instHMul
                                                                   ((@AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩)) (@DivisionRing.toRatAlgebra capture.K _
                                                                   (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩))) → Matrix x4 x4 capture.K) (@Pi.instMul (@AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _
                                                                   (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩)) (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩))) (fun a => Matrix x4 x4 capture.K) (fun
                                                                   (i : @AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩)) (@DivisionRing.toRatAlgebra capture.K _
                                                                   (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩))) => @Matrix.instMulOfFintypeOfAddCommMonoid x4 capture.K (@Fintype.ofFinite x4 (@NF.instMulElArrMatOfHFinite._proof_1 (@Sigma.mk
                                                                   ((ρ : { ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField // Finite ρ.1.2 }) × (ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K)) (fun ρ =>
                                                                   ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (@Sigma.mk ({ ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField // Finite ρ.1.2 }) (fun ρ =>
                                                                   ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (@Subtype.mk ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Finite ρ.1.2) (@Sigma.mk
                                                                   ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => StationField) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Type) (@Sigma.mk (PUnit.{1}) (fun ρ => Type) PUnit.unit
                                                                   (@AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩)) (@DivisionRing.toRatAlgebra capture.K _
                                                                   (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩)))) x4) capture) x5) x6) (@OfNat.ofNat ((@AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _
                                                                   (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩)) (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩))) → Matrix x4 x4 capture.K) (nat_lit 1)
                                                                   (@One.toOfNat1 ((@AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩))
                                                                   (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩))) → Matrix x4 x4 capture.K) (@Pi.instOne (@AlgEquiv ℚ capture.K capture.K _ _ _
                                                                   (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩)) (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩))) (fun a =>
                                                                   Matrix x4 x4 capture.K) (fun (x8 : @AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩))
                                                                   (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩))) => @Matrix.one x4 capture.K (fun a b => Classical.propDecidable
                                                                   (a = b)) _ _))))))) _ _))) x6 (@OfNat.ofNat ((@AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩))
                                                                   (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩))) → Matrix x4 x4 capture.K) (nat_lit 1) (@One.toOfNat1
                                                                   ((@AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩)) (@DivisionRing.toRatAlgebra capture.K _
                                                                   (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩))) → Matrix x4 x4 capture.K) (@Pi.instOne (@AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _
                                                                   (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩)) (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩))) (fun a => Matrix x4 x4 capture.K) (fun
                                                                   (i : @AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩)) (@DivisionRing.toRatAlgebra capture.K _
                                                                   (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩))) => @Matrix.one x4 capture.K (fun a b => Classical.propDecidable (a = b)) _ _))))) (@HMul.hMul
                                                                   ((@AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩)) (@DivisionRing.toRatAlgebra capture.K _
                                                                   (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩))) → Matrix x4 x4 capture.K) ((@AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1
                                                                   ⟨PUnit.unit, capture⟩)) (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩))) → Matrix x4 x4 capture.K) ((@AlgEquiv ℚ capture.K capture.K _ _ _
                                                                   (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩)) (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1
                                                                   ⟨PUnit.unit, capture⟩))) → Matrix x4 x4 capture.K) (@instHMul ((@AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1
                                                                   ⟨PUnit.unit, capture⟩)) (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩))) → Matrix x4 x4 capture.K) (@Pi.instMul
                                                                   (@AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩)) (@DivisionRing.toRatAlgebra capture.K _
                                                                   (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩))) (fun a => Matrix x4 x4 capture.K) (fun (i : @AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _
                                                                   (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩)) (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩))) =>
                                                                   @Matrix.instMulOfFintypeOfAddCommMonoid x4 capture.K (@Fintype.ofFinite x4 (@NF.instMulElArrMatOfHFinite._proof_1 (@Sigma.mk
                                                                   ((ρ : { ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField // Finite ρ.1.2 }) × (ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K)) (fun ρ =>
                                                                   ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (@Sigma.mk ({ ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField // Finite ρ.1.2 }) (fun ρ =>
                                                                   ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (@Subtype.mk ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Finite ρ.1.2) (@Sigma.mk
                                                                   ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => StationField) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Type) (@Sigma.mk (PUnit.{1}) (fun ρ => Type) PUnit.unit
                                                                   (@AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩)) (@DivisionRing.toRatAlgebra capture.K _
                                                                   (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩)))) x4) capture) x5) (@OfNat.ofNat ((@AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1
                                                                   ⟨PUnit.unit, capture⟩)) (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩))) → Matrix x4 x4 capture.K) (nat_lit 1) (@One.toOfNat1
                                                                   ((@AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩)) (@DivisionRing.toRatAlgebra capture.K _
                                                                   (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩))) → Matrix x4 x4 capture.K) (@Pi.instOne (@AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _
                                                                   (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩)) (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩))) (fun a => Matrix x4 x4 capture.K) (fun
                                                                   (x8 : @AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩)) (@DivisionRing.toRatAlgebra capture.K _
                                                                   (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩))) => @Matrix.one x4 capture.K (fun a b => Classical.propDecidable (a = b)) _ _))))) x6))) _ _))) (@OfNat.ofNat
                                                                   ((@AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩)) (@DivisionRing.toRatAlgebra capture.K _
                                                                   (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩))) → Matrix x4 x4 capture.K) (nat_lit 1) (@One.toOfNat1 ((@AlgEquiv ℚ capture.K capture.K _ _ _
                                                                   (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩)) (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1
                                                                   ⟨PUnit.unit, capture⟩))) → Matrix x4 x4 capture.K) (@Pi.instOne (@AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1
                                                                   ⟨PUnit.unit, capture⟩)) (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩))) (fun a => Matrix x4 x4 capture.K) (fun
                                                                   (i : @AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩)) (@DivisionRing.toRatAlgebra capture.K _
                                                                   (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩))) => @Matrix.one x4 capture.K (fun a b => Classical.propDecidable (a = b)) _ _)))) x6) from (by
                                                                    set_option backward.isDefEq.respectTransparency false in
                                                                    let q4 := z.toParams
                                                                    let q5 := q4.k
                                                                    let q8 := q4.L
                                                                    let q12 := NF.Gal q5
                                                                    have q23 := @NF.instMulElArrMatOfHFinite._proof_2 q5 q12 _ (Settings.finite q4.toSettings) x 1
                                                                    let q30 := Arr q12 (NF.mat q5 q8 q8)
                                                                    have q34 := @NF.instMulElArrMatOfHFinite._proof_2 q5 q12 _ (Settings.finite q4.toSettings) 1 x
                                                                    have q49 := fun (q1 : ShelfModel.Stage) => have q47 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q5 q2) => have q45 := (fun (q6 : ShelfModel.Sample → Type)
                                                                      (q7 : Rep q1 q8 q6) => have q9 := (Transfer.tr_fact (IsHFinite q8) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ q8 _ q6
                                                                      (@Transfer.Prog.models_empty q1) q7)) :); have q43 := (fun (q10 : Reidx q1) (q11 : ∀ (i : ShelfModel.Sample), Finite (q6 (q10.run i))) =>
                                                                      have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q12 _ (fun i => Gal((q2 (q10.run i)).K/ℚ)) (@Transfer.Prog.models_empty q10.stage)
                                                                      (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q5 _ _ (@Transfer.Prog.models_empty q10.stage)
                                                                      (@Rep.reidx q1 _ _ _ q2 q3 q10))) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q8 _ (fun i => q6 (q10.run i))
                                                                      (@Transfer.Prog.models_empty q10.stage) (@Rep.reidx q1 _ _ _ q6 q7 q10) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q8 _
                                                                      (fun i => q6 (q10.run i)) q14 (@Rep.reidx q1 _ _ _ q6 q7 q10) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q5 _ (fun i =>
                                                                      q2 (q10.run i)) q15 (Rep.reidx q3 q10) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q16 :);
                                                                      have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Params.mat q4) _ (fun i => Matrix (q6 (q10.run i)) (q6 (q10.run i)) (q2
                                                                      (q10.run i)).K) q13 q17 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q18 :); have q41 := (fun (q20 : Reidx q10.stage)
                                                                      (q21 : (i : ShelfModel.Sample) → Gal((q2 (q10.run (q20.run i))).K/ℚ) → Matrix (q6 (q10.run (q20.run i))) (q6 (q10.run (q20.run i))) (q2 (q10.run (q20.run i))).K)
                                                                      (q22 : Rep q20.stage x q21) => have q25 := (fun (q24 : ShelfModel.Sample) => q11 (q20.run q24) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                      (GermKit.U.standard Type) _ q12 _ (fun i => Gal((q2 (q10.run (q20.run i))).K/ℚ)) (@Transfer.Prog.models_empty q20.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
                                                                      (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q5 _ _ (@Transfer.Prog.models_empty q20.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx q3 q10) q20))) :);
                                                                      have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q8 _ (fun i => q6 (q10.run (q20.run i))) q26 (@Rep.reidx _ _ _ _ _
                                                                      (@Rep.reidx q1 _ _ _ q6 q7 q10) q20) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q5 _ (fun i => q2 (q10.run
                                                                      (q20.run i))) q27 (@Rep.reidx _ _ _ _ _ (Rep.reidx q3 q10) q20) :); have q29 := (@Transfer.Prog.models_assumeProof q20.stage
                                                                      ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Finite ρ.1.2) _ (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => StationField)
                                                                      (fixed StationField) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                                      (GermKit.U.standard Type) Transfer.Prog.empty q12) q8) q5) (Settings.finite q4.toSettings) (fun i => ⟨⟨⟨PUnit.unit, Gal((q2 (q10.run (q20.run i))).K/ℚ)⟩, q6 (q10.run
                                                                      (q20.run i))⟩, q2 (q10.run (q20.run i))⟩) q25 q28 :); have q31 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                      ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) q30 _ x _ q21 q29 q22 :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instOneElArrMat._proof_1 q5 q12 q8) _ q28 :);
                                                                      have q33 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q30 _ 1 _ (fun (i : ShelfModel.Sample) => @OfNat.ofNat (Gal((q2
                                                                      (q10.run (q20.run i))).K/ℚ) → Matrix (q6 (q10.run (q20.run i))) (q6 (q10.run (q20.run i))) (q2 (q10.run (q20.run i))).K) (nat_lit 1) (@One.toOfNat1 (Gal((q2 (q10.run
                                                                      (q20.run i))).K/ℚ) → Matrix (q6 (q10.run (q20.run i))) (q6 (q10.run (q20.run i))) (q2 (q10.run (q20.run i))).K) (@Pi.instOne (Gal((q2 (q10.run (q20.run i))).K/ℚ))
                                                                      (fun a => Matrix (q6 (q10.run (q20.run i))) (q6 (q10.run (q20.run i))) (q2 (q10.run (q20.run i))).K) (fun (x36 : Gal((q2 (q10.run (q20.run i))).K/ℚ)) => @Matrix.one (q6
                                                                      (q10.run (q20.run i))) ((q2 (q10.run (q20.run i))).K) (fun a b => Classical.propDecidable (a = b)) _ _)))) q31 q32 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ q34 _
                                                                      (@Transfer.Prog.models_push _ _ _ q30 _ x _ q21 (@Transfer.Prog.models_push _ _ _ q30 _ _ _ _ q29 q32) q22) :); have q36 := (Transfer.tr_eq _ _ _ _ _ _
                                                                      (Transfer.Prog.rep_read _ _ _ _ _ q23 _ q33) q35 :); have q39 := (fun (q37 : ShelfModel.Sample) => q0 (q2 (q10.run (q20.run q37))) _ (q11 (q20.run q37)) (q21 q37) :);
                                                                      (Transfer.doneBase q20.stage _ (Transfer.finish _ _ q36 q39) :) :); (Transfer.discharge _ _ (Params.branch q4) _ _ q19 q41 :) :); (Transfer.dischargeProof _ _ _ (id
                                                                      (Settings.finite q4.toSettings)) _ q9 q43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q45 :) :);
                                                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q47 :)
                                                                    exact Transfer.doneClose _ _ q49); clear x; intro capture capture capture x); funext σ; simp

omit [Pages z] [HIdx z.L] in
private theorem mat_one (x : z.mat) : x * 1 = 1 * x := by (suffices q0 : ∀ (capture : Type), ∀ (x4 : StationField), ∀ (x5 : Finite capture), ∀ (x6 : Matrix capture capture x4.K), @Eq (Matrix capture capture x4.K) (@HMul.hMul
                                                             (Matrix capture capture x4.K) (Matrix capture capture x4.K) (Matrix capture capture x4.K) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid capture capture capture x4.K
                                                             (@Fintype.ofFinite capture (@NF.instHMulElMatOfHFinite._proof_3 (@Sigma.mk
                                                             ((ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) × Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (fun ρ =>
                                                             Matrix ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) (⟨⟨⟨⟨⟨⟨PUnit.unit, capture⟩, capture⟩, x4⟩, capture⟩, x5⟩, x6⟩) (@OfNat.ofNat (Matrix capture capture x4.K) (nat_lit 1) (@One.toOfNat1
                                                             (Matrix capture capture x4.K) (@Matrix.one capture x4.K (fun a b => Classical.propDecidable (a = b)) _ _)))))) _ _) x6 (@OfNat.ofNat (Matrix capture capture x4.K) (nat_lit 1)
                                                             (@One.toOfNat1 (Matrix capture capture x4.K) (@Matrix.one capture x4.K (fun a b => Classical.propDecidable (a = b)) _ _)))) (@HMul.hMul (Matrix capture capture x4.K)
                                                             (Matrix capture capture x4.K) (Matrix capture capture x4.K) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid capture capture capture x4.K (@Fintype.ofFinite capture
                                                             (@NF.instHMulElMatOfHFinite._proof_3 (@Sigma.mk
                                                             ((ρ : { ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) × Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (fun ρ =>
                                                             Matrix ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) (@Sigma.mk ({ ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type // Finite ρ.1.1.2 }) (fun ρ =>
                                                             Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (⟨⟨⟨⟨⟨PUnit.unit, capture⟩, capture⟩, x4⟩, capture⟩, x5⟩) (@OfNat.ofNat (Matrix capture capture x4.K) (nat_lit 1) (@One.toOfNat1
                                                             (Matrix capture capture x4.K) (@Matrix.one capture x4.K (fun a b => Classical.propDecidable (a = b)) _ _)))) x6))) _ _) (@OfNat.ofNat (Matrix capture capture x4.K) (nat_lit 1)
                                                             (@One.toOfNat1 (Matrix capture capture x4.K) (@Matrix.one capture x4.K (fun a b => Classical.propDecidable (a = b)) _ _))) x6) from (by
                                                              set_option backward.isDefEq.respectTransparency false in
                                                              let q4 := z.toParams
                                                              let q5 := q4.L
                                                              let q8 := fixed StationField
                                                              let q9 := q4.k
                                                              have q20 := @NF.instHMulElMatOfHFinite._proof_2 q9 q5 _ q5 (Settings.finite q4.toSettings) x 1
                                                              let q28 := NF.mat q9 q5 q5
                                                              have q32 := @NF.instHMulElMatOfHFinite._proof_2 q9 q5 _ q5 (Settings.finite q4.toSettings) 1 x
                                                              have q47 := fun (q1 : ShelfModel.Stage) => have q45 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q5 q2) => have q10 := (Transfer.tr_fact (IsHFinite q5) _
                                                                (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ q5 _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q43 := (fun
                                                                (q6 : ShelfModel.Sample → StationField) (q7 : Rep q1 q9 q6) => have q41 := (fun (q11 : Reidx q1) (q12 : ∀ (i : ShelfModel.Sample), Finite (q2 (q11.run i))) =>
                                                                have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _ (fun i => q2 (q11.run i)) (@Transfer.Prog.models_empty q11.stage)
                                                                (@Rep.reidx q1 _ _ _ q2 q3 q11) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _ (fun i => q2 (q11.run i)) q13
                                                                (@Rep.reidx q1 _ _ _ q2 q3 q11) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => StationField) q8 _ q9 _ (fun i => q6 (q11.run i)) q14 (Rep.reidx q7 q11) :);
                                                                have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q15 :); have q39 := (fun (q17 : Reidx q11.stage) (q18 : (i : ShelfModel.Sample) → Matrix (q2
                                                                (q11.run (q17.run i))) (q2 (q11.run (q17.run i))) (q6 (q11.run (q17.run i))).K) (q19 : Rep q17.stage x q18) => have q22 := (fun (q21 : ShelfModel.Sample) => q12
                                                                (q17.run q21) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _ (fun i => q2 (q11.run (q17.run i)))
                                                                (@Transfer.Prog.models_empty q17.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q2 q3 q11) q17) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                (GermKit.U.standard Type) _ q5 _ (fun i => q2 (q11.run (q17.run i))) q23 (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q2 q3 q11) q17) :); have q25 := (Transfer.Prog.models_push _
                                                                (fun ρ => StationField) q8 _ q9 _ (fun i => q6 (q11.run (q17.run i))) q24 (@Rep.reidx _ q8 _ _ _ (Rep.reidx q7 q11) q17) :); have q26 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                Type) (GermKit.U.standard Type) _ q5 _ (fun i => q2 (q11.run (q17.run i))) q25 (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q2 q3 q11) q17) :);
                                                                have q27 := (@Transfer.Prog.models_assumeProof q17.stage ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × Type) (fun ρ => Finite ρ.1.1.2) _ (Transfer.Prog.push
                                                                ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
                                                                StationField) q8 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                                (GermKit.U.standard Type) Transfer.Prog.empty q5) q5) q9) q5) (Settings.finite q4.toSettings) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q11.run (q17.run i))⟩, q2 (q11.run (q17.run i))⟩, q6
                                                                (q11.run (q17.run i))⟩, q2 (q11.run (q17.run i))⟩) q22 q26 :); have q29 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                Matrix ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q28 _ x _ q18 q27 q19 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instOneElMat._proof_1 q9 q5) _
                                                                (@Transfer.Prog.models_push _ _ _ q8 _ q9 _ _ q23 (@Rep.reidx _ q8 _ _ _ (Rep.reidx q7 q11) q17)) :); have q31 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                Matrix ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) q28 _ 1 _ (fun (i : ShelfModel.Sample) => @OfNat.ofNat (Matrix (q2 (q11.run (q17.run i))) (q2 (q11.run (q17.run i))) (q6 (q11.run
                                                                (q17.run i))).K) (nat_lit 1) (@One.toOfNat1 (Matrix (q2 (q11.run (q17.run i))) (q2 (q11.run (q17.run i))) (q6 (q11.run (q17.run i))).K) (@Matrix.one (q2 (q11.run (q17.run i)))
                                                                ((q6 (q11.run (q17.run i))).K) (fun a b => Classical.propDecidable (a = b)) _ _))) q29 q30 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ q32 _
                                                                (@Transfer.Prog.models_push _ _ _ q28 _ x _ q18 (@Transfer.Prog.models_push _ _ _ q28 _ _ _ _ q27 q30) q19) :); have q34 := (Transfer.tr_eq _ _ _ _ _ _
                                                                (Transfer.Prog.rep_read _ _ _ _ _ q20 _ q31) q33 :); have q37 := (fun (q35 : ShelfModel.Sample) => q0 _ (q6 (q11.run (q17.run q35))) (q12 (q17.run q35)) (q18 q35) :);
                                                                (Transfer.doneBase q17.stage _ (Transfer.finish _ _ q34 q37) :) :); (Transfer.discharge _ _ (Params.mat q4) _ _ q16 q39 :) :); (Transfer.dischargeProof _ _ _ (id
                                                                (Settings.finite q4.toSettings)) _ q10 q41 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q43 :) :);
                                                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q45 :)
                                                              exact Transfer.doneClose _ _ q47); clear x; intro capture capture capture x); simp

private theorem pivot : t.Pivot t.spin 1 where
  flies := t.flies_spin ..
  integral := z.ok_one.integralAt _
  cross := by rw [z.vert_one]; exact branch_one _
  bij := by
    rw [Deck.vert,z.verY_one t.live t.has z.valid_sep]
    exact (1 : t.Sep.Aut).bijective
  encode := mat_one _
  mask _ := mat_one _

private abbrev pushed := t.br (t.spin * z.vert (z.front t.E))

private theorem pushed_eq : pushed t = (t.br t.spin).comp t.encode :=
  z.brY_mul t.live t.has z.valid_sep z.valid_sep z.valid_sep (t.flies_spin ..) (t.flies ..)

private theorem pushed_injective : (pushed t).Injective := by
  rw [pushed_eq]
  exact (t.gw_bij t.live).1.comp (t.E_bij t.live z.valid_sep).1

private theorem pushed_le (h : Shield.Wear z) {lo hi V W} (k : t.Sleeve lo hi V W) :
    ((pushed t).image W).leak t.C.range ≤ V.leak t.C.range := by
  rw [pushed_eq,Hom.image_comp]
  exact (h t _ 1 (pivot t) _ _ _ _ k).trans_eq (t.encode_leak V)

end

theorem guarded (u : Play) : u.Guarded := by
  intro s p ι _ g lo hi k
  have e : u.tint s p (g.G 0) = pushed (u.deck g s p) := by
    rw [tint,playY,u.pal_twist]
    rfl
  have i : (u.tint s p (g.G 0)).Injective := by
    rw [e]; exact pushed_injective _
  rw [faded,faded,←u.paint_image s p (g.Ggood 0) i,e]
  exact pushed_le (u.deck g s p) (wear u.history) (u.sleeve g p lo hi k)

end OAI.NumberTheory.ShaFiniteness.Init.Play
