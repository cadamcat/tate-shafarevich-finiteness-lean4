-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Geo.Loupe

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open OAI.NumberTheory.RankCircuits NSA Growth HX HX.Obj
open Housing
open scoped Classical
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx}

def gap (p : (fixed Stage)) (G : Scale) (k : ℕ) := 1/(G.res (Abar p))^k

variable {p : (fixed Stage)}
open scoped Track SAM.Clock

def rate (f : Steps p) : ℝˢ := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Step (delta% ρ.2)) (fun ρ => ℝ) (fun ρ => Rise.beta (Step.r (delta% ρ.2))) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Step (delta% ρ.2))
  (Steps p) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) f) (fixed ℝ) (by
                                   (set_option backward.isDefEq.respectTransparency false in
                                    have q15 := fun (q1 : ShelfModel.Stage) => have q13 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q10 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Step (q2 (q4.run i)))
                                      (q6 : Rep q4.stage f q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                                      have q8 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ q5 q7 q6 :); have q9 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Rise.beta (Step.r ρ.2)) _ (fixed ℝ) _ q8
                                      (@Transfer.tr_std q4.stage Type ℝ) :); (Transfer.doneBase q4.stage _ q9 :) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                      have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q11 :); (Transfer.discharge _ _ _ _ _ q12 q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q13 :)
                                    exact Transfer.doneClose _ _ q15))
def keep (f : Steps p) : Tests p ⟶ᵢ IPred (Points p) := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Step (delta% ρ.2)) (fun ρ => Fin (Stage.tests (delta% (delta% ρ.1).2)) → Mask (delta% (delta% ρ.1).2)) (fun ρ => Step.theta
  (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Step (delta% ρ.2)) (Steps p) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) f) (Arr (Tests p) (IPred (Points p))) (by
                                                            (set_option backward.isDefEq.respectTransparency false in
                                                             have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q19 := (fun (q4 : Reidx q1)
                                                               (q5 : (i : ShelfModel.Sample) → Step (q2 (q4.run i))) (q6 : Rep q4.stage f q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2
                                                               (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (tests._proof_1 p) _ q7 :);
                                                               have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (tests p) _ (fun i => Stage.tests (q2 (q4.run i))) (@Transfer.Prog.models_empty q4.stage) q8 :);
                                                               have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Tests p) _
                                                               (fun i => Fin (Stage.tests (q2 (q4.run i)))) (@Transfer.Prog.models_empty q4.stage) q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
                                                               (Points p) _ (fun i => Node (q2 (q4.run i))) (@Transfer.Prog.models_empty q4.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q7) :); have q13 := (Transfer.Prog.models_push _
                                                               (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q12 (@Transfer.tr_std q4.stage Type Prop) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                               ρ.1.2 → ρ.2) _ _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (IPred (Points p)) _ (fun i => Node (q2
                                                               (q4.run i)) → Prop) q11 q14 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2)
                                                               (Steps p) _ f _ q5 q7 q6 :); have q18 := (@Transfer.Prog.fits q4.stage ((ρ : (_ : PUnit.{1}) × Stage) × Step ρ.2) (fun ρ => Fin (Stage.tests ρ.1.2) → Mask ρ.1.2) (fun ρ =>
                                                               Step.theta ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Step ρ.2) (Steps p) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
                                                               (fixed Stage) Transfer.Prog.empty p) f) (Arr (Tests p) (IPred (Points p))) (fun i => ⟨⟨PUnit.unit, q2 (q4.run i)⟩, q5 i⟩) q17 q16 :); (Transfer.doneBase q4.stage _ q18 :) :);
                                                               have q20 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                               Step ρ.2) _ _ q20 :); (Transfer.discharge _ _ _ _ _ q21 q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q22 :)
                                                             exact Transfer.doneClose _ _ q24))
def good (f : Steps p) : IPred (Points p) := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Step (delta% ρ.2)) (fun ρ => Mask (delta% (delta% ρ.1).2)) (fun ρ => Step.ok (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage)
  (fun ρ => Step (delta% ρ.2)) (Steps p) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) f) (IPred (Points p)) (by
                                                 (set_option backward.isDefEq.respectTransparency false in
                                                  have q18 := fun (q1 : ShelfModel.Stage) => have q16 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q13 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Step (q2
                                                    (q4.run i))) (q6 : Rep q4.stage f q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Points p) _ (fun i => Node (q2 (q4.run i)))
                                                    (@Transfer.Prog.models_empty q4.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q4.stage)
                                                    (@Rep.reidx q1 _ _ p q2 q3 q4))) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q7
                                                    (@Transfer.tr_std q4.stage Type Prop) :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                                                    (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2)
                                                    (Steps p) _ f _ q5 q10 q6 :); have q12 := (@Transfer.Prog.fits q4.stage ((ρ : (_ : PUnit.{1}) × Stage) × Step ρ.2) (fun ρ => Mask ρ.1.2) (fun ρ => Step.ok ρ.2) (Transfer.Prog.push
                                                    ((_ : PUnit.{1}) × Stage) (fun ρ => Step ρ.2) (Steps p) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) f) (IPred (Points p)) (fun i => ⟨⟨PUnit.unit, q2
                                                    (q4.run i)⟩, q5 i⟩) q11 q9 :); (Transfer.doneBase q4.stage _ q12 :) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
                                                    (@Transfer.Prog.models_empty q1) q3 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q14 :); (Transfer.discharge _ _ _ _ _ q15 q13 :) :);
                                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q16 :)
                                                  exact Transfer.doneClose _ _ q18))

open scoped Stage Rise in
set_option maxHeartbeats 4000000 in
/-- Retention readable in the sense required for amplification. -/
theorem reads (f : Steps p) (d : Tests p) : SAM.Reads (reso p) (poseX f) (good f) (keep f d) := by
  refine ⟨(Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Rise.Stamp (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)), ?_, 
                               (Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Step (delta% ρ.2)) × Fin (Stage.tests (delta% (delta% ρ.1).2))) (fun ρ => ℕ → Node (delta% (delta% (delta% ρ.1).1).2) → Rise.Stamp
                                  (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => Step.scan (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Step (delta% ρ.2)) (fun ρ => Fin (Stage.tests
                                  (delta% (delta% ρ.1).2))) (Tests p) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Step (delta% ρ.2)) (Steps p) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
                                  (fixed Stage) Transfer.Prog.empty p) f) d) (Arr (fixed ℕ) (Arr (Points p) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Rise.Stamp (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
                                  (fixed Stage) Transfer.Prog.empty p)))) (by
                                   (set_option backward.isDefEq.respectTransparency false in
                                    let q17 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Rise.Stamp ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)
                                    let q22 := Arr (Points p) q17
                                    have q32 := fun (q1 : ShelfModel.Stage) => have q30 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q27 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Step (q2 (q4.run i)))
                                      (q6 : Rep q4.stage f q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                                      have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (tests._proof_1 p) _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (tests p) _ (fun i => Stage.tests (q2 (q4.run i)))
                                      (@Transfer.Prog.models_empty q4.stage) q8 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q9 :); have q26 := (fun (q11 : Reidx q4.stage) (q12 : (i : ShelfModel.Sample) → Fin
                                      (Stage.tests (q2 (q4.run (q11.run i))))) (q13 : Rep q11.stage d q12) => have q14 := (@Transfer.Prog.models_push q11.stage ((ρ : (_ : PUnit.{1}) × Stage) × Step ρ.2) (fun ρ => Fin (Stage.tests ρ.1.2))
                                      (Tests p) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Step ρ.2) (Steps p) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) f) d (fun i => ⟨⟨PUnit.unit, q2
                                      (q4.run (q11.run i))⟩, q5 (q11.run i)⟩) q12 (@Transfer.Prog.models_push _ _ _ _ _ f _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ p _
                                      (Rep.reidx q3 q4) q11)) (@Rep.reidx _ _ _ f q5 q6 q11)) q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ)
                                      (@Transfer.Prog.models_empty q11.stage) (@Transfer.tr_std q11.stage Type ℕ) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Points p) _ (fun i => Node (q2
                                      (q4.run (q11.run i)))) (@Transfer.Prog.models_empty q11.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q11.stage)
                                      (@Rep.reidx _ _ _ p _ (Rep.reidx q3 q4) q11))) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run i)))
                                      (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q4) q11) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Rise.Stamp ρ.2) _ _ q18 :); have q20 := (Transfer.Prog.models_push _
                                      (fun ρ => Type) (GermKit.U.standard Type) _ q17 _ (fun i => Rise.Stamp (q2 (q4.run (q11.run i)))) q16 q19 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q20 :);
                                      have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q22 _ (fun i => Node (q2 (q4.run (q11.run i))) → Rise.Stamp (q2 (q4.run (q11.run i)))) q15 q21 :);
                                      have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q23 :); have q25 := (@Transfer.Prog.fits q11.stage ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Step ρ.2) × Fin (Stage.tests ρ.1.2))
                                      (fun ρ => ℕ → Node ρ.1.1.2 → Rise.Stamp ρ.1.1.2) (fun ρ => Step.scan ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Step ρ.2) (fun ρ => Fin (Stage.tests ρ.1.2)) (Tests p)
                                      (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Step ρ.2) (Steps p) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) f) d) (Arr (fixed ℕ) q22) (fun i =>
                                      ⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run i))⟩, q5 (q11.run i)⟩, q12 i⟩) q14 q24 :); (Transfer.doneBase q11.stage _ q25 :) :); (Transfer.discharge _ _ (Tests p) _ _ q10 q26 :) :);
                                      have q28 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q28 :);
                                      (Transfer.discharge _ _ _ _ _ q29 q27 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q30 :)
                                    exact Transfer.doneClose _ _ q32))), bands p, ?_⟩
  · (suffices q0 : ∀ {p : Stage}, Finite (Rise.Stamp p) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Rise.Stamp ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)
        have q13 := fun (q1 : ShelfModel.Stage) => have q11 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Rise.Stamp ρ.2) _ _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => Rise.Stamp
          (q2 i)) (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q7 :); have q10 := (Transfer.finish _ _ (Transfer.tr_fact (IsHFinite q4) _ q8) (fun (q9 : ShelfModel.Sample) => @q0
          (q2 q9)) :); (Transfer.doneBase q1 _ q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q11 :)
        exact Transfer.doneClose _ _ q13); clear p reads f d; intro p); infer_instance
  (suffices q0 : ∀ {x4 : Stage}, ∀ (x5 : Step x4), ∀ (x6 : Fin (Stage.tests x4)), @And (Nat.cast (Nat.card (Rise.Stamp x4)) ≤ Stage.precision x4) (@And (Nat.cast (Stage.e x4).d ≤ Stage.precision x4) (@And
     (∀ (a : Node x4), (Step.ok x5 a) → ∀ (b : Node x4), (Step.ok x5 b) → @Eq (Rise.Stamp x4) (@Step.scan x4 x5 x6 (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) a) (@Step.scan x4 x5 x6 (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) b)) (@And
     (∀ (t : ℕ), (t < (Stage.e x4).d) → ∀ (h : Rise.Stamp x4), @Exists (Fin (Stage.e x4).d) (fun (i : Fin (Stage.e x4).d) =>
     ∀ (a : Node x4), (Step.ok x5 a) → ∀ (b : Node x4), (Step.ok x5 b) → (Step.scan x5 x6 t a = h) → (Step.scan x5 x6 t b = h) → (@LE.le ℝ _ (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ (Step.posX x5 a i - Step.posX x5 b i))
     ((Stage.precision x4)⁻¹)) → @Eq (Rise.Stamp x4) (@Step.scan x4 x5 x6 (@HAdd.hAdd ℕ ℕ ℕ _ t (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) a) (@Step.scan x4 x5 x6 (@HAdd.hAdd ℕ ℕ ℕ _ t (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) b)))
     (∀ (a : Node x4), Step.ok x5 a → ∀ (b : Node x4), Step.ok x5 b → Step.scan x5 x6 (Stage.e x4).d a = Step.scan x5 x6 (Stage.e x4).d b → Step.theta x5 x6 a → Step.theta x5 x6 b)))) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed Stage
      let q15 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Rise.Stamp ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) q4 Transfer.Prog.empty p)
      let q16 := hcard q15
      let q17 := GermKit.U.standard Type
      let q24 := fixed ℝ
      let q36 := Points p
      let q40 := fixed Prop
      let q52 := IPred q36
      let q55 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Step ρ.2) (Steps p) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) q4 Transfer.Prog.empty p) f
      have q62 := fun (q43 : ShelfModel.Stage) => have q60 := (fun (q44 : ShelfModel.Sample → Stage) (q45 : Rep q43 p q44) => have q57 := (fun (q46 : Reidx q43) (q47 : (i : ShelfModel.Sample) → Step (q44 (q46.run i)))
        (q48 : Rep q46.stage f q47) => have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ q36 _ (fun i => Node (q44 (q46.run i))) (@Transfer.Prog.models_empty q46.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ p _ _ (@Transfer.Prog.models_empty q46.stage) (@Rep.reidx q43 q4 _ p q44 q45 q46))) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ q40 _ (fun i => Prop) q49
        (@Transfer.tr_std q46.stage Type Prop) :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q50 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q44 (q46.run i))
        (@Transfer.Prog.models_empty q46.stage) (Rep.reidx q45 q46) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ q47 q53 q48 :); have q56 := (@Transfer.Prog.fits q46.stage
        ((ρ : (_ : PUnit.{1}) × Stage) × Step ρ.2) (fun ρ => Mask ρ.1.2) (fun ρ => Step.ok ρ.2) q55 q52 (fun i => ⟨⟨PUnit.unit, q44 (q46.run i)⟩, q47 i⟩) q54 q51 :); (Transfer.doneBase q46.stage _ q56 :) :);
        have q58 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q44 (@Transfer.Prog.models_empty q43) q45 :); have q59 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q58 :); (Transfer.discharge _ _ _ _ _ q59 q57 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q43 Type Stage) q60 :)
      let q64 := Arr q36 q40
      let q86 := Arr q36 q15
      let q87 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Step ρ.2) (fun ρ => Fin (Stage.tests ρ.1.2)) (Tests p) q55 d
      let q88 := Arr (fixed ℕ) q86
      have q118 := fun (q89 : ShelfModel.Stage) => have q116 := (fun (q90 : ShelfModel.Sample → Stage) (q91 : Rep q89 p q90) => have q113 := (fun (q92 : Reidx q89) (q93 : (i : ShelfModel.Sample) → Step (q90 (q92.run i)))
        (q94 : Rep q92.stage f q93) => have q95 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q90 (q92.run i)) (@Transfer.Prog.models_empty q92.stage) (Rep.reidx q91 q92) :);
        have q96 := (Transfer.Prog.rep_read _ _ _ _ _ (tests._proof_1 p) _ q95 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (tests p) _ (fun i => Stage.tests (q90 (q92.run i)))
        (@Transfer.Prog.models_empty q92.stage) q96 :); have q98 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q97 :); have q112 := (fun (q99 : Reidx q92.stage) (q100 : (i : ShelfModel.Sample) → Fin (Stage.tests (q90 (q92.run
        (q99.run i))))) (q101 : Rep q99.stage d q100) => have q102 := (@Transfer.Prog.models_push q99.stage ((ρ : (_ : PUnit.{1}) × Stage) × Step ρ.2) (fun ρ => Fin (Stage.tests ρ.1.2)) (Tests p) q55 d (fun i => ⟨⟨PUnit.unit, q90 (q92.run
        (q99.run i))⟩, q93 (q99.run i)⟩) q100 (@Transfer.Prog.models_push _ _ _ _ _ f _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ p _ (Rep.reidx q91 q92) q99))
        (@Rep.reidx _ _ _ f q93 q94 q99)) q101 :); have q103 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q99.stage) (@Transfer.tr_std q99.stage Type ℕ) :);
        have q104 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ q36 _ (fun i => Node (q90 (q92.run (q99.run i)))) (@Transfer.Prog.models_empty q99.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q4 _ p _ _ (@Transfer.Prog.models_empty q99.stage) (@Rep.reidx _ q4 _ p _ (Rep.reidx q91 q92) q99))) :); have q105 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q90 (q92.run (q99.run i)))
        (@Transfer.Prog.models_empty q99.stage) (Rep.reidx (Rep.reidx q91 q92) q99) :); have q106 := (Transfer.Prog.rep_readType _ (fun ρ => Rise.Stamp ρ.2) _ _ q105 :); have q107 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ q15 _
        (fun i => Rise.Stamp (q90 (q92.run (q99.run i)))) q104 q106 :); have q108 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q107 :); have q109 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ q86 _ (fun i => Node (q90
        (q92.run (q99.run i))) → Rise.Stamp (q90 (q92.run (q99.run i)))) q103 q108 :); have q110 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q109 :); have q111 := (@Transfer.Prog.fits q99.stage
        ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Step ρ.2) × Fin (Stage.tests ρ.1.2)) (fun ρ => ℕ → Node ρ.1.1.2 → Rise.Stamp ρ.1.1.2) (fun ρ => Step.scan ρ.1.2 ρ.2) q87 q88 (fun i => ⟨⟨⟨PUnit.unit, q90 (q92.run (q99.run i))⟩, q93
        (q99.run i)⟩, q100 i⟩) q102 q110 :); (Transfer.doneBase q99.stage _ q111 :) :); (Transfer.discharge _ _ (Tests p) _ _ q98 q112 :) :); have q114 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q90
        (@Transfer.Prog.models_empty q89) q91 :); have q115 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q114 :); (Transfer.discharge _ _ _ _ _ q115 q113 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q89 Type Stage) q116 :)
      have q119 := Transfer.doneClose _ _ q118
      let q120 := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Step ρ.2) × Fin (Stage.tests ρ.1.2)) (fun ρ => ℕ → Node ρ.1.1.2 → Rise.Stamp ρ.1.1.2) (fun ρ => Step.scan ρ.1.2 ρ.2) q87 q88 q119
      let q121 := ieval q120 0
      let q214 := Arr (Axes p) q24
      let q300 := ieval q120 (bands p)
      let q316 := ieval (keep f) d
      have q342 := fun (q319 : ShelfModel.Stage) => have q340 := (fun (q320 : ShelfModel.Sample → Stage) (q321 : Rep q319 p q320) => have q337 := (fun (q322 : Reidx q319) (q323 : (i : ShelfModel.Sample) → Step (q320 (q322.run i)))
        (q324 : Rep q322.stage f q323) => have q325 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q320 (q322.run i)) (@Transfer.Prog.models_empty q322.stage) (Rep.reidx q321 q322) :);
        have q326 := (Transfer.Prog.rep_read _ _ _ _ _ (tests._proof_1 p) _ q325 :); have q327 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (tests p) _ (fun i => Stage.tests (q320 (q322.run i)))
        (@Transfer.Prog.models_empty q322.stage) q326 :); have q328 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q327 :); have q329 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ (Tests p) _ (fun i => Fin (Stage.tests
        (q320 (q322.run i)))) (@Transfer.Prog.models_empty q322.stage) q328 :); have q330 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ q36 _ (fun i => Node (q320 (q322.run i))) (@Transfer.Prog.models_empty q322.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ q325) :); have q331 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ q40 _ (fun i => Prop) q330 (@Transfer.tr_std q322.stage Type Prop) :); have q332 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 → ρ.2) _ _ q331 :); have q333 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ q52 _ (fun i => Node (q320 (q322.run i)) → Prop) q329 q332 :); have q334 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q333 :); have q335 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ q323 q325 q324 :); have q336 := (@Transfer.Prog.fits q322.stage ((ρ : (_ : PUnit.{1}) × Stage) × Step ρ.2) (fun ρ => Fin
        (Stage.tests ρ.1.2) → Mask ρ.1.2) (fun ρ => Step.theta ρ.2) q55 (Arr (Tests p) q52) (fun i => ⟨⟨PUnit.unit, q320 (q322.run i)⟩, q323 i⟩) q335 q334 :); (Transfer.doneBase q322.stage _ q336 :) :);
        have q338 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q320 (@Transfer.Prog.models_empty q319) q321 :); have q339 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q338 :);
        (Transfer.discharge _ _ _ _ _ q339 q337 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q319 Type Stage) q340 :)
      have q375 := fun (q1 : ShelfModel.Stage) => have q373 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q370 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Step (q2 (q5.run i))) (q7 : Rep q5.stage f q6) =>
        have q8 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (tests._proof_1 p) _ q8 :);
        have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (tests p) _ (fun i => Stage.tests (q2 (q5.run i))) (@Transfer.Prog.models_empty q5.stage) q9 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Fin ρ.2) _ _ q10 :); have q369 := (fun (q12 : Reidx q5.stage) (q13 : (i : ShelfModel.Sample) → Fin (Stage.tests (q2 (q5.run (q12.run i))))) (q14 : Rep q12.stage d q13) => have q18 := (Transfer.Prog.models_push _ (fun ρ =>
        Stage) q4 _ p _ (fun i => q2 (q5.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q5) q12) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Rise.Stamp ρ.2) _ _ q18 :);
        have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ q15 _ (fun i => Rise.Stamp (q2 (q5.run (q12.run i)))) (@Transfer.Prog.models_empty q12.stage) q19 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _
        (hcard._proof_1 q15) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q16 _ (fun i => Nat.card (Rise.Stamp (q2 (q5.run (q12.run i))))) (@Transfer.Prog.models_empty q12.stage) q21 :);
        have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q16) _ q22 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q24 _ (hnatCast q16) _ (fun i => Nat.cast (Nat.card (Rise.Stamp (q2 (q5.run
        (q12.run i)))))) (@Transfer.Prog.models_empty q12.stage) q23 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (reso._proof_1 p) _ q18 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q24 _ (reso p) _ (fun i =>
        Stage.precision (q2 (q5.run (q12.run i)))) q25 q26 :); have q28 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q27 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (bands._proof_1 p) _ q18 :);
        have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (bands p) _ (fun i => (Stage.e (q2 (q5.run (q12.run i)))).d) (@Transfer.Prog.models_empty q12.stage) q29 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast (bands p)) _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q24 _ (hnatCast (bands p)) _ (fun i => Nat.cast (Stage.e (q2 (q5.run (q12.run i)))).d)
        (@Transfer.Prog.models_empty q12.stage) q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q24 _ (reso p) _ (fun i => Stage.precision (q2 (q5.run (q12.run i)))) q32 q26 :); have q34 := (Transfer.Prog.tr_readProp _
        (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q33 :); have q138 := (fun (q35 : NSA.Obj.El q36) (q37 : Reidx q12.stage) (q38 : (i : ShelfModel.Sample) → Node (q2 (q5.run (q12.run (q37.run i))))) (q39 : Rep q37.stage q35 q38) =>
        have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ q36 _ (fun i => Node (q2 (q5.run (q12.run (q37.run i))))) (@Transfer.Prog.models_empty q37.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q4 _ p _ _ (@Transfer.Prog.models_empty q37.stage) (@Rep.reidx _ q4 _ p _ (Rep.reidx (Rep.reidx q3 q5) q12) q37))) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ q40 _ (fun i => Prop) q41
        (@Transfer.tr_std q37.stage Type Prop) :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q62) _ (@Transfer.Prog.models_push _ _ _ _ _ f _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ p _ _
        (@Transfer.Prog.models_empty q37.stage) (@Rep.reidx _ q4 _ p _ (Rep.reidx (Rep.reidx q3 q5) q12) q37)) (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f q6 q7 q12) q37)) :); have q65 := (@Transfer.Prog.models_push q37.stage
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q64 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q17 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q17 Transfer.Prog.empty q36) q40) (good f) (fun i =>
        ⟨⟨PUnit.unit, Node (q2 (q5.run (q12.run (q37.run i))))⟩, Prop⟩) (fun i => Step.ok (q6 (q12.run (q37.run i)))) q42 q63 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q36 _ q35 _ q38 q65 q39 :);
        have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q36 q40 (good f) q35) _ q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Prop) q40 _ (ieval (good f) q35) _ (fun i => Step.ok (q6 (q12.run (q37.run i)))
        (q38 i)) (@Transfer.Prog.models_empty q37.stage) q67 :); have q69 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q68 :); have q136 := (fun (q70 : NSA.Obj.El q36) (q71 : Reidx q37.stage) (q72 : (i : ShelfModel.Sample) → Node (q2
        (q5.run (q12.run (q37.run (q71.run i)))))) (q73 : Rep q71.stage q70 q72) => have q74 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q37) q71 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _
        (fun i => q2 (q5.run (q12.run (q37.run (q71.run i))))) (@Transfer.Prog.models_empty q71.stage) q74 :); have q76 := (Transfer.Prog.rep_readType _ (fun ρ => Node ρ.2) _ _ q75 :); have q77 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q17 _ q36 _ (fun i => Node (q2 (q5.run (q12.run (q37.run (q71.run i)))))) (@Transfer.Prog.models_empty q71.stage) q76 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ q40 _ (fun i => Prop) q77
        (@Transfer.tr_std q71.stage Type Prop) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ (fun i => q6 (q12.run (q37.run (q71.run i)))) q75 (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f _
        (@Rep.reidx _ _ _ f q6 q7 q12) q37) q71) :); have q80 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q62) _ q79 :); have q81 := (@Transfer.Prog.models_push q71.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
        ρ.1.2 → ρ.2) q64 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q17 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q17 Transfer.Prog.empty q36) q40) (good f) (fun i => ⟨⟨PUnit.unit, Node (q2 (q5.run (q12.run (q37.run
        (q71.run i)))))⟩, Prop⟩) (fun i => Step.ok (q6 (q12.run (q37.run (q71.run i))))) q78 q80 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q36 _ q70 _ q72 q81 q73 :); have q83 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 q36 q40 (good f) q70) _ q82 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Prop) q40 _ (ieval (good f) q70) _ (fun i => Step.ok (q6 (q12.run (q37.run (q71.run i)))) (q72 i))
        (@Transfer.Prog.models_empty q71.stage) q83 :); have q85 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q84 :); have q122 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ (fixed ℕ) _ (fun i => ℕ)
        (@Transfer.Prog.models_empty q71.stage) (@Transfer.tr_std q71.stage Type ℕ) :); have q123 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ q86 _ (fun i => Node (q2 (q5.run (q12.run (q37.run (q71.run i))))) → Rise.Stamp (q2
        (q5.run (q12.run (q37.run (q71.run i)))))) q122 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q17 _ q15 _ _ q77 (@Transfer.Prog.rep_readType _ _ _ _ _ q75))) :);
        have q124 := (Transfer.Prog.rep_read _ _ _ _ _ q119 _ (@Transfer.Prog.models_push _ _ _ _ q55 d _ _ q79 (@Rep.reidx _ _ _ d _ (@Rep.reidx _ _ _ d q13 q14 q37) q71)) :); have q125 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → ρ.2) q88 _ q120 _ (fun i => Step.scan (q6 (q12.run (q37.run (q71.run i)))) (q13 (q37.run (q71.run i)))) q123 q124 :); have q126 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed ℕ) _ 0 _ (fun i => 0) q125
        (@Transfer.tr_std q71.stage ℕ 0) :); have q127 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ℕ) q86 q120 0) _ q126 :); have q128 := (Transfer.Prog.rep_readType _ (fun ρ => Rise.Stamp ρ.2) _ _ q75 :);
        have q129 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ q15 _ (fun i => Rise.Stamp (q2 (q5.run (q12.run (q37.run (q71.run i)))))) q77 q128 :); have q130 := (@Transfer.Prog.models_push q71.stage
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q86 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q17 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q17 Transfer.Prog.empty q36) q15) q121 (fun i =>
        ⟨⟨PUnit.unit, Node (q2 (q5.run (q12.run (q37.run (q71.run i)))))⟩, Rise.Stamp (q2 (q5.run (q12.run (q37.run (q71.run i)))))⟩) (fun i => Step.scan (q6 (q12.run (q37.run (q71.run i)))) (q13 (q37.run (q71.run i))) 0) q129 q127 :);
        have q131 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q36 _ q35 _ (fun i => q38 (q71.run i)) q130 (@Rep.reidx _ q36 _ q35 q38 q39 q71) :); have q132 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 q36 q15 q121 q35) _ q131 :); have q133 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q36 _ q70 _ q72 q130 q73 :); have q134 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q36 q15 q121 q70) _ q133 :);
        have q135 := (Transfer.tr_eq _ _ (ieval q121 q35) (ieval q121 q70) _ _ q132 q134 :); (Transfer.tr_arrow (q70 ∈ good f) _ _ _ q85 q135 :) :); have q137 := (Transfer.tr_all _ _ (fun b => b ∈ good f → ieval q121 q35 = ieval q121 b)
        (fun i b => Step.ok (q6 (q12.run (q37.run i))) b → Step.scan (q6 (q12.run (q37.run i))) (q13 (q37.run i)) 0 (q38 i) = Step.scan (q6 (q12.run (q37.run i))) (q13 (q37.run i)) 0 b) (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ p _ _ (@Transfer.Prog.models_empty q37.stage) (@Rep.reidx _ q4 _ p _ (Rep.reidx (Rep.reidx q3 q5) q12) q37))) q136 :); (Transfer.tr_arrow (q35 ∈ good f) _ _ _ q69 q137 :) :);
        have q139 := (Transfer.tr_all _ _ (fun a => a ∈ good f → ∀ b ∈ good f, ieval q121 a = ieval q121 b) (fun i a => Step.ok (q6 (q12.run i)) a → ∀ (b : Node (q2 (q5.run (q12.run i)))), Step.ok (q6 (q12.run i)) b → Step.scan (q6
        (q12.run i)) (q13 i) 0 a = Step.scan (q6 (q12.run i)) (q13 i) 0 b) (@Transfer.Prog.rep_readType _ _ _ _ _ q18) q138 :);
        have q270 : (∀ (q140 : NSA.Obj.El (fixed ℕ)) (q141 : Reidx q12.stage) (q142 : ShelfModel.Sample → ℕ), Rep q141.stage (α := fun (i : ShelfModel.Sample) => ℕ) q140 q142 → Transfer.Tr q141.stage (Transfer.Prog.readProp
          ((_ : (_ : Unit) × ℕ) × ℕ) (fun (ρ : (_ : (_ : Unit) × ℕ) × ℕ) => ρ.fst (β := fun (ρ : (_ : Unit) × ℕ) => ℕ).snd (β := fun (ρ : Unit) => ℕ) < ρ.snd (β := fun (ρ : (_ : Unit) × ℕ) => ℕ)) (Transfer.Prog.push ((_ : Unit) × ℕ) (fun
          (ρ : (_ : Unit) × ℕ) => ℕ) (fixed ℕ) (Transfer.Prog.push Unit (fun (ρ : Unit) => ℕ) (fixed ℕ) Transfer.Prog.empty q140) (bands p)) → ∀ (x : NSA.Obj.El q15), ∃ (i : NSA.Obj.El (Axes p)), ∀ a ∈ good f, ∀ b ∈ good f, ieval
          (ieval q120 q140) a = x → ieval (ieval q120 q140) b = x → |ieval (ieval (poseX f) a) i - ieval (ieval (poseX f) b) i| ≤ (reso p)⁻¹ → ieval (ieval q120 (q140 + OfNat.ofNat (nat_lit 1))) a = ieval (ieval q120 (q140 + OfNat.ofNat
          (nat_lit 1))) b) fun (i : ShelfModel.Sample) => LT.lt (α := ℕ) (Sigma.snd (β := fun (ρ : Unit) => ℕ) (Sigma.fst (β := fun (ρ : (_ : Unit) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : Unit) =>
          ℕ) () (q142 i)) (Stage.e (q2 (q5.run (q12.run (q141.run i))))).d)) : ℕ) (Sigma.snd (β := fun (ρ : (_ : Unit) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : Unit) => ℕ) () (q142 i)) (Stage.e (q2
          (q5.run (q12.run (q141.run i))))).d) : ℕ) → ∀ (y : Rise.Stamp (q2 (q5.run (q12.run (q141.run i))))), ∃ (i_1 : Fin (Stage.e (q2 (q5.run (q12.run (q141.run i))))).d), ∀ (a : Node (q2 (q5.run (q12.run (q141.run i))))), Step.ok (q6
          (q12.run (q141.run i))) a → ∀ (b : Node (q2 (q5.run (q12.run (q141.run i))))), Step.ok (q6 (q12.run (q141.run i))) b → Step.scan (q6 (q12.run (q141.run i))) (q13 (q141.run i)) (q142 i) a = y → Step.scan (q6 (q12.run (q141.run i)))
          (q13 (q141.run i)) (q142 i) b = y → |Step.posX (q6 (q12.run (q141.run i))) a i_1 - Step.posX (q6 (q12.run (q141.run i))) b i_1| ≤ (Stage.precision (q2 (q5.run (q12.run (q141.run i)))))⁻¹ → Step.scan (q6 (q12.run (q141.run i)))
          (q13 (q141.run i)) (q142 i + OfNat.ofNat (nat_lit 1)) a = Step.scan (q6 (q12.run (q141.run i))) (q13 (q141.run i)) (q142 i + OfNat.ofNat (nat_lit 1)) b) := (fun (q140 : NSA.Obj.El (fixed ℕ)) (q141 : Reidx q12.stage)
        (q142 : ShelfModel.Sample → ℕ) (q143 : Rep q141.stage q140 q142) => have q144 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q140 _ q142 (@Transfer.Prog.models_empty q141.stage) q143 :);
        have q145 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run (q12.run (q141.run i)))) (@Transfer.Prog.models_empty q141.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q141) :);
        have q146 := (Transfer.Prog.rep_read _ _ _ _ _ (bands._proof_1 p) _ q145 :); have q147 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (bands p) _ (fun i => (Stage.e (q2 (q5.run (q12.run (q141.run i))))).d) q144 q146 :);
        have q148 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q147 :); let q193 := (ieval q120 q140 :); let q248 := (ieval q120 (q140 + 1) :); have q267 := (fun (q149 : NSA.Obj.El q15) (q150 : Reidx q141.stage)
        (q151 : (i : ShelfModel.Sample) → Rise.Stamp (q2 (q5.run (q12.run (q141.run (q150.run i)))))) (q152 : Rep q150.stage q149 q151) => have q153 := (Transfer.Prog.rep_read _ _ _ _ _ (bands._proof_1 p) _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q4 _ p _ _ (@Transfer.Prog.models_empty q150.stage) (@Rep.reidx _ q4 _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q141) q150)) :); have q154 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (bands p) _
        (fun i => (Stage.e (q2 (q5.run (q12.run (q141.run (q150.run i)))))).d) (@Transfer.Prog.models_empty q150.stage) q153 :); have q155 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q154 :); have q265 := (fun (q156 : NSA.Obj.El
        (Axes p)) (q157 : Reidx q150.stage) (q158 : (i : ShelfModel.Sample) → Fin (Stage.e (q2 (q5.run (q12.run (q141.run (q150.run (q157.run i))))))).d) (q159 : Rep q157.stage q156 q158) => have q160 := (Transfer.Prog.models_push _
        (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run (q12.run (q141.run (q150.run (q157.run i)))))) (@Transfer.Prog.models_empty q157.stage) (@Rep.reidx _ q4 _ p _ (@Rep.reidx _ q4 _ p _ (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q5) q12) q141) q150) q157) :); have q161 := (Transfer.Prog.rep_readType _ (fun ρ => Node ρ.2) _ _ q160 :); have q170 := (Rep.reidx (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f _
        (@Rep.reidx _ _ _ f q6 q7 q12) q141) q150) q157 :); have q263 : (∀ (q162 : NSA.Obj.El q36) (q163 : Reidx q157.stage) (q164 : (i : ShelfModel.Sample) → Node (q2 (q5.run (q12.run (q141.run (q150.run (q157.run
                                                              (q163.run i)))))))), Rep q163.stage (α := fun (i : ShelfModel.Sample) => Node (q2 (q5.run (q12.run (q141.run (q150.run (q157.run
                                                              (q163.run i)))))))) q162 q164 → Transfer.Tr q163.stage (q162 ∈ good f → ∀ x ∈ good f, ieval q193 q162 = q149 → ieval q193 x = q149 → |ieval (ieval (poseX f) q162) q156 - ieval
                                                              (ieval (poseX f) x) q156| ≤ (reso p)⁻¹ → ieval q248 q162 = ieval q248 x) fun (i : ShelfModel.Sample) => Sigma.snd (β := fun (ρ : Unit) => Prop) (Sigma.mk (β := fun (ρ : Unit) =>
                                                              Prop) () (Step.ok (q6 (q12.run (q141.run (q150.run (q157.run (q163.run i)))))) (q164 i))) → ∀ (y : Node (q2 (q5.run (q12.run (q141.run (q150.run (q157.run
                                                              (q163.run i)))))))), Step.ok (q6 (q12.run (q141.run (q150.run (q157.run (q163.run i)))))) y → Step.scan (q6 (q12.run (q141.run (q150.run (q157.run (q163.run i)))))) (q13
                                                              (q141.run (q150.run (q157.run (q163.run i))))) (q142 (q150.run (q157.run (q163.run i)))) (q164 i) = q151 (q157.run (q163.run i)) → Step.scan (q6 (q12.run (q141.run (q150.run
                                                              (q157.run (q163.run i)))))) (q13 (q141.run (q150.run (q157.run (q163.run i))))) (q142 (q150.run (q157.run (q163.run i)))) y = q151 (q157.run (q163.run i)) → |Step.posX (q6
                                                              (q12.run (q141.run (q150.run (q157.run (q163.run i)))))) (q164 i) (q158 (q163.run i)) - Step.posX (q6 (q12.run (q141.run (q150.run (q157.run (q163.run i)))))) y (q158
                                                              (q163.run i))| ≤ (Stage.precision (q2 (q5.run (q12.run (q141.run (q150.run (q157.run (q163.run i))))))))⁻¹ → Step.scan (q6 (q12.run (q141.run (q150.run (q157.run
                                                              (q163.run i)))))) (q13 (q141.run (q150.run (q157.run (q163.run i))))) (q142 (q150.run (q157.run (q163.run i))) + OfNat.ofNat (nat_lit 1)) (q164 i) = Step.scan (q6 (q12.run
                                                              (q141.run (q150.run (q157.run (q163.run i)))))) (q13 (q141.run (q150.run (q157.run (q163.run i))))) (q142 (q150.run (q157.run (q163.run i))) + OfNat.ofNat (nat_lit 1)) y) := (fun
        (q162 : NSA.Obj.El q36) (q163 : Reidx q157.stage) (q164 : (i : ShelfModel.Sample) → Node (q2 (q5.run (q12.run (q141.run (q150.run (q157.run (q163.run i)))))))) (q165 : Rep q163.stage q162 q164) =>
        have q166 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run (q12.run (q141.run (q150.run (q157.run (q163.run i))))))) (@Transfer.Prog.models_empty q163.stage) (@Rep.reidx _ q4 _ p _
        (@Rep.reidx _ q4 _ p _ (@Rep.reidx _ q4 _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q141) q150) q157) q163) :); have q167 := (Transfer.Prog.rep_readType _ (fun ρ => Node ρ.2) _ _ q166 :);
        have q168 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ q36 _ (fun i => Node (q2 (q5.run (q12.run (q141.run (q150.run (q157.run (q163.run i)))))))) (@Transfer.Prog.models_empty q163.stage) q167 :);
        have q169 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ q40 _ (fun i => Prop) q168 (@Transfer.tr_std q163.stage Type Prop) :); have q171 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ (fun i => q6
        (q12.run (q141.run (q150.run (q157.run (q163.run i)))))) q166 (Rep.reidx q170 q163) :); have q172 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q62) _ q171 :); have q173 := (@Transfer.Prog.models_push q163.stage
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q64 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q17 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q17 Transfer.Prog.empty q36) q40) (good f) (fun i =>
        ⟨⟨PUnit.unit, Node (q2 (q5.run (q12.run (q141.run (q150.run (q157.run (q163.run i)))))))⟩, Prop⟩) (fun i => Step.ok (q6 (q12.run (q141.run (q150.run (q157.run (q163.run i))))))) q169 q172 :);
        have q174 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q36 _ q162 _ q164 q173 q165 :); have q175 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q36 q40 (good f) q162) _ q174 :); have q176 := (Transfer.Prog.models_push _
        (fun ρ => Prop) q40 _ (ieval (good f) q162) _ (fun i => Step.ok (q6 (q12.run (q141.run (q150.run (q157.run (q163.run i)))))) (q164 i)) (@Transfer.Prog.models_empty q163.stage) q175 :); have q177 := (Transfer.Prog.tr_readProp _
        (fun ρ => ρ.2) _ _ q176 :); have q196 := (Rep.reidx (@Rep.reidx _ _ _ d _ (@Rep.reidx _ _ _ d _ (@Rep.reidx _ _ _ d q13 q14 q141) q150) q157) q163 :); have q199 := (Rep.reidx (Rep.reidx (Rep.reidx q143 q150) q157) q163 :);
        let q215 := (ieval (ieval (poseX f) q162) q156 :); have q223 := (@ieval._proof_1 (Axes p) q24 (ieval (poseX f) q162) q156 :);
        have q260 : (∀ (q178 : NSA.Obj.El q36) (q179 : Reidx q163.stage) (q180 : (i : ShelfModel.Sample) → Node (q2 (q5.run (q12.run (q141.run (q150.run (q157.run (q163.run (q179.run i))))))))), Rep q179.stage (α := fun
          (i : ShelfModel.Sample) => Node (q2 (q5.run (q12.run (q141.run (q150.run (q157.run (q163.run (q179.run i))))))))) q178 q180 → Transfer.Tr q179.stage
          (q178 ∈ good f → ieval q193 q162 = q149 → ieval q193 q178 = q149 → Transfer.Prog.readProp ((_ : (_ : Unit) × ℝ) × ℝ) (fun (ρ : (_ : (_ : Unit) × ℝ) × ℝ) => ρ.fst (β := fun (ρ : (_ : Unit) × ℝ) => ℝ).snd (β := fun (ρ : Unit) =>
          ℝ) ≤ ρ.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ)) (Transfer.Prog.push ((_ : Unit) × ℝ) (fun (ρ : (_ : Unit) × ℝ) => ℝ) q24 (Transfer.Prog.push Unit (fun (ρ : Unit) => ℝ) q24 Transfer.Prog.empty |q215 - ieval (ieval
          (poseX f) q178) q156|) (reso p)⁻¹) → ieval q248 q162 = ieval q248 q178) fun (i : ShelfModel.Sample) => Sigma.snd (β := fun (ρ : Unit) => Prop) (Sigma.mk (β := fun (ρ : Unit) => Prop) () (Step.ok (q6 (q12.run (q141.run (q150.run
          (q157.run (q163.run (q179.run i))))))) (q180 i))) → Eq (α := (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) =>
          Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd
          (β := fun (x : (_ : PUnit.{1}) × Type) => Type)).fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun
          (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) =>
          Type) PUnit.unit (Node (q2 (q5.run (q12.run (q141.run (q150.run (q157.run (q163.run (q179.run i)))))))))) (Rise.Stamp (q2 (q5.run (q12.run (q141.run (q150.run (q157.run (q163.run (q179.run i)))))))))) (Step.scan (q6 (q12.run
          (q141.run (q150.run (q157.run (q163.run (q179.run i))))))) (q13 (q141.run (q150.run (q157.run (q163.run (q179.run i)))))) (q142 (q150.run (q157.run (q163.run (q179.run i))))))) (q164 (q179.run i))).1.1.2) ((Sigma.mk (β := fun
          (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type))) => ρ.fst (β := fun
          (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)).fst (β := fun
          (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) =>
          Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (Node (q2 (q5.run (q12.run (q141.run (q150.run
          (q157.run (q163.run (q179.run i)))))))))) (Rise.Stamp (q2 (q5.run (q12.run (q141.run (q150.run (q157.run (q163.run (q179.run i)))))))))) (Step.scan (q6 (q12.run (q141.run (q150.run (q157.run (q163.run (q179.run i))))))) (q13
          (q141.run (q150.run (q157.run (q163.run (q179.run i)))))) (q142 (q150.run (q157.run (q163.run (q179.run i))))))) (q164 (q179.run i)) : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun
          (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type))) × ρ.fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun
          (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)).fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)).1.2
          (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type))) => ρ.fst
          (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)).fst (β := fun
          (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) =>
          Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (Node (q2 (q5.run (q12.run (q141.run (q150.run
          (q157.run (q163.run (q179.run i)))))))))) (Rise.Stamp (q2 (q5.run (q12.run (q141.run (q150.run (q157.run (q163.run (q179.run i)))))))))) (Step.scan (q6 (q12.run (q141.run (q150.run (q157.run (q163.run (q179.run i))))))) (q13
          (q141.run (q150.run (q157.run (q163.run (q179.run i)))))) (q142 (q150.run (q157.run (q163.run (q179.run i))))))) (q164 (q179.run i))).2) (q151 (q157.run (q163.run (q179.run i)))) → Eq (α := (Sigma.mk (β := fun
          (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type))) => ρ.fst (β := fun
          (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)).fst (β := fun
          (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) =>
          Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (Node (q2 (q5.run (q12.run (q141.run (q150.run
          (q157.run (q163.run (q179.run i)))))))))) (Rise.Stamp (q2 (q5.run (q12.run (q141.run (q150.run (q157.run (q163.run (q179.run i)))))))))) (Step.scan (q6 (q12.run (q141.run (q150.run (q157.run (q163.run (q179.run i))))))) (q13
          (q141.run (q150.run (q157.run (q163.run (q179.run i)))))) (q142 (q150.run (q157.run (q163.run (q179.run i))))))) (q180 i)).1.1.2) ((Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun
          (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun
          (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)).fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type))
          (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Sigma.mk
          (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (Node (q2 (q5.run (q12.run (q141.run (q150.run (q157.run (q163.run (q179.run i)))))))))) (Rise.Stamp (q2 (q5.run (q12.run
          (q141.run (q150.run (q157.run (q163.run (q179.run i)))))))))) (Step.scan (q6 (q12.run (q141.run (q150.run (q157.run (q163.run (q179.run i))))))) (q13 (q141.run (q150.run (q157.run (q163.run (q179.run i)))))) (q142 (q150.run
          (q157.run (q163.run (q179.run i))))))) (q180 i) : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun
          (x : (_ : PUnit.{1}) × Type) => Type))) × ρ.fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun
          (x : (_ : PUnit.{1}) × Type) => Type)).fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)).1.2 (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun
          (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun
          (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)).fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type))
          (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Sigma.mk
          (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (Node (q2 (q5.run (q12.run (q141.run (q150.run (q157.run (q163.run (q179.run i)))))))))) (Rise.Stamp (q2 (q5.run (q12.run
          (q141.run (q150.run (q157.run (q163.run (q179.run i)))))))))) (Step.scan (q6 (q12.run (q141.run (q150.run (q157.run (q163.run (q179.run i))))))) (q13 (q141.run (q150.run (q157.run (q163.run (q179.run i)))))) (q142 (q150.run
          (q157.run (q163.run (q179.run i))))))) (q180 i)).2) (q151 (q157.run (q163.run (q179.run i)))) → LE.le (α := ℝ) (Sigma.snd (β := fun (ρ : Unit) => ℝ) (Sigma.fst (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun
          (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () |Step.posX (p := q2 (q5.run (q12.run (q141.run (q150.run (q157.run (q163.run (q179.run i)))))))) (q6 (q12.run (q141.run (q150.run (q157.run (q163.run
          (q179.run i))))))) (q164 (q179.run i)) (q158 (q163.run (q179.run i))) - Step.posX (q6 (q12.run (q141.run (q150.run (q157.run (q163.run (q179.run i))))))) (q180 i) (q158 (q163.run (q179.run i)))|) (Stage.precision (q2 (q5.run
          (q12.run (q141.run (q150.run (q157.run (q163.run (q179.run i)))))))))⁻¹)) : ℝ) (Sigma.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () |Step.posX
          (p := q2 (q5.run (q12.run (q141.run (q150.run (q157.run (q163.run (q179.run i)))))))) (q6 (q12.run (q141.run (q150.run (q157.run (q163.run (q179.run i))))))) (q164 (q179.run i)) (q158 (q163.run (q179.run i))) - Step.posX (q6
          (q12.run (q141.run (q150.run (q157.run (q163.run (q179.run i))))))) (q180 i) (q158 (q163.run (q179.run i)))|) (Stage.precision (q2 (q5.run (q12.run (q141.run (q150.run (q157.run (q163.run (q179.run i)))))))))⁻¹) : ℝ) → Eq
          (α := (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type))) =>
          ρ.fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)).fst (β := fun
          (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) =>
          Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (Node (q2 (q5.run (q12.run (q141.run (q150.run
          (q157.run (q163.run (q179.run i)))))))))) (Rise.Stamp (q2 (q5.run (q12.run (q141.run (q150.run (q157.run (q163.run (q179.run i)))))))))) (Step.scan (q6 (q12.run (q141.run (q150.run (q157.run (q163.run (q179.run i))))))) (q13
          (q141.run (q150.run (q157.run (q163.run (q179.run i)))))) (q142 (q150.run (q157.run (q163.run (q179.run i)))) + OfNat.ofNat (nat_lit 1)))) (q164 (q179.run i))).1.1.2) ((Sigma.mk (β := fun
          (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type))) => ρ.fst (β := fun
          (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)).fst (β := fun
          (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) =>
          Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (Node (q2 (q5.run (q12.run (q141.run (q150.run
          (q157.run (q163.run (q179.run i)))))))))) (Rise.Stamp (q2 (q5.run (q12.run (q141.run (q150.run (q157.run (q163.run (q179.run i)))))))))) (Step.scan (q6 (q12.run (q141.run (q150.run (q157.run (q163.run (q179.run i))))))) (q13
          (q141.run (q150.run (q157.run (q163.run (q179.run i)))))) (q142 (q150.run (q157.run (q163.run (q179.run i)))) + OfNat.ofNat (nat_lit 1)))) (q164 (q179.run i)) : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun
          (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type))) × ρ.fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun
          (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)).fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)).1.2
          (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type))) => ρ.fst
          (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)).fst (β := fun
          (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) =>
          Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (Node (q2 (q5.run (q12.run (q141.run (q150.run
          (q157.run (q163.run (q179.run i)))))))))) (Rise.Stamp (q2 (q5.run (q12.run (q141.run (q150.run (q157.run (q163.run (q179.run i)))))))))) (Step.scan (q6 (q12.run (q141.run (q150.run (q157.run (q163.run (q179.run i))))))) (q13
          (q141.run (q150.run (q157.run (q163.run (q179.run i)))))) (q142 (q150.run (q157.run (q163.run (q179.run i)))) + OfNat.ofNat (nat_lit 1)))) (q164 (q179.run i))).2) ((Sigma.mk (β := fun
          (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type))) => ρ.fst (β := fun
          (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)).fst (β := fun
          (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) =>
          Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (Node (q2 (q5.run (q12.run (q141.run (q150.run
          (q157.run (q163.run (q179.run i)))))))))) (Rise.Stamp (q2 (q5.run (q12.run (q141.run (q150.run (q157.run (q163.run (q179.run i)))))))))) (Step.scan (q6 (q12.run (q141.run (q150.run (q157.run (q163.run (q179.run i))))))) (q13
          (q141.run (q150.run (q157.run (q163.run (q179.run i)))))) (q142 (q150.run (q157.run (q163.run (q179.run i)))) + OfNat.ofNat (nat_lit 1)))) (q180 i) : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun
          (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type))) × ρ.fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun
          (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)).fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)).1.2
          (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type))) => ρ.fst
          (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)).fst (β := fun
          (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) =>
          Type) → ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (Node (q2 (q5.run (q12.run (q141.run (q150.run
          (q157.run (q163.run (q179.run i)))))))))) (Rise.Stamp (q2 (q5.run (q12.run (q141.run (q150.run (q157.run (q163.run (q179.run i)))))))))) (Step.scan (q6 (q12.run (q141.run (q150.run (q157.run (q163.run (q179.run i))))))) (q13
          (q141.run (q150.run (q157.run (q163.run (q179.run i)))))) (q142 (q150.run (q157.run (q163.run (q179.run i)))) + OfNat.ofNat (nat_lit 1)))) (q180 i)).2)) := (fun (q178 : NSA.Obj.El q36) (q179 : Reidx q163.stage)
        (q180 : (i : ShelfModel.Sample) → Node (q2 (q5.run (q12.run (q141.run (q150.run (q157.run (q163.run (q179.run i))))))))) (q181 : Rep q179.stage q178 q180) => have q182 := (Rep.reidx (@Rep.reidx _ q4 _ p _ (@Rep.reidx _ q4 _ p _
        (@Rep.reidx _ q4 _ p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q141) q150) q157) q163) q179 :); have q183 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run (q12.run (q141.run (q150.run (q157.run
        (q163.run (q179.run i)))))))) (@Transfer.Prog.models_empty q179.stage) q182 :); have q184 := (Transfer.Prog.rep_readType _ (fun ρ => Node ρ.2) _ _ q183 :); have q185 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ q36 _
        (fun i => Node (q2 (q5.run (q12.run (q141.run (q150.run (q157.run (q163.run (q179.run i))))))))) (@Transfer.Prog.models_empty q179.stage) q184 :); have q186 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ q40 _ (fun i =>
        Prop) q185 (@Transfer.tr_std q179.stage Type Prop) :); have q187 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q62) _ (@Transfer.Prog.models_push _ _ _ _ _ f _ _ q183 (@Rep.reidx _ _ _ f _
        (Rep.reidx q170 q163) q179)) :); have q188 := (@Transfer.Prog.models_push q179.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q64 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q17
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q17 Transfer.Prog.empty q36) q40) (good f) (fun i => ⟨⟨PUnit.unit, Node (q2 (q5.run (q12.run (q141.run (q150.run (q157.run (q163.run (q179.run i))))))))⟩, Prop⟩) (fun i => Step.ok (q6
        (q12.run (q141.run (q150.run (q157.run (q163.run (q179.run i)))))))) q186 q187 :); have q189 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q36 _ q178 _ q180 q188 q181 :); have q190 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 q36 q40 (good f) q178) _ q189 :); have q191 := (Transfer.Prog.models_push _ (fun ρ => Prop) q40 _ (ieval (good f) q178) _ (fun i => Step.ok (q6 (q12.run (q141.run (q150.run (q157.run (q163.run (q179.run i)))))))
        (q180 i)) (@Transfer.Prog.models_empty q179.stage) q190 :); have q192 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q191 :); have q194 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ (fixed ℕ) _ (fun i => ℕ)
        (@Transfer.Prog.models_empty q179.stage) (@Transfer.tr_std q179.stage Type ℕ) :); have q195 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ q86 _ (fun i => Node (q2 (q5.run (q12.run (q141.run (q150.run (q157.run (q163.run
        (q179.run i)))))))) → Rise.Stamp (q2 (q5.run (q12.run (q141.run (q150.run (q157.run (q163.run (q179.run i))))))))) q194 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q17 _ q15 _ _ q185
        (@Transfer.Prog.rep_readType _ _ _ _ _ q183))) :); have q197 := (@Transfer.Prog.models_push q179.stage ((ρ : (_ : PUnit.{1}) × Stage) × Step ρ.2) (fun ρ => Fin (Stage.tests ρ.1.2)) (Tests p) q55 d (fun i => ⟨⟨PUnit.unit, q2 (q5.run
        (q12.run (q141.run (q150.run (q157.run (q163.run (q179.run i)))))))⟩, q6 (q12.run (q141.run (q150.run (q157.run (q163.run (q179.run i))))))⟩) (fun i => q13 (q141.run (q150.run (q157.run (q163.run (q179.run i))))))
        (@Transfer.Prog.models_push _ _ _ _ _ f _ _ q183 (@Rep.reidx _ _ _ f _ (Rep.reidx q170 q163) q179)) (Rep.reidx q196 q179) :); have q198 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q88 _ q120 _ (fun i => Step.scan (q6
        (q12.run (q141.run (q150.run (q157.run (q163.run (q179.run i))))))) (q13 (q141.run (q150.run (q157.run (q163.run (q179.run i))))))) q195 (Transfer.Prog.rep_read _ _ _ _ _ q119 _ q197) :); have q200 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.1.2) (fixed ℕ) _ q140 _ (fun i => q142 (q150.run (q157.run (q163.run (q179.run i))))) q198 (Rep.reidx q199 q179) :); have q201 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ℕ) q86 q120 q140) _ q200 :);
        have q202 := (Transfer.Prog.rep_readType _ (fun ρ => Rise.Stamp ρ.2) _ _ q183 :); have q203 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ q15 _ (fun i => Rise.Stamp (q2 (q5.run (q12.run (q141.run (q150.run (q157.run
        (q163.run (q179.run i))))))))) q185 q202 :); have q204 := (@Transfer.Prog.models_push q179.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q86 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q17
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q17 Transfer.Prog.empty q36) q15) q193 (fun i => ⟨⟨PUnit.unit, Node (q2 (q5.run (q12.run (q141.run (q150.run (q157.run (q163.run (q179.run i))))))))⟩, Rise.Stamp (q2 (q5.run (q12.run
        (q141.run (q150.run (q157.run (q163.run (q179.run i))))))))⟩) (fun i => Step.scan (q6 (q12.run (q141.run (q150.run (q157.run (q163.run (q179.run i))))))) (q13 (q141.run (q150.run (q157.run (q163.run (q179.run i)))))) (q142 (q150.run
        (q157.run (q163.run (q179.run i)))))) q203 q201 :); have q205 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q36 _ q162 _ (fun i => q164 (q179.run i)) q204 (@Rep.reidx _ q36 _ q162 q164 q165 q179) :);
        have q206 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q36 q15 q193 q162) _ q205 :); have q207 := (Transfer.tr_eq _ _ (ieval q193 q162) _ _ _ q206 (@Rep.reidx _ q15 _ q149 _ (@Rep.reidx _ q15 _ q149 _
        (@Rep.reidx _ q15 _ q149 q151 q152 q157) q163) q179) :); have q208 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q36 _ q178 _ q180 q204 q181 :); have q209 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 q36 q15 q193 q178) _ q208 :); have q210 := (Transfer.tr_eq _ _ (ieval q193 q178) _ _ _ q209 (@Rep.reidx _ q15 _ q149 _ (@Rep.reidx _ q15 _ q149 _ (@Rep.reidx _ q15 _ q149 q151 q152 q157) q163) q179) :);
        let q216 := (ieval (ieval (poseX f) q178) q156 :); let q217 := (q215 - q216 :); have q222 := (fun (q211 : ShelfModel.Stage) => have q220 := (fun (q212 : ShelfModel.Sample → ℝ) (q213 : Rep q211 q217 q212) =>
        have q218 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q24 _ q217 _ q212 (@Transfer.Prog.models_empty q211) q213 :); have q219 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ q24 _ q218 (@Transfer.tr_std q211 Type ℝ) :);
        (Transfer.doneBase q211 _ q219 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q211 Type ℝ) q220 :) :); have q224 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ (Axes p) _ (fun i => Fin (Stage.e (q2 (q5.run
        (q12.run (q141.run (q150.run (q157.run (q163.run (q179.run i))))))))).d) (@Transfer.Prog.models_empty q179.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty q179.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (bands._proof_1 p) _ q183))) :); have q225 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ q24 _ (fun i => ℝ) q224
        (@Transfer.tr_std q179.stage Type ℝ) :); have q226 := (Transfer.Prog.rep_read _ _ _ _ _ (@poseX._proof_1 p f) _ (@Transfer.Prog.models_push _ _ _ _ _ f _ _ q183 (@Rep.reidx _ _ _ f _ (Rep.reidx q170 q163) q179)) :);
        have q227 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ q214 _ (fun i => Fin (Stage.e (q2 (q5.run (q12.run (q141.run (q150.run (q157.run (q163.run (q179.run i))))))))).d → ℝ) q185
        (@Transfer.Prog.rep_readType _ _ _ _ _ q225) :); have q228 := (@Transfer.Prog.models_push q179.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q36 q214) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
        Type) q17 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q17 Transfer.Prog.empty q36) q214) (poseX f) (fun i => ⟨⟨PUnit.unit, Node (q2 (q5.run (q12.run (q141.run (q150.run (q157.run (q163.run (q179.run i))))))))⟩, Fin (Stage.e (q2
        (q5.run (q12.run (q141.run (q150.run (q157.run (q163.run (q179.run i))))))))).d → ℝ⟩) (fun i => Step.posX (q6 (q12.run (q141.run (q150.run (q157.run (q163.run (q179.run i)))))))) q227 q226 :);
        have q229 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q36 _ q162 _ (fun i => q164 (q179.run i)) q228 (@Rep.reidx _ q36 _ q162 q164 q165 q179) :); have q230 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q36 q214
        (poseX f) q162) _ q229 :); have q231 := (@Transfer.Prog.models_push q179.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q214 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q17
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q17 Transfer.Prog.empty (Axes p)) q24) (ieval (poseX f) q162) (fun i => ⟨⟨PUnit.unit, Fin (Stage.e (q2 (q5.run (q12.run (q141.run (q150.run (q157.run (q163.run
        (q179.run i))))))))).d⟩, ℝ⟩) (fun i => Step.posX (q6 (q12.run (q141.run (q150.run (q157.run (q163.run (q179.run i))))))) (q164 (q179.run i))) q225 q230 :); have q232 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2)
        (Axes p) _ q156 _ (fun i => q158 (q163.run (q179.run i))) q231 (@Rep.reidx _ _ _ q156 _ (@Rep.reidx _ _ _ q156 q158 q159 q163) q179) :); have q233 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q24 _ q215 _ (fun i => Step.posX (q6
        (q12.run (q141.run (q150.run (q157.run (q163.run (q179.run i))))))) (q164 (q179.run i)) (q158 (q163.run (q179.run i)))) (@Transfer.Prog.models_empty q179.stage) (Transfer.Prog.rep_read _ _ _ _ _ q223 _ q232) :);
        have q234 := (@ieval._proof_1 (Axes p) q24 (ieval (poseX f) q178) q156 :); have q235 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q36 _ q178 _ q180 q228 q181 :); have q236 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 q36 q214 (poseX f) q178) _ q235 :); have q237 := (@Transfer.Prog.models_push q179.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q214 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
        Type) q17 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q17 Transfer.Prog.empty (Axes p)) q24) (ieval (poseX f) q178) (fun i => ⟨⟨PUnit.unit, Fin (Stage.e (q2 (q5.run (q12.run (q141.run (q150.run (q157.run (q163.run
        (q179.run i))))))))).d⟩, ℝ⟩) (fun i => Step.posX (q6 (q12.run (q141.run (q150.run (q157.run (q163.run (q179.run i))))))) (q180 i)) q225 q236 :); have q238 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Axes p) _ q156 _
        (fun i => q158 (q163.run (q179.run i))) q237 (@Rep.reidx _ _ _ q156 _ (@Rep.reidx _ _ _ q156 q158 q159 q163) q179) :); have q239 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q24 _ q216 _ (fun i => Step.posX (q6 (q12.run (q141.run
        (q150.run (q157.run (q163.run (q179.run i))))))) (q180 i) (q158 (q163.run (q179.run i)))) q233 (Transfer.Prog.rep_read _ _ _ _ _ q234 _ q238) :); have q240 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instSubHy._proof_1 ℝ Real.instSub q215 q216) _ q239 :); have q241 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q24 _ q217 _ (fun i => Step.posX (q6 (q12.run (q141.run (q150.run (q157.run (q163.run (q179.run i))))))) (q164
        (q179.run i)) (q158 (q163.run (q179.run i))) - Step.posX (q6 (q12.run (q141.run (q150.run (q157.run (q163.run (q179.run i))))))) (q180 i) (q158 (q163.run (q179.run i)))) (@Transfer.Prog.models_empty q179.stage) q240 :);
        have q242 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q222) _ q241 :); have q243 := (Transfer.rep_rewrite _ _ _ (@internal_abs ℝ _ _ _) _ _ q242 :); have q244 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q24 _
        (|q217|) _ (fun i => |Step.posX (q6 (q12.run (q141.run (q150.run (q157.run (q163.run (q179.run i))))))) (q164 (q179.run i)) (q158 (q163.run (q179.run i))) - Step.posX (q6 (q12.run (q141.run (q150.run (q157.run (q163.run
        (q179.run i))))))) (q180 i) (q158 (q163.run (q179.run i)))|) (@Transfer.Prog.models_empty q179.stage) q243 :); have q245 := (Transfer.Prog.rep_read _ _ _ _ _ (@instInvHy._proof_1 ℝ Real.instInv (reso p)) _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q24 _ _ _ _ (@Transfer.Prog.models_empty q179.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q24 (reso._proof_1 p) _ q183)) :); have q246 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q24 _
        ((reso p)⁻¹) _ (fun i => (Stage.precision (q2 (q5.run (q12.run (q141.run (q150.run (q157.run (q163.run (q179.run i)))))))))⁻¹) q244 q245 :); have q247 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q246 :);
        have q249 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q140 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q140 _ _ (@Transfer.Prog.models_empty q179.stage)
        (Rep.reidx q199 q179)) (@Transfer.tr_std _ ℕ _)) :); have q250 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed ℕ) _ (q140 + 1) _ (fun i => q142 (q150.run (q157.run (q163.run (q179.run i)))) + 1) q198 q249 :);
        have q251 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ℕ) q86 q120 (q140 + 1)) _ q250 :); have q252 := (@Transfer.Prog.models_push q179.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q86
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q17 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q17 Transfer.Prog.empty q36) q15) q248 (fun i => ⟨⟨PUnit.unit, Node (q2 (q5.run (q12.run (q141.run (q150.run (q157.run
        (q163.run (q179.run i))))))))⟩, Rise.Stamp (q2 (q5.run (q12.run (q141.run (q150.run (q157.run (q163.run (q179.run i))))))))⟩) (fun i => Step.scan (q6 (q12.run (q141.run (q150.run (q157.run (q163.run (q179.run i))))))) (q13 (q141.run
        (q150.run (q157.run (q163.run (q179.run i)))))) (q142 (q150.run (q157.run (q163.run (q179.run i)))) + 1)) q203 q251 :); have q253 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q36 _ q162 _ (fun i => q164 (q179.run i)) q252
        (@Rep.reidx _ q36 _ q162 q164 q165 q179) :); have q254 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q36 q15 q248 q162) _ q253 :); have q255 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q36 _ q178 _ q180 q252 q181 :);
        have q256 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q36 q15 q248 q178) _ q255 :); have q257 := (Transfer.tr_eq _ _ (ieval q248 q162) (ieval q248 q178) _ _ q254 q256 :); have q258 := (Transfer.tr_arrow _ _ _ _ q210
        (Transfer.tr_arrow _ _ _ _ q247 q257) :); (Transfer.tr_arrow (q178 ∈ good f) _ _ _ q192 (Transfer.tr_arrow _ _ _ _ q207 q258) :) :); have q261 := (Transfer.tr_all _ _ (fun b =>
        b ∈ good f → ieval q193 q162 = q149 → ieval q193 b = q149 → |q215 - ieval (ieval (poseX f) b) q156| ≤ (reso p)⁻¹ → ieval q248 q162 = ieval q248 b) (fun i b => Step.ok (q6 (q12.run (q141.run (q150.run (q157.run
        (q163.run i)))))) b → Step.scan (q6 (q12.run (q141.run (q150.run (q157.run (q163.run i)))))) (q13 (q141.run (q150.run (q157.run (q163.run i))))) (q142 (q150.run (q157.run (q163.run i)))) (q164 i) = q151 (q157.run
        (q163.run i)) → Step.scan (q6 (q12.run (q141.run (q150.run (q157.run (q163.run i)))))) (q13 (q141.run (q150.run (q157.run (q163.run i))))) (q142 (q150.run (q157.run (q163.run i)))) b = q151 (q157.run (q163.run i)) → |Step.posX (q6
        (q12.run (q141.run (q150.run (q157.run (q163.run i)))))) (q164 i) (q158 (q163.run i)) - Step.posX (q6 (q12.run (q141.run (q150.run (q157.run (q163.run i)))))) b (q158 (q163.run i))| ≤ (Stage.precision (q2 (q5.run (q12.run (q141.run
        (q150.run (q157.run (q163.run i))))))))⁻¹ → Step.scan (q6 (q12.run (q141.run (q150.run (q157.run (q163.run i)))))) (q13 (q141.run (q150.run (q157.run (q163.run i))))) (q142 (q150.run (q157.run (q163.run i))) + 1)
        (q164 i) = Step.scan (q6 (q12.run (q141.run (q150.run (q157.run (q163.run i)))))) (q13 (q141.run (q150.run (q157.run (q163.run i))))) (q142 (q150.run (q157.run (q163.run i))) + 1) b) q167 q260 :); (Transfer.tr_arrow
        (q162 ∈ good f) _ _ _ q177 q261 :) :); (Transfer.tr_all _ _ (fun a => a ∈ good f → ∀ b ∈ good f, ieval q193 a = q149 → ieval q193 b = q149 → |ieval (ieval (poseX f) a) q156 - ieval (ieval
        (poseX f) b) q156| ≤ (reso p)⁻¹ → ieval q248 a = ieval q248 b) (fun i a => Step.ok (q6 (q12.run (q141.run (q150.run (q157.run i))))) a → ∀ (b : Node (q2 (q5.run (q12.run (q141.run (q150.run (q157.run i))))))), Step.ok (q6 (q12.run
        (q141.run (q150.run (q157.run i))))) b → Step.scan (q6 (q12.run (q141.run (q150.run (q157.run i))))) (q13 (q141.run (q150.run (q157.run i)))) (q142 (q150.run (q157.run i))) a = q151 (q157.run i) → Step.scan (q6 (q12.run (q141.run
        (q150.run (q157.run i))))) (q13 (q141.run (q150.run (q157.run i)))) (q142 (q150.run (q157.run i))) b = q151 (q157.run i) → |Step.posX (q6 (q12.run (q141.run (q150.run (q157.run i))))) a (q158 i) - Step.posX (q6 (q12.run (q141.run
        (q150.run (q157.run i))))) b (q158 i)| ≤ (Stage.precision (q2 (q5.run (q12.run (q141.run (q150.run (q157.run i)))))))⁻¹ → Step.scan (q6 (q12.run (q141.run (q150.run (q157.run i))))) (q13 (q141.run (q150.run (q157.run i)))) (q142
        (q150.run (q157.run i)) + 1) a = Step.scan (q6 (q12.run (q141.run (q150.run (q157.run i))))) (q13 (q141.run (q150.run (q157.run i)))) (q142 (q150.run (q157.run i)) + 1) b) q161 q263 :) :); (Transfer.tr_ex (Axes p) _ (fun i =>
        ∀ a ∈ good f, ∀ b ∈ good f, ieval q193 a = q149 → ieval q193 b = q149 → |ieval (ieval (poseX f) a) i - ieval (ieval (poseX f) b) i| ≤ (reso p)⁻¹ → ieval q248 a = ieval q248 b) (fun i i_1 => ∀ (a : Node (q2 (q5.run (q12.run (q141.run
        (q150.run i)))))), Step.ok (q6 (q12.run (q141.run (q150.run i)))) a → ∀ (b : Node (q2 (q5.run (q12.run (q141.run (q150.run i)))))), Step.ok (q6 (q12.run (q141.run (q150.run i)))) b → Step.scan (q6 (q12.run (q141.run (q150.run i))))
        (q13 (q141.run (q150.run i))) (q142 (q150.run i)) a = q151 i → Step.scan (q6 (q12.run (q141.run (q150.run i)))) (q13 (q141.run (q150.run i))) (q142 (q150.run i)) b = q151 i → |Step.posX (q6 (q12.run (q141.run
        (q150.run i)))) a i_1 - Step.posX (q6 (q12.run (q141.run (q150.run i)))) b i_1| ≤ (Stage.precision (q2 (q5.run (q12.run (q141.run (q150.run i))))))⁻¹ → Step.scan (q6 (q12.run (q141.run (q150.run i)))) (q13 (q141.run (q150.run i)))
        (q142 (q150.run i) + 1) a = Step.scan (q6 (q12.run (q141.run (q150.run i)))) (q13 (q141.run (q150.run i))) (q142 (q150.run i) + 1) b) q155 q265 :) :); have q268 := (Transfer.Prog.rep_readType _ (fun ρ => Rise.Stamp ρ.2) _ _ q145 :);
        have q269 := (@Transfer.tr_all q141.stage q15 (fun i => Rise.Stamp (q2 (q5.run (q12.run (q141.run i))))) (fun h => ∃ i, ∀ a ∈ good f, ∀ b ∈ good f, ieval q193 a = h → ieval q193 b = h → |ieval (ieval (poseX f) a) i - ieval (ieval
        (poseX f) b) i| ≤ (reso p)⁻¹ → ieval q248 a = ieval q248 b) (fun i h => ∃ i_1, ∀ (a : Node (q2 (q5.run (q12.run (q141.run i))))), Step.ok (q6 (q12.run (q141.run i))) a → ∀ (b : Node (q2 (q5.run (q12.run (q141.run i))))), Step.ok (q6
        (q12.run (q141.run i))) b → Step.scan (q6 (q12.run (q141.run i))) (q13 (q141.run i)) (q142 i) a = h → Step.scan (q6 (q12.run (q141.run i))) (q13 (q141.run i)) (q142 i) b = h → |Step.posX (q6 (q12.run (q141.run i))) a i_1 - Step.posX
        (q6 (q12.run (q141.run i))) b i_1| ≤ (Stage.precision (q2 (q5.run (q12.run (q141.run i)))))⁻¹ → Step.scan (q6 (q12.run (q141.run i))) (q13 (q141.run i)) (q142 i + 1) a = Step.scan (q6 (q12.run (q141.run i))) (q13 (q141.run i))
        (q142 i + 1) b) q268 q267 :); (Transfer.tr_arrow _ _ _ _ q148 q269 :) :); have q271 := (Transfer.tr_all _ _ (fun t => t < bands p → ∀ (h : NSA.Obj.El q15), ∃ i, ∀ a ∈ good f, ∀ b ∈ good f, ieval (ieval q120 t) a = h → ieval
        (ieval q120 t) b = h → |ieval (ieval (poseX f) a) i - ieval (ieval (poseX f) b) i| ≤ (reso p)⁻¹ → ieval (ieval q120 (t + 1)) a = ieval (ieval q120 (t + 1)) b) (fun i t => t < (Stage.e (q2 (q5.run (q12.run i)))).d → ∀ (h : Rise.Stamp
        (q2 (q5.run (q12.run i)))), ∃ i_1, ∀ (a : Node (q2 (q5.run (q12.run i)))), Step.ok (q6 (q12.run i)) a → ∀ (b : Node (q2 (q5.run (q12.run i)))), Step.ok (q6 (q12.run i)) b → Step.scan (q6 (q12.run i)) (q13 i) t a = h → Step.scan (q6
        (q12.run i)) (q13 i) t b = h → |Step.posX (q6 (q12.run i)) a i_1 - Step.posX (q6 (q12.run i)) b i_1| ≤ (Stage.precision (q2 (q5.run (q12.run i))))⁻¹ → Step.scan (q6 (q12.run i)) (q13 i) (t + 1) a = Step.scan (q6 (q12.run i)) (q13 i)
        (t + 1) b) (@Transfer.tr_std q12.stage Type ℕ) q270 :); have q361 := (fun (q272 : NSA.Obj.El q36) (q273 : Reidx q12.stage) (q274 : (i : ShelfModel.Sample) → Node (q2 (q5.run (q12.run (q273.run i)))))
        (q275 : Rep q273.stage q272 q274) => have q276 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ q36 _ (fun i => Node (q2 (q5.run (q12.run (q273.run i))))) (@Transfer.Prog.models_empty q273.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ p _ _ (@Transfer.Prog.models_empty q273.stage) (@Rep.reidx _ q4 _ p _ (Rep.reidx (Rep.reidx q3 q5) q12) q273))) :);
        have q277 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ q40 _ (fun i => Prop) q276 (@Transfer.tr_std q273.stage Type Prop) :); have q278 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q62) _
        (@Transfer.Prog.models_push _ _ _ _ _ f _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ p _ _ (@Transfer.Prog.models_empty q273.stage) (@Rep.reidx _ q4 _ p _ (Rep.reidx (Rep.reidx q3 q5) q12) q273)) (@Rep.reidx _ _ _ f _
        (@Rep.reidx _ _ _ f q6 q7 q12) q273)) :); have q279 := (@Transfer.Prog.models_push q273.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q64 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q17
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q17 Transfer.Prog.empty q36) q40) (good f) (fun i => ⟨⟨PUnit.unit, Node (q2 (q5.run (q12.run (q273.run i))))⟩, Prop⟩) (fun i => Step.ok (q6 (q12.run (q273.run i)))) q277 q278 :);
        have q280 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q36 _ q272 _ q274 q279 q275 :); have q281 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q36 q40 (good f) q272) _ q280 :); have q282 := (Transfer.Prog.models_push _
        (fun ρ => Prop) q40 _ (ieval (good f) q272) _ (fun i => Step.ok (q6 (q12.run (q273.run i))) (q274 i)) (@Transfer.Prog.models_empty q273.stage) q281 :); have q283 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q282 :);
        have q358 := (fun (q284 : NSA.Obj.El q36) (q285 : Reidx q273.stage) (q286 : (i : ShelfModel.Sample) → Node (q2 (q5.run (q12.run (q273.run (q285.run i)))))) (q287 : Rep q285.stage q284 q286) => have q288 := (Rep.reidx (Rep.reidx
        (Rep.reidx (Rep.reidx q3 q5) q12) q273) q285 :); have q289 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run (q12.run (q273.run (q285.run i))))) (@Transfer.Prog.models_empty q285.stage) q288 :);
        have q290 := (Transfer.Prog.rep_readType _ (fun ρ => Node ρ.2) _ _ q289 :); have q291 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ q36 _ (fun i => Node (q2 (q5.run (q12.run (q273.run (q285.run i))))))
        (@Transfer.Prog.models_empty q285.stage) q290 :); have q292 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ q40 _ (fun i => Prop) q291 (@Transfer.tr_std q285.stage Type Prop) :); have q293 := (Transfer.Prog.models_push _
        (fun ρ => Step ρ.2) (Steps p) _ f _ (fun i => q6 (q12.run (q273.run (q285.run i)))) q289 (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f q6 q7 q12) q273) q285) :); have q294 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q62) _ q293 :); have q295 := (@Transfer.Prog.models_push q285.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q64 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q17
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q17 Transfer.Prog.empty q36) q40) (good f) (fun i => ⟨⟨PUnit.unit, Node (q2 (q5.run (q12.run (q273.run (q285.run i)))))⟩, Prop⟩) (fun i => Step.ok (q6 (q12.run (q273.run
        (q285.run i))))) q292 q294 :); have q296 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q36 _ q284 _ q286 q295 q287 :); have q297 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q36 q40 (good f) q284) _ q296 :);
        have q298 := (Transfer.Prog.models_push _ (fun ρ => Prop) q40 _ (ieval (good f) q284) _ (fun i => Step.ok (q6 (q12.run (q273.run (q285.run i)))) (q286 i)) (@Transfer.Prog.models_empty q285.stage) q297 :);
        have q299 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q298 :); have q301 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q285.stage)
        (@Transfer.tr_std q285.stage Type ℕ) :); have q302 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ q86 _ (fun i => Node (q2 (q5.run (q12.run (q273.run (q285.run i))))) → Rise.Stamp (q2 (q5.run (q12.run (q273.run
        (q285.run i)))))) q301 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q17 _ q15 _ _ q291 (@Transfer.Prog.rep_readType _ _ _ _ _ q289))) :); have q303 := (Transfer.Prog.rep_read _ _ _ _ _ q119 _
        (@Transfer.Prog.models_push _ _ _ _ q55 d _ _ q293 (@Rep.reidx _ _ _ d _ (@Rep.reidx _ _ _ d q13 q14 q273) q285)) :); have q304 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q88 _ q120 _ (fun i => Step.scan (q6 (q12.run
        (q273.run (q285.run i)))) (q13 (q273.run (q285.run i)))) q302 q303 :); have q305 := (Transfer.Prog.rep_read _ _ _ _ _ (bands._proof_1 p) _ q289 :); have q306 := (@Transfer.Prog.models_push q285.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q88 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
        Type) q17 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q17 Transfer.Prog.empty (fixed ℕ)) q86) q120) (bands p) (fun i => ⟨⟨⟨PUnit.unit, ℕ⟩, Node (q2 (q5.run (q12.run (q273.run (q285.run i))))) → Rise.Stamp (q2 (q5.run (q12.run
        (q273.run (q285.run i)))))⟩, Step.scan (q6 (q12.run (q273.run (q285.run i)))) (q13 (q273.run (q285.run i)))⟩) (fun i => (Stage.e (q2 (q5.run (q12.run (q273.run (q285.run i)))))).d) q304 q305 :);
        have q307 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ℕ) q86 q120 (bands p)) _ q306 :); have q308 := (Transfer.Prog.rep_readType _ (fun ρ => Rise.Stamp ρ.2) _ _ q289 :); have q309 := (Transfer.Prog.models_push _
        (fun ρ => Type) q17 _ q15 _ (fun i => Rise.Stamp (q2 (q5.run (q12.run (q273.run (q285.run i)))))) q291 q308 :); have q310 := (@Transfer.Prog.models_push q285.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q86
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q17 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q17 Transfer.Prog.empty q36) q15) q300 (fun i => ⟨⟨PUnit.unit, Node (q2 (q5.run (q12.run (q273.run
        (q285.run i)))))⟩, Rise.Stamp (q2 (q5.run (q12.run (q273.run (q285.run i)))))⟩) (fun i => Step.scan (q6 (q12.run (q273.run (q285.run i)))) (q13 (q273.run (q285.run i))) (Stage.e (q2 (q5.run (q12.run (q273.run
        (q285.run i)))))).d) q309 q307 :); have q311 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q36 _ q272 _ (fun i => q274 (q285.run i)) q310 (@Rep.reidx _ q36 _ q272 q274 q275 q285) :);
        have q312 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q36 q15 q300 q272) _ q311 :); have q313 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q36 _ q284 _ q286 q310 q287 :);
        have q314 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q36 q15 q300 q284) _ q313 :); have q315 := (Transfer.tr_eq _ _ (ieval q300 q272) (ieval q300 q284) _ _ q312 q314 :); have q317 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q17 _ (Tests p) _ (fun i => Fin (Stage.tests (q2 (q5.run (q12.run (q273.run (q285.run i))))))) (@Transfer.Prog.models_empty q285.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q285.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (tests._proof_1 p) _ q289))) :); have q318 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ q52 _ (fun i => Node (q2 (q5.run
        (q12.run (q273.run (q285.run i))))) → Prop) q317 (@Transfer.Prog.rep_readType _ _ _ _ _ q292) :); have q343 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q342) _ q293 :);
        have q344 := (@Transfer.Prog.models_push q285.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (Tests p) q52) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q17
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q17 Transfer.Prog.empty (Tests p)) q52) (keep f) (fun i => ⟨⟨PUnit.unit, Fin (Stage.tests (q2 (q5.run (q12.run (q273.run (q285.run i))))))⟩, Node (q2 (q5.run (q12.run (q273.run
        (q285.run i))))) → Prop⟩) (fun i => Step.theta (q6 (q12.run (q273.run (q285.run i))))) q318 q343 :); have q345 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Tests p) _ d _ (fun i => q13 (q273.run (q285.run i))) q344
        (@Rep.reidx _ _ _ d _ (@Rep.reidx _ _ _ d q13 q14 q273) q285) :); have q346 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (Tests p) q52 (keep f) d) _ q345 :); have q347 := (@Transfer.Prog.models_push q285.stage
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q64 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q17 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q17 Transfer.Prog.empty q36) q40) q316 (fun i =>
        ⟨⟨PUnit.unit, Node (q2 (q5.run (q12.run (q273.run (q285.run i)))))⟩, Prop⟩) (fun i => Step.theta (q6 (q12.run (q273.run (q285.run i)))) (q13 (q273.run (q285.run i)))) q292 q346 :); have q348 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) q36 _ q272 _ (fun i => q274 (q285.run i)) q347 (@Rep.reidx _ q36 _ q272 q274 q275 q285) :); have q349 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q36 q40 q316 q272) _ q348 :);
        have q350 := (Transfer.Prog.models_push _ (fun ρ => Prop) q40 _ (ieval q316 q272) _ (fun i => Step.theta (q6 (q12.run (q273.run (q285.run i)))) (q13 (q273.run (q285.run i))) (q274 (q285.run i)))
        (@Transfer.Prog.models_empty q285.stage) q349 :); have q351 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q350 :); have q352 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q36 _ q284 _ q286 q347 q287 :);
        have q353 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q36 q40 q316 q284) _ q352 :); have q354 := (Transfer.Prog.models_push _ (fun ρ => Prop) q40 _ (ieval q316 q284) _ (fun i => Step.theta (q6 (q12.run (q273.run
        (q285.run i)))) (q13 (q273.run (q285.run i))) (q286 i)) (@Transfer.Prog.models_empty q285.stage) q353 :); have q355 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q354 :); have q356 := (Transfer.tr_arrow (q272 ∈ q316)
        (q284 ∈ q316) _ _ q351 q355 :); (Transfer.tr_arrow (q284 ∈ good f) _ _ _ q299 (Transfer.tr_arrow _ _ _ _ q315 q356) :) :); have q359 := (Transfer.tr_all _ _ (fun b =>
        b ∈ good f → ieval q300 q272 = ieval q300 b → q272 ∈ q316 → b ∈ q316) (fun i b => Step.ok (q6 (q12.run (q273.run i))) b → Step.scan (q6 (q12.run (q273.run i))) (q13 (q273.run i)) (Stage.e (q2 (q5.run (q12.run (q273.run i))))).d
        (q274 i) = Step.scan (q6 (q12.run (q273.run i))) (q13 (q273.run i)) (Stage.e (q2 (q5.run (q12.run (q273.run i))))).d b → Step.theta (q6 (q12.run (q273.run i))) (q13 (q273.run i)) (q274 i) → Step.theta (q6 (q12.run (q273.run i)))
        (q13 (q273.run i)) b) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ p _ _ (@Transfer.Prog.models_empty q273.stage) (@Rep.reidx _ q4 _ p _ (Rep.reidx (Rep.reidx q3 q5) q12) q273))) q358 :);
        (Transfer.tr_arrow (q272 ∈ good f) _ _ _ q283 q359 :) :); have q362 := (Transfer.tr_all _ _ (fun a => a ∈ good f → ∀ b ∈ good f, ieval q300 a = ieval q300 b → a ∈ q316 → b ∈ q316) (fun i a => Step.ok (q6 (q12.run i)) a → ∀ (b : Node
        (q2 (q5.run (q12.run i)))), Step.ok (q6 (q12.run i)) b → Step.scan (q6 (q12.run i)) (q13 i) (Stage.e (q2 (q5.run (q12.run i)))).d a = Step.scan (q6 (q12.run i)) (q13 i) (Stage.e (q2 (q5.run (q12.run i)))).d b → Step.theta (q6
        (q12.run i)) (q13 i) a → Step.theta (q6 (q12.run i)) (q13 i) b) (@Transfer.Prog.rep_readType _ _ _ _ _ q18) q361 :); have q363 := (Transfer.tr_and _ _ _ _ q139 (Transfer.tr_and _ _ _ _ q271 q362) :);
        have q364 := (Transfer.tr_and _ _ _ _ q28 (Transfer.tr_and _ _ _ _ q34 q363) :); have q367 := (fun (q365 : ShelfModel.Sample) => @q0 (q2 (q5.run (q12.run q365))) (q6 (q12.run q365)) (q13 q365) :); (Transfer.doneBase q12.stage _
        (Transfer.finish _ _ q364 q367) :) :); (Transfer.discharge _ _ (Tests p) _ _ q11 q369 :) :); have q371 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q372 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q371 :); (Transfer.discharge _ _ _ _ _ q372 q370 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q373 :)
      exact Transfer.doneClose _ _ q375); clear p reads f d; intro p f d)
  rw [Nat.card_eq_fintype_card]
  exact ⟨Rise.stamp_bound p, by (set_option backward.isDefEq.respectTransparency false in
                                 let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                 let q4 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 500 Cash.Proof.eps)
                                 let q5 := Cash.Proof.pre (Cash.L.Lg q4) 1 Cash.Proof.eps
                                 let q6 := Cash.Proof.leaf ⟨1, 0, 0⟩ q5
                                 let q7 : ℝ := Nat.cast (Stage.A p)
                                 let q8 := Cash.Proof.pre q7 1 Cash.Proof.eps
                                 let q9 := Cash.Proof.leaf ⟨1, 0, 0⟩ q8
                                 let q10 := Cash.Proof.pre (Cash.L.Lg q9) 1 Cash.Proof.eps
                                 let q11 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
                                 let q12 := Cash.Proof.node q6 q11
                                 have q13 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q3 (Stage.N p))
                                 have q14 := Cash.Proof.preB (Stage.N p) _ _ _ 1 1 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                 have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q14 rfl
                                 have q16 := Cash.Proof.preB (Stage.N p) _ _ _ 2 1 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                 have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 rfl
                                 have q18 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q13 q15) (@Cash.Proof.normAtom ℝ q3 (Stage.N p)) q17
                                 have q19 := Cash.Proof.preB (Stage.N p) _ _ _ 3 3 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                 have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q19 rfl
                                 have q21 := Cash.Proof.preB (Stage.N p) _ _ _ 6 1 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                 have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q21 rfl
                                 have q23 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q18 q20) (@Cash.Proof.normAtom ℝ q3 (Stage.N p)) q22
                                 have q24 := Cash.Proof.preB (Stage.N p) _ _ _ 7 7 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                 have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q24 rfl
                                 have q26 := Cash.Proof.preB (Stage.N p) _ _ _ 14 1 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                 have q27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q26 rfl
                                 have q28 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q23 q25) (@Cash.Proof.normAtom ℝ q3 (Stage.N p)) q27
                                 have q29 := Cash.Proof.preB (Stage.N p) _ _ _ 15 15 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                 have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q29 rfl
                                 have q31 := Cash.Proof.preB (Stage.N p) _ _ _ 30 1 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                 have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q31 rfl
                                 have q33 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q28 q30) (@Cash.Proof.normAtom ℝ q3 (Stage.N p)) q32
                                 have q34 := Cash.Proof.preB (Stage.N p) _ _ _ 31 31 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                 have q35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q34 rfl
                                 have q36 := Cash.Proof.preB (Stage.N p) _ _ _ 62 62 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                 have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q36 rfl
                                 have q38 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q33 q35) q37
                                 have q39 := Cash.Proof.preB (Stage.N p) _ _ _ 124 1 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                 have q40 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q39 rfl
                                 have q41 := Cash.Proof.powSucc _ _ _ _ _ q38 (@Cash.Proof.normAtom ℝ q3 (Stage.N p)) q40
                                 have q42 := Cash.Proof.preB (Stage.N p) _ _ _ 125 125 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                 have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q42 rfl
                                 have q44 := Cash.Proof.preB (Stage.N p) _ _ _ 250 250 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                 have q45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q44 rfl
                                 have q46 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q41 q43) q45
                                 have q47 := @Cash.Proof.cLeaf ℝ q3 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q48 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 q7) q47
                                 have q49 := @Cash.Proof.aj ℝ q3 q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q8)
                                 have q50 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q46 q48 q49) (Stage.cast_A p)
                                 have q52 := fun (q2 : Cash.L.D q12 3) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q4) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q9)
                                   (@Cash.Proof.left1 ℝ _ q4 _ q9 _ q4 (@Cash.Proof.cLeaf ℝ _ q8 _ _ rfl) (@Cash.Proof.azr ℝ _ q4)) (@Cash.Proof.left1 ℝ _ q6 q11 _ _ q6 (@Cash.Proof.cLeaf ℝ _ q10 _ _ rfl) (@Cash.Proof.azr ℝ _ q6)) _ _ 4 _
                                   (@Cash.L.topD ℝ q3 q4) (@Cash.L.topD ℝ q3 q9) (Cash.L.packD _ _ q50) q2 rfl
                                 have q53 := @Cash.L.unpackD ℝ q3 q12 Cash.Proof.Kind.eq (Cash.L.refute _ _ q52)
                                 have q54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q5) rfl
                                 have q55 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q10) rfl
                                 have q56 := Cash.Proof.mulL _ _ _ _ _ _ q54 q55 (@Cash.Proof.aj ℝ _ _ _)
                                 let q57 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 31 Cash.Proof.eps)
                                 let q58 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 62 Cash.Proof.eps)
                                 let q59 := Cash.Proof.pre (Cash.L.Lg q57) 1 Cash.Proof.eps
                                 have q60 := @Cash.Proof.aLeaf ℝ q3 q59 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q61 := @Cash.Proof.cLeaf ℝ q3 q59 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                 let q62 := Cash.Proof.pre (Cash.L.Lg q58) 1 Cash.Proof.eps
                                 let q63 := Cash.Proof.leaf ⟨1, 0, 0⟩ q62
                                 have q64 := Cash.Proof.left1 _ _ _ _ _ q61 (@Cash.Proof.azr ℝ q3 q63)
                                 have q65 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q57) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q58) q35 q60 q64
                                 have q66 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q62) (@Eq.refl Bool true)
                                 have q67 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨8, 0, 0⟩) (⟨0, 16, 0⟩) (@Cash.Proof.epsR ℝ q3 q59) (@Eq.refl Bool true)
                                 let q68 := Cash.Proof.leaf ⟨8, 0, 0⟩ q62
                                 let q69 := Cash.Proof.leaf ⟨0, 16, 0⟩ q59
                                 have q70 := Cash.Proof.mulL _ _ _ _ _ _ q66 q67 (@Cash.Proof.aj ℝ q3 q68 q69)
                                 have q71 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q65)) q70
                                 let q73 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 200 Cash.Proof.eps)
                                 let q74 := Cash.Proof.pre (Cash.L.Lg q73) 1 Cash.Proof.eps
                                 let q75 := Cash.Proof.leaf ⟨1, 0, 0⟩ q74
                                 let q76 : ℝ := Cash.Proof.pre (Nat.cast (Stage.e p).d) 1 Cash.Proof.eps
                                 let q77 := Cash.Proof.leaf ⟨1, 0, 0⟩ q76
                                 let q78 := Cash.Proof.pre (Cash.L.Lg q77) 1 Cash.Proof.eps
                                 let q79 := Cash.Proof.node q75 (Cash.Proof.leaf ⟨0, 1, 0⟩ q78)
                                 have q80 := Cash.Proof.preB (Stage.N p) _ _ _ 6 6 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                 have q81 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q80 rfl
                                 have q82 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q18 q20) q81
                                 have q83 := Cash.Proof.preB (Stage.N p) _ _ _ 12 12 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                 have q84 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q83 rfl
                                 have q85 := Cash.Proof.preB (Stage.N p) _ _ _ 24 1 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                 have q86 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q85 rfl
                                 have q87 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q82 q84) (@Cash.Proof.normAtom ℝ q3 (Stage.N p)) q86
                                 have q88 := Cash.Proof.preB (Stage.N p) _ _ _ 25 25 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                 have q89 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q88 rfl
                                 have q90 := Cash.Proof.preB (Stage.N p) _ _ _ 50 50 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                 have q91 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q90 rfl
                                 have q92 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q87 q89) q91
                                 have q93 := Cash.Proof.preB (Stage.N p) _ _ _ 100 100 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                 have q94 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q93 rfl
                                 have q95 := @Cash.Proof.normAtom ℝ q3 (Nat.cast (Stage.e p).d)
                                 have q96 := @Cash.Proof.cLeaf ℝ q3 q76 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q97 := @Cash.Proof.aj ℝ q3 q73 (Cash.Proof.leaf ⟨0, 1, 0⟩ q76)
                                 have q98 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q92 q94) (Cash.Proof.normNeg _ _ _ q95 q96) q97
                                 have q99 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q98 (Stage.cast_d p)
                                 have q100 := @Cash.Proof.cLeaf ℝ q3 q76 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q101 := Cash.Proof.left1 _ _ _ _ _ q100 (@Cash.Proof.azr ℝ q3 q73)
                                 have q102 := @Cash.Proof.cLeaf ℝ q3 q78 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 let q103 := Cash.Proof.leaf ⟨1, 0, 0⟩ q78
                                 have q104 := @Cash.Proof.left1 ℝ _ q75 (Cash.Proof.leaf ⟨0, 1, 0⟩ q78) q103 Cash.Proof.z q75 q102 (@Cash.Proof.azr ℝ q3 q75)
                                 have q106 := fun (q72 : Cash.L.D q79 3) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q73) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q77) q101 q104 _ _ 4 _
                                   (@Cash.L.topD ℝ q3 q73) (@Cash.L.topD ℝ q3 q77) (Cash.L.packD _ _ q99) q72 (@Eq.refl Bool true)
                                 have q107 := @Cash.L.unpackD ℝ q3 q79 Cash.Proof.Kind.eq (Cash.L.refute _ _ q106)
                                 have q108 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨5, 0, 1⟩) (⟨5, 0, 1⟩) (@Cash.Proof.epsR ℝ q3 q74) (@Eq.refl Bool true)
                                 have q109 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨5, 0, 1⟩) (⟨0, 5, 1⟩) (@Cash.Proof.epsR ℝ q3 q78) rfl
                                 let q110 := Cash.Proof.leaf ⟨5, 0, 1⟩ q74
                                 let q111 := Cash.Proof.leaf ⟨0, 5, 1⟩ q78
                                 have q112 := Cash.Proof.mulL _ _ _ _ _ _ q108 q109 (@Cash.Proof.aj ℝ q3 q110 q111)
                                 have q113 := Cash.Proof.preB q7 _ _ _ 15 15 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                 have q114 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q113 rfl
                                 let q115 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 15 Cash.Proof.eps)
                                 let q116 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 30 Cash.Proof.eps)
                                 let q117 := Cash.Proof.pre (Cash.L.Lg q115) 1 Cash.Proof.eps
                                 have q118 := @Cash.Proof.aLeaf ℝ q3 q117 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q119 := @Cash.Proof.cLeaf ℝ q3 q117 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                 let q120 := Cash.Proof.pre (Cash.L.Lg q116) 1 Cash.Proof.eps
                                 let q121 := Cash.Proof.leaf ⟨1, 0, 0⟩ q120
                                 have q122 := Cash.Proof.left0 _ _ _ _ _ q119 (@Cash.Proof.azl ℝ q3 q121)
                                 have q123 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q115) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q116) q114 q118 q122
                                 have q124 := @Cash.Proof.cLeaf ℝ q3 q120 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q125 := Cash.Proof.both _ _ _ _ _ _ _ q119 q124 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                 have q126 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q117) (@Eq.refl Bool true)
                                 have q127 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q3 q120) rfl
                                 let q128 := Cash.Proof.leaf ⟨1, 0, 0⟩ q117
                                 let q129 := Cash.Proof.leaf ⟨0, 1, 1⟩ q120
                                 have q130 := Cash.Proof.mulL _ _ _ _ _ _ q126 q127 (@Cash.Proof.aj ℝ q3 q128 q129)
                                 have q131 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) q130 (Cash.L.negD _ _ 4 q125 (Cash.L.packD _ _ q123))
                                 have q132 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node q128 q129) Cash.Proof.Kind.eq q131
                                 have q133 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 640, 0⟩) (⟨0, 640, 0⟩) (@Cash.Proof.epsR ℝ q3 q117) rfl
                                 have q134 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 640, 0⟩) (⟨320, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q120) rfl
                                 let q135 := Cash.Proof.leaf ⟨0, 640, 0⟩ q117
                                 let q136 := Cash.Proof.leaf ⟨320, 0, 0⟩ q120
                                 have q137 := Cash.Proof.mulL _ _ _ _ _ _ q133 q134 (@Cash.Proof.aj ℝ q3 q135 q136)
                                 have q138 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q107 q112) (Cash.Proof.heqMul _ _ _ q132 q137) (@Cash.Proof.left0 ℝ _ q110 q111 _ _ _ (@Cash.Proof.right0 ℝ _ q135 q136 q110 _ _
                                   (@Cash.Proof.aj ℝ _ q110 q135) (@Cash.Proof.aj ℝ _ _ q136)) (@Cash.Proof.aj ℝ _ _ q111))
                                 let q140 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 2 Cash.Proof.eps)
                                 let q141 := Cash.Proof.pre (Cash.L.Lg q140) 1 Cash.Proof.eps
                                 let q142 := Cash.Proof.leaf ⟨1, 0, 0⟩ q141
                                 let q143 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 3 Cash.Proof.eps)
                                 let q144 := Cash.Proof.pre (Cash.L.Lg q143) 1 Cash.Proof.eps
                                 let q145 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 1 Cash.Proof.eps)
                                 let q146 := Cash.Proof.pre (Cash.L.Lg q145) 1 Cash.Proof.eps
                                 let q147 := Cash.Proof.leaf ⟨1, 0, 0⟩ q146
                                 let q148 := Cash.Proof.node q142 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q144) q147)
                                 have q149 := @Cash.Proof.cLeaf ℝ q3 q141 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q150 := @Cash.Proof.cLeaf ℝ q3 q146 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 let q151 := Cash.Proof.leaf ⟨1, 0, 0⟩ q144
                                 have q152 := Cash.Proof.left1 _ _ _ _ _ q150 (@Cash.Proof.azr ℝ q3 q151)
                                 have q153 := Cash.Proof.both _ _ _ _ _ _ _ q149 q152 (@Cash.Proof.azl ℝ q3 q151)
                                 have q154 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q140) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q145) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q143) q17
                                   (@Cash.Proof.aj ℝ q3 q142 q147) q153
                                 let q157 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 6 Cash.Proof.eps)
                                 let q159 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 12 Cash.Proof.eps)
                                 let q161 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 24 Cash.Proof.eps)
                                 let q163 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 25 Cash.Proof.eps)
                                 let q165 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 50 Cash.Proof.eps)
                                 let q167 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 100 Cash.Proof.eps)
                                 let q171 := Cash.Proof.pre (Stage.precision p) 1 Cash.Proof.eps
                                 let q172 := Cash.Proof.leaf ⟨1, 0, 0⟩ q171
                                 have q173 := Cash.Proof.preB q7 _ _ _ 2000 2000 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                 have q174 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q173 rfl
                                 have q175 := Cash.Proof.preB q7 _ _ _ 2 1 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                 have q176 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q175 rfl
                                 have q177 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q3 q7)
                                 have q178 := Cash.Proof.preB q7 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                 have q179 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q178 rfl
                                 have q180 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q177 q179) (@Cash.Proof.normAtom ℝ q3 q7) q176
                                 have q181 := Cash.Proof.preB q7 _ _ _ 3 3 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                 have q182 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q181 rfl
                                 have q183 := Cash.Proof.preB q7 _ _ _ 6 1 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                 have q184 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q183 rfl
                                 have q185 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q180 q182) (@Cash.Proof.normAtom ℝ q3 q7) q184
                                 have q186 := Cash.Proof.preB q7 _ _ _ 7 7 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                 have q187 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q186 rfl
                                 have q188 := Cash.Proof.preB q7 _ _ _ 14 1 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                 have q189 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q188 rfl
                                 have q190 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q185 q187) (@Cash.Proof.normAtom ℝ q3 q7) q189
                                 have q191 := Cash.Proof.preB q7 _ _ _ 30 1 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                 have q192 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q191 rfl
                                 have q193 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q190 q114) (@Cash.Proof.normAtom ℝ q3 q7) q192
                                 have q194 := Cash.Proof.preB q7 _ _ _ 31 31 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                 have q195 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q194 rfl
                                 have q196 := Cash.Proof.preB q7 _ _ _ 62 62 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                 have q197 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q196 rfl
                                 have q198 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q193 q195) q197
                                 have q199 := Cash.Proof.preB q7 _ _ _ 124 1 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                 have q200 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q199 rfl
                                 have q201 := Cash.Proof.powSucc _ _ _ _ _ q198 (@Cash.Proof.normAtom ℝ q3 q7) q200
                                 have q202 := Cash.Proof.preB q7 _ _ _ 125 125 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                 have q203 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q202 rfl
                                 have q204 := Cash.Proof.preB q7 _ _ _ 250 250 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                 have q205 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q204 rfl
                                 have q206 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q201 q203) q205
                                 have q207 := Cash.Proof.preB q7 _ _ _ 500 500 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                 have q208 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q207 rfl
                                 have q209 := Cash.Proof.preB q7 _ _ _ 1000 1000 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                 have q210 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q209 rfl
                                 have q211 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q206 q208) q210
                                 have q212 := @Cash.Proof.cLeaf ℝ q3 q171 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q213 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (Stage.precision p)) q212
                                 let q214 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 4000 Cash.Proof.eps)
                                 have q215 := @Cash.Proof.aj ℝ q3 q214 (Cash.Proof.leaf ⟨0, 1, 0⟩ q171)
                                 have q216 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q211 q174) q213 q215
                                 have q217 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q216 (Stage.precision_eq p)
                                 have q218 := @Cash.Proof.cLeaf ℝ q3 q171 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q219 := @Cash.Proof.left1 ℝ _ q214 (Cash.Proof.leaf ⟨0, 1, 0⟩ q171) q172 Cash.Proof.z q214 q218 (@Cash.Proof.azr ℝ q3 q214)
                                 let q220 := Cash.Proof.pre (Cash.L.Lg q172) 1 Cash.Proof.eps
                                 have q221 := @Cash.Proof.cLeaf ℝ q3 q220 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 let q222 := Cash.Proof.pre (Cash.L.Lg q214) 1 Cash.Proof.eps
                                 let q223 := Cash.Proof.leaf ⟨1, 0, 0⟩ q222
                                 have q224 := Cash.Proof.left1 _ _ _ _ _ q221 (@Cash.Proof.azr ℝ q3 q223)
                                 let q225 := Cash.Proof.leaf ⟨0, 1, 0⟩ q220
                                 let q226 := Cash.Proof.node q223 q225
                                 have q228 := fun (q170 : Cash.L.D q172 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q214) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q172) q219 q224 5 _ 4 _
                                   (Cash.L.packD _ _ (Cash.Proof.hsq _ _ q174)) q170 (Cash.L.packD _ _ q217) (@Cash.L.topD ℝ q3 q226) (@Eq.refl Bool true)
                                 have q230 := Cash.Proof.left1 _ _ _ _ _ q218 (@Cash.Proof.azr ℝ q3 q77)
                                 have q231 := @Cash.Proof.left1 ℝ _ q103 q225 (Cash.Proof.leaf ⟨1, 0, 0⟩ q220) Cash.Proof.z q103 q221 (@Cash.Proof.azr ℝ q3 q103)
                                 let q232 := Cash.Proof.node q103 q225
                                 have q252 := @Cash.Proof.cLeaf ℝ q3 q141 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q253 := @Cash.Proof.cLeaf ℝ q3 q144 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q254 := @Cash.Proof.cLeaf ℝ q3 q146 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q255 := Cash.Proof.both _ _ _ _ _ _ _ q253 q254 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                 have q256 := Cash.Proof.both _ _ _ _ _ _ _ q252 q255 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                 have q260 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q141) (@Eq.refl Bool true)
                                 have q261 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) (@Cash.Proof.epsR ℝ q3 q144) rfl
                                 have q262 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q146) rfl
                                 have q263 := Cash.Proof.mulL _ _ _ _ _ _ q261 q262 (@Cash.Proof.aj ℝ _ _ _)
                                 let q264 := Cash.Proof.leaf ⟨32, 0, 0⟩ q141
                                 let q265 := Cash.Proof.leaf ⟨0, 32, 0⟩ q144
                                 let q266 := Cash.Proof.leaf ⟨32, 0, 0⟩ q146
                                 have q267 := @Cash.Proof.aj ℝ q3 q264 (Cash.Proof.node q265 q266)
                                 let q269 := Cash.Proof.node q110 q135
                                 let q270 := Cash.Proof.node q266 q136
                                 have q271 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q3 q136 q266) (@Cash.Proof.aj ℝ q3 q265 q270)
                                 let q272 := Cash.Proof.node q269 q264
                                 let q273 := Cash.Proof.node q265 q270
                                 have q274 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q3 q269 q264) q271 (@Cash.Proof.aj ℝ q3 q272 q273)
                                 have q275 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q272 q273) q111
                                 let q277 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 15 Cash.Proof.eps)
                                 let q278 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 30 Cash.Proof.eps)
                                 let q279 := Cash.Proof.pre (Cash.L.Lg q277) 1 Cash.Proof.eps
                                 have q280 := @Cash.Proof.aLeaf ℝ q3 q279 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q281 := @Cash.Proof.cLeaf ℝ q3 q279 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                 let q282 := Cash.Proof.pre (Cash.L.Lg q278) 1 Cash.Proof.eps
                                 let q283 := Cash.Proof.leaf ⟨1, 0, 0⟩ q282
                                 have q284 := Cash.Proof.left1 _ _ _ _ _ q281 (@Cash.Proof.azr ℝ q3 q283)
                                 have q285 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q277) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q278) q30 q280 q284
                                 have q286 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q282) (@Eq.refl Bool true)
                                 have q287 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨16, 0, 0⟩) (⟨0, 32, 0⟩) (@Cash.Proof.epsR ℝ q3 q279) (@Eq.refl Bool true)
                                 let q288 := Cash.Proof.leaf ⟨16, 0, 0⟩ q282
                                 let q289 := Cash.Proof.leaf ⟨0, 32, 0⟩ q279
                                 have q290 := Cash.Proof.mulL _ _ _ _ _ _ q286 q287 (@Cash.Proof.aj ℝ q3 q288 q289)
                                 have q291 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q285)) q290
                                 let q292 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 250 Cash.Proof.eps)
                                 let q293 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 500 Cash.Proof.eps)
                                 let q294 := Cash.Proof.pre (Cash.L.Lg q292) 1 Cash.Proof.eps
                                 have q295 := @Cash.Proof.aLeaf ℝ q3 q294 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q296 := @Cash.Proof.cLeaf ℝ q3 q294 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                 let q297 := Cash.Proof.pre (Cash.L.Lg q293) 1 Cash.Proof.eps
                                 let q298 := Cash.Proof.leaf ⟨1, 0, 0⟩ q297
                                 have q299 := Cash.Proof.left0 _ _ _ _ _ q296 (@Cash.Proof.azl ℝ q3 q298)
                                 have q300 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q292) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q293) q205 q295 q299
                                 have q301 := @Cash.Proof.cLeaf ℝ q3 q297 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q302 := Cash.Proof.both _ _ _ _ _ _ _ q296 q301 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                 have q303 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q294) (@Eq.refl Bool true)
                                 have q304 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q3 q297) rfl
                                 let q305 := Cash.Proof.leaf ⟨1, 0, 0⟩ q294
                                 let q306 := Cash.Proof.leaf ⟨0, 1, 1⟩ q297
                                 have q307 := Cash.Proof.mulL _ _ _ _ _ _ q303 q304 (@Cash.Proof.aj ℝ q3 q305 q306)
                                 have q308 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) q307 (Cash.L.negD _ _ 4 q302 (Cash.L.packD _ _ q300))
                                 have q309 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node q305 q306) Cash.Proof.Kind.eq q308
                                 have q310 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 40, 0⟩) (⟨0, 40, 0⟩) (@Cash.Proof.epsR ℝ q3 q294) rfl
                                 have q311 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 40, 0⟩) (⟨20, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q297) rfl
                                 let q312 := Cash.Proof.leaf ⟨20, 0, 0⟩ q297
                                 have q313 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 40, 0⟩ q294) q312
                                 have q314 := Cash.Proof.heqMul _ _ _ q309 (Cash.Proof.mulL _ _ _ _ _ _ q310 q311 q313)
                                 let q315 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 125 Cash.Proof.eps)
                                 let q316 := Cash.Proof.pre (Cash.L.Lg q315) 1 Cash.Proof.eps
                                 have q317 := @Cash.Proof.aLeaf ℝ q3 q316 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q318 := @Cash.Proof.cLeaf ℝ q3 q316 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q319 := @Cash.Proof.left1 ℝ _ q305 (Cash.Proof.leaf ⟨0, 2, 0⟩ q316) (Cash.Proof.leaf ⟨2, 0, 0⟩ q316) Cash.Proof.z q305 q318 (@Cash.Proof.azr ℝ q3 q305)
                                 have q320 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q315) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q292) q203 q317 q319
                                 have q321 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨40, 0, 0⟩) (⟨40, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q294) rfl
                                 have q322 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨40, 0, 0⟩) (⟨0, 80, 0⟩) (@Cash.Proof.epsR ℝ q3 q316) (@Eq.refl Bool true)
                                 let q323 := Cash.Proof.leaf ⟨0, 80, 0⟩ q316
                                 have q324 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨40, 0, 0⟩ q294) q323
                                 have q325 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q320)) (Cash.Proof.mulL _ _ _ _ _ _ q321 q322 q324)
                                 have q326 := Cash.Proof.hadd _ _ _ _ _ q314 q325 (@Cash.Proof.left0 ℝ _ _ q312 _ q323 _ (@Cash.Proof.right0 ℝ _ _ q323 _ _ q323 (@Cash.Proof.cLeaf ℝ _ q294 _ _ (@Eq.refl Bool true))
                                   (@Cash.Proof.azl ℝ _ q323)) (@Cash.Proof.aj ℝ _ q323 q312))
                                 let q328 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 125 Cash.Proof.eps)
                                 let q329 := Cash.Proof.pre (Cash.L.Lg q328) 1 Cash.Proof.eps
                                 let q330 := Cash.Proof.leaf ⟨1, 0, 0⟩ q329
                                 let q331 := Cash.Proof.leaf ⟨0, 1, 0⟩ q146
                                 let q332 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 124 Cash.Proof.eps)
                                 let q333 := Cash.Proof.pre (Cash.L.Lg q332) 1 Cash.Proof.eps
                                 let q334 := Cash.Proof.node (Cash.Proof.node q330 q331) (Cash.Proof.leaf ⟨0, 1, 0⟩ q333)
                                 let q335 := Cash.Proof.leaf ⟨1, 0, 0⟩ q333
                                 have q336 := Cash.Proof.left1 _ _ _ _ _ q150 (@Cash.Proof.azr ℝ q3 q330)
                                 have q337 := @Cash.Proof.cLeaf ℝ q3 q333 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q338 := Cash.Proof.both _ _ _ _ _ _ _ q336 q337 (@Cash.Proof.azr ℝ q3 q330)
                                 have q339 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q332) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q145) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q328) q40
                                   (@Cash.Proof.ajs ℝ q3 q335 q147) q338
                                 let q347 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 14 Cash.Proof.eps)
                                 let q349 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 7 Cash.Proof.eps)
                                 have q379 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q3 q333) rfl
                                 have q380 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q329) (@Eq.refl Bool true)
                                 have q381 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q3 q146) rfl
                                 let q382 := Cash.Proof.leaf ⟨4, 0, 0⟩ q329
                                 let q383 := Cash.Proof.leaf ⟨0, 4, 0⟩ q146
                                 have q384 := Cash.Proof.mulL _ _ _ _ _ _ q380 q381 (@Cash.Proof.aj ℝ q3 q382 q383)
                                 let q385 := Cash.Proof.leaf ⟨0, 4, 0⟩ q333
                                 have q386 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q382 q383) q385
                                 let q390 := Cash.Proof.node q288 (Cash.Proof.node q323 q382)
                                 have q391 := @Cash.Proof.aLeaf ℝ q3 q146 (⟨32, 0, 0⟩) (⟨0, 4, 0⟩) (⟨28, 0, 0⟩) rfl
                                 let q392 := Cash.Proof.leaf ⟨28, 0, 0⟩ q146
                                 have q393 := Cash.Proof.left0 _ _ _ _ _ q391 (@Cash.Proof.aj ℝ q3 q392 q136)
                                 let q394 := Cash.Proof.node q265 q312
                                 let q395 := Cash.Proof.node q392 q136
                                 have q396 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q3 q265 q312) q393 (@Cash.Proof.aj ℝ q3 q394 q395)
                                 let q397 := Cash.Proof.node q272 q390
                                 let q398 := Cash.Proof.node q394 q395
                                 have q399 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q3 q272 q390) q396 (@Cash.Proof.aj ℝ q3 q397 q398)
                                 let q400 := Cash.Proof.node q385 q289
                                 let q401 := Cash.Proof.node q111 q400
                                 have q402 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q397 q398) q401
                                 have q403 := Cash.Proof.both _ _ _ _ _ _ _ q399 (@Cash.Proof.aj ℝ q3 q111 q400) q402
                                 let q405 := Cash.Proof.node q312 q69
                                 have q406 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q3 q69 q312) (@Cash.Proof.aj ℝ q3 q265 q405)
                                 let q407 := Cash.Proof.node q265 q405
                                 have q408 := Cash.Proof.right0 _ _ _ _ _ q406 (@Cash.Proof.aj ℝ q3 q407 q395)
                                 let q409 := Cash.Proof.node q68 q397
                                 let q410 := Cash.Proof.node q407 q395
                                 have q411 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q3 q68 q397) q408 (@Cash.Proof.aj ℝ q3 q409 q410)
                                 have q412 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q409 q410) q401
                                 let q414 := Cash.Proof.pre (Cash.L.Lg q159) 1 Cash.Proof.eps
                                 have q415 := @Cash.Proof.aLeaf ℝ q3 q414 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q416 := @Cash.Proof.cLeaf ℝ q3 q414 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                 let q417 := Cash.Proof.pre (Cash.L.Lg q161) 1 Cash.Proof.eps
                                 let q418 := Cash.Proof.leaf ⟨1, 0, 0⟩ q417
                                 have q419 := Cash.Proof.left0 _ _ _ _ _ q416 (@Cash.Proof.azl ℝ q3 q418)
                                 have q420 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q159) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q161) q84 q415 q419
                                 have q421 := @Cash.Proof.cLeaf ℝ q3 q417 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q422 := Cash.Proof.both _ _ _ _ _ _ _ q416 q421 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                 have q423 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q414) (@Eq.refl Bool true)
                                 have q424 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q3 q417) rfl
                                 let q425 := Cash.Proof.leaf ⟨1, 0, 0⟩ q414
                                 let q426 := Cash.Proof.leaf ⟨0, 1, 1⟩ q417
                                 have q427 := Cash.Proof.mulL _ _ _ _ _ _ q423 q424 (@Cash.Proof.aj ℝ q3 q425 q426)
                                 have q428 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) q427 (Cash.L.negD _ _ 4 q422 (Cash.L.packD _ _ q420))
                                 have q429 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node q425 q426) Cash.Proof.Kind.eq q428
                                 have q430 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨40, 0, 0⟩) (⟨40, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q414) rfl
                                 have q431 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨40, 0, 0⟩) (⟨0, 20, 0⟩) (@Cash.Proof.epsR ℝ q3 q417) rfl
                                 let q432 := Cash.Proof.leaf ⟨40, 0, 0⟩ q414
                                 let q433 := Cash.Proof.leaf ⟨0, 20, 0⟩ q417
                                 have q434 := Cash.Proof.mulL _ _ _ _ _ _ q430 q431 (@Cash.Proof.aj ℝ q3 q432 q433)
                                 let q436 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 2 Cash.Proof.eps)
                                 let q437 := Cash.Proof.pre (Cash.L.Lg q436) 1 Cash.Proof.eps
                                 let q438 := Cash.Proof.leaf ⟨1, 0, 0⟩ q437
                                 let q439 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 3 Cash.Proof.eps)
                                 let q440 := Cash.Proof.pre (Cash.L.Lg q439) 1 Cash.Proof.eps
                                 let q441 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
                                 let q442 := Cash.Proof.node q438 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q440) q441)
                                 have q443 := @Cash.Proof.cLeaf ℝ q3 q437 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q444 := @Cash.Proof.cLeaf ℝ q3 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 let q445 := Cash.Proof.leaf ⟨1, 0, 0⟩ q440
                                 have q446 := Cash.Proof.left1 _ _ _ _ _ q444 (@Cash.Proof.azr ℝ q3 q445)
                                 have q447 := Cash.Proof.both _ _ _ _ _ _ _ q443 q446 (@Cash.Proof.azl ℝ q3 q445)
                                 have q448 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q436) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q9) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q439) q176
                                   (@Cash.Proof.aj ℝ q3 q438 q441) q447
                                 have q452 := @Cash.Proof.left1 ℝ _ q6 q11 q441 Cash.Proof.z q6 q444 (@Cash.Proof.azr ℝ q3 q6)
                                 let q455 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 250 Cash.Proof.eps)
                                 have q461 := @Cash.Proof.cLeaf ℝ q3 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q462 := Cash.Proof.left1 _ _ _ _ _ q461 (@Cash.Proof.azr ℝ q3 q4)
                                 have q470 := @Cash.Proof.cLeaf ℝ q3 q437 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q471 := @Cash.Proof.cLeaf ℝ q3 q440 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q472 := @Cash.Proof.cLeaf ℝ q3 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q473 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q440) q441 q445 q11 Cash.Proof.z Cash.Proof.z Cash.Proof.z q471 q472 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                 have q474 := Cash.Proof.both _ _ _ _ _ _ _ q470 q473 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                 have q478 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2560, 0⟩) (⟨0, 2560, 0⟩) (@Cash.Proof.epsR ℝ q3 q437) (@Eq.refl Bool true)
                                 have q479 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2560, 0⟩) (⟨2560, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q440) (@Eq.refl Bool true)
                                 have q480 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2560, 0⟩) (⟨0, 2560, 0⟩) (@Cash.Proof.epsR ℝ q3 q10) rfl
                                 let q481 := Cash.Proof.leaf ⟨2560, 0, 0⟩ q440
                                 let q482 := Cash.Proof.leaf ⟨0, 2560, 0⟩ q10
                                 have q483 := Cash.Proof.mulL _ _ _ _ _ _ q479 q480 (@Cash.Proof.aj ℝ q3 q481 q482)
                                 let q484 := Cash.Proof.leaf ⟨0, 2560, 0⟩ q437
                                 have q485 := @Cash.Proof.aj ℝ q3 q484 (Cash.Proof.node q481 q482)
                                 have q488 := @Cash.Proof.aLeaf ℝ q3 q144 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q489 := @Cash.Proof.cLeaf ℝ q3 q144 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                 let q490 := Cash.Proof.pre (Cash.L.Lg q157) 1 Cash.Proof.eps
                                 let q491 := Cash.Proof.leaf ⟨1, 0, 0⟩ q490
                                 have q492 := Cash.Proof.left0 _ _ _ _ _ q489 (@Cash.Proof.azl ℝ q3 q491)
                                 have q493 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q143) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q157) q20 q488 q492
                                 have q494 := @Cash.Proof.cLeaf ℝ q3 q490 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q495 := Cash.Proof.both _ _ _ _ _ _ _ q489 q494 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                 have q496 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q144) rfl
                                 have q497 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q3 q490) rfl
                                 have q498 := Cash.Proof.mulL _ _ _ _ _ _ q496 q497 (@Cash.Proof.aj ℝ _ q151 _)
                                 have q499 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) q498 (Cash.L.negD _ _ 4 q495 (Cash.L.packD _ _ q493))
                                 have q500 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node q151 (Cash.Proof.leaf ⟨0, 1, 1⟩ q490)) Cash.Proof.Kind.eq q499
                                 have q501 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q144) rfl
                                 have q502 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨32, 0, 0⟩) (⟨0, 16, 0⟩) (@Cash.Proof.epsR ℝ q3 q490) rfl
                                 have q503 := Cash.Proof.mulL _ _ _ _ _ _ q501 q502 (@Cash.Proof.aj ℝ _ _ _)
                                 have q506 := fun (q504 : Cash.L.D q226 3) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q214) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q172) q219 q224 _ _ 4 _
                                   (@Cash.L.topD ℝ q3 q214) (@Cash.L.topD ℝ q3 q172) (Cash.L.packD _ _ q217) q504 rfl
                                 have q507 := @Cash.L.unpackD ℝ q3 q226 Cash.Proof.Kind.eq (Cash.L.refute _ _ q506)
                                 have q508 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 5, 1⟩) (⟨0, 5, 1⟩) (@Cash.Proof.epsR ℝ q3 q222) (@Eq.refl Bool true)
                                 have q509 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 5, 1⟩) (⟨5, 0, 1⟩) (@Cash.Proof.epsR ℝ q3 q220) (@Eq.refl Bool true)
                                 let q510 := Cash.Proof.leaf ⟨0, 5, 1⟩ q222
                                 let q511 := Cash.Proof.leaf ⟨5, 0, 1⟩ q220
                                 have q512 := Cash.Proof.mulL _ _ _ _ _ _ q508 q509 (@Cash.Proof.aj ℝ q3 q510 q511)
                                 have q513 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q500 q503) (Cash.Proof.heqMul _ _ _ q507 q512) (@Cash.Proof.both ℝ _ _ _ q510 q511 _ _ _ (@Cash.Proof.aj ℝ _ _ q510)
                                   (@Cash.Proof.ajs ℝ _ _ q511) (@Cash.Proof.aj ℝ _ _ _))
                                 have q514 := @Cash.Proof.aLeaf ℝ q3 q297 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                 let q515 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 1000 Cash.Proof.eps)
                                 have q516 := @Cash.Proof.cLeaf ℝ q3 q297 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                 let q517 := Cash.Proof.pre (Cash.L.Lg q515) 1 Cash.Proof.eps
                                 let q518 := Cash.Proof.leaf ⟨1, 0, 0⟩ q517
                                 have q519 := Cash.Proof.left0 _ _ _ _ _ q516 (@Cash.Proof.azl ℝ q3 q518)
                                 have q520 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q293) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q515) q208 q514 q519
                                 have q521 := @Cash.Proof.cLeaf ℝ q3 q517 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q522 := Cash.Proof.both _ _ _ _ _ _ _ q516 q521 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                 have q523 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q297) rfl
                                 have q524 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q3 q517) rfl
                                 have q525 := Cash.Proof.mulL _ _ _ _ _ _ q523 q524 (@Cash.Proof.aj ℝ _ q298 _)
                                 have q526 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) q525 (Cash.L.negD _ _ 4 q522 (Cash.L.packD _ _ q520))
                                 have q527 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node q298 (Cash.Proof.leaf ⟨0, 1, 1⟩ q517)) Cash.Proof.Kind.eq q526
                                 have q528 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 20, 0⟩) (⟨0, 20, 0⟩) (@Cash.Proof.epsR ℝ q3 q297) rfl
                                 have q529 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 20, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q517) rfl
                                 have q530 := Cash.Proof.mulL _ _ _ _ _ _ q528 q529 (@Cash.Proof.aj ℝ _ _ _)
                                 let q532 := Cash.Proof.node q283 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q59) q147)
                                 have q533 := @Cash.Proof.cLeaf ℝ q3 q282 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 let q534 := Cash.Proof.leaf ⟨1, 0, 0⟩ q59
                                 have q535 := Cash.Proof.left1 _ _ _ _ _ q150 (@Cash.Proof.azr ℝ q3 q534)
                                 have q536 := Cash.Proof.both _ _ _ _ _ _ _ q533 q535 (@Cash.Proof.azl ℝ q3 q534)
                                 have q537 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q278) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q145) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q57) q32
                                   (@Cash.Proof.aj ℝ q3 q283 q147) q536
                                 have q538 := @Cash.Proof.cLeaf ℝ q3 q282 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q539 := @Cash.Proof.cLeaf ℝ q3 q59 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q540 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q59) q147 q534 q331 Cash.Proof.z Cash.Proof.z Cash.Proof.z q539 q254 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                 have q541 := Cash.Proof.both _ _ _ _ _ _ _ q538 q540 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                 have q545 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@Cash.Proof.epsR ℝ q3 q282) rfl
                                 have q546 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q59) rfl
                                 have q547 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@Cash.Proof.epsR ℝ q3 q146) rfl
                                 let q548 := Cash.Proof.leaf ⟨16, 0, 0⟩ q59
                                 let q549 := Cash.Proof.leaf ⟨0, 16, 0⟩ q146
                                 have q550 := Cash.Proof.mulL _ _ _ _ _ _ q546 q547 (@Cash.Proof.aj ℝ q3 q548 q549)
                                 let q551 := Cash.Proof.leaf ⟨0, 16, 0⟩ q282
                                 have q552 := @Cash.Proof.aj ℝ q3 q551 (Cash.Proof.node q548 q549)
                                 let q554 := Cash.Proof.leaf ⟨0, 20, 0⟩ q297
                                 let q555 := Cash.Proof.node q554 q548
                                 have q556 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q3 q554 q548) (@Cash.Proof.aj ℝ q3 q555 q549)
                                 let q557 := Cash.Proof.node q555 q549
                                 have q558 := Cash.Proof.right1 _ _ _ _ _ q556 (@Cash.Proof.aj ℝ q3 q551 q557)
                                 let q559 := Cash.Proof.leaf ⟨10, 0, 0⟩ q517
                                 have q560 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q551 q557) q559
                                 let q562 := Cash.Proof.node (Cash.Proof.leaf ⟨32, 0, 0⟩ q144) q510
                                 let q563 := Cash.Proof.node q562 q555
                                 have q564 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q3 q562 q555) (@Cash.Proof.aj ℝ q3 q563 q549)
                                 let q565 := Cash.Proof.node q563 q549
                                 have q566 := Cash.Proof.right1 _ _ _ _ _ q564 (@Cash.Proof.aj ℝ q3 q551 q565)
                                 let q567 := Cash.Proof.leaf ⟨0, 16, 0⟩ q490
                                 let q568 := Cash.Proof.node q511 q567
                                 have q569 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q551 q565) (Cash.Proof.node q559 q568)
                                 have q570 := Cash.Proof.both _ _ _ _ _ _ _ q566 (@Cash.Proof.ajs ℝ q3 q568 q559) q569
                                 let q572 := Cash.Proof.node q481 q559
                                 have q573 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q3 q481 q559) (@Cash.Proof.aj ℝ q3 q572 q433)
                                 let q574 := Cash.Proof.node q572 q433
                                 have q575 := Cash.Proof.left0 _ _ _ _ _ q573 (@Cash.Proof.aj ℝ q3 q574 q482)
                                 let q576 := Cash.Proof.node q574 q482
                                 have q577 := Cash.Proof.right0 _ _ _ _ _ q575 (@Cash.Proof.aj ℝ q3 q576 q568)
                                 let q578 := Cash.Proof.node q432 q484
                                 let q579 := Cash.Proof.node q578 q563
                                 have q580 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q3 q578 q563) (@Cash.Proof.aj ℝ q3 q579 q549)
                                 let q581 := Cash.Proof.node q579 q549
                                 have q582 := Cash.Proof.right1 _ _ _ _ _ q580 (@Cash.Proof.aj ℝ q3 q551 q581)
                                 let q583 := Cash.Proof.node q576 q568
                                 have q584 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q551 q581) q583
                                 have q586 := @Cash.Proof.aLeaf ℝ q3 q329 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q587 := @Cash.Proof.cLeaf ℝ q3 q329 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                 let q588 := Cash.Proof.pre (Cash.L.Lg q455) 1 Cash.Proof.eps
                                 let q589 := Cash.Proof.leaf ⟨1, 0, 0⟩ q588
                                 have q590 := Cash.Proof.left0 _ _ _ _ _ q587 (@Cash.Proof.azl ℝ q3 q589)
                                 have q591 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q328) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q455) q43 q586 q590
                                 have q592 := @Cash.Proof.cLeaf ℝ q3 q588 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q593 := Cash.Proof.both _ _ _ _ _ _ _ q587 q592 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                 have q594 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q329) rfl
                                 have q595 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q3 q588) rfl
                                 let q596 := Cash.Proof.leaf ⟨0, 1, 1⟩ q588
                                 have q597 := Cash.Proof.mulL _ _ _ _ _ _ q594 q595 (@Cash.Proof.aj ℝ q3 q330 q596)
                                 have q598 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) q597 (Cash.L.negD _ _ 4 q593 (Cash.L.packD _ _ q591))
                                 have q599 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node q330 q596) Cash.Proof.Kind.eq q598
                                 have q600 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q3 q329) rfl
                                 have q601 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 4, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q588) rfl
                                 let q602 := Cash.Proof.leaf ⟨0, 4, 0⟩ q329
                                 let q603 := Cash.Proof.leaf ⟨2, 0, 0⟩ q588
                                 have q604 := Cash.Proof.mulL _ _ _ _ _ _ q600 q601 (@Cash.Proof.aj ℝ q3 q602 q603)
                                 let q605 := Cash.Proof.node q579 q603
                                 have q606 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q3 q579 q603) (@Cash.Proof.aj ℝ q3 q605 q549)
                                 let q607 := Cash.Proof.node q551 q602
                                 let q608 := Cash.Proof.node q605 q549
                                 have q609 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q3 q551 q602) q606 (@Cash.Proof.aj ℝ q3 q607 q608)
                                 have q610 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q607 q608) q583
                                 let q612 := Cash.Proof.pre (Cash.L.Lg q163) 1 Cash.Proof.eps
                                 have q613 := @Cash.Proof.aLeaf ℝ q3 q612 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q614 := @Cash.Proof.cLeaf ℝ q3 q612 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                 let q615 := Cash.Proof.pre (Cash.L.Lg q165) 1 Cash.Proof.eps
                                 have q616 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q615)
                                 have q617 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q163) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q165) q89 q613 (Cash.Proof.left0 _ _ _ _ _ q614 q616)
                                 have q618 := @Cash.Proof.cLeaf ℝ q3 q615 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q619 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q612) (Cash.Proof.leaf ⟨1, 0, 0⟩ q615) (Cash.Proof.leaf ⟨2, 0, 0⟩ q612) (Cash.Proof.leaf
                                   ⟨0, 1, 0⟩ q615) Cash.Proof.z Cash.Proof.z Cash.Proof.z q614 q618 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                 have q620 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q612) (@Eq.refl Bool true)
                                 have q621 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q3 q615) (@Eq.refl Bool true)
                                 let q622 := Cash.Proof.leaf ⟨1, 0, 0⟩ q612
                                 let q623 := Cash.Proof.leaf ⟨0, 1, 1⟩ q615
                                 have q624 := Cash.Proof.mulL _ _ _ _ _ _ q620 q621 (@Cash.Proof.aj ℝ q3 q622 q623)
                                 have q625 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) q624 (Cash.L.negD _ _ 4 q619 (Cash.L.packD _ _ q617))
                                 have q626 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node q622 q623) Cash.Proof.Kind.eq q625
                                 have q627 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) (⟨20, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q612) rfl
                                 have q628 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨20, 0, 0⟩) (⟨0, 10, 0⟩) (@Cash.Proof.epsR ℝ q3 q615) rfl
                                 let q629 := Cash.Proof.leaf ⟨0, 10, 0⟩ q615
                                 have q630 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨20, 0, 0⟩ q612) q629
                                 have q631 := Cash.Proof.heqMul _ _ _ q626 (Cash.Proof.mulL _ _ _ _ _ _ q627 q628 q630)
                                 let q633 := Cash.Proof.node (Cash.Proof.node q622 q331) (Cash.Proof.leaf ⟨0, 1, 0⟩ q417)
                                 have q634 := Cash.Proof.left1 _ _ _ _ _ q150 (@Cash.Proof.azr ℝ q3 q622)
                                 have q635 := @Cash.Proof.cLeaf ℝ q3 q417 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q636 := Cash.Proof.both _ _ _ _ _ _ _ q634 q635 (@Cash.Proof.azr ℝ q3 q622)
                                 have q637 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q161) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q145) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q163) q86
                                   (@Cash.Proof.ajs ℝ q3 q418 q147) q636
                                 have q641 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 20, 0⟩) (⟨20, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q417) rfl
                                 have q642 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 20, 0⟩) (⟨0, 20, 0⟩) (@Cash.Proof.epsR ℝ q3 q612) rfl
                                 have q643 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 20, 0⟩) (⟨20, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q146) rfl
                                 let q644 := Cash.Proof.leaf ⟨0, 20, 0⟩ q612
                                 let q645 := Cash.Proof.leaf ⟨20, 0, 0⟩ q146
                                 have q646 := Cash.Proof.mulL _ _ _ _ _ _ q642 q643 (@Cash.Proof.aj ℝ q3 q644 q645)
                                 let q647 := Cash.Proof.leaf ⟨20, 0, 0⟩ q417
                                 have q648 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q644 q645) q647
                                 let q651 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 31 Cash.Proof.eps)
                                 let q652 := Cash.Proof.pre (Cash.L.Lg q651) 1 Cash.Proof.eps
                                 let q653 := Cash.Proof.node q121 (Cash.Proof.node q441 (Cash.Proof.leaf ⟨0, 1, 0⟩ q652))
                                 have q654 := @Cash.Proof.cLeaf ℝ q3 q120 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 let q655 := Cash.Proof.leaf ⟨1, 0, 0⟩ q652
                                 have q656 := Cash.Proof.left0 _ _ _ _ _ q444 (@Cash.Proof.azl ℝ q3 q655)
                                 have q657 := Cash.Proof.both _ _ _ _ _ _ _ q654 q656 (@Cash.Proof.azl ℝ q3 q655)
                                 have q658 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q116) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q9) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q651) q192
                                   (@Cash.Proof.aj ℝ q3 q121 q441) q657
                                 let q663 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 14 Cash.Proof.eps)
                                 let q665 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 7 Cash.Proof.eps)
                                 let q667 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 6 Cash.Proof.eps)
                                 have q681 := @Cash.Proof.cLeaf ℝ q3 q652 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q682 := Cash.Proof.both _ _ _ _ _ _ _ q472 q681 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                 have q683 := Cash.Proof.both _ _ _ _ _ _ _ q124 q682 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                 have q687 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 320, 0⟩) (⟨0, 320, 0⟩) (@Cash.Proof.epsR ℝ q3 q120) rfl
                                 have q688 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 320, 0⟩) (⟨0, 320, 0⟩) (@Cash.Proof.epsR ℝ q3 q10) rfl
                                 have q689 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 320, 0⟩) (⟨320, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q652) rfl
                                 have q690 := Cash.Proof.mulL _ _ _ _ _ _ q688 q689 (@Cash.Proof.aj ℝ _ _ _)
                                 let q691 := Cash.Proof.leaf ⟨0, 320, 0⟩ q120
                                 let q692 := Cash.Proof.leaf ⟨0, 320, 0⟩ q10
                                 let q693 := Cash.Proof.leaf ⟨320, 0, 0⟩ q652
                                 have q694 := @Cash.Proof.aj ℝ q3 q691 (Cash.Proof.node q692 q693)
                                 have q697 := @Cash.Proof.aLeaf ℝ q3 q588 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q698 := @Cash.Proof.cLeaf ℝ q3 q588 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                 let q699 := Cash.Proof.leaf ⟨0, 2, 0⟩ q588
                                 have q700 := @Cash.Proof.left0 ℝ _ q699 q6 q603 Cash.Proof.z q6 q698 (@Cash.Proof.azl ℝ q3 q6)
                                 have q701 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q455) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q4) q45 q697 q700
                                 have q702 := @Cash.Proof.cLeaf ℝ q3 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q703 := Cash.Proof.both _ _ _ _ _ _ _ q698 q702 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                 have q704 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q588) rfl
                                 have q705 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q3 q5) rfl
                                 have q706 := Cash.Proof.mulL _ _ _ _ _ _ q704 q705 (@Cash.Proof.aj ℝ _ q589 _)
                                 have q707 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) q706 (Cash.L.negD _ _ 4 q703 (Cash.L.packD _ _ q701))
                                 have q708 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node q589 (Cash.Proof.leaf ⟨0, 1, 1⟩ q5)) Cash.Proof.Kind.eq q707
                                 have q709 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q3 q588) rfl
                                 have q710 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q5) rfl
                                 have q711 := Cash.Proof.mulL _ _ _ _ _ _ q709 q710 (@Cash.Proof.aj ℝ q3 q699 q6)
                                 let q712 := Cash.Proof.node q645 q691
                                 let q713 := Cash.Proof.node q712 q6
                                 have q714 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q3 q712 q6) (@Cash.Proof.aj ℝ q3 q644 q713)
                                 let q715 := Cash.Proof.node q644 q713
                                 have q716 := Cash.Proof.right1 _ _ _ _ _ q714 (@Cash.Proof.aj ℝ q3 q699 q715)
                                 let q717 := Cash.Proof.node q647 q692
                                 have q718 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q699 q715) (Cash.Proof.node q717 q693)
                                 have q720 := @Cash.Proof.cLeaf ℝ q3 q612 (⟨20, 0, 0⟩) (⟨0, 20, 0⟩) rfl
                                 have q721 := @Cash.Proof.right0 ℝ _ q644 q713 (Cash.Proof.leaf ⟨20, 0, 0⟩ q612) Cash.Proof.z q713 q720 (@Cash.Proof.azl ℝ q3 q713)
                                 have q722 := Cash.Proof.right1 _ _ _ _ _ q721 (@Cash.Proof.aj ℝ q3 q699 q713)
                                 let q723 := Cash.Proof.node q693 q629
                                 have q724 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q3 q629 q693) (@Cash.Proof.aj ℝ q3 q717 q723)
                                 have q725 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q699 q713) (Cash.Proof.node q717 q723)
                                 let q728 := Cash.Proof.leaf ⟨1, 0, 0⟩ q316
                                 let q729 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 124 Cash.Proof.eps)
                                 let q730 := Cash.Proof.pre (Cash.L.Lg q729) 1 Cash.Proof.eps
                                 let q731 := Cash.Proof.node (Cash.Proof.node q728 (Cash.Proof.leaf ⟨0, 1, 0⟩ q730)) q11
                                 let q732 := Cash.Proof.leaf ⟨1, 0, 0⟩ q730
                                 have q733 := @Cash.Proof.cLeaf ℝ q3 q730 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q734 := @Cash.Proof.left1 ℝ _ q728 (Cash.Proof.leaf ⟨0, 1, 0⟩ q730) q732 Cash.Proof.z q728 q733 (@Cash.Proof.azr ℝ q3 q728)
                                 have q735 := Cash.Proof.both _ _ _ _ _ _ _ q734 q444 (@Cash.Proof.azr ℝ q3 q728)
                                 have q736 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q729) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q9) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q315) q200
                                   (@Cash.Proof.aj ℝ q3 q732 q441) q735
                                 let q740 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 62 Cash.Proof.eps)
                                 have q750 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨80, 0, 0⟩) (⟨0, 80, 0⟩) (@Cash.Proof.epsR ℝ q3 q10) rfl
                                 have q751 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨80, 0, 0⟩) (⟨80, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q316) rfl
                                 have q752 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨80, 0, 0⟩) (⟨0, 80, 0⟩) (@Cash.Proof.epsR ℝ q3 q730) (@Eq.refl Bool true)
                                 let q753 := Cash.Proof.leaf ⟨80, 0, 0⟩ q316
                                 let q754 := Cash.Proof.leaf ⟨0, 80, 0⟩ q730
                                 have q755 := Cash.Proof.mulL _ _ _ _ _ _ q751 q752 (@Cash.Proof.aj ℝ q3 q753 q754)
                                 have q756 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q753 q754) (Cash.Proof.leaf ⟨0, 80, 0⟩ q10)
                                 let q759 := Cash.Proof.pre (Cash.L.Lg q663) 1 Cash.Proof.eps
                                 let q760 := Cash.Proof.node (Cash.Proof.node q128 (Cash.Proof.leaf ⟨0, 1, 0⟩ q759)) q11
                                 let q761 := Cash.Proof.leaf ⟨1, 0, 0⟩ q759
                                 have q762 := @Cash.Proof.cLeaf ℝ q3 q759 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q763 := @Cash.Proof.left1 ℝ _ q128 (Cash.Proof.leaf ⟨0, 1, 0⟩ q759) q761 Cash.Proof.z q128 q762 (@Cash.Proof.azr ℝ q3 q128)
                                 have q764 := Cash.Proof.both _ _ _ _ _ _ _ q763 q444 (@Cash.Proof.azr ℝ q3 q128)
                                 have q765 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q663) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q9) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q115) q189
                                   (@Cash.Proof.aj ℝ q3 q761 q441) q764
                                 have q769 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨640, 0, 0⟩) (⟨0, 640, 0⟩) (@Cash.Proof.epsR ℝ q3 q10) rfl
                                 have q770 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨640, 0, 0⟩) (⟨640, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q117) rfl
                                 have q771 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨640, 0, 0⟩) (⟨0, 640, 0⟩) (@Cash.Proof.epsR ℝ q3 q759) (@Eq.refl Bool true)
                                 let q772 := Cash.Proof.leaf ⟨640, 0, 0⟩ q117
                                 let q773 := Cash.Proof.leaf ⟨0, 640, 0⟩ q759
                                 have q774 := Cash.Proof.mulL _ _ _ _ _ _ q770 q771 (@Cash.Proof.aj ℝ q3 q772 q773)
                                 have q775 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q772 q773) (Cash.Proof.leaf ⟨0, 640, 0⟩ q10)
                                 have q777 := @Cash.Proof.aLeaf ℝ q3 q10 (⟨0, 80, 0⟩) (⟨0, 640, 0⟩) (⟨0, 720, 0⟩) rfl
                                 let q778 := Cash.Proof.node q772 q753
                                 let q779 := Cash.Proof.node q754 q773
                                 have q780 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q3 q753 q772) (@Cash.Proof.aj ℝ q3 q754 q773) (@Cash.Proof.aj ℝ q3 q778 q779)
                                 have q781 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q778 q779) (Cash.Proof.leaf ⟨0, 720, 0⟩ q10)
                                 let q784 := Cash.Proof.pre (Cash.L.Lg q667) 1 Cash.Proof.eps
                                 let q785 := Cash.Proof.leaf ⟨1, 0, 0⟩ q784
                                 let q786 := Cash.Proof.pre (Cash.L.Lg q665) 1 Cash.Proof.eps
                                 let q787 := Cash.Proof.node q785 (Cash.Proof.node q441 (Cash.Proof.leaf ⟨0, 1, 0⟩ q786))
                                 have q788 := @Cash.Proof.cLeaf ℝ q3 q784 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q789 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q786)
                                 have q790 := Cash.Proof.both _ _ _ _ _ _ _ q788 (Cash.Proof.left0 _ _ _ _ _ q444 q789) q789
                                 have q791 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q667) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q9) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q665) q184
                                   (@Cash.Proof.aj ℝ q3 q785 q441) q790
                                 have q793 := @Cash.Proof.cLeaf ℝ q3 q784 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q794 := @Cash.Proof.cLeaf ℝ q3 q786 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q795 := @Cash.Proof.both ℝ _ q441 (Cash.Proof.leaf ⟨0, 1, 0⟩ q786) q11 (Cash.Proof.leaf ⟨1, 0, 0⟩ q786) Cash.Proof.z Cash.Proof.z Cash.Proof.z q472 q794 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                 have q796 := Cash.Proof.both _ _ _ _ _ _ _ q793 q795 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                 have q800 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1280, 0⟩) (⟨0, 1280, 0⟩) (@Cash.Proof.epsR ℝ q3 q784) (@Eq.refl Bool true)
                                 have q801 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1280, 0⟩) (⟨0, 1280, 0⟩) (@Cash.Proof.epsR ℝ q3 q10) rfl
                                 have q802 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1280, 0⟩) (⟨1280, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q786) (@Eq.refl Bool true)
                                 let q803 := Cash.Proof.leaf ⟨0, 1280, 0⟩ q10
                                 let q804 := Cash.Proof.leaf ⟨1280, 0, 0⟩ q786
                                 have q805 := Cash.Proof.mulL _ _ _ _ _ _ q801 q802 (@Cash.Proof.aj ℝ q3 q803 q804)
                                 let q806 := Cash.Proof.leaf ⟨0, 1280, 0⟩ q784
                                 have q807 := @Cash.Proof.aj ℝ q3 q806 (Cash.Proof.node q803 q804)
                                 let q809 := Cash.Proof.node q779 q806
                                 have q810 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q3 q779 q806) (@Cash.Proof.aj ℝ q3 q778 q809)
                                 have q811 := @Cash.Proof.aLeaf ℝ q3 q10 (⟨0, 720, 0⟩) (⟨0, 1280, 0⟩) (⟨0, 2000, 0⟩) rfl
                                 let q812 := Cash.Proof.leaf ⟨0, 2000, 0⟩ q10
                                 have q813 := Cash.Proof.right0 _ _ _ _ _ q811 (@Cash.Proof.aj ℝ q3 q812 q804)
                                 have q814 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q778 q809) (Cash.Proof.node q812 q804)
                                 let q816 := Cash.Proof.node q713 q809
                                 have q817 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q3 q713 q809) (@Cash.Proof.aj ℝ q3 q699 q816)
                                 let q818 := Cash.Proof.node q699 q816
                                 have q819 := Cash.Proof.right1 _ _ _ _ _ q817 (@Cash.Proof.aj ℝ q3 q778 q818)
                                 have q820 := @Cash.Proof.aLeaf ℝ q3 q10 (⟨0, 320, 0⟩) (⟨0, 2000, 0⟩) (⟨0, 2320, 0⟩) rfl
                                 let q821 := Cash.Proof.leaf ⟨0, 2320, 0⟩ q10
                                 have q822 := Cash.Proof.left1 _ _ _ _ _ q820 (@Cash.Proof.aj ℝ q3 q647 q821)
                                 let q823 := Cash.Proof.node q647 q821
                                 let q824 := Cash.Proof.node q723 q804
                                 have q825 := Cash.Proof.both _ _ _ _ _ _ _ q822 (@Cash.Proof.aj ℝ q3 q723 q804) (@Cash.Proof.aj ℝ q3 q823 q824)
                                 have q826 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q778 q818) (Cash.Proof.node q823 q824)
                                 have q828 := @Cash.Proof.cLeaf ℝ q3 q588 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                 have q829 := @Cash.Proof.left1 ℝ _ q579 q603 q699 Cash.Proof.z q579 q828 (@Cash.Proof.azr ℝ q3 q579)
                                 have q830 := @Cash.Proof.aLeaf ℝ q3 q146 (⟨0, 16, 0⟩) (⟨20, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                                 let q831 := Cash.Proof.leaf ⟨4, 0, 0⟩ q146
                                 have q832 := Cash.Proof.right0 _ _ _ _ _ q830 (@Cash.Proof.aj ℝ q3 q831 q691)
                                 let q833 := Cash.Proof.node q831 q691
                                 have q834 := Cash.Proof.right0 _ _ _ _ _ q832 (@Cash.Proof.aj ℝ q3 q833 q6)
                                 let q835 := Cash.Proof.node q833 q6
                                 have q836 := Cash.Proof.right0 _ _ _ _ _ q834 (@Cash.Proof.aj ℝ q3 q835 q809)
                                 let q837 := Cash.Proof.node q835 q809
                                 have q838 := Cash.Proof.both _ _ _ _ _ _ _ q829 q836 (@Cash.Proof.aj ℝ q3 q579 q837)
                                 let q839 := Cash.Proof.node q753 q602
                                 have q840 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q3 q602 q753) (@Cash.Proof.aj ℝ q3 q551 q839)
                                 let q841 := Cash.Proof.node q551 q839
                                 have q842 := Cash.Proof.right1 _ _ _ _ _ q840 (@Cash.Proof.aj ℝ q3 q772 q841)
                                 have q843 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q772 q841) (Cash.Proof.node q579 q837)
                                 have q844 := @Cash.Proof.cLeaf ℝ q3 q417 (⟨0, 20, 0⟩) (⟨20, 0, 0⟩) rfl
                                 have q845 := @Cash.Proof.left1 ℝ _ q572 q433 q647 Cash.Proof.z q572 q844 (@Cash.Proof.azr ℝ q3 q572)
                                 have q846 := @Cash.Proof.aLeaf ℝ q3 q10 (⟨0, 2560, 0⟩) (⟨0, 2320, 0⟩) (⟨0, 4880, 0⟩) rfl
                                 let q847 := Cash.Proof.leaf ⟨0, 4880, 0⟩ q10
                                 have q848 := Cash.Proof.both _ _ _ _ _ _ _ q845 q846 (@Cash.Proof.aj ℝ q3 q572 q847)
                                 let q849 := Cash.Proof.node q723 q511
                                 let q850 := Cash.Proof.node q567 q804
                                 have q851 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q3 q511 q723) (@Cash.Proof.aj ℝ q3 q567 q804) (@Cash.Proof.aj ℝ q3 q849 q850)
                                 have q852 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q572 q847) (Cash.Proof.node q849 q850)
                                 have q853 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q842 q838 q843) (Cash.Proof.both _ _ _ _ _ _ _ q848 q851 q852) (@Cash.Proof.aj ℝ _ _ _)
                                 have q855 := @Cash.Proof.cLeaf ℝ q3 q117 (⟨0, 640, 0⟩) (⟨640, 0, 0⟩) rfl
                                 have q856 := @Cash.Proof.left1 ℝ _ q110 q135 q772 Cash.Proof.z q110 q855 (@Cash.Proof.azr ℝ q3 q110)
                                 let q857 := Cash.Proof.node q110 q264
                                 have q858 := @Cash.Proof.left0 ℝ _ q269 q264 q772 q110 q857 q856 (@Cash.Proof.aj ℝ q3 q110 q264)
                                 have q859 := @Cash.Proof.cLeaf ℝ q3 q282 (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
                                 have q860 := @Cash.Proof.cLeaf ℝ q3 q316 (⟨0, 80, 0⟩) (⟨80, 0, 0⟩) rfl
                                 have q861 := @Cash.Proof.cLeaf ℝ q3 q329 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                 have q862 := @Cash.Proof.both ℝ _ q323 q382 q753 q602 Cash.Proof.z Cash.Proof.z Cash.Proof.z q860 q861 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                 have q863 := @Cash.Proof.both ℝ _ q288 (Cash.Proof.node q323 q382) q551 q839 Cash.Proof.z Cash.Proof.z Cash.Proof.z q859 q862 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                 have q864 := Cash.Proof.both _ _ _ _ _ _ _ q858 q863 (@Cash.Proof.azr ℝ q3 q857)
                                 have q865 := @Cash.Proof.left1 ℝ _ q68 q397 (Cash.Proof.node q772 q841) q857 (Cash.Proof.node q68 q857) q864 (@Cash.Proof.aj ℝ q3 q68 q857)
                                 have q866 := @Cash.Proof.cLeaf ℝ q3 q297 (⟨20, 0, 0⟩) (⟨0, 20, 0⟩) rfl
                                 have q867 := @Cash.Proof.cLeaf ℝ q3 q59 (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) rfl
                                 have q868 := @Cash.Proof.both ℝ _ q312 q69 q554 q548 Cash.Proof.z Cash.Proof.z Cash.Proof.z q866 q867 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                 have q869 := @Cash.Proof.cLeaf ℝ q3 q144 (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                                 have q870 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨32, 0, 0⟩ q144) q510 q265 Cash.Proof.z q510 q869 (@Cash.Proof.azl ℝ q3 q510)
                                 have q871 := Cash.Proof.both _ _ _ _ _ _ _ q870 q868 (@Cash.Proof.azr ℝ q3 q510)
                                 have q872 := @Cash.Proof.right1 ℝ _ q578 q563 q407 q510 (Cash.Proof.node q578 q510) q871 (@Cash.Proof.aj ℝ q3 q578 q510)
                                 have q873 := @Cash.Proof.aLeaf ℝ q3 q146 (⟨28, 0, 0⟩) (⟨4, 0, 0⟩) (⟨32, 0, 0⟩) rfl
                                 have q874 := @Cash.Proof.cLeaf ℝ q3 q120 (⟨320, 0, 0⟩) (⟨0, 320, 0⟩) rfl
                                 have q875 := Cash.Proof.both _ _ _ _ _ _ _ q873 q874 (@Cash.Proof.azr ℝ q3 q266)
                                 let q876 := Cash.Proof.node q266 q6
                                 have q877 := @Cash.Proof.right0 ℝ _ q833 q6 q395 q266 q876 q875 (@Cash.Proof.aj ℝ q3 q266 q6)
                                 have q878 := Cash.Proof.right0 _ _ _ _ _ q877 (@Cash.Proof.aj ℝ q3 q876 q809)
                                 have q879 := Cash.Proof.both _ _ _ _ _ _ _ q872 q878 (@Cash.Proof.aj ℝ _ _ _)
                                 have q880 := Cash.Proof.both _ _ _ _ _ _ _ q865 q879 (@Cash.Proof.aj ℝ _ _ _)
                                 let q881 := Cash.Proof.node q111 q847
                                 have q882 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q3 q111 q847) (@Cash.Proof.aj ℝ q3 q572 q881)
                                 let q883 := Cash.Proof.node q850 q400
                                 have q884 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q3 q400 q850) (@Cash.Proof.aj ℝ q3 q849 q883)
                                 let q885 := Cash.Proof.node q572 q881
                                 let q886 := Cash.Proof.node q849 q883
                                 have q887 := Cash.Proof.both _ _ _ _ _ _ _ q882 q884 (@Cash.Proof.aj ℝ q3 q885 q886)
                                 have q888 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.node q68 q857) (Cash.Proof.node (Cash.Proof.node q578 q510) (Cash.Proof.node q876 q809))) (Cash.Proof.node q885 q886)
                                 have q890 := @Cash.Proof.aLeaf ℝ q3 q440 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q891 := @Cash.Proof.cLeaf ℝ q3 q440 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q892 := @Cash.Proof.left1 ℝ _ q785 (Cash.Proof.leaf ⟨0, 2, 0⟩ q440) (Cash.Proof.leaf ⟨2, 0, 0⟩ q440) Cash.Proof.z q785 q891 (@Cash.Proof.azr ℝ q3 q785)
                                 have q893 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q439) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q667) q182 q890 q892
                                 have q894 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1280, 0, 0⟩) (⟨1280, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q784) rfl
                                 have q895 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1280, 0, 0⟩) (⟨0, 2560, 0⟩) (@Cash.Proof.epsR ℝ q3 q440) rfl
                                 let q896 := Cash.Proof.leaf ⟨1280, 0, 0⟩ q784
                                 let q897 := Cash.Proof.leaf ⟨0, 2560, 0⟩ q440
                                 have q898 := Cash.Proof.mulL _ _ _ _ _ _ q894 q895 (@Cash.Proof.aj ℝ q3 q896 q897)
                                 have q899 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q893)) q898
                                 have q900 := @Cash.Proof.aLeaf ℝ q3 q517 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                 let q901 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 2000 Cash.Proof.eps)
                                 have q902 := @Cash.Proof.cLeaf ℝ q3 q517 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                 let q903 := Cash.Proof.pre (Cash.L.Lg q901) 1 Cash.Proof.eps
                                 have q904 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q903)
                                 have q905 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q515) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q901) q210 q900 (Cash.Proof.left0 _ _ _ _ _ q902 q904)
                                 have q906 := @Cash.Proof.cLeaf ℝ q3 q903 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q907 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q517) (Cash.Proof.leaf ⟨1, 0, 0⟩ q903) (Cash.Proof.leaf ⟨2, 0, 0⟩ q517) (Cash.Proof.leaf
                                   ⟨0, 1, 0⟩ q903) Cash.Proof.z Cash.Proof.z Cash.Proof.z q902 q906 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                 have q908 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q517) rfl
                                 have q909 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q3 q903) (@Eq.refl Bool true)
                                 let q910 := Cash.Proof.leaf ⟨0, 1, 1⟩ q903
                                 have q911 := Cash.Proof.mulL _ _ _ _ _ _ q908 q909 (@Cash.Proof.aj ℝ q3 q518 q910)
                                 have q912 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) q911 (Cash.L.negD _ _ 4 q907 (Cash.L.packD _ _ q905))
                                 have q913 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node q518 q910) Cash.Proof.Kind.eq q912
                                 have q914 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 10, 0⟩) (⟨0, 10, 0⟩) (@Cash.Proof.epsR ℝ q3 q517) rfl
                                 have q915 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 10, 0⟩) (⟨5, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q903) rfl
                                 let q916 := Cash.Proof.leaf ⟨0, 10, 0⟩ q517
                                 have q917 := @Cash.Proof.aj ℝ q3 q916 (Cash.Proof.leaf ⟨5, 0, 0⟩ q903)
                                 have q918 := Cash.Proof.heqMul _ _ _ q913 (Cash.Proof.mulL _ _ _ _ _ _ q914 q915 q917)
                                 have q919 := Cash.Proof.hadd _ _ _ _ _ q899 q918 (@Cash.Proof.left1 ℝ _ q896 q897 _ _ _ (@Cash.Proof.right0 ℝ _ q916 _ q897 _ _ (@Cash.Proof.aj ℝ _ q897 q916) (@Cash.Proof.aj ℝ _ _ _))
                                   (@Cash.Proof.aj ℝ _ q896 _))
                                 have q920 := @Cash.Proof.aLeaf ℝ q3 q146 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q921 := @Cash.Proof.cLeaf ℝ q3 q146 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q922 := @Cash.Proof.left1 ℝ _ q142 (Cash.Proof.leaf ⟨0, 2, 0⟩ q146) (Cash.Proof.leaf ⟨2, 0, 0⟩ q146) Cash.Proof.z q142 q921 (@Cash.Proof.azr ℝ q3 q142)
                                 have q923 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q145) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q140) q15 q920 q922
                                 have q924 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32, 0⟩) (⟨0, 32, 0⟩) (@Cash.Proof.epsR ℝ q3 q141) rfl
                                 have q925 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 32, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q146) rfl
                                 let q926 := Cash.Proof.leaf ⟨0, 32, 0⟩ q141
                                 let q927 := Cash.Proof.leaf ⟨64, 0, 0⟩ q146
                                 have q928 := Cash.Proof.mulL _ _ _ _ _ _ q924 q925 (@Cash.Proof.aj ℝ q3 q926 q927)
                                 have q929 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q923)) q928
                                 have q930 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q919 q929 (@Cash.Proof.left0 ℝ _ q896 _ _ _ _ (@Cash.Proof.right1 ℝ _ q926 q927 q896 _ _ (@Cash.Proof.ajs ℝ _ q896 q927) (@Cash.Proof.aj ℝ _ q926 _))
                                   (@Cash.Proof.aj ℝ _ _ _))
                                 have q931 := @Cash.Proof.aLeaf ℝ q3 q903 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q932 := @Cash.Proof.cLeaf ℝ q3 q903 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q933 := @Cash.Proof.left1 ℝ _ q223 (Cash.Proof.leaf ⟨0, 2, 0⟩ q903) (Cash.Proof.leaf ⟨2, 0, 0⟩ q903) Cash.Proof.z q223 q932 (@Cash.Proof.azr ℝ q3 q223)
                                 have q934 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q901) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q214) q174 q931 q933
                                 have q935 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨5, 0, 1⟩) (⟨5, 0, 1⟩) (@Cash.Proof.epsR ℝ q3 q222) rfl
                                 have q936 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨5, 0, 1⟩) (⟨0, 5, 0⟩) (@Cash.Proof.epsR ℝ q3 q903) rfl
                                 let q937 := Cash.Proof.leaf ⟨5, 0, 1⟩ q222
                                 let q938 := Cash.Proof.leaf ⟨0, 5, 0⟩ q903
                                 have q939 := Cash.Proof.mulL _ _ _ _ _ _ q935 q936 (@Cash.Proof.aj ℝ q3 q937 q938)
                                 have q940 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q934)) q939
                                 have q942 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q943 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) Cash.Proof.z q9 q942 (@Cash.Proof.azl ℝ q3 q9)
                                 have q944 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl)
                                 have q951 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q952 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q3) q951
                                 have q953 := @Cash.Proof.ajs ℝ q3 q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                 have q954 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q7) q952 q953
                                 have q960 := Cash.Proof.both _ _ _ _ _ _ _ q951 q461 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                 have q964 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨9999, 0, 0⟩) (⟨9999, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q10) rfl
                                 let q966 := Cash.Proof.pre (Cash.L.Lg q349) 1 Cash.Proof.eps
                                 have q967 := @Cash.Proof.aLeaf ℝ q3 q966 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q968 := @Cash.Proof.cLeaf ℝ q3 q966 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                 let q969 := Cash.Proof.pre (Cash.L.Lg q347) 1 Cash.Proof.eps
                                 let q970 := Cash.Proof.leaf ⟨1, 0, 0⟩ q969
                                 have q971 := Cash.Proof.left1 _ _ _ _ _ q968 (@Cash.Proof.azr ℝ q3 q970)
                                 have q972 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q349) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q347) q25 q967 q971
                                 have q973 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q969) (@Eq.refl Bool true)
                                 have q974 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨32, 0, 0⟩) (⟨0, 64, 0⟩) (@Cash.Proof.epsR ℝ q3 q966) (@Eq.refl Bool true)
                                 let q975 := Cash.Proof.leaf ⟨32, 0, 0⟩ q969
                                 let q976 := Cash.Proof.leaf ⟨0, 64, 0⟩ q966
                                 have q977 := Cash.Proof.mulL _ _ _ _ _ _ q973 q974 (@Cash.Proof.aj ℝ q3 q975 q976)
                                 have q978 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q972)) q977
                                 let q980 := Cash.Proof.node q938 q975
                                 let q981 := Cash.Proof.leaf ⟨9999, 0, 0⟩ q10
                                 have q982 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q3 q938 q975) (@Cash.Proof.aj ℝ q3 q980 q981)
                                 let q983 := Cash.Proof.node q980 q981
                                 have q984 := Cash.Proof.right0 _ _ _ _ _ q982 (@Cash.Proof.aj ℝ q3 q983 q976)
                                 have q985 := @Cash.Proof.aj ℝ q3 q937 (Cash.Proof.node q983 q976)
                                 let q987 := Cash.Proof.pre (Cash.L.Lg q167) 1 Cash.Proof.eps
                                 have q988 := @Cash.Proof.aLeaf ℝ q3 q987 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q989 := @Cash.Proof.cLeaf ℝ q3 q987 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q990 := @Cash.Proof.left1 ℝ _ q75 (Cash.Proof.leaf ⟨0, 2, 0⟩ q987) (Cash.Proof.leaf ⟨2, 0, 0⟩ q987) Cash.Proof.z q75 q989 (@Cash.Proof.azr ℝ q3 q75)
                                 have q991 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q167) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q73) q94 q988 q990
                                 have q992 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 5, 1⟩) (⟨0, 5, 1⟩) (@Cash.Proof.epsR ℝ q3 q74) rfl
                                 have q993 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 5, 1⟩) (⟨5, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q987) (@Eq.refl Bool true)
                                 let q994 := Cash.Proof.leaf ⟨0, 5, 1⟩ q74
                                 let q995 := Cash.Proof.leaf ⟨5, 0, 0⟩ q987
                                 have q996 := Cash.Proof.mulL _ _ _ _ _ _ q992 q993 (@Cash.Proof.aj ℝ q3 q994 q995)
                                 have q997 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q991)) q996
                                 have q998 := @Cash.Proof.aLeaf ℝ q3 q10 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q999 := @Cash.Proof.cLeaf ℝ q3 q10 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q1000 := @Cash.Proof.left1 ℝ _ q438 (Cash.Proof.leaf ⟨0, 2, 0⟩ q10) (Cash.Proof.leaf ⟨2, 0, 0⟩ q10) Cash.Proof.z q438 q999 (@Cash.Proof.azr ℝ q3 q438)
                                 have q1001 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q9) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q436) q179 q998 q1000
                                 have q1002 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2560, 0, 0⟩) (⟨2560, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q437) rfl
                                 have q1003 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2560, 0, 0⟩) (⟨0, 5120, 0⟩) (@Cash.Proof.epsR ℝ q3 q10) rfl
                                 let q1004 := Cash.Proof.leaf ⟨2560, 0, 0⟩ q437
                                 have q1005 := @Cash.Proof.aj ℝ q3 q1004 (Cash.Proof.leaf ⟨0, 5120, 0⟩ q10)
                                 have q1006 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q1001)) (Cash.Proof.mulL _ _ _ _ _ _ q1002 q1003 q1005)
                                 have q1007 := Cash.Proof.hadd _ _ _ _ _ q997 q1006 (@Cash.Proof.both ℝ _ q994 q995 q1004 _ _ _ _ (@Cash.Proof.aj ℝ _ q994 q1004) (@Cash.Proof.aj ℝ _ q995 _) (@Cash.Proof.aj ℝ _ _ _))
                                 have q1008 := @Cash.Proof.aLeaf ℝ q3 q10 (⟨9999, 0, 0⟩) (⟨0, 5120, 0⟩) (⟨4879, 0, 0⟩) rfl
                                 let q1009 := Cash.Proof.leaf ⟨4879, 0, 0⟩ q10
                                 have q1010 := Cash.Proof.right1 _ _ _ _ _ q1008 (@Cash.Proof.aj ℝ q3 q995 q1009)
                                 let q1011 := Cash.Proof.node q995 q1009
                                 have q1012 := Cash.Proof.left1 _ _ _ _ _ q1010 (@Cash.Proof.aj ℝ q3 q980 q1011)
                                 let q1013 := Cash.Proof.node q980 q1011
                                 have q1014 := Cash.Proof.left0 _ _ _ _ _ q1012 (@Cash.Proof.aj ℝ q3 q1013 q976)
                                 let q1015 := Cash.Proof.node q1004 q937
                                 have q1016 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q3 q937 q1004) (@Cash.Proof.aj ℝ q3 q994 q1015)
                                 have q1017 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q994 q1015) (Cash.Proof.node q1013 q976)
                                 have q1019 := @Cash.Proof.cLeaf ℝ q3 q903 (⟨5, 0, 0⟩) (⟨0, 5, 0⟩) rfl
                                 have q1020 := @Cash.Proof.right0 ℝ _ q938 q975 (Cash.Proof.leaf ⟨5, 0, 0⟩ q903) Cash.Proof.z q975 q1019 (@Cash.Proof.azl ℝ q3 q975)
                                 have q1021 := Cash.Proof.right0 _ _ _ _ _ q1020 (@Cash.Proof.aj ℝ q3 q975 q1011)
                                 let q1022 := Cash.Proof.node q897 q916
                                 let q1023 := Cash.Proof.node q975 q1011
                                 have q1024 := Cash.Proof.left1 _ _ _ _ _ q1021 (@Cash.Proof.aj ℝ q3 q1022 q1023)
                                 let q1025 := Cash.Proof.node q1022 q1023
                                 have q1026 := Cash.Proof.right0 _ _ _ _ _ q1024 (@Cash.Proof.aj ℝ q3 q1025 q976)
                                 let q1027 := Cash.Proof.node q927 q896
                                 let q1028 := Cash.Proof.node q994 q926
                                 let q1029 := Cash.Proof.node q1015 q1027
                                 have q1030 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q3 q926 q994) (@Cash.Proof.ajs ℝ q3 q1027 q1015) (@Cash.Proof.aj ℝ q3 q1028 q1029)
                                 have q1031 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q1028 q1029) (Cash.Proof.node q1025 q976)
                                 let q1034 := Cash.Proof.node q147 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q966) q491)
                                 have q1035 := @Cash.Proof.cLeaf ℝ q3 q490 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 let q1036 := Cash.Proof.leaf ⟨1, 0, 0⟩ q966
                                 have q1037 := Cash.Proof.left1 _ _ _ _ _ q1035 (@Cash.Proof.azr ℝ q3 q1036)
                                 have q1038 := Cash.Proof.both _ _ _ _ _ _ _ q150 q1037 (@Cash.Proof.azl ℝ q3 q1036)
                                 have q1039 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q157) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q145) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q349) q22
                                   (@Cash.Proof.ajs ℝ q3 q491 q147) q1038
                                 have q1040 := @Cash.Proof.cLeaf ℝ q3 q966 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q1041 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q966) q491 q1036 (Cash.Proof.leaf ⟨0, 1, 0⟩ q490) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1040 q494 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                 have q1042 := Cash.Proof.both _ _ _ _ _ _ _ q254 q1041 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                 have q1046 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 64, 0⟩) (⟨0, 64, 0⟩) (@Cash.Proof.epsR ℝ q3 q146) rfl
                                 have q1047 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 64, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q966) rfl
                                 have q1048 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 64, 0⟩) (⟨0, 64, 0⟩) (@Cash.Proof.epsR ℝ q3 q490) rfl
                                 let q1049 := Cash.Proof.leaf ⟨64, 0, 0⟩ q966
                                 let q1050 := Cash.Proof.leaf ⟨0, 64, 0⟩ q490
                                 have q1051 := Cash.Proof.mulL _ _ _ _ _ _ q1047 q1048 (@Cash.Proof.aj ℝ q3 q1049 q1050)
                                 let q1052 := Cash.Proof.leaf ⟨0, 64, 0⟩ q146
                                 have q1053 := @Cash.Proof.aj ℝ q3 q1052 (Cash.Proof.node q1049 q1050)
                                 have q1055 := @Cash.Proof.aLeaf ℝ q3 q652 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q1056 := @Cash.Proof.cLeaf ℝ q3 q652 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                 let q1057 := Cash.Proof.pre (Cash.L.Lg q740) 1 Cash.Proof.eps
                                 have q1058 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q1057)
                                 have q1059 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q651) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q740) q195 q1055 (Cash.Proof.left0 _ _ _ _ _ q1056 q1058)
                                 have q1060 := @Cash.Proof.cLeaf ℝ q3 q1057 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q1061 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q652) (Cash.Proof.leaf ⟨1, 0, 0⟩ q1057) (Cash.Proof.leaf ⟨2, 0, 0⟩ q652) (Cash.Proof.leaf
                                   ⟨0, 1, 0⟩ q1057) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1056 q1060 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                 have q1062 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q652) rfl
                                 have q1063 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q3 q1057) (@Eq.refl Bool true)
                                 let q1064 := Cash.Proof.leaf ⟨0, 1, 1⟩ q1057
                                 have q1065 := Cash.Proof.mulL _ _ _ _ _ _ q1062 q1063 (@Cash.Proof.aj ℝ q3 q655 q1064)
                                 have q1066 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) q1065 (Cash.L.negD _ _ 4 q1061 (Cash.L.packD _ _ q1059))
                                 have q1067 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node q655 q1064) Cash.Proof.Kind.eq q1066
                                 have q1068 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 320, 0⟩) (⟨0, 320, 0⟩) (@Cash.Proof.epsR ℝ q3 q652) rfl
                                 have q1069 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 320, 0⟩) (⟨160, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q1057) rfl
                                 let q1070 := Cash.Proof.leaf ⟨0, 320, 0⟩ q652
                                 have q1071 := @Cash.Proof.aj ℝ q3 q1070 (Cash.Proof.leaf ⟨160, 0, 0⟩ q1057)
                                 have q1072 := Cash.Proof.heqMul _ _ _ q1067 (Cash.Proof.mulL _ _ _ _ _ _ q1068 q1069 q1071)
                                 have q1073 := @Cash.Proof.aLeaf ℝ q3 q615 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q1074 := @Cash.Proof.cLeaf ℝ q3 q615 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q1075 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q987)
                                 have q1076 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q165) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q167) q91 q1073 (Cash.Proof.left1 _ _ _ _ _ q1074 q1075)
                                 have q1077 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 5, 0⟩) (⟨0, 5, 0⟩) (@Cash.Proof.epsR ℝ q3 q987) rfl
                                 have q1078 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 5, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q615) rfl
                                 let q1079 := Cash.Proof.leaf ⟨0, 5, 0⟩ q987
                                 let q1080 := Cash.Proof.leaf ⟨10, 0, 0⟩ q615
                                 have q1081 := Cash.Proof.mulL _ _ _ _ _ _ q1077 q1078 (@Cash.Proof.aj ℝ q3 q1079 q1080)
                                 have q1082 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q1076)) q1081
                                 have q1083 := @Cash.Proof.aLeaf ℝ q3 q1057 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q1084 := @Cash.Proof.cLeaf ℝ q3 q1057 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q1085 := @Cash.Proof.left1 ℝ _ q732 (Cash.Proof.leaf ⟨0, 2, 0⟩ q1057) (Cash.Proof.leaf ⟨2, 0, 0⟩ q1057) Cash.Proof.z q732 q1084 (@Cash.Proof.azr ℝ q3 q732)
                                 have q1086 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q740) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q729) q197 q1083 q1085
                                 have q1087 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨80, 0, 0⟩) (⟨80, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q730) rfl
                                 have q1088 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨80, 0, 0⟩) (⟨0, 160, 0⟩) (@Cash.Proof.epsR ℝ q3 q1057) rfl
                                 let q1089 := Cash.Proof.leaf ⟨80, 0, 0⟩ q730
                                 have q1090 := @Cash.Proof.aj ℝ q3 q1089 (Cash.Proof.leaf ⟨0, 160, 0⟩ q1057)
                                 have q1091 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q1086)) (Cash.Proof.mulL _ _ _ _ _ _ q1087 q1088 q1090)
                                 have q1092 := Cash.Proof.hadd _ _ _ _ _ q1082 q1091 (@Cash.Proof.right1 ℝ _ q1089 _ _ _ _ (@Cash.Proof.left1 ℝ _ q1079 q1080 _ _ _ (@Cash.Proof.aj ℝ _ q1080 _) (@Cash.Proof.aj ℝ _ q1079 _))
                                   (@Cash.Proof.aj ℝ _ q1089 _))
                                 have q1093 := @Cash.Proof.cLeaf ℝ q3 q1057 (⟨160, 0, 0⟩) (⟨0, 160, 0⟩) rfl
                                 have q1094 := @Cash.Proof.right1 ℝ _ q1080 (Cash.Proof.leaf ⟨0, 160, 0⟩ q1057) (Cash.Proof.leaf ⟨160, 0, 0⟩ q1057) Cash.Proof.z q1080 q1093 (@Cash.Proof.azr ℝ q3 q1080)
                                 have q1095 := Cash.Proof.left1 _ _ _ _ _ q1094 (@Cash.Proof.aj ℝ q3 q1070 q1080)
                                 let q1096 := Cash.Proof.node q1070 q1080
                                 have q1097 := Cash.Proof.right1 _ _ _ _ _ q1095 (@Cash.Proof.aj ℝ q3 q1079 q1096)
                                 have q1098 := @Cash.Proof.aj ℝ q3 q1089 (Cash.Proof.node q1079 q1096)
                                 have q1099 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q1072 q1092 (Cash.Proof.right1 _ _ _ _ _ q1097 q1098)
                                 let q1100 := Cash.Proof.node q1049 q1096
                                 have q1101 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q3 q1049 q1096) (@Cash.Proof.aj ℝ q3 q1100 q1050)
                                 let q1102 := Cash.Proof.node q1100 q1050
                                 have q1103 := Cash.Proof.right1 _ _ _ _ _ q1101 (@Cash.Proof.aj ℝ q3 q1079 q1102)
                                 let q1104 := Cash.Proof.node q1052 q1089
                                 have q1105 := @Cash.Proof.aj ℝ q3 q1104 (Cash.Proof.node q1079 q1102)
                                 have q1106 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q3 q1052 q1089) q1103 q1105
                                 have q1130 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨5, 0, 1⟩) (⟨5, 0, 1⟩) (@Cash.Proof.epsR ℝ q3 q78) rfl
                                 have q1131 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨5, 0, 1⟩) (⟨0, 5, 1⟩) (@Cash.Proof.epsR ℝ q3 q220) rfl
                                 let q1132 := Cash.Proof.leaf ⟨5, 0, 1⟩ q78
                                 let q1133 := Cash.Proof.leaf ⟨0, 5, 1⟩ q220
                                 have q1134 := Cash.Proof.mulL _ _ _ _ _ _ q1130 q1131 (@Cash.Proof.aj ℝ q3 q1132 q1133)
                                 let q1136 := Cash.Proof.node q1100 q1133
                                 have q1137 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q3 q1100 q1133) (@Cash.Proof.aj ℝ q3 q1136 q1050)
                                 let q1138 := Cash.Proof.node q1132 q1079
                                 let q1139 := Cash.Proof.node q1136 q1050
                                 have q1140 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q3 q1079 q1132) q1137 (@Cash.Proof.aj ℝ q3 q1138 q1139)
                                 have q1141 := @Cash.Proof.aj ℝ q3 q1104 (Cash.Proof.node q1138 q1139)
                                 have q1143 := @Cash.Proof.aLeaf ℝ q3 q490 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q1144 := @Cash.Proof.cLeaf ℝ q3 q490 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q1145 := @Cash.Proof.left1 ℝ _ q425 (Cash.Proof.leaf ⟨0, 2, 0⟩ q490) (Cash.Proof.leaf ⟨2, 0, 0⟩ q490) Cash.Proof.z q425 q1144 (@Cash.Proof.azr ℝ q3 q425)
                                 have q1146 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q157) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q159) q81 q1143 q1145
                                 have q1147 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 40, 0⟩) (⟨0, 40, 0⟩) (@Cash.Proof.epsR ℝ q3 q414) rfl
                                 have q1148 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 40, 0⟩) (⟨80, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q490) rfl
                                 let q1149 := Cash.Proof.leaf ⟨0, 40, 0⟩ q414
                                 let q1150 := Cash.Proof.leaf ⟨80, 0, 0⟩ q490
                                 have q1151 := Cash.Proof.mulL _ _ _ _ _ _ q1147 q1148 (@Cash.Proof.aj ℝ q3 q1149 q1150)
                                 have q1152 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q1146)) q1151
                                 have q1153 := @Cash.Proof.aLeaf ℝ q3 q786 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q1154 := @Cash.Proof.cLeaf ℝ q3 q786 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q1155 := @Cash.Proof.left1 ℝ _ q761 (Cash.Proof.leaf ⟨0, 2, 0⟩ q786) (Cash.Proof.leaf ⟨2, 0, 0⟩ q786) Cash.Proof.z q761 q1154 (@Cash.Proof.azr ℝ q3 q761)
                                 have q1156 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q665) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q663) q187 q1153 q1155
                                 have q1157 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨640, 0, 0⟩) (⟨640, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q759) rfl
                                 have q1158 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨640, 0, 0⟩) (⟨0, 1280, 0⟩) (@Cash.Proof.epsR ℝ q3 q786) rfl
                                 let q1159 := Cash.Proof.leaf ⟨640, 0, 0⟩ q759
                                 let q1160 := Cash.Proof.leaf ⟨0, 1280, 0⟩ q786
                                 have q1161 := Cash.Proof.mulL _ _ _ _ _ _ q1157 q1158 (@Cash.Proof.aj ℝ q3 q1159 q1160)
                                 have q1162 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q1156)) q1161
                                 have q1163 := Cash.Proof.hadd _ _ _ _ _ q1152 q1162 (@Cash.Proof.both ℝ _ q1149 q1150 q1159 q1160 _ _ _ (@Cash.Proof.aj ℝ _ q1149 q1159) (@Cash.Proof.aj ℝ _ q1150 q1160) (@Cash.Proof.aj ℝ _ _ _))
                                 have q1164 := @Cash.Proof.aLeaf ℝ q3 q62 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q1165 := @Cash.Proof.cLeaf ℝ q3 q62 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q1166 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q62) q335 (Cash.Proof.leaf ⟨2, 0, 0⟩ q62) Cash.Proof.z q335 q1165 (@Cash.Proof.azl ℝ q3 q335)
                                 have q1167 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q58) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q332) q37 q1164 q1166
                                 have q1168 := @Cash.Proof.cLeaf ℝ q3 q333 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q1169 := Cash.Proof.both _ _ _ _ _ _ _ q1165 q1168 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                 have q1170 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q62) rfl
                                 have q1171 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q3 q333) rfl
                                 let q1172 := Cash.Proof.leaf ⟨0, 1, 1⟩ q333
                                 have q1173 := Cash.Proof.mulL _ _ _ _ _ _ q1170 q1171 (@Cash.Proof.aj ℝ q3 q63 q1172)
                                 have q1174 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) q1173 (Cash.L.negD _ _ 4 q1169 (Cash.L.packD _ _ q1167))
                                 have q1175 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node q63 q1172) Cash.Proof.Kind.eq q1174
                                 have q1176 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@Cash.Proof.epsR ℝ q3 q62) rfl
                                 have q1177 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 8, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q333) rfl
                                 let q1178 := Cash.Proof.leaf ⟨0, 8, 0⟩ q62
                                 let q1179 := Cash.Proof.leaf ⟨4, 0, 0⟩ q333
                                 have q1180 := Cash.Proof.mulL _ _ _ _ _ _ q1176 q1177 (@Cash.Proof.aj ℝ q3 q1178 q1179)
                                 let q1182 := Cash.Proof.node q147 (Cash.Proof.node q970 (Cash.Proof.leaf ⟨0, 1, 0⟩ q279))
                                 have q1183 := @Cash.Proof.cLeaf ℝ q3 q969 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q1184 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q279)
                                 have q1185 := Cash.Proof.both _ _ _ _ _ _ _ q150 (Cash.Proof.left0 _ _ _ _ _ q1183 q1184) q1184
                                 have q1186 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q347) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q145) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q277) q27
                                   (@Cash.Proof.ajs ℝ q3 q970 q147) q1185
                                 have q1187 := @Cash.Proof.cLeaf ℝ q3 q969 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q1188 := @Cash.Proof.cLeaf ℝ q3 q279 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q1189 := @Cash.Proof.both ℝ _ q970 (Cash.Proof.leaf ⟨0, 1, 0⟩ q279) (Cash.Proof.leaf ⟨0, 1, 0⟩ q969) (Cash.Proof.leaf ⟨1, 0, 0⟩ q279) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1187 q1188
                                   (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                 have q1190 := Cash.Proof.both _ _ _ _ _ _ _ q254 q1189 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                 have q1194 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32, 0⟩) (⟨0, 32, 0⟩) (@Cash.Proof.epsR ℝ q3 q146) rfl
                                 have q1195 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32, 0⟩) (⟨0, 32, 0⟩) (@Cash.Proof.epsR ℝ q3 q969) rfl
                                 have q1196 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q279) rfl
                                 let q1197 := Cash.Proof.leaf ⟨0, 32, 0⟩ q969
                                 let q1198 := Cash.Proof.leaf ⟨32, 0, 0⟩ q279
                                 have q1199 := Cash.Proof.mulL _ _ _ _ _ _ q1195 q1196 (@Cash.Proof.aj ℝ q3 q1197 q1198)
                                 let q1200 := Cash.Proof.leaf ⟨0, 32, 0⟩ q146
                                 have q1201 := @Cash.Proof.aj ℝ q3 q1200 (Cash.Proof.node q1197 q1198)
                                 let q1204 := Cash.Proof.node q1200 q1159
                                 have q1205 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q3 q1159 q1200) (@Cash.Proof.aj ℝ q3 q1149 q1204)
                                 let q1206 := Cash.Proof.node q1149 q1204
                                 have q1207 := Cash.Proof.right1 _ _ _ _ _ q1205 (@Cash.Proof.aj ℝ q3 q1178 q1206)
                                 let q1208 := Cash.Proof.node q1150 q1160
                                 let q1209 := Cash.Proof.node q1179 q1198
                                 let q1210 := Cash.Proof.node q1208 q1209
                                 have q1211 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q3 q1208 q1209) (@Cash.Proof.aj ℝ q3 q1197 q1210)
                                 have q1212 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q1178 q1206) (Cash.Proof.node q1197 q1210)
                                 have q1214 := @Cash.Proof.aLeaf ℝ q3 q146 (⟨0, 64, 0⟩) (⟨0, 32, 0⟩) (⟨0, 96, 0⟩) rfl
                                 let q1215 := Cash.Proof.leaf ⟨0, 96, 0⟩ q146
                                 let q1216 := Cash.Proof.node q1089 q1159
                                 have q1217 := Cash.Proof.both _ _ _ _ _ _ _ q1214 (@Cash.Proof.aj ℝ q3 q1089 q1159) (@Cash.Proof.aj ℝ q3 q1215 q1216)
                                 let q1218 := Cash.Proof.node q1215 q1216
                                 have q1219 := Cash.Proof.right1 _ _ _ _ _ q1217 (@Cash.Proof.aj ℝ q3 q1149 q1218)
                                 have q1220 := @Cash.Proof.aj ℝ q3 q1178 (Cash.Proof.node q1149 q1218)
                                 have q1221 := @Cash.Proof.aLeaf ℝ q3 q490 (⟨0, 64, 0⟩) (⟨80, 0, 0⟩) (⟨16, 0, 0⟩) rfl
                                 let q1222 := Cash.Proof.leaf ⟨16, 0, 0⟩ q490
                                 have q1223 := Cash.Proof.right0 _ _ _ _ _ q1221 (@Cash.Proof.aj ℝ q3 q1222 q1160)
                                 let q1224 := Cash.Proof.node q1222 q1160
                                 have q1225 := Cash.Proof.right0 _ _ _ _ _ q1223 (@Cash.Proof.aj ℝ q3 q1224 q1209)
                                 let q1226 := Cash.Proof.node q1224 q1209
                                 have q1227 := Cash.Proof.left1 _ _ _ _ _ q1225 (@Cash.Proof.aj ℝ q3 q1136 q1226)
                                 let q1228 := Cash.Proof.node q1132 q1197
                                 have q1229 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q3 q1132 q1197) (@Cash.Proof.aj ℝ q3 q1228 q1079)
                                 have q1230 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q1228 q1079) (Cash.Proof.node q1136 q1226)
                                 have q1231 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q1219 q1220) (Cash.Proof.both _ _ _ _ _ _ _ q1229 q1227 q1230) (@Cash.Proof.aj ℝ _ _ _)
                                 let q1233 := Cash.Proof.node q1149 q1004
                                 have q1234 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q3 q1004 q1149) (@Cash.Proof.aj ℝ q3 q1233 q937)
                                 have q1235 := @Cash.Proof.aLeaf ℝ q3 q146 (⟨64, 0, 0⟩) (⟨0, 96, 0⟩) (⟨0, 32, 0⟩) rfl
                                 let q1236 := Cash.Proof.node q1216 q896
                                 have q1237 := Cash.Proof.both _ _ _ _ _ _ _ q1235 (@Cash.Proof.ajs ℝ q3 q896 q1216) (@Cash.Proof.aj ℝ q3 q1200 q1236)
                                 let q1238 := Cash.Proof.node q1233 q937
                                 let q1239 := Cash.Proof.node q1200 q1236
                                 have q1240 := Cash.Proof.both _ _ _ _ _ _ _ q1234 q1237 (@Cash.Proof.aj ℝ q3 q1238 q1239)
                                 have q1241 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q1178 q1028) (Cash.Proof.node q1238 q1239)
                                 have q1242 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q3 q1028 q1178) q1240 q1241
                                 have q1243 := @Cash.Proof.cLeaf ℝ q3 q969 (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                 have q1244 := @Cash.Proof.right1 ℝ _ q1132 q1197 q975 Cash.Proof.z q1132 q1243 (@Cash.Proof.azr ℝ q3 q1132)
                                 have q1245 := @Cash.Proof.cLeaf ℝ q3 q987 (⟨5, 0, 0⟩) (⟨0, 5, 0⟩) rfl
                                 have q1246 := @Cash.Proof.left0 ℝ _ q995 q1009 q1079 Cash.Proof.z q1009 q1245 (@Cash.Proof.azl ℝ q3 q1009)
                                 have q1247 := @Cash.Proof.both ℝ _ q975 q1011 q1228 q1079 q1132 q1009 (Cash.Proof.node q1132 q1009) q1244 q1246 (@Cash.Proof.aj ℝ q3 q1132 q1009)
                                 have q1248 := @Cash.Proof.aj ℝ q3 q1022 (Cash.Proof.node q1132 q1009)
                                 have q1249 := @Cash.Proof.cLeaf ℝ q3 q966 (⟨0, 64, 0⟩) (⟨64, 0, 0⟩) rfl
                                 have q1250 := @Cash.Proof.right0 ℝ _ q1049 q1096 q976 Cash.Proof.z q1096 q1249 (@Cash.Proof.azl ℝ q3 q1096)
                                 have q1251 := @Cash.Proof.right0 ℝ _ q1100 q1133 q976 q1096 (Cash.Proof.node q1096 q1133) q1250 (@Cash.Proof.aj ℝ q3 q1096 q1133)
                                 have q1252 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q1096 q1133) q1226
                                 have q1253 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q1247 q1248) (Cash.Proof.right0 _ _ _ _ _ q1251 q1252) (@Cash.Proof.aj ℝ _ _ _)
                                 have q1254 := Cash.Proof.both _ _ _ _ _ _ _ q1242 q1253 (@Cash.Proof.aj ℝ _ _ _)
                                 have q1256 := @Cash.Proof.cLeaf ℝ q3 q62 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
                                 have q1257 := @Cash.Proof.cLeaf ℝ q3 q74 (⟨5, 0, 1⟩) (⟨0, 5, 1⟩) rfl
                                 have q1258 := @Cash.Proof.cLeaf ℝ q3 q141 (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                 have q1259 := @Cash.Proof.both ℝ _ q110 q264 q994 q926 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1257 q1258 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                 have q1260 := @Cash.Proof.both ℝ _ q68 q857 q1178 q1028 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1256 q1259 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                 have q1261 := @Cash.Proof.cLeaf ℝ q3 q414 (⟨40, 0, 0⟩) (⟨0, 40, 0⟩) rfl
                                 have q1262 := @Cash.Proof.cLeaf ℝ q3 q437 (⟨0, 2560, 0⟩) (⟨2560, 0, 0⟩) rfl
                                 have q1263 := @Cash.Proof.both ℝ _ q432 q484 q1149 q1004 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1261 q1262 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                 have q1264 := @Cash.Proof.cLeaf ℝ q3 q222 (⟨0, 5, 1⟩) (⟨5, 0, 1⟩) rfl
                                 have q1265 := @Cash.Proof.both ℝ _ q578 q510 q1233 q937 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1263 q1264 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                 have q1266 := @Cash.Proof.cLeaf ℝ q3 q146 (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                 have q1267 := Cash.Proof.left0 _ _ _ _ _ q1266 (@Cash.Proof.azl ℝ q3 q6)
                                 have q1268 := @Cash.Proof.cLeaf ℝ q3 q730 (⟨0, 80, 0⟩) (⟨80, 0, 0⟩) rfl
                                 have q1269 := @Cash.Proof.cLeaf ℝ q3 q759 (⟨0, 640, 0⟩) (⟨640, 0, 0⟩) rfl
                                 have q1270 := @Cash.Proof.both ℝ _ q754 q773 q1089 q1159 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1268 q1269 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                 have q1271 := @Cash.Proof.cLeaf ℝ q3 q784 (⟨0, 1280, 0⟩) (⟨1280, 0, 0⟩) rfl
                                 have q1272 := @Cash.Proof.both ℝ _ q779 q806 q1216 q896 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1270 q1271 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                 have q1273 := @Cash.Proof.both ℝ _ q876 q809 q1200 q1236 q6 Cash.Proof.z q6 q1267 q1272 (@Cash.Proof.azr ℝ q3 q6)
                                 have q1274 := @Cash.Proof.both ℝ _ (Cash.Proof.node q578 q510) (Cash.Proof.node q876 q809) q1238 q1239 Cash.Proof.z q6 q6 q1265 q1273 (@Cash.Proof.azl ℝ q3 q6)
                                 have q1275 := @Cash.Proof.both ℝ _ (Cash.Proof.node q68 q857) (Cash.Proof.node (Cash.Proof.node q578 q510) (Cash.Proof.node q876 q809)) (Cash.Proof.node q1178 q1028)
                                   (Cash.Proof.node q1238 q1239) Cash.Proof.z q6 q6 q1260 q1274 (@Cash.Proof.azl ℝ q3 q6)
                                 have q1276 := @Cash.Proof.cLeaf ℝ q3 q652 (⟨320, 0, 0⟩) (⟨0, 320, 0⟩) rfl
                                 have q1277 := @Cash.Proof.cLeaf ℝ q3 q615 (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) rfl
                                 have q1278 := @Cash.Proof.both ℝ _ q693 q629 q1070 q1080 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1276 q1277 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                 have q1279 := @Cash.Proof.cLeaf ℝ q3 q220 (⟨5, 0, 1⟩) (⟨0, 5, 1⟩) rfl
                                 have q1280 := @Cash.Proof.both ℝ _ q723 q511 q1096 q1133 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1278 q1279 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                 have q1281 := @Cash.Proof.cLeaf ℝ q3 q490 (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) rfl
                                 have q1282 := @Cash.Proof.cLeaf ℝ q3 q786 (⟨1280, 0, 0⟩) (⟨0, 1280, 0⟩) rfl
                                 have q1283 := @Cash.Proof.both ℝ _ q567 q804 q1222 q1160 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1281 q1282 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                 have q1284 := @Cash.Proof.cLeaf ℝ q3 q333 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                 have q1285 := @Cash.Proof.cLeaf ℝ q3 q279 (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                                 have q1286 := @Cash.Proof.both ℝ _ q385 q289 q1179 q1198 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1284 q1285 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                 have q1287 := @Cash.Proof.both ℝ _ q850 q400 q1224 q1209 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1283 q1286 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                 have q1288 := @Cash.Proof.both ℝ _ q849 q883 (Cash.Proof.node q1096 q1133) q1226 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1280 q1287 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                 have q1289 := @Cash.Proof.cLeaf ℝ q3 q440 (⟨2560, 0, 0⟩) (⟨0, 2560, 0⟩) rfl
                                 have q1290 := @Cash.Proof.cLeaf ℝ q3 q517 (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                                 have q1291 := @Cash.Proof.both ℝ _ q481 q559 q897 q916 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1289 q1290 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                 have q1292 := @Cash.Proof.cLeaf ℝ q3 q78 (⟨0, 5, 1⟩) (⟨5, 0, 1⟩) rfl
                                 have q1293 := @Cash.Proof.aLeaf ℝ q3 q10 (⟨0, 4880, 0⟩) (⟨4879, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q1294 := Cash.Proof.both _ _ _ _ _ _ _ q1292 q1293 (@Cash.Proof.azl ℝ q3 q11)
                                 have q1295 := @Cash.Proof.both ℝ _ q572 q881 q1022 (Cash.Proof.node q1132 q1009) Cash.Proof.z q11 q11 q1291 q1294 (@Cash.Proof.azl ℝ q3 q11)
                                 have q1296 := Cash.Proof.both _ _ _ _ _ _ _ q1295 q1288 (@Cash.Proof.azr ℝ q3 q11)
                                 have q1297 := Cash.Proof.both _ _ _ _ _ _ _ q1275 q1296 (@Cash.Proof.aj ℝ q3 q6 q11)
                                 have q1300 := fun (q1 : ¬Nat.cast (Stage.e p).d ≤ Stage.precision p) => have q229 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q77 _ _ q95 q213 (@Cash.Proof.aj ℝ _ q77 _))
                                   (Cash.Proof.negLE _ _ _ q1) :); have q234 := (fun (q169 : Cash.L.D q77 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q77)
                                   (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q172) q230 q231 _ _ 1 _ q169 (Cash.L.refute _ _ q228) (Cash.L.packD _ _ q229) (@Cash.L.topD ℝ q3 q232) (@Eq.refl Bool true) :); have q236 := (fun
                                   (q168 : Cash.L.D q73 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q73) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q77) q101 q104 _ _ 4 _ q168
                                   (Cash.L.refute _ _ q234) (Cash.L.packD _ _ q99) (@Cash.L.topD ℝ q3 q79) rfl :); have q238 := (fun (q166 : Cash.L.D q167 6) => Cash.L.Product.conflict _ _ _ q94 _ 5 _ q166 (Cash.L.packD _ _
                                   (Cash.Proof.hsq _ _ q91)) (Cash.L.refute _ _ q236) rfl :); have q240 := (fun (q164 : Cash.L.D q165 6) => Cash.L.Product.conflict _ _ _ q91 _ 5 _ q164 (Cash.L.packD _ _ (Cash.Proof.hsq _ _ q89))
                                   (Cash.L.refute _ _ q238) rfl :); have q242 := (fun (q162 : Cash.L.D q163 4) => Cash.L.Product.conflict _ _ _ q89 _ _ _ q162 (@Cash.L.topD ℝ q3 q163) (Cash.L.refute _ _ q240) rfl :); have q244 := (fun
                                   (q160 : Cash.L.D q161 4) => Cash.L.Product.conflict _ _ _ q86 _ _ _ q160 (@Cash.L.topD ℝ q3 q145) (Cash.L.refute _ _ q242) rfl :); have q245 := (Cash.L.intersect _ _ 5 (Cash.L.refute _ _ q244)
                                   (Cash.L.packD _ _ (Cash.Proof.hsq _ _ q84)) :); have q247 := (fun (q158 : Cash.L.D q159 6) => Cash.L.Product.conflict _ _ _ q84 _ 5 _ q158 (Cash.L.packD _ _ (Cash.Proof.hsq _ _ q81)) q245 rfl :);
                                   have q249 := (fun (q156 : Cash.L.D q157 6) => Cash.L.Product.conflict _ _ _ q81 _ 5 _ q156 (Cash.L.packD _ _ (Cash.Proof.hsq _ _ q20)) (Cash.L.refute _ _ q247) rfl :); have q251 := (fun
                                   (q155 : Cash.L.D q143 4) => Cash.L.Product.conflict _ _ _ q20 _ _ _ q155 (@Cash.L.topD ℝ q3 q143) (Cash.L.refute _ _ q249) rfl :); have q258 := (fun (q139 : Cash.L.D q148 3) => Cash.L.orClash _ _ _ _ q154
                                   (Cash.L.refute _ _ q251) (Cash.L.negD _ _ _ q256 q139) :); have q259 := (@Cash.L.unpackD ℝ q3 q148 Cash.Proof.Kind.eq (Cash.L.refute _ _ q258) :); have q268 := (Cash.Proof.heqMul _ _ _ q259
                                   (Cash.Proof.mulL _ _ _ _ _ _ q260 q263 q267) :); have q276 := (Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q138 q268 (Cash.Proof.left0 _ _ _ _ _ q274 q275) :); have q353 := (fun (q351 : Cash.L.D q140 4) =>
                                   Cash.L.Product.conflict _ _ _ q17 _ _ _ q351 (@Cash.L.topD ℝ q3 q145) (Cash.L.refute _ _ q251) rfl :); have q354 := (Cash.L.intersect _ _ 5 (Cash.L.refute _ _ q353) (Cash.L.packD _ _
                                   (Cash.Proof.hsq _ _ q15)) :); have q356 := (fun (q350 : Cash.L.D q145 4) => Cash.L.Product.conflict _ _ _ q15 _ _ _ q350 (@Cash.L.topD ℝ q3 q145) q354 rfl :); have q358 := (fun (q348 : Cash.L.D q349 4) =>
                                   Cash.L.Product.conflict _ _ _ q22 _ _ _ (Cash.L.refute _ _ q249) (Cash.L.refute _ _ q356) q348 rfl :); have q360 := (fun (q346 : Cash.L.D q347 4) => Cash.L.Product.conflict _ _ _ q25 _ _ _
                                   (Cash.L.refute _ _ q358) (Cash.L.refute _ _ q358) q346 rfl :); have q361 := (Cash.L.intersect _ _ 5 (Cash.L.refute _ _ q360) (Cash.L.packD _ _ (Cash.Proof.hsq _ _ q25)) :); have q363 := (fun
                                   (q345 : Cash.L.D q277 4) => Cash.L.Product.conflict _ _ _ q27 _ _ _ q361 (Cash.L.refute _ _ q356) q345 rfl :); have q365 := (fun (q344 : Cash.L.D q278 4) => Cash.L.Product.conflict _ _ _ q30 _ _ _
                                   (Cash.L.refute _ _ q363) (Cash.L.refute _ _ q363) q344 rfl :); have q366 := (Cash.L.intersect _ _ 5 (Cash.L.refute _ _ q365) (Cash.L.packD _ _ (Cash.Proof.hsq _ _ q30)) :); have q368 := (fun
                                   (q343 : Cash.L.D q57 4) => Cash.L.Product.conflict _ _ _ q32 _ _ _ q366 (Cash.L.refute _ _ q356) q343 rfl :); have q370 := (fun (q342 : Cash.L.D q58 4) => Cash.L.Product.conflict _ _ _ q35 _ _ _
                                   (Cash.L.refute _ _ q368) (Cash.L.refute _ _ q368) q342 rfl :); have q371 := (Cash.L.intersect _ _ 5 (Cash.L.refute _ _ q370) (Cash.L.packD _ _ (Cash.Proof.hsq _ _ q35)) :); have q373 := (fun
                                   (q341 : Cash.L.D q332 6) => Cash.L.Product.conflict _ _ _ q37 _ _ _ q371 q371 q341 rfl :); have q375 := (fun (q340 : Cash.L.D q328 4) => Cash.L.Product.conflict _ _ _ q40 _ _ _ (Cash.L.refute _ _ q373)
                                   (Cash.L.refute _ _ q356) q340 rfl :); have q377 := (fun (q327 : Cash.L.D q334 3) => Cash.L.orClash _ _ _ _ q339 (Cash.L.refute _ _ q375) q327 :); have q378 := (@Cash.L.unpackD ℝ q3 q334 Cash.Proof.Kind.eq
                                   (Cash.L.refute _ _ q377) :); have q387 := (Cash.Proof.heqMul _ _ _ q378 (Cash.Proof.mulL _ _ _ _ _ _ q384 q379 q386) :); have q388 := (Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q326 q387
                                   (@Cash.Proof.right0 ℝ _ _ q385 _ _ _ (@Cash.Proof.both ℝ _ q323 q312 q382 q383 _ _ _ (@Cash.Proof.aj ℝ _ q323 q382) (@Cash.Proof.aj ℝ _ q312 q383) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ q385)) :);
                                   have q389 := (Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q291 q388 (@Cash.Proof.both ℝ _ q288 q289 _ q385 _ _ _ (@Cash.Proof.right0 ℝ _ _ _ q288 _ _ (@Cash.Proof.aj ℝ _ q288 _) (@Cash.Proof.aj ℝ _ _ _))
                                   (@Cash.Proof.ajs ℝ _ q289 q385) (@Cash.Proof.aj ℝ _ _ _)) :); have q404 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q276 q389 q403 :);
                                   have q413 := (Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q71 q404 (Cash.Proof.right0 _ _ _ _ _ q411 q412) :); have q457 := (fun (q454 : Cash.L.D q455 4) => Cash.L.Product.conflict _ _ _ q43 _ _ _
                                   (Cash.L.refute _ _ q375) (Cash.L.refute _ _ q375) q454 rfl :); have q458 := (Cash.L.intersect _ _ 5 (Cash.L.refute _ _ q457) (Cash.L.packD _ _ (Cash.Proof.hsq _ _ q43)) :); have q460 := (fun
                                   (q453 : Cash.L.D q4 6) => Cash.L.Product.conflict _ _ _ q45 _ _ _ q458 q458 q453 rfl :); have q464 := (fun (q451 : Cash.L.D q9 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                                   (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q4) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q9) q462 q452 _ _ 4 _ (Cash.L.refute _ _ q460) q451 (Cash.L.packD _ _ q50) (@Cash.L.topD ℝ q3 q12)
                                   (@Eq.refl Bool true) :); have q466 := (fun (q450 : Cash.L.D q436 6) => Cash.L.Product.conflict _ _ _ q179 _ _ _ (Cash.L.refute _ _ q464) (Cash.L.refute _ _ q464) q450 rfl :); have q468 := (fun
                                   (q449 : Cash.L.D q439 6) => Cash.L.Product.conflict _ _ _ q176 _ _ _ (Cash.L.refute _ _ q466) (Cash.L.refute _ _ q464) q449 rfl :); have q469 := (@Cash.L.weaken ℝ _ q439 1 3 rfl
                                   (Cash.L.refute _ _ q468) :); have q476 := (fun (q435 : Cash.L.D q442 3) => Cash.L.orClash _ _ _ _ q448 q469 (Cash.L.negD _ _ _ q474 q435) :); have q477 := (@Cash.L.unpackD ℝ q3 q442 Cash.Proof.Kind.eq
                                   (Cash.L.refute _ _ q476) :); have q486 := (Cash.Proof.heqMul _ _ _ q477 (Cash.Proof.mulL _ _ _ _ _ _ q478 q483 q485) :); have q487 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q429 q434) q486
                                   (@Cash.Proof.both ℝ _ q432 q433 q484 _ _ _ _ (@Cash.Proof.aj ℝ _ q432 q484) (@Cash.Proof.right0 ℝ _ q481 q482 q433 _ _ (@Cash.Proof.ajs ℝ _ q433 q481) (@Cash.Proof.aj ℝ _ _ q482))
                                   (@Cash.Proof.aj ℝ _ _ _)) :); have q543 := (fun (q531 : Cash.L.D q532 3) => Cash.L.orClash _ _ _ _ q537 (Cash.L.refute _ _ q368) (Cash.L.negD _ _ _ q541 q531) :);
                                   have q544 := (@Cash.L.unpackD ℝ q3 q532 Cash.Proof.Kind.eq (Cash.L.refute _ _ q543) :); have q553 := (Cash.Proof.heqMul _ _ _ q544 (Cash.Proof.mulL _ _ _ _ _ _ q545 q550 q552) :);
                                   have q561 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q527 q530) q553 (Cash.Proof.left0 _ _ _ _ _ q558 q560) :);
                                   have q571 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q513 q561 q570 :); have q585 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q487 q571
                                   (Cash.Proof.both _ _ _ _ _ _ _ q582 q577 q584) :); have q611 := (Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q585 (Cash.Proof.heqMul _ _ _ q599 q604) (Cash.Proof.left0 _ _ _ _ _ q609 q610) :);
                                   have q639 := (fun (q632 : Cash.L.D q633 3) => Cash.L.orClash _ _ _ _ q637 (Cash.L.refute _ _ q242) q632 :); have q640 := (@Cash.L.unpackD ℝ q3 q633 Cash.Proof.Kind.eq (Cash.L.refute _ _ q639) :);
                                   have q649 := (Cash.Proof.heqMul _ _ _ q640 (Cash.Proof.mulL _ _ _ _ _ _ q646 q641 q648) :); have q669 := (fun (q666 : Cash.L.D q667 6) => Cash.L.Product.conflict _ _ _ q182 _ _ _ (Cash.L.refute _ _ q468)
                                   (Cash.L.refute _ _ q468) q666 rfl :); have q671 := (fun (q664 : Cash.L.D q665 6) => Cash.L.Product.conflict _ _ _ q184 _ _ _ (Cash.L.refute _ _ q669) (Cash.L.refute _ _ q464) q664 rfl :); have q673 := (fun
                                   (q662 : Cash.L.D q663 6) => Cash.L.Product.conflict _ _ _ q187 _ _ _ (Cash.L.refute _ _ q671) (Cash.L.refute _ _ q671) q662 rfl :); have q675 := (fun (q661 : Cash.L.D q115 6) =>
                                   Cash.L.Product.conflict _ _ _ q189 _ _ _ (Cash.L.refute _ _ q673) (Cash.L.refute _ _ q464) q661 rfl :); have q677 := (fun (q660 : Cash.L.D q116 6) => Cash.L.Product.conflict _ _ _ q114 _ _ _
                                   (Cash.L.refute _ _ q675) (Cash.L.refute _ _ q675) q660 rfl :); have q679 := (fun (q659 : Cash.L.D q651 6) => Cash.L.Product.conflict _ _ _ q192 _ _ _ (Cash.L.refute _ _ q677)
                                   (Cash.L.refute _ _ q464) q659 rfl :); have q680 := (@Cash.L.weaken ℝ _ q651 1 3 rfl (Cash.L.refute _ _ q679) :); have q685 := (fun (q650 : Cash.L.D q653 3) => Cash.L.orClash _ _ _ _ q658 q680
                                   (Cash.L.negD _ _ _ q683 q650) :); have q686 := (@Cash.L.unpackD ℝ q3 q653 Cash.Proof.Kind.eq (Cash.L.refute _ _ q685) :); have q695 := (Cash.Proof.heqMul _ _ _ q686
                                   (Cash.Proof.mulL _ _ _ _ _ _ q687 q690 q694) :); have q696 := (Cash.Proof.hadd _ _ _ _ _ q649 q695 (@Cash.Proof.both ℝ _ _ q647 q691 _ _ _ _ (@Cash.Proof.left1 ℝ _ q644 q645 q691 _ _
                                   (@Cash.Proof.aj ℝ _ q645 q691) (@Cash.Proof.aj ℝ _ q644 _)) (@Cash.Proof.right0 ℝ _ q692 q693 q647 _ _ (@Cash.Proof.aj ℝ _ q647 q692) (@Cash.Proof.aj ℝ _ _ q693)) (@Cash.Proof.aj ℝ _ _ _)) :);
                                   have q719 := (Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q696 (Cash.Proof.heqMul _ _ _ q708 q711) (Cash.Proof.left0 _ _ _ _ _ q716 q718) :);
                                   have q726 := (Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q631 q719 (Cash.Proof.both _ _ _ _ _ _ _ q722 q724 q725) :); have q742 := (fun (q739 : Cash.L.D q740 6) => Cash.L.Product.conflict _ _ _ q195 _ _ _
                                   (Cash.L.refute _ _ q679) (Cash.L.refute _ _ q679) q739 rfl :); have q744 := (fun (q738 : Cash.L.D q729 6) => Cash.L.Product.conflict _ _ _ q197 _ _ _ (Cash.L.refute _ _ q742)
                                   (Cash.L.refute _ _ q742) q738 rfl :); have q746 := (fun (q737 : Cash.L.D q315 6) => Cash.L.Product.conflict _ _ _ q200 _ _ _ (Cash.L.refute _ _ q744) (Cash.L.refute _ _ q464) q737 rfl :);
                                   have q747 := (@Cash.L.weaken ℝ _ q315 1 3 rfl (Cash.L.refute _ _ q746) :); have q748 := (fun (q727 : Cash.L.D q731 3) => Cash.L.orClash _ _ _ _ q736 q747 q727 :);
                                   have q749 := (@Cash.L.unpackD ℝ q3 q731 Cash.Proof.Kind.eq (Cash.L.refute _ _ q748) :); have q757 := (Cash.Proof.heqMul _ _ _ q749 (Cash.Proof.mulL _ _ _ _ _ _ q755 q750 q756) :);
                                   have q766 := (@Cash.L.weaken ℝ _ q115 1 3 rfl (Cash.L.refute _ _ q675) :); have q767 := (fun (q758 : Cash.L.D q760 3) => Cash.L.orClash _ _ _ _ q765 q766 q758 :);
                                   have q768 := (@Cash.L.unpackD ℝ q3 q760 Cash.Proof.Kind.eq (Cash.L.refute _ _ q767) :); have q776 := (Cash.Proof.heqMul _ _ _ q768 (Cash.Proof.mulL _ _ _ _ _ _ q774 q769 q775) :);
                                   have q782 := (Cash.Proof.hadd _ _ _ _ _ q757 q776 (Cash.Proof.both _ _ _ _ _ _ _ q780 q777 q781) :); have q792 := (@Cash.L.weaken ℝ _ q665 1 3 rfl (Cash.L.refute _ _ q671) :); have q798 := (fun
                                   (q783 : Cash.L.D q787 3) => Cash.L.orClash _ _ _ _ q791 q792 (Cash.L.negD _ _ _ q796 q783) :); have q799 := (@Cash.L.unpackD ℝ q3 q787 Cash.Proof.Kind.eq (Cash.L.refute _ _ q798) :);
                                   have q808 := (Cash.Proof.heqMul _ _ _ q799 (Cash.Proof.mulL _ _ _ _ _ _ q800 q805 q807) :); have q815 := (Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q782 q808
                                   (Cash.Proof.both _ _ _ _ _ _ _ q810 q813 q814) :); have q827 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q726 q815 (Cash.Proof.both _ _ _ _ _ _ _ q819 q825 q826) :);
                                   have q854 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q611 q827 q853 :); have q889 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q413 q854
                                   (Cash.Proof.both _ _ _ _ _ _ _ q880 q887 q888) :); have q949 := (fun (q946 : q7 = 0) => have q947 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ q7 _ _ _
                                   (@Cash.Proof.normZero ℝ _) q48 (@Cash.Proof.azl ℝ _ _)) q946 :); have q948 := (Cash.L.intersect _ 4 3 (Cash.L.packD _ _ q947) (@Cash.L.negD ℝ _ q9 _ 3 q47 (@Cash.L.weaken ℝ _ q9 1 3 (@Eq.refl Bool true)
                                   (Cash.L.refute _ _ q464))) :); (Cash.L.botD _ q948 :) :); have q959 := (fun (q945 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q8)) 1) =>
                                   have q957 := (fun (q950 : 1 ≤ q7) => have q955 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q954 q950 :); have q956 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q955) (@Cash.L.negD ℝ _ _ _ 1
                                   (@Cash.Proof.both ℝ _ _ _ _ q9 _ _ _ q951 q461 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) q945) :); (Cash.L.botD _ q956 :) :); (Or.elim (Cash.L.Rules.natGap (Stage.A p)) q949 q957 :) :); have q962 := (fun
                                   (q941 : Cash.L.D q441 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q9) (@Cash.L.linkOne ℝ q3 Cash.L.Rules.realLaw) q943 (@Cash.Proof.azr ℝ q3 q441) _ 1 5 _
                                   (@Cash.L.topD ℝ q3 q9) q944 (Cash.L.negD _ _ _ q960 (Cash.L.refute _ _ q959)) q941 (@Eq.refl Bool true) :); have q963 := (@Cash.L.unpackD ℝ q3 q441 Cash.Proof.Kind.ge (Cash.L.refute _ _ q962) :);
                                   have q965 := (Cash.Proof.hmul _ _ _ _ _ q963 (@Cash.Proof.hpos ℝ q3 (⟨9999, 0, 0⟩) rfl) q964 :); have q979 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q965 q978 (@Cash.Proof.right0 ℝ _ q975 q976 _ _ _
                                   (@Cash.Proof.ajs ℝ _ _ q975) (@Cash.Proof.aj ℝ _ _ q976)) :); have q986 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q940 q979 (Cash.Proof.left1 _ _ _ _ _ q984 q985) :);
                                   have q1018 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ q986 q1007 (Cash.Proof.both _ _ _ _ _ _ _ q1016 q1014 q1017) :);
                                   have q1032 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ q930 q1018 (Cash.Proof.both _ _ _ _ _ _ _ q1030 q1026 q1031) :); have q1044 := (fun (q1033 : Cash.L.D q1034 3) =>
                                   Cash.L.orClash _ _ _ _ q1039 (Cash.L.refute _ _ q358) (Cash.L.negD _ _ _ q1042 q1033) :); have q1045 := (@Cash.L.unpackD ℝ q3 q1034 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1044) :);
                                   have q1054 := (Cash.Proof.heqMul _ _ _ q1045 (Cash.Proof.mulL _ _ _ _ _ _ q1046 q1051 q1053) :); have q1107 := (Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q1054 q1099 q1106 :); have q1116 := (fun
                                   (q1114 : Cash.L.D q292 6) => Cash.L.Product.conflict _ _ _ q203 _ _ _ (Cash.L.refute _ _ q746) (Cash.L.refute _ _ q746) q1114 rfl :); have q1118 := (fun (q1113 : Cash.L.D q293 6) =>
                                   Cash.L.Product.conflict _ _ _ q205 _ _ _ (Cash.L.refute _ _ q1116) (Cash.L.refute _ _ q1116) q1113 rfl :); have q1120 := (fun (q1112 : Cash.L.D q515 6) => Cash.L.Product.conflict _ _ _ q208 _ _ _
                                   (Cash.L.refute _ _ q1118) (Cash.L.refute _ _ q1118) q1112 rfl :); have q1122 := (fun (q1111 : Cash.L.D q901 6) => Cash.L.Product.conflict _ _ _ q210 _ _ _ (Cash.L.refute _ _ q1120)
                                   (Cash.L.refute _ _ q1120) q1111 rfl :); have q1124 := (fun (q1110 : Cash.L.D q214 6) => Cash.L.Product.conflict _ _ _ q174 _ _ _ (Cash.L.refute _ _ q1122) (Cash.L.refute _ _ q1122) q1110 rfl :);
                                   have q1126 := (fun (q1109 : Cash.L.D q172 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q214) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q172) q219 q224 _ _ 4 _
                                   (Cash.L.refute _ _ q1124) q1109 (Cash.L.packD _ _ q217) (@Cash.L.topD ℝ q3 q226) rfl :); have q1128 := (fun (q1108 : Cash.L.D q232 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                                   (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q77) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q172) q230 q231 _ _ 1 _ (@Cash.L.topD ℝ q3 q77) (Cash.L.refute _ _ q1126) (Cash.L.packD _ _ q229) q1108 rfl :);
                                   have q1129 := (@Cash.L.unpackD ℝ q3 q232 Cash.Proof.Kind.gt (Cash.L.refute _ _ q1128) :); have q1135 := (Cash.Proof.hmul _ _ _ _ _ q1129 (@Cash.Proof.hpos ℝ q3 (⟨5, 0, 1⟩) rfl) q1134 :);
                                   have q1142 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q1107 q1135 (Cash.Proof.left1 _ _ _ _ _ q1140 q1141) :); have q1192 := (fun (q1181 : Cash.L.D q1182 3) =>
                                   Cash.L.orClash _ _ _ _ q1186 (Cash.L.refute _ _ q363) (Cash.L.negD _ _ _ q1190 q1181) :); have q1193 := (@Cash.L.unpackD ℝ q3 q1182 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1192) :);
                                   have q1202 := (Cash.Proof.heqMul _ _ _ q1193 (Cash.Proof.mulL _ _ _ _ _ _ q1194 q1199 q1201) :); have q1203 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q1175 q1180) q1202
                                   (@Cash.Proof.both ℝ _ q1178 q1179 q1200 _ _ _ _ (@Cash.Proof.aj ℝ _ q1178 q1200) (@Cash.Proof.right1 ℝ _ q1197 q1198 q1179 _ _ (@Cash.Proof.aj ℝ _ q1179 q1198) (@Cash.Proof.aj ℝ _ q1197 _))
                                   (@Cash.Proof.aj ℝ _ _ _)) :); have q1213 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q1163 q1203 (Cash.Proof.both _ _ _ _ _ _ _ q1207 q1211 q1212) :);
                                   have q1232 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q1142 q1213 q1231 :); have q1255 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q1032 q1232 q1254 :);
                                   have q1298 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q889 q1255 q1297 :); have q1299 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q53 q56) q1298
                                   (@Cash.Proof.both ℝ _ _ q441 q6 q11 _ _ _ (@Cash.Proof.cLeaf ℝ _ q5 _ _ (@Eq.refl Bool true)) q472 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :); (Cash.Proof.hfalse q1299 :)
                                 exact Classical.byContradiction q1300), fun _ _ _ _ => f.start ..,
    fun i hi _ => ⟨⟨i,hi⟩,fun _ hx _ hy ex ey prox =>
      f.next _ ⟨i,hi⟩ hx hy (ex.trans ey.symm) prox⟩, fun x _ y _ e h =>
        f.final.mpr (e ▸ f.final.mp h)⟩

theorem cols_rate (f : Steps p) : (cols f : ℝˢ) ≤ rate f * Rows p := by
  (suffices q0 : ∀ {p : Stage} (f : Step p), Nat.cast (Rise.cols (Step.r f)) ≤ Rise.beta (Step.r f) * Nat.cast (Stage.rows p) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q13 := @instMulHy._proof_1 ℝ Real.instMul (rate f) (hnatCast (Rows p))
      have q28 := fun (q14 : ShelfModel.Stage) => have q26 := (fun (q15 : ShelfModel.Sample → Stage) (q16 : Rep q14 p q15) => have q23 := (fun (q17 : Reidx q14) (q18 : (i : ShelfModel.Sample) → Step (q15 (q17.run i)))
        (q19 : Rep q17.stage f q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q15 (q17.run i)) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q16 q17) :);
        have q21 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ q18 q20 q19 :); have q22 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Rise.beta (Step.r ρ.2)) _ (fixed ℝ) _ q21 (@Transfer.tr_std q17.stage Type ℝ) :);
        (Transfer.doneBase q17.stage _ q22 :) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q15 (@Transfer.Prog.models_empty q14) q16 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Step ρ.2) _ _ q24 :); (Transfer.discharge _ _ _ _ _ q25 q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 Type Stage) q26 :)
      have q45 := fun (q1 : ShelfModel.Stage) => have q43 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q40 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Step (q2 (q4.run i))) (q6 : Rep q4.stage f q5) =>
        have q7 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2)
        (Steps p) _ f _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@cols._proof_1 p f) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (cols f) _ (fun i => Rise.cols (Step.r (q5 i)))
        (@Transfer.Prog.models_empty q4.stage) q9 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (cols f)) _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast
        (cols f)) _ (fun i => Nat.cast (Rise.cols (Step.r (q5 i)))) (@Transfer.Prog.models_empty q4.stage) q11 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q28) _ q8 :); have q30 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) (fixed ℝ) _ (rate f) _ (fun i => Rise.beta (Step.r (q5 i))) (@Transfer.Prog.models_empty q4.stage) q29 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (Rows._proof_1 p) _ q7 :);
        have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Rows p) _ (fun i => Stage.rows (q2 (q4.run i))) (@Transfer.Prog.models_empty q4.stage) q31 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast (Rows p)) _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (Rows p)) _ (fun i => Nat.cast (Stage.rows (q2 (q4.run i)))) q30 q33 :);
        have q35 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (rate f * hnatCast (Rows p)) _ (fun i => Rise.beta (Step.r (q5 i)) * Nat.cast (Stage.rows (q2 (q4.run i)))) q12 (Transfer.Prog.rep_read _ _ _ _ _ q13 _ q34) :);
        have q36 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q35 :); have q38 := (fun (q37 : ShelfModel.Sample) => @q0 (q2 (q4.run q37)) (q5 q37) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q36 q38) :) :);
        have q41 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q41 :);
        (Transfer.discharge _ _ _ _ _ q42 q40 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q43 :)
      exact Transfer.doneClose _ _ q45); clear p cols_rate f; intro p f); exact f.r.cols_le

def weight {p : (fixed Stage)} (m : Masks p) : ℝˢ := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Mask (delta% ρ.2)) (fun ρ => ℝ) (fun ρ => stake (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Mask
  (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Mask (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
  (fixed Stage) Transfer.Prog.empty p) m) (fixed ℝ) (by
                                                         (set_option backward.isDefEq.respectTransparency false in
                                                          have q15 := fun (q1 : ShelfModel.Stage) => have q13 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q10 := (fun (q4 : Reidx q1)
                                                            (q5 : (i : ShelfModel.Sample) → Mask (q2 (q4.run i))) (q6 : Rep q4.stage m q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2
                                                            (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Mask ρ.2) (Transfer.Prog.readType
                                                            ((_ : PUnit.{1}) × Stage) (fun ρ => Mask ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) _ m _ q5 q7 q6 :);
                                                            have q9 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => stake ρ.2) _ (fixed ℝ) _ q8 (@Transfer.tr_std q4.stage Type ℝ) :); (Transfer.doneBase q4.stage _ q9 :) :);
                                                            have q11 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                            Mask ρ.2) _ _ q11 :); (Transfer.discharge _ _ _ _ _ q12 q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q13 :)
                                                          exact Transfer.doneClose _ _ q15))

namespace Track

theorem weight_bd (m : Masks p) :
    0 ≤ weight m ∧ weight m ≤ 1/2 := by
  (suffices q0 : ∀ {p : Stage} (m : Mask p), OfNat.ofNat (nat_lit 0) ≤ stake m ∧ stake m ≤ OfNat.ofNat (nat_lit 1) / Nat.cast (nat_lit 2) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q22 := fun (q8 : ShelfModel.Stage) => have q20 := (fun (q9 : ShelfModel.Sample → Stage) (q10 : Rep q8 p q9) => have q17 := (fun (q11 : Reidx q8) (q12 : (i : ShelfModel.Sample) → Mask (q9 (q11.run i)))
        (q13 : Rep q11.stage m q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q9 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q10 q11) :);
        have q15 := (Transfer.Prog.models_push _ (fun ρ => Mask ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Mask ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
        (fixed Stage) Transfer.Prog.empty p)) _ m _ q12 q14 q13 :); have q16 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => stake ρ.2) _ (fixed ℝ) _ q15 (@Transfer.tr_std q11.stage Type ℝ) :); (Transfer.doneBase q11.stage _ q16 :) :);
        have q18 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q9 (@Transfer.Prog.models_empty q8) q10 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Mask ρ.2) _ _ q18 :);
        (Transfer.discharge _ _ _ _ _ q19 q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8 Type Stage) q20 :)
      have q29 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q30 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv 1 2
      have q42 := fun (q1 : ShelfModel.Stage) => have q40 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q37 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Mask (q2 (q4.run i))) (q6 : Rep q4.stage m q5) =>
        have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q4.stage) (@Transfer.tr_std q4.stage ℝ 0) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Stage)
        (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Mask ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ =>
        Mask ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) _ m _ q5 q23 q6 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q22) _ q24 :);
        have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (weight m) _ (fun i => stake (q5 i)) q7 q25 :); have q27 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q26 :); have q28 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) (fixed ℝ) _ (weight m) _ (fun i => stake (q5 i)) (@Transfer.Prog.models_empty q4.stage) q25 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ q30 _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q4.stage) (@Transfer.tr_std _ ℝ _)) (@Transfer.tr_std _ ℝ _)) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (1 / 2) _
        (fun i => 1 / Nat.cast 2) q28 q31 :); have q33 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q32 :); have q35 := (fun (q34 : ShelfModel.Sample) => @q0 (q2 (q4.run q34)) (q5 q34) :); have q36 := (Transfer.finish _ _
        (Transfer.tr_and _ _ _ _ q27 q33) q35 :); (Transfer.doneBase q4.stage _ q36 :) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q39 := (Transfer.Prog.rep_readType _ (fun ρ => Mask ρ.2) _ _ q38 :); (Transfer.discharge _ _ _ _ _ q39 q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q40 :)
      exact Transfer.doneClose _ _ q42); clear p weight_bd m; intro p m)
  simpa using p.stake_rule m

end Track

namespace Console
variable {V : C.Obj} (a : Console p V) (f : Steps p)

/-- For scalar replay. -/
theorem view_dim (m : Masks p) {P : Window p} (e : (Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Scope (delta% ρ.2)) × Mask (delta% (delta% ρ.1).2)) (fun ρ => (delta% (delta% ρ.1).2) = Seat (delta% ρ.2)) (Transfer.Prog.push
  ((ρ : (_ : PUnit.{1}) × Stage) × Scope (delta% ρ.2)) (fun ρ => Mask (delta% (delta% ρ.1).2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Mask (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
  (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ =>
  Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) P) m))) :
    (a.view P).dim = G.res (weight m) := by
  rw [show a.view P = a.seats m by unfold seats; congr 1; (suffices q0 : ∀ {p : Stage} {P : Scope p} (m : Mask p), P = Seat m → P = Seat m from (by
                                                              set_option backward.isDefEq.respectTransparency false in
                                                              have q29 := fun (q1 : ShelfModel.Stage) => have q27 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q24 := (fun (q4 : Reidx q1)
                                                                (q5 : (i : ShelfModel.Sample) → Scope (q2 (q4.run i))) (q6 : Rep q4.stage P q5) => have q21 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Mask (q2 (q4.run
                                                                (q7.run i)))) (q9 : Rep q7.stage m q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q7.run i)))
                                                                (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.2) (Transfer.Prog.readType
                                                                ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) _ P _ (fun i => q5 (q7.run i)) q10
                                                                (@Rep.reidx _ _ _ P q5 q6 q7) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Mask ρ.1.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Mask ρ.2)
                                                                (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) _ m _ q8 q11 q9 :); have q13 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                                                ρ.1.2 = Seat ρ.2) _ _ q12 :); have q20 := (fun (q14 : Reidx q7.stage) (q15 : ∀ (i : ShelfModel.Sample), q5 (q7.run (q14.run i)) = Seat (q8 (q14.run i))) =>
                                                                have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@seats._proof_1 p m) _ (@Transfer.Prog.models_push _ _ _ _ _ m _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _
                                                                (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx q3 q4) q7) q14)) (@Rep.reidx _ _ _ m q8 q9 q14)) :); have q17 := (Transfer.tr_eq _ _ _ _ _ _
                                                                (@Rep.reidx _ _ _ P _ (@Rep.reidx _ _ _ P q5 q6 q7) q14) q16 :); have q19 := (Transfer.finish _ _ q17 (fun (q18 : ShelfModel.Sample) => q0 _ (q15 q18)) :);
                                                                (Transfer.doneBase q14.stage _ q19 :) :); (Transfer.dischargeProof _ _ _ e _ q13 q20 :) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _
                                                                (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Mask ρ.2) _ _ q22 :);
                                                                (Transfer.discharge _ _ _ _ _ q23 q21 :) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                                                have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q25 :); (Transfer.discharge _ _ _ _ _ q26 q24 :) :);
                                                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q27 :)
                                                              exact Transfer.doneClose _ _ q29); clear p a view_dim m P e; intro p P m e); exact e]
  exact a.sized m (by (suffices q0 : ∀ {p : Stage} (m : Mask p), stake m = stake m from (by
                          set_option backward.isDefEq.respectTransparency false in
                          have q21 := fun (q7 : ShelfModel.Stage) => have q19 := (fun (q8 : ShelfModel.Sample → Stage) (q9 : Rep q7 p q8) => have q16 := (fun (q10 : Reidx q7) (q11 : (i : ShelfModel.Sample) → Mask (q8 (q10.run i)))
                            (q12 : Rep q10.stage m q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q8 (q10.run i)) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q9 q10) :);
                            have q14 := (Transfer.Prog.models_push _ (fun ρ => Mask ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Mask ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
                            (fixed Stage) Transfer.Prog.empty p)) _ m _ q11 q13 q12 :); have q15 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => stake ρ.2) _ (fixed ℝ) _ q14 (@Transfer.tr_std q10.stage Type ℝ) :);
                            (Transfer.doneBase q10.stage _ q15 :) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q8 (@Transfer.Prog.models_empty q7) q9 :); have q18 := (Transfer.Prog.rep_readType _
                            (fun ρ => Mask ρ.2) _ _ q17 :); (Transfer.discharge _ _ _ _ _ q18 q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 Type Stage) q19 :)
                          have q35 := fun (q1 : ShelfModel.Stage) => have q33 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q30 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Mask (q2 (q4.run i)))
                            (q6 : Rep q4.stage m q5) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                            have q23 := (Transfer.Prog.models_push _ (fun ρ => Mask ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Mask ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
                            (fixed Stage) Transfer.Prog.empty p)) _ m _ q5 q22 q6 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q21) _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
                            (weight m) _ (fun i => stake (q5 i)) q23 q24 :); have q26 := (Transfer.Prog.tr_readProp _ (fun ρ => stake ρ.1.2 = ρ.2) _ _ q25 :); have q28 := (fun (q27 : ShelfModel.Sample) => @q0 (q2 (q4.run q27)) (q5 q27) :);
                            (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q26 q28) :) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                            have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Mask ρ.2) _ _ q31 :); (Transfer.discharge _ _ _ _ _ q32 q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q33 :)
                          exact Transfer.doneClose _ _ q35); clear p a view_dim m P e; intro p m); rfl)

variable [Track p G]

set_option maxHeartbeats 4000000 in
private theorem loss_dim :
    (a.X f).obj.dim - (a.zoom (mouth f) (good f)).dim ≤ gap p G 99 := by
  let m : Masks p := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Step (delta% ρ.2)) (fun ρ => Mask (delta% (delta% ρ.1).2)) (fun ρ => Step.lost (delta% ρ.2) (Step.suite (delta% ρ.2))) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage)
    (fun ρ => Step (delta% ρ.2)) (Steps p) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) f) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Mask (delta% ρ.2))
    (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (by
                         (set_option backward.isDefEq.respectTransparency false in
                          have q16 := fun (q1 : ShelfModel.Stage) => have q14 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q11 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Step (q2 (q4.run i)))
                            (q6 : Rep q4.stage f q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                            have q8 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Mask ρ.2) _ _ q7 :); have q10 := (Transfer.Prog.fits _ (fun ρ =>
                            Mask ρ.1.2) (fun ρ => Step.lost ρ.2 (Step.suite ρ.2)) _ (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Mask ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
                            (fixed Stage) Transfer.Prog.empty p)) _ q8 q9 :); (Transfer.doneBase q4.stage _ q10 :) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                            have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q12 :); (Transfer.discharge _ _ _ _ _ q13 q11 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q14 :)
                          exact Transfer.doneClose _ _ q16))
  have e := a.dim_add (P:=aperture (mouth f) (good f))
    (Q:=Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Step (delta% ρ.2)) (fun ρ => Slot (delta% (delta% ρ.1).2) → Prop) (fun ρ => Seat (Step.lost (delta% ρ.2) (Step.suite (delta% ρ.2)))) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage)
       (fun ρ => Step (delta% ρ.2)) (Steps p) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) f) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2))
       (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (by
            (set_option backward.isDefEq.respectTransparency false in
             have q16 := fun (q1 : ShelfModel.Stage) => have q14 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q11 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Step (q2 (q4.run i)))
               (q6 : Rep q4.stage f q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
               have q8 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q7 :); have q10 := (Transfer.Prog.fits _ (fun ρ => Slot ρ.1.2 → Prop)
               (fun ρ => Seat (Step.lost ρ.2 (Step.suite ρ.2))) _ (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) _ q8 q9 :);
               (Transfer.doneBase q4.stage _ q10 :) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ =>
               Step ρ.2) _ _ q12 :); (Transfer.discharge _ _ _ _ _ q13 q11 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q14 :)
             exact Transfer.doneClose _ _ q16))) (R:=mouth f)
    (by (suffices q0 : ∀ {p : Stage} (f : Step p) (i : Slot p), Seat (Step.input f) i ↔ focus (Seat (Step.input f)) (Step.ok f) i ∨ Seat (Step.lost f (Step.suite f)) i from (by
            set_option backward.isDefEq.respectTransparency false in
            let q4 := fixed Stage
            let q11 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) q4 Transfer.Prog.empty p
            let q12 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q11
            let q28 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Step ρ.2) (Steps p) q11 f
            have q34 := fun (q14 : ShelfModel.Stage) => have q32 := (fun (q15 : ShelfModel.Sample → Stage) (q16 : Rep q14 p q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q15
              (@Transfer.Prog.models_empty q14) q16 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q17 :); have q30 := (fun (q19 : Reidx q14) (q20 : (i : ShelfModel.Sample) → Step (q15 (q19.run i)))
              (q21 : Rep q19.stage f q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q15 (q19.run i)) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx q16 q19) :);
              have q23 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ q20 q22 q21 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Node ρ.2) _ _ q22 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type)
              (GermKit.U.standard Type) _ (Points p) _ (fun i => Node (q15 (q19.run i))) (@Transfer.Prog.models_empty q19.stage) q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _
              (fun i => Prop) q25 (@Transfer.tr_std q19.stage Type Prop) :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q26 :); have q29 := (@Transfer.Prog.fits.{0, 0} q19.stage
              ((ρ : (_ : PUnit.{1}) × Stage) × Step ρ.2) (fun ρ => Mask ρ.1.2) (fun ρ => Step.ok ρ.2) q28 (IPred (Points p)) (fun i => ⟨⟨PUnit.unit, q15 (q19.run i)⟩, q20 i⟩) q23 q27 :); (Transfer.doneBase q19.stage _ q29 :) :);
              (@Transfer.discharge q14 ShelfModel.Stage.first (Transfer.Prog.Fits ((ρ : (_ : PUnit.{1}) × Stage) × Step ρ.2) (fun ρ => Mask ρ.1.2) (fun ρ => Step.ok ρ.2) q28 (IPred (Points p))) (Steps p) f (fun i => Step
              (q15 i)) q18 q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 Type Stage) q32 :)
            let q36 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q12 q11 (mouth f)
            have q56 := fun (q40 : ShelfModel.Stage) => have q54 := (fun (q41 : ShelfModel.Sample → Stage) (q42 : Rep q40 p q41) => have q43 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q41
              (@Transfer.Prog.models_empty q40) q42 :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q43 :); have q52 := (fun (q45 : Reidx q40) (q46 : (i : ShelfModel.Sample) → Step (q41 (q45.run i)))
              (q47 : Rep q45.stage f q46) => have q48 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q41 (q45.run i)) (@Transfer.Prog.models_empty q45.stage) (Rep.reidx q42 q45) :);
              have q49 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ q46 q48 q47 :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q48 :); have q51 := (@Transfer.Prog.fits q45.stage
              ((ρ : (_ : PUnit.{1}) × Stage) × Step ρ.2) (fun ρ => Slot ρ.1.2 → Prop) (fun ρ => Seat (Step.lost ρ.2 (Step.suite ρ.2))) q28 q12 (fun i => ⟨⟨PUnit.unit, q41 (q45.run i)⟩, q46 i⟩) q49 q50 :);
              (Transfer.doneBase q45.stage _ q51 :) :); (@Transfer.discharge q40 ShelfModel.Stage.first (Transfer.Prog.Fits ((ρ : (_ : PUnit.{1}) × Stage) × Step ρ.2) (fun ρ => Slot ρ.1.2 → Prop) (fun ρ => Seat (Step.lost ρ.2
              (Step.suite ρ.2))) q28 q12) (Steps p) f (fun i => Step (q41 i)) q44 q52 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q40 Type Stage) q54 :)
            have q58 := Transfer.doneClose _ _ q56
            have q69 := fun (q1 : ShelfModel.Stage) => have q67 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q64 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Step (q2 (q5.run i)))
              (q7 : Rep q5.stage f q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q9 := (Transfer.Prog.models_push _
              (fun ρ => Step ρ.2) (Steps p) _ f _ q6 q8 q7 :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (@mouth._proof_1 p f) _ q9 :); have q13 := (@Transfer.Prog.models_push q5.stage ((_ : PUnit.{1}) × Stage) (fun ρ =>
              Scope ρ.2) q12 q11 (mouth f) (fun i => ⟨PUnit.unit, q2 (q5.run i)⟩) (fun i => Seat (Step.input (q6 i))) q8 q10 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q34) _ q9 :);
              have q37 := (@Transfer.Prog.models_push q5.stage ((ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) (fun ρ => Node ρ.1.2 → Prop) (IPred (Points p)) q36 (good f) (fun i => ⟨⟨PUnit.unit, q2 (q5.run i)⟩, Seat (Step.input (q6 i))⟩)
              (fun i => Step.ok (q6 i)) q13 q35 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (@aperture._proof_1 p (mouth f) (good f)) _ q37 :); have q39 := (@Transfer.Prog.models_push q5.stage
              ((ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) (fun ρ => Scope ρ.1.2) q12 q36 (aperture (mouth f) (good f)) (fun i => ⟨⟨PUnit.unit, q2 (q5.run i)⟩, Seat (Step.input (q6 i))⟩) (fun i => focus (Seat (Step.input (q6 i))) (Step.ok
              (q6 i))) q13 q38 :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q56) _ q9 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.1.2) q12 _ (Transfer.Prog.read
              ((ρ : (_ : PUnit.{1}) × Stage) × Step ρ.2) (fun ρ => Slot ρ.1.2 → Prop) (fun ρ => Seat (Step.lost ρ.2 (Step.suite ρ.2))) q28 q12 q58) _ (fun i => Seat (Step.lost (q6 i) (Step.suite (q6 i)))) q39 q57 :);
              have q60 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i : Slot ρ.1.1.1.2), ρ.1.1.2 i ↔ ρ.1.2 i ∨ ρ.2 i) _ _ q59 :); have q62 := (fun (q61 : ShelfModel.Sample) => @q0 (q2 (q5.run q61)) (q6 q61) :); (Transfer.doneBase q5.stage _
              (Transfer.finish _ _ q60 q62) :) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q66 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q65 :);
              (Transfer.discharge _ _ _ _ _ q66 q64 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q67 :)
            exact Transfer.doneClose _ _ q69); rename_i qc0; clear p a f qc0 loss_dim m; intro p f); rw [←f.focus_not_ok]; intro i; unfold focus; tauto)
    (by (suffices q0 : ∀ {p : Stage} (f : Step p) (i : Slot p), focus (Seat (Step.input f)) (Step.ok f) i → ¬Seat (Step.lost f (Step.suite f)) i from (by
            set_option backward.isDefEq.respectTransparency false in
            let q10 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)
            let q23 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Step ρ.2) (Steps p) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) f
            have q30 := fun (q12 : ShelfModel.Stage) => have q28 := (fun (q13 : ShelfModel.Sample → Stage) (q14 : Rep q12 p q13) => have q25 := (fun (q15 : Reidx q12) (q16 : (i : ShelfModel.Sample) → Step (q13 (q15.run i)))
              (q17 : Rep q15.stage f q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Points p) _ (fun i => Node (q13 (q15.run i))) (@Transfer.Prog.models_empty q15.stage)
              (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q15.stage) (@Rep.reidx q12 _ _ p q13 q14 q15))) :); have q19 := (Transfer.Prog.models_push _ (fun ρ =>
              Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q18 (@Transfer.tr_std q15.stage Type Prop) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q19 :);
              have q21 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q13 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q14 q15) :); have q22 := (Transfer.Prog.models_push _ (fun ρ =>
              Step ρ.2) (Steps p) _ f _ q16 q21 q17 :); have q24 := (@Transfer.Prog.fits q15.stage ((ρ : (_ : PUnit.{1}) × Stage) × Step ρ.2) (fun ρ => Mask ρ.1.2) (fun ρ => Step.ok ρ.2) q23 (IPred (Points p)) (fun i => ⟨⟨PUnit.unit, q13
              (q15.run i)⟩, q16 i⟩) q22 q20 :); (Transfer.doneBase q15.stage _ q24 :) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q13 (@Transfer.Prog.models_empty q12) q14 :);
              have q27 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q26 :); (Transfer.discharge _ _ _ _ _ q27 q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 Type Stage) q28 :)
            have q50 := fun (q35 : ShelfModel.Stage) => have q48 := (fun (q36 : ShelfModel.Sample → Stage) (q37 : Rep q35 p q36) => have q45 := (fun (q38 : Reidx q35) (q39 : (i : ShelfModel.Sample) → Step (q36 (q38.run i)))
              (q40 : Rep q38.stage f q39) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q36 (q38.run i)) (@Transfer.Prog.models_empty q38.stage) (Rep.reidx q37 q38) :);
              have q42 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ q39 q41 q40 :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q41 :); have q44 := (Transfer.Prog.fits _ (fun ρ =>
              Slot ρ.1.2 → Prop) (fun ρ => Seat (Step.lost ρ.2 (Step.suite ρ.2))) _ q10 _ q42 q43 :); (Transfer.doneBase q38.stage _ q44 :) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q36
              (@Transfer.Prog.models_empty q35) q37 :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q46 :); (Transfer.discharge _ _ _ _ _ q47 q45 :) :);
              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q35 Type Stage) q48 :)
            have q52 := Transfer.doneClose _ _ q50
            have q63 := fun (q1 : ShelfModel.Stage) => have q61 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q58 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Step (q2 (q4.run i)))
              (q6 : Rep q4.stage f q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
              have q8 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@mouth._proof_1 p f) _ q8 :); have q11 := (@Transfer.Prog.models_push q4.stage
              ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (mouth f) (fun i => ⟨PUnit.unit, q2 (q4.run i)⟩) (fun i => Seat (Step.input
              (q5 i))) q7 q9 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q30) _ q8 :); have q32 := (@Transfer.Prog.models_push q4.stage ((ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) (fun ρ => Node ρ.1.2 → Prop)
              (IPred (Points p)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (mouth f)) (good f) (fun i => ⟨⟨PUnit.unit, q2
              (q4.run i)⟩, Seat (Step.input (q5 i))⟩) (fun i => Step.ok (q5 i)) q11 q31 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@aperture._proof_1 p (mouth f) (good f)) _ q32 :); have q34 := (@Transfer.Prog.models_push q4.stage
              ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (aperture (mouth f) (good f)) (fun i => ⟨PUnit.unit, q2 (q4.run i)⟩) (fun i =>
              focus (Seat (Step.input (q5 i))) (Step.ok (q5 i))) q7 q33 :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q50) _ q8 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.2) q10 _
              (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Step ρ.2) (fun ρ => Slot ρ.1.2 → Prop) (fun ρ => Seat (Step.lost ρ.2 (Step.suite ρ.2))) q23 q10 q52) _ (fun i => Seat (Step.lost (q5 i) (Step.suite (q5 i)))) q34 q51 :);
              have q54 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i : Slot ρ.1.1.2), ρ.1.2 i → ¬ρ.2 i) _ _ q53 :); have q56 := (fun (q55 : ShelfModel.Sample) => @q0 (q2 (q4.run q55)) (q5 q55) :); (Transfer.doneBase q4.stage _
              (Transfer.finish _ _ q54 q56) :) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ =>
              Step ρ.2) _ _ q59 :); (Transfer.discharge _ _ _ _ _ q60 q58 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q61 :)
            exact Transfer.doneClose _ _ q63); rename_i qc0; clear p a f qc0 loss_dim m; intro p f); rw [←f.focus_not_ok]; intro i; unfold focus; tauto)
  rw [Sub.dim_obj,X,e,a.zoom_dim,add_sub_cancel_left,
    a.view_dim m (by unfold m; (suffices q0 : ∀ {x11 : Stage}, ∀ (x12 : Step x11), @Eq (Scope x11) (Seat (Step.lost x12 (Step.suite x12))) (Seat (Step.lost x12 (Step.suite x12))) from (by
                                   set_option backward.isDefEq.respectTransparency false in
                                   let q4 := fixed Stage
                                   let q18 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) q4 Transfer.Prog.empty p
                                   let q19 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q18
                                   have q26 := fun (q9 : ShelfModel.Stage) => have q24 := (fun (q10 : ShelfModel.Sample → Stage) (q11 : Rep q9 p q10) => have q21 := (fun (q12 : Reidx q9) (q13 : (i : ShelfModel.Sample) → Step (q10
                                     (q12.run i))) (q14 : Rep q12.stage f q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q10 (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q11 q12) :);
                                     have q16 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ q13 q15 q14 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q15 :); have q20 := (Transfer.Prog.fits _
                                     (fun ρ => Slot ρ.1.2 → Prop) (fun ρ => Seat (Step.lost ρ.2 (Step.suite ρ.2))) _ q19 _ q16 q17 :); (Transfer.doneBase q12.stage _ q20 :) :); have q22 := (Transfer.Prog.models_push _ (fun ρ =>
                                     Stage) q4 _ p _ q10 (@Transfer.Prog.models_empty q9) q11 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q22 :); (Transfer.discharge _ _ _ _ _ q23 q21 :) :);
                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9 Type Stage) q24 :)
                                   let q29 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Step ρ.2) (Steps p) q18 f
                                   have q30 := Transfer.doneClose _ _ q26
                                   let q43 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Mask ρ.2) q18
                                   have q48 := fun (q32 : ShelfModel.Stage) => have q46 := (fun (q33 : ShelfModel.Sample → Stage) (q34 : Rep q32 p q33) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q33
                                     (@Transfer.Prog.models_empty q32) q34 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q35 :); have q45 := (fun (q37 : Reidx q32) (q38 : (i : ShelfModel.Sample) → Step (q33
                                     (q37.run i))) (q39 : Rep q37.stage f q38) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q33 (q37.run i)) (@Transfer.Prog.models_empty q37.stage) (Rep.reidx q34 q37) :);
                                     have q41 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ q38 q40 q39 :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => Mask ρ.2) _ _ q40 :); have q44 := (Transfer.Prog.fits _
                                     (fun ρ => Mask ρ.1.2) (fun ρ => Step.lost ρ.2 (Step.suite ρ.2)) _ q43 _ q41 q42 :); (Transfer.doneBase q37.stage _ q44 :) :); (Transfer.discharge _ _ _ _ _ q36 q45 :) :);
                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q32 Type Stage) q46 :)
                                   have q50 := Transfer.doneClose _ _ q48
                                   have q61 := fun (q1 : ShelfModel.Stage) => have q59 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q56 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Step (q2 (q5.run i)))
                                     (q7 : Rep q5.stage f q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :);
                                     have q27 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ q6 q8 q7 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q26) _ q27 :);
                                     have q31 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.2) q19 _ (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Step ρ.2) (fun ρ => Slot ρ.1.2 → Prop) (fun ρ => Seat (Step.lost ρ.2
                                     (Step.suite ρ.2))) q29 q19 q30) _ (fun i => Seat (Step.lost (q6 i) (Step.suite (q6 i)))) q8 q28 :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q48) _ q27 :);
                                     have q51 := (Transfer.Prog.models_push _ (fun ρ => Mask ρ.1.2) q43 _ (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Step ρ.2) (fun ρ => Mask ρ.1.2) (fun ρ => Step.lost ρ.2
                                     (Step.suite ρ.2)) q29 q43 q50) _ (fun i => Step.lost (q6 i) (Step.suite (q6 i))) q31 q49 :); have q52 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 = Seat ρ.2) _ _ q51 :); have q54 := (fun
                                     (q53 : ShelfModel.Sample) => @q0 (q2 (q5.run q53)) (q6 q53) :); (Transfer.doneBase q5.stage _ (Transfer.finish _ _ q52 q54) :) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q2
                                     (@Transfer.Prog.models_empty q1) q3 :); have q58 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q57 :); (Transfer.discharge _ _ _ _ _ q58 q56 :) :);
                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q59 :)
                                   exact Transfer.doneClose _ _ q61); rename_i qc0; clear p a f qc0 loss_dim m e; intro p f); rfl)]
  have h : weight m ≤ 1/(Abar p)^100 := by
    unfold m; (suffices q0 : ∀ {p : Stage} (f : Step p), stake (Step.lost f (Step.suite f)) ≤ 1 / Nat.cast (Stage.A p) ^ 100 from (by
                  set_option backward.isDefEq.respectTransparency false in
                  let q13 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Mask ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)
                  let q14 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Step ρ.2) (Steps p) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) f
                  have q30 := fun (q15 : ShelfModel.Stage) => have q28 := (fun (q16 : ShelfModel.Sample → Stage) (q17 : Rep q15 p q16) => have q25 := (fun (q18 : Reidx q15) (q19 : (i : ShelfModel.Sample) → Step (q16 (q18.run i)))
                    (q20 : Rep q18.stage f q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q16 (q18.run i)) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx q17 q18) :);
                    have q22 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ q19 q21 q20 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Mask ρ.2) _ _ q21 :); have q24 := (Transfer.Prog.fits _ (fun ρ =>
                    Mask ρ.1.2) (fun ρ => Step.lost ρ.2 (Step.suite ρ.2)) _ q13 _ q22 q23 :); (Transfer.doneBase q18.stage _ q24 :) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q16
                    (@Transfer.Prog.models_empty q15) q17 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q26 :); (Transfer.discharge _ _ _ _ _ q27 q25 :) :);
                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15 Type Stage) q28 :)
                  have q31 := Transfer.doneClose _ _ q30
                  let q32 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Step ρ.2) (fun ρ => Mask ρ.1.2) (fun ρ => Step.lost ρ.2 (Step.suite ρ.2)) q14 q13 q31
                  have q41 := fun (q7 : ShelfModel.Stage) => have q39 := (fun (q8 : ShelfModel.Sample → Stage) (q9 : Rep q7 p q8) => have q36 := (fun (q10 : Reidx q7) (q11 : (i : ShelfModel.Sample) → Mask (q8 (q10.run i)))
                    (q12 : Rep q10.stage q32 q11) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q8 (q10.run i)) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q9 q10) :);
                    have q34 := (Transfer.Prog.models_push _ (fun ρ => Mask ρ.2) q13 _ q32 _ q11 q33 q12 :); have q35 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => stake ρ.2) _ (fixed ℝ) _ q34 (@Transfer.tr_std q10.stage Type ℝ) :);
                    (Transfer.doneBase q10.stage _ q35 :) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q8 (@Transfer.Prog.models_empty q7) q9 :); have q38 := (Transfer.Prog.rep_readType _ (fun ρ =>
                    Mask ρ.2) _ _ q37 :); (Transfer.discharge _ _ _ _ _ q38 q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 Type Stage) q39 :)
                  let q47 := Abar p ^ 100
                  have q48 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv 1 q47
                  have q50 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 100 (Abar p)
                  have q65 := fun (q1 : ShelfModel.Stage) => have q63 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q60 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Step (q2 (q4.run i)))
                    (q6 : Rep q4.stage f q5) => have q42 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                    have q43 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ q5 q42 q6 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Mask ρ.2) q13 _ q32 _ (fun i => Step.lost (q5 i) (Step.suite (q5 i))) q42
                    (Transfer.Prog.rep_read _ _ _ _ _ q31 _ q43) :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q41) _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (weight q32) _
                    (fun i => stake (Step.lost (q5 i) (Step.suite (q5 i)))) (@Transfer.Prog.models_empty q4.stage) q45 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1)
                    (@Transfer.Prog.models_empty q4.stage) (@Transfer.tr_std q4.stage ℝ 1) :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (Abar._proof_1 p) _ q42 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
                    (Abar p) _ (fun i => Nat.cast (Stage.A (q2 (q4.run i)))) (@Transfer.Prog.models_empty q4.stage) q51 :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ q50 _ q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                    (fixed ℝ) _ q47 _ ((fun i => Nat.cast (Stage.A (q2 (q4.run i))) ^ 100 : (ShelfModel.Sample → ℝ)) :) q49 q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (1 / q47) _ ((fun i => 1 / Nat.cast
                    (Stage.A (q2 (q4.run i))) ^ 100 : (ShelfModel.Sample → ℝ)) :) q46 (Transfer.Prog.rep_read _ _ _ _ _ q48 _ q54) :); have q56 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q55 :); have q58 := (fun
                    (q57 : ShelfModel.Sample) => @q0 (q2 (q4.run q57)) (q5 q57) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q56 q58) :) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
                    (@Transfer.Prog.models_empty q1) q3 :); have q62 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q61 :); (Transfer.discharge _ _ _ _ _ q62 q60 :) :);
                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q63 :)
                  exact Transfer.doneClose _ _ q65); rename_i qc0; clear p a f qc0 loss_dim m e; intro p f); simpa using f.lost_bound
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := weight m
   let q3 := Scale.res G q2
   let q4 := gap p G 99
   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
   let q8 := Tropic.Step.one q7
   let q10 := Scale.R.val (Scale.res G (Abar p))
   let q11 := Abar p - q10
   let q13 := Nbar p ^ 500
   let q14 : (NSA.Obj.El (fixed ℝ)) := hnatCast (SAM.Clock.q (meter p G)) ^ 128
   let q15 := @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 1) (Scale.R.val (Scale.res G (Abar p) ^ 99))
   let q16 := q10 ^ 99
   let q17 := Tropic.Op.inv q7 q16
   let q18 := Scale.R.val q3
   let q19 := Tropic.Op.sub q7 q18 q15
   let q20 := Abar p ^ 100
   let q21 := Tropic.Op.inv q7 q20
   let q22 := q2 - q18
   let q23 : (Tropic.Basis q7) := { base := 25800409, env := Tropic.fork q7 11 (Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q8) (Tropic.fork q7 1 (fun h => Abar p) fun h => hnatCast (SAM.Clock.q (meter p G))))
                                      (Tropic.fork q7 3 (fun h => q14) (Tropic.fork q7 4 (fun h => Nbar p) fun h => q13))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 (hnatCast (SAM.Clock.q (meter p G))))
                                      (Tropic.fork q7 7 (fun h => Scale.v G) fun h => Tropic.Step.cost q7 (Scale.v G))) (Tropic.fork q7 9 (fun h => q11) (Tropic.fork q7 10 (fun h => q10) fun h => Tropic.Op.sub q7 (Abar p) q13))))
                                      (Tropic.fork q7 17 (Tropic.fork q7 14 (Tropic.fork q7 12 (fun h => q15) (Tropic.fork q7 13 (fun h => q17) fun h => q19)) (Tropic.fork q7 15 (fun h => q18) (Tropic.fork q7 16 (fun h => Tropic.Op.sub q7
     (Nbar p) q14) fun h => 1 / q20))) (Tropic.fork q7 20 (Tropic.fork q7 18 (fun h => q21) (Tropic.fork q7 19 (fun h => Tropic.Op.sub q7 q2 (1 / q20)) fun h => q2)) (Tropic.fork q7 21 (fun h => q16) (Tropic.fork q7 22 (fun h => q20)
     fun h => q22)))) }
   have q24 := Tropic.spot_intro q7 q23 1 (Abar p) 25800409 rfl rfl
   have q25 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q23 9 q11 25800409 rfl rfl) _ _ (Tropic.spot_intro q7 q23 10 q10 25800409 rfl rfl) _ _ q24 (Tropic.Op.subRow q7 (Abar p) q10)
   have q26 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q7 q23 _ _ (@Tropic.spot_intro q7 q23 11 _ 25800409 rfl rfl) q13 _ (@Tropic.spot_intro q7 q23 5 q13 25800409 rfl rfl) _ _ q24 (@Tropic.Op.subRow q7 _ q13))
   have q27 := Tropic.Lin.ofZero _ _ true q13 _ (Tropic.Lin.rzPlus _ _ _ q25 _ q26)
   have q30 := Tropic.Op.scaleMul _ _ _ q15 _ _ (Tropic.Op.divRow q7 q8 q16) (Tropic.Op.oneRow q7)
   have q31 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q23 12 q15 25800409 rfl rfl) _ _ (Tropic.spot_intro q7 q23 13 q17 25800409 rfl rfl) _ _ q30
   have q34 := Tropic.Lin.ofZero _ _ true q19 _ (@Tropic.Lin.rzNeg q7 q23 _ (@Tropic.Lin.radd q7 q23 q19 _ (Tropic.spot_intro q7 q23 14 q19 25800409 rfl rfl) q15 _ (Tropic.spot_intro q7 q23 12 q15 25800409 rfl rfl) q18 _
     (@Tropic.spot_intro q7 q23 15 q18 25800409 rfl rfl) (@Tropic.Op.subRow q7 q18 q15)))
   have q39 := Tropic.Lin.ofZero _ _ true q18 _ (@Tropic.Lin.rzNeg q7 q23 _ (@Tropic.Lin.radd q7 q23 q22 _ (Tropic.spot_intro q7 q23 23 q22 25800409 rfl rfl) q18 _ (Tropic.spot_intro q7 q23 15 q18 25800409 rfl rfl) q2 _
     (Tropic.spot_intro q7 q23 20 q2 25800409 rfl rfl) (@Tropic.Op.subRow q7 q2 q18)))
   let q41 := Tropic.Step.two q7
   have q45 := fun (q43 : Tropic.Good q7 false false q8) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q43)
   have q46 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q23 0 q8 25800409 rfl rfl)
   have q47 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q46) 101
   let q50 := Scale.R.val q4
   have q60 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q7 q23 _ _ (@Tropic.spot_intro q7 q23 17 _ 25800409 rfl rfl) q21 _ (@Tropic.spot_intro q7 q23 18 q21 25800409 rfl rfl) 1 1 (@Tropic.Op.scaleMul q7 q8 q21 _ 1 1
     (@Tropic.Op.divRow q7 q8 q20) (Tropic.Op.oneRow q7)))
   have q61 := Tropic.Lin.rzPlus _ _ _ q60 _ (@Tropic.Lin.radd q7 q23 _ _ (@Tropic.spot_intro q7 q23 19 _ 25800409 rfl rfl) _ _ (@Tropic.spot_intro q7 q23 17 _ 25800409 rfl rfl) q2 _ (Tropic.spot_intro q7 q23 20 q2 25800409 rfl rfl)
     (@Tropic.Op.subRow q7 q2 _))
   have q63 := Tropic.spot_intro q7 q23 19 (Tropic.Op.sub q7 q2 (1 / q20)) 25800409 rfl rfl
   have q64 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q2 (1 / q20))) (@Tropic.Op.leSub q7 q2 _) h
   have q100 := Tropic.spot_intro q7 q23 2 (hnatCast (SAM.Clock.q (meter p G))) 25800409 rfl rfl
   have q101 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q41 _ q46) 64000
   have q104 := Tropic.Lin.ofZero _ _ true q14 _ (@Tropic.Lin.rzNeg q7 q23 _ (@Tropic.Lin.radd q7 q23 _ _ (@Tropic.spot_intro q7 q23 16 _ 25800409 rfl rfl) q14 _ (Tropic.spot_intro q7 q23 3 q14 25800409 rfl rfl) _ _
     (@Tropic.spot_intro q7 q23 4 _ 25800409 rfl rfl) (@Tropic.Op.subRow q7 _ q14)))
   have q105 := Tropic.spot_intro q7 q23 4 (Nbar p) 25800409 rfl rfl
   have q106 := Tropic.spot_intro q7 q23 16 (Tropic.Op.sub q7 (Nbar p) q14) 25800409 rfl rfl
   have q107 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 _ q14) (@Track.link p G _))
   have q111 := fun (q109 : Tropic.Good q7 true true q14) => Tropic.Step.cmp_z _ _ _ _ (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@SAM.Clock.q_trigger G _))) (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 _ q14 127 rfl)
     (@Tropic.Step.sign_zero q7 q14 (@Tropic.Step.pow_even q7 _ q14 64 rfl) q109))
   have q113 := fun (q103 : ¬Tropic.Promo q7 true q14 (Nbar p)) => have q108 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25800409 4))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q105 q103) (Tropic.Pack.spot
     (Nat.pow 25800409 16)) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q106 q107) :); (Tropic.Lin.finish q7 q23 true q14 true (Tropic.Pack.spot (Nat.pow 25800409 3)) (Tropic.spot_intro q7 q23 3 q14 25800409 rfl rfl) (Tropic.Pack.plus
                                                                                 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25800409 16)) (Tropic.Pack.spot (Nat.pow 25800409 3))) (Tropic.Pack.swap
                                                                                 (Tropic.Pack.spot (Nat.pow 25800409 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25800409 4))) (Tropic.Pack.spot
                                                                                 (Nat.pow 25800409 16)))) (Tropic.Lin.plus _ _ _ _ _ q104 _ q108) 0 (@Tropic.checked q7 q23 _ 25800409 rfl rfl) q111 :)
   have q114 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q113)
   have q117 := fun (q115 : Tropic.Good q7 false false q14) => Tropic.Step.cmp_z _ _ _ _ (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@SAM.Clock.q_trigger G _))) (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 _ q14 127 rfl) q115)
   have q119 := fun (q102 : Tropic.Good q7 false false q13) => Tropic.Step.cmp_link _ q41 _ _ q114 q117 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 _ q13 499 rfl) q102)
   have q135 := @Iff.mp _ (¬Tropic.Cmp q7 q41 (hnatCast (SAM.Clock.q (meter p G))) q8) (@Iff.refl _) (@And.right _ _ (@SAM.Clock.q_trigger G _))
   have q136 := Tropic.Mag.ofPow _ _ _ _ q100 _ _ (Tropic.spot_intro q7 q23 3 q14 25800409 rfl rfl) _ rfl (Tropic.Step.cmp_z _ _ _ _ q135)
   have q137 := Tropic.Mag.ofUnit _ _ q41 _ (Tropic.Mag.negUnit _ _ _ q136)
   have q138 := Tropic.Mag.ofUnit _ _ q41 _ (@Tropic.Mag.negUnit q7 q23 _ (@Tropic.Mag.ofPow q7 q23 _ _ q105 q13 _ (Tropic.spot_intro q7 q23 5 q13 25800409 rfl rfl) 500 rfl (@Tropic.Step.cmp_link q7 q41 q14 _ q114 q117)))
   have q139 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q137 500) _ q138
   have q158 := Tropic.Lin.ofZero _ _ true q15 _ (@Tropic.Lin.rzNeg q7 q23 _ (@Tropic.Lin.radd q7 q23 q19 _ (Tropic.spot_intro q7 q23 14 q19 25800409 rfl rfl) q15 _ (Tropic.spot_intro q7 q23 12 q15 25800409 rfl rfl) q18 _
     (Tropic.spot_intro q7 q23 15 q18 25800409 rfl rfl) (@Tropic.Op.subRow q7 q18 q15)))
   have q172 := Tropic.checked q7 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25800409 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25800409 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25800409 0)) 64000) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25800409 10)) 99) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25800409 21))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25800409 21)) (Tropic.Pack.spot (Nat.pow 25800409 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 25800409 1)) 100) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25800409 22))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25800409 22)) (Tropic.Pack.spot (Nat.pow 25800409 18))))) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25800409 2)) 128) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25800409 3))))) 500) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25800409 4)) 500) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25800409 5)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 25800409 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25800409 0)))) 63999) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25800409 20)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25800409 15)))))
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25800409 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25800409 3)))) 500) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25800409 10))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25800409 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25800409 1)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25800409 10)))) 100) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25800409 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25800409 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25800409 15))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25800409 12)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25800409 18)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25800409 20))))))))) 25800409 rfl rfl
   have q181 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q46)
   have q190 := Tropic.spot_intro q7 q23 11 (Tropic.Op.sub q7 (Abar p) q13) 25800409 rfl rfl
   have q191 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 _ q13) (@Track.A_rule p))
   have q195 := fun (q193 : Tropic.Good q7 true true q13) => Tropic.Step.cmp_link _ q41 _ _ q114 q117 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 _ q13 499 rfl) (@Tropic.Step.sign_zero q7 q13 (@Tropic.Step.pow_even q7 _ q13 250 rfl) q193))
   have q199 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q46) 63999
   have q200 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (@Tropic.Mag.negUnit q7 q23 _ (@Tropic.Mag.ofPow q7 q23 _ _ q105 q13 _ (Tropic.spot_intro q7 q23 5 q13 25800409 rfl rfl) 500 rfl (@Tropic.Step.cmp_link q7 q41 q14 _ q114 q117)))
   have q201 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 q23 _ _ (@Tropic.Mag.ofUnit q7 q23 _ _ (Tropic.Mag.negUnit _ _ _ q136)) 500) _ q200
   have q216 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q46) 6400001
   have q219 := fun (q217 : ¬Tropic.Promo q7 true q13 (Abar p)) => Tropic.Lin.finish q7 q23 true q13 true (Tropic.Pack.spot (Nat.pow 25800409 5)) (Tropic.spot_intro q7 q23 5 q13 25800409 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25800409 11)) (Tropic.Pack.spot (Nat.pow 25800409 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25800409 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25800409 1))) (Tropic.Pack.spot (Nat.pow 25800409 11)))) (@Tropic.Lin.plus q7 q23 _ q13 _ (@Tropic.Lin.ofZero q7 q23 _ q13 _ q26) _ (@Tropic.Lin.plus q7 q23 _ q13 _ (@Tropic.Lin.ofNotPromo q7 q23 q13 _ _ _ q24 q217) _
     (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q190 q191))) 0 (@Tropic.checked q7 q23 _ 25800409 rfl rfl) q195
   have q220 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q219)
   have q221 := Tropic.Mag.ofPow _ _ _ _ q24 _ _ (Tropic.spot_intro q7 q23 22 q20 25800409 rfl rfl) _ rfl (Tropic.Step.cmp_link _ q41 _ _ q220 q119)
   have q222 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q221)
   have q225 := fun (q223 : Tropic.Good q7 false false q20) => Tropic.Step.cmp_link _ q41 _ _ q220 q119 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 _ q20 99 rfl) q223)
   have q226 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q7 q23 22 q20 25800409 rfl rfl) _ _ (Tropic.spot_intro q7 q23 18 q21 25800409 rfl rfl) rfl q225
   have q227 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q226)
   have q228 := Tropic.Mag.plus _ _ _ _ q227 _ (@Tropic.Mag.times q7 q23 _ _ (@Tropic.Mag.ofUnit q7 q23 _ _ (Tropic.Mag.negUnit _ _ _ q136)) 50000)
   have q229 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q216 _ q222) _ q228
   have q237 := Tropic.checked q7 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25800409 17)) 1) (Tropic.Pack.swap (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 25800409 18)) 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25800409 19)) (Tropic.Pack.spot (Nat.pow 25800409 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25800409 20)))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25800409 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25800409 19))))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25800409 20))) 1))) 25800409 rfl rfl
   have q277 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q7 (Scale.v G) (hnatCast (SAM.Clock.q (meter p G)))) _ q136
   have q278 := Tropic.Mag.ofPow _ _ _ _ q105 _ _ (Tropic.spot_intro q7 q23 5 q13 25800409 rfl rfl) _ rfl (Tropic.Step.cmp_link _ q41 _ _ q114 q117)
   have q279 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q7 (Scale.v G) (hnatCast (SAM.Clock.q (meter p G)))) _ q278
   have q280 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q277 500) _ q279
   have q281 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q23 _ _ q46) _ q280
   have q282 := Tropic.spot_intro q7 q23 6 (Tropic.Step.cost q7 (hnatCast (SAM.Clock.q (meter p G)))) 25800409 rfl rfl
   have q283 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Scale.v G) (hnatCast (SAM.Clock.q (meter p G))))
   have q284 := Tropic.Mag.marked _ _ _ _ _ q282 (Tropic.Mag.rightMark _ _ _ _ q283)
   have q285 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q284 64000) _ (@Tropic.Mag.times q7 q23 _ _ (@Tropic.Mag.weak q7 q23 _ q41 _ _ q100 _ _ q282 (@Tropic.Step.cost_lb q7 _) (Tropic.Step.cmp_z _ _ _ _ q135)
     (@Tropic.Mag.twoMark q7 _)) 64000)
   have q288 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q7 _ q14) (@Track.link p G _))
   have q291 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q113)
   have q293 := fun (q286 : ¬Tropic.Cmp q7 q41 (Nbar p) q14) => have q287 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q23 3 q14 25800409 rfl rfl) q286 :); have q289 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25800409 3))) q287 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25800409 16))) (Tropic.Lin.ofGood _ _ _ (Nbar p) _ _ _ q106 q288) :); have q290 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q23 _ _ _
     (@Tropic.Lin.radd q7 q23 _ _ q106 q14 _ (Tropic.spot_intro q7 q23 3 q14 25800409 rfl rfl) _ _ q105 (@Tropic.Op.subRow q7 _ q14))) _ q289 :);
     (Tropic.Lin.finish q7 q23 true (Nbar p) true (Tropic.Pack.spot (Nat.pow 25800409 4)) q105 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25800409 16)) (Tropic.Pack.spot (Nat.pow 25800409 3)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25800409 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25800409 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25800409 16))))) q290 0
        (@Tropic.checked q7 q23 _ 25800409 rfl rfl) q291 :)
   have q294 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 (Scale.v G) (hnatCast (SAM.Clock.q (meter p G))))
   have q295 := Tropic.Mag.weak _ _ _ _ _ _ q105 _ _ (Tropic.spot_intro q7 q23 3 q14 25800409 rfl rfl) (Classical.byContradiction q293) (Tropic.Step.cmp_link _ q41 _ _ q114 q117) q294
   have q298 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q7 _ q13) (@Track.A_rule p))
   have q301 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q219)
   have q303 := fun (q296 : ¬Tropic.Cmp q7 q41 (Abar p) q13) => have q297 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q23 5 q13 25800409 rfl rfl) q296 :); have q299 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25800409 5))) q297 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25800409 11))) (Tropic.Lin.ofGood _ _ _ (Abar p) _ _ _ q190 q298) :); have q300 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q23 _ _ _
     (@Tropic.Lin.radd q7 q23 _ _ q190 q13 _ (Tropic.spot_intro q7 q23 5 q13 25800409 rfl rfl) _ _ q24 (@Tropic.Op.subRow q7 _ q13))) _ q299 :);
     (Tropic.Lin.finish q7 q23 true (Abar p) true (Tropic.Pack.spot (Nat.pow 25800409 1)) q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25800409 11)) (Tropic.Pack.spot (Nat.pow 25800409 5)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25800409 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25800409 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25800409 11))))) q300 0
        (@Tropic.checked q7 q23 _ 25800409 rfl rfl) q301 :)
   have q307 := Tropic.checked q7 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25800409 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25800409 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 25800409 0)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25800409 2)) 128) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25800409 3)))) 500) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25800409 4)) 500) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25800409 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25800409 6))) 64000) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25800409 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25800409 2)))) 64000)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 25800409 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25800409 4)))) 500) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25800409 5)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25800409 1)))))))) 25800409 rfl rfl
   have q309 := Tropic.spot_intro q7 q23 7 (Scale.v G) 25800409 rfl rfl
   have q310 := Tropic.spot_intro q7 q23 8 (Tropic.Step.cost q7 (Scale.v G)) 25800409 rfl rfl
   have q311 := @Iff.mp _ (¬Tropic.Cmp q7 (hnatCast (SAM.Clock.q (meter p G))) (Scale.v G) q8) (@Iff.refl _) (@And.left _ _ (@SAM.Clock.q_trigger G _))
   have q312 := Tropic.Mag.weak _ _ _ q41 _ _ q309 _ _ q310 (Tropic.Step.cost_lb q7 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q311) q294
   have q313 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q23 _ _ _ (@Tropic.spot_intro q7 q23 8 _ 25800409 rfl rfl) (@Tropic.Mag.leftMark q7 _ _ _ q283)) _ q312
   have q314 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q23 _ _ q46) _ q313
   have q315 := Tropic.checked q7 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25800409 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25800409 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25800409 0))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25800409 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25800409 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25800409 7))))))) 25800409 rfl rfl
   have q316 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q23 0 q8 25800409 rfl rfl) _ _ q309 q311 q45 _ q314 q315
   have q318 := fun (q1 : ¬q3 ≤ q4) => have q53 := (fun (q49 : q18 = q50) => have q51 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q18 q15) q49) :); have q52 := (@Iff.mpr (q18 ≤ q50) (Tropic.Good q7 true true q19)
     (Tropic.Op.leSub q7 q18 q15) q51 :); (q1 (Iff.mpr (@RTrop.le G q3 q4) q52) :) :); have q54 := (Tropic.Op.impApp _ _ (@Scale.R.gap G q3 q4) (Iff.mpr (@Iff.refl _) q53) :); have q56 := (fun (q48 : ¬Tropic.Cmp q7 (Scale.v G) q8 q19) =>
     @Iff.mp _ (¬¬Grow (Scale.v G) 1 (q18 - q50)) (@Iff.refl _) q54 (@Iff.mpr _ _ (@Iff.refl _) q48) :); have q57 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q23 0 q8 25800409 rfl rfl) _ _
     (Tropic.spot_intro q7 q23 14 q19 25800409 rfl rfl) (Classical.byContradiction q56) q45 (Tropic.Mag.rootMark q7 (Scale.v G)) :); have q70 := (fun (q68 : Tropic.Good q7 false false q19) => have q69 := (@Iff.mpr (q18 ≤ q50)
     (Tropic.Good q7 true true q19) (Tropic.Op.leSub q7 q18 q15) (Tropic.Step.of_zero _ _ true q68) :); (q1 (Iff.mpr (@RTrop.le G q3 q4) q69) :) :); have q162 := (fun (q160 : ¬Tropic.Good q7 true false q19) => q1 (@Iff.mpr _ _
     (@RTrop.le G q3 q4) (@Iff.mpr _ _ (Tropic.Op.leSub q7 q18 q15) (@Tropic.Step.sign_cover q7 q19 q160))) :); have q163 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q7 q23 14 q19 25800409 rfl rfl)
     (Classical.byContradiction q162) :); have q245 := (fun (q35 : Tropic.Promo q7 true q19 q18) => have q71 := (Tropic.Step.cmp_link _ q41 _ _ (Tropic.Step.promo_cmp _ _ _ _ q35) q70 :); have q87 := (Tropic.Mag.weak _ _ _ q41 _ _
     (Tropic.spot_intro q7 q23 14 q19 25800409 rfl rfl) _ _ (Tropic.spot_intro q7 q23 15 q18 25800409 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q35) q70 (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q205 := (fun
     (q40 : Tropic.Cmp q7 q41 q18 q2) => have q73 := (fun (q67 : Tropic.Good q7 true true q2) => have q72 := (Tropic.Step.sign_zero q7 q2 (And.left (@Track.weight_bd p m)) q67 :); (Tropic.Step.cmp_link _ _ _ _ q40 q71 q72 :) :);
     have q75 := (fun (q59 : ¬Tropic.Cmp q7 q41 q2 q21) => have q62 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q23 18 q21 25800409 rfl rfl) q59 :); have q65 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25800409 18))) q62 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25800409 19))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q63 q64) :); have q66 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q2 _ q61) _ q65 :); (Tropic.Lin.finish q7 q23 true q2 true (Tropic.Pack.spot (Nat.pow 25800409 20)) (Tropic.spot_intro q7 q23 20 q2 25800409 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25800409 17)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25800409 18)) 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 25800409 19)) (Tropic.Pack.spot (Nat.pow 25800409 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25800409 20))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25800409 18))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25800409 19))))) q66 0 (@Tropic.checked q7 q23 _ 25800409 rfl rfl) q73 :) :); have q78 := (fun (q58 : Tropic.Good q7 false false (Abar p)) => have q76 := (Iff.mpr
     (Tropic.Step.inv_good q7 q20 q21 rfl false false) (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q7 _ q20 99 rfl) q58) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q75) (Tropic.Step.cmp_link _ _ _ _ q40 q71) q76 :) :);
     have q79 := (Tropic.Mag.ofPow _ _ _ _ q24 _ _ (Tropic.spot_intro q7 q23 22 q20 25800409 rfl rfl) _ rfl q78 :); have q80 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q79) :); have q83 := (fun
     (q81 : Tropic.Good q7 false false q20) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q75) (Tropic.Step.cmp_link _ _ _ _ q40 q71) (@Iff.mpr _ _ (Tropic.Step.inv_good q7 q20 q21 rfl false false) q81) :);
     have q84 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q7 q23 22 q20 25800409 rfl rfl) _ _ (Tropic.spot_intro q7 q23 18 q21 25800409 rfl rfl) rfl q83 :); have q85 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _
     (Tropic.Mag.negUnit _ _ _ q84) :); have q86 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q47 _ q57) _ (Tropic.Mag.plus _ _ _ _ q80 _ q85) :); have q89 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q7 q23 15 q18 25800409 rfl rfl) _ _ (Tropic.spot_intro q7 q23 20 q2 25800409 rfl rfl) q40 q71 (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q90 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q7 q23 20 q2 25800409 rfl rfl) _ _ (Tropic.spot_intro q7 q23 18 q21 25800409 rfl rfl) (Classical.byContradiction q75) (Tropic.Step.cmp_link _ _ _ _ q40 q71) (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q93 := (fun
     (q42 : ¬Tropic.Cmp q7 (Scale.v G) (Abar p) q8) => have q88 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 q23 _ _ (@Tropic.Mag.strong q7 q23 _ _ q8 _ (Tropic.spot_intro q7 q23 0 q8 25800409 rfl rfl) _ _ q24 q42 q45) 99) _ q87 :);
     have q91 := (Tropic.Mag.plus _ _ _ _ q88 _ (Tropic.Mag.plus _ _ _ _ q89 _ q90) :); have q92 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q23 0 q8 25800409 rfl rfl) _ _ q24 q42 q45 _ (Tropic.Mag.plus _ _ _ _ q86 _ q91)
     (@Tropic.checked q7 q23 _ 25800409 rfl rfl) :); (Tropic.Mag.finish _ _ q92 :) :); have q94 := (Tropic.Op.impApp _ _ (@Scale.res_approx G (Abar p)) (Classical.byContradiction q93) :); have q95 := (@Iff.mp _ (¬Tropic.Cmp q7
     (Scale.v G) q8 q11) (@Iff.refl _) q94 :); have q169 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q23 20 q2 25800409 rfl rfl) _ _ (Tropic.spot_intro q7 q23 18 q21 25800409 rfl rfl) (Classical.byContradiction q75)
     (Tropic.Step.cmp_link _ _ _ _ q40 q71) (Tropic.Mag.rootMark q7 q41) :); have q186 := (fun (q97 : Tropic.Promo q7 true q13 q10) => have q120 := (Tropic.Step.cmp_link _ q41 _ _ (Tropic.Step.promo_cmp _ _ _ _ q97) q119 :);
     have q121 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q7 q23 10 q10 25800409 rfl rfl) _ _ (Tropic.spot_intro q7 q23 21 q16 25800409 rfl rfl) _ rfl q120 :); have q124 := (fun (q122 : Tropic.Good q7 false false q16) =>
     Tropic.Step.cmp_link _ q41 _ _ (Tropic.Step.promo_cmp _ _ _ _ q97) q119 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 q10 q16 98 rfl) q122) :); have q125 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q7 q23 21 q16 25800409 rfl rfl) _ _
     (Tropic.spot_intro q7 q23 13 q17 25800409 rfl rfl) rfl q124 :); have q126 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q41 _ q121) _ (Tropic.Mag.ofUnit _ _ q41 _ q125) :); have q142 := (Tropic.Mag.weak _ _ _ q41 _ _
     (Tropic.spot_intro q7 q23 5 q13 25800409 rfl rfl) _ _ (Tropic.spot_intro q7 q23 10 q10 25800409 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q97) q119 (Tropic.Mag.rootMark q7 q41) :); have q143 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.times q7 q23 q41 _ (@Tropic.Mag.weak q7 q23 q41 q41 q14 _ (Tropic.spot_intro q7 q23 3 q14 25800409 rfl rfl) _ _ q105 q114 q117 (@Tropic.Mag.rootMark q7 q41)) 500) _ q142 :); have q144 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q7 q23 q41 _ (@Tropic.Mag.times q7 q23 q41 _ (@Tropic.Mag.strong q7 q23 q41 q41 q8 _ (Tropic.spot_intro q7 q23 0 q8 25800409 rfl rfl) _ _ q100 q135 q45) 63999) _ (@Tropic.Mag.weak q7 q23 q41 q41 q18 _
     (Tropic.spot_intro q7 q23 15 q18 25800409 rfl rfl) q2 _ (Tropic.spot_intro q7 q23 20 q2 25800409 rfl rfl) q40 q71 (@Tropic.Mag.rootMark q7 q41))) _ q143 :); have q148 := (fun (q146 : Tropic.Good q7 true true q17) =>
     Tropic.Step.promo_sign _ _ _ _ q97 (@Iff.mp _ _ (Tropic.Step.pow_odd q7 q10 q16 49 rfl true) (@Iff.mp _ _ (Tropic.Step.inv_good q7 q16 q17 rfl true true) q146)) :); have q150 := (fun (q145 : ¬Tropic.Promo q7 true q17 q15) =>
     Tropic.Lin.finish q7 q23 true q17 true (Tropic.Pack.spot (Nat.pow 25800409 13)) (Tropic.spot_intro q7 q23 13 q17 25800409 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25800409 12)) 1)
     (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25800409 13)) 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25800409 12)))) (@Tropic.Lin.plus q7 q23 _ q17 _ (Tropic.Lin.ofZero _ _ true q17 _ q31) _
     (@Tropic.Lin.ofNotPromo q7 q23 q17 _ q15 _ (Tropic.spot_intro q7 q23 12 q15 25800409 rfl rfl) q145)) 0 (@Tropic.checked q7 q23 _ 25800409 rfl rfl) q148 :); have q151 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q150) :); have q154 := (fun (q152 : Tropic.Good q7 false false q17) => Tropic.Step.cmp_link _ q41 _ _ (Tropic.Step.promo_cmp _ _ _ _ q97) q119 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 q10 q16 98 rfl)
     (@Iff.mp _ _ (@Tropic.Step.inv_good q7 q16 q17 rfl _ _) q152)) :); have q155 := (Tropic.Mag.weak _ _ _ q41 _ _ (Tropic.spot_intro q7 q23 13 q17 25800409 rfl rfl) _ _ (Tropic.spot_intro q7 q23 12 q15 25800409 rfl rfl) q151 q154
     (Tropic.Mag.rootMark q7 q41) :); have q165 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q150) :); have q167 := (fun (q157 : ¬Tropic.Cmp q7 q41 q15 q18) => have q159 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q7 q23 15 q18 25800409 rfl rfl) q157 :); have q164 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25800409 15))) q159 (Tropic.Pack.spot (Nat.pow 25800409 14)) q163 :);
     (Tropic.Lin.finish q7 q23 true q15 true (Tropic.Pack.spot (Nat.pow 25800409 12)) (Tropic.spot_intro q7 q23 12 q15 25800409 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 25800409 14)) (Tropic.Pack.spot (Nat.pow 25800409 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25800409 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25800409 15))) (Tropic.Pack.spot
     (Nat.pow 25800409 14)))) (Tropic.Lin.plus _ _ _ _ _ q158 _ q164) 0 (@Tropic.checked q7 q23 _ 25800409 rfl rfl) q165 :) :); have q168 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q23 12 q15 25800409 rfl rfl) _ _
     (Tropic.spot_intro q7 q23 15 q18 25800409 rfl rfl) (Classical.byContradiction q167) (Tropic.Step.cmp_link _ q41 _ _ q151 q154) (Tropic.Mag.rootMark q7 q41) :); have q174 := (fun (q99 : Tropic.Promo q7 true q10 (Abar p)) =>
     have q127 := (Tropic.Step.cmp_link _ q41 _ _ (Tropic.Step.promo_cmp _ _ _ _ q99) q120 :); have q128 := (Tropic.Mag.ofPow _ _ _ _ q24 _ _ (Tropic.spot_intro q7 q23 22 q20 25800409 rfl rfl) _ rfl q127 :);
     have q129 := (Tropic.Mag.ofUnit _ _ q41 _ (Tropic.Mag.negUnit _ _ _ q128) :); have q132 := (fun (q130 : Tropic.Good q7 false false q20) => Tropic.Step.cmp_link _ q41 _ _ (Tropic.Step.promo_cmp _ _ _ _ q99) q120 (@Iff.mp _ _
     (@Tropic.Step.pow_zero_link q7 _ q20 99 rfl) q130) :); have q133 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q7 q23 22 q20 25800409 rfl rfl) _ _ (Tropic.spot_intro q7 q23 18 q21 25800409 rfl rfl) rfl q132 :);
     have q134 := (Tropic.Mag.ofUnit _ _ q41 _ (Tropic.Mag.negUnit _ _ _ q133) :); have q140 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q129 _ q134) _ q139 :); have q141 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q101 _ q126) _ q140 :); have q156 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 q23 q41 _ (@Tropic.Mag.weak q7 q23 q41 q41 q10 _ (Tropic.spot_intro q7 q23 10 q10 25800409 rfl rfl) _ _ q24
     (Tropic.Step.promo_cmp _ _ _ _ q99) q120 (Tropic.Mag.rootMark q7 q41)) 100) _ q155 :); have q170 := (Tropic.Mag.plus _ _ _ _ q156 _ (Tropic.Mag.plus _ _ _ _ q168 _ q169) :); have q171 := (Tropic.Mag.plus _ _ _ _ q141 _
     (Tropic.Mag.plus _ _ _ _ q144 _ q170) :); have q173 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q23 0 q8 25800409 rfl rfl) _ _ q100 q135 q45 _ q171 q172 :); (Tropic.Mag.finish _ _ q173 :) :); have q179 := (fun
     (q98 : ¬Tropic.Promo q7 false q10 q11) => have q175 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q23 9 q11 25800409 rfl rfl) q98 :); have q176 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25800409 1))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q24 q174) (Tropic.Pack.spot (Nat.pow 25800409 9)) q175 :); have q177 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q23 _ q10 _
     (@Tropic.Lin.rzNeg q7 q23 _ q25)) _ q176 :); (Tropic.Lin.finish q7 q23 true q10 true (Tropic.Pack.spot (Nat.pow 25800409 10)) (Tropic.spot_intro q7 q23 10 q10 25800409 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25800409 9)) (Tropic.Pack.spot (Nat.pow 25800409 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25800409 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25800409 1))) (Tropic.Pack.spot (Nat.pow 25800409 9)))) q177 0 (@Tropic.checked q7 q23 _ 25800409 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q97) :) :); have q180 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q179) :); have q182 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q181 100) _ (@Tropic.Mag.ofUnit q7 q23 _ _ q121) :); have q183 := (Tropic.Mag.plus _ _ _ _ q182 _ (@Tropic.Mag.plus q7 q23 _ _
     (@Tropic.Mag.ofUnit q7 q23 _ _ q125) _ (@Tropic.Mag.weak q7 q23 _ _ q18 _ (Tropic.spot_intro q7 q23 15 q18 25800409 rfl rfl) q8 _ (Tropic.spot_intro q7 q23 0 q8 25800409 rfl rfl) (@Scale.R.mod G q3) q71 (Tropic.Mag.rootMark q7
     (Scale.v G)))) :); have q184 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q23 _ _ (@Tropic.Mag.times q7 q23 _ _ (@Tropic.Mag.strong q7 q23 _ _ q11 _ (Tropic.spot_intro q7 q23 9 q11 25800409 rfl rfl) q8 _
     (Tropic.spot_intro q7 q23 0 q8 25800409 rfl rfl) q95 (Tropic.Step.cmp_link _ q41 _ _ q180 q120)) 98) _ (@Tropic.Mag.times q7 q23 _ _ (@Tropic.Mag.weak q7 q23 _ q41 q10 _ (Tropic.spot_intro q7 q23 10 q10 25800409 rfl rfl) q11 _
     (Tropic.spot_intro q7 q23 9 q11 25800409 rfl rfl) q180 q120 (Tropic.Mag.twoMark q7 (Scale.v G))) 99)) _ (@Tropic.Mag.plus q7 q23 _ _ (@Tropic.Mag.weak q7 q23 _ q41 q17 _ (Tropic.spot_intro q7 q23 13 q17 25800409 rfl rfl) q15 _
     (Tropic.spot_intro q7 q23 12 q15 25800409 rfl rfl) q151 q154 (Tropic.Mag.twoMark q7 (Scale.v G))) _ (@Tropic.Mag.weak q7 q23 _ q41 q15 _ (Tropic.spot_intro q7 q23 12 q15 25800409 rfl rfl) q18 _
     (Tropic.spot_intro q7 q23 15 q18 25800409 rfl rfl) (Classical.byContradiction q167) (Tropic.Step.cmp_link _ q41 _ _ q151 q154) (Tropic.Mag.twoMark q7 (Scale.v G)))) :); have q185 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q7 q23 9 q11 25800409 rfl rfl) _ _ (Tropic.spot_intro q7 q23 0 q8 25800409 rfl rfl) q95 (Tropic.Step.cmp_link _ q41 _ _ q180 q120) _ (Tropic.Mag.plus _ _ _ _ q183 _ q184)
     (@Tropic.checked q7 q23 _ 25800409 rfl rfl) :); (Tropic.Mag.finish _ _ q185 :) :); have q187 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q23 10 q10 25800409 rfl rfl) q186 :); have q188 := (Tropic.Lin.plus _ _ _ _ _ q27
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25800409 10))) q187 :); have q197 := (fun (q96 : ¬Tropic.Promo q7 true q13 q11) => have q189 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q23 9 q11 25800409 rfl rfl) q96 :);
     have q192 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25800409 9))) q189 (Tropic.Pack.spot (Nat.pow 25800409 11)) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q190 q191) :); (Tropic.Lin.finish q7 q23 true q13 true
     (Tropic.Pack.spot (Nat.pow 25800409 5)) (Tropic.spot_intro q7 q23 5 q13 25800409 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25800409 9))
     (Tropic.Pack.spot (Nat.pow 25800409 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25800409 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25800409 11)) (Tropic.Pack.spot
     (Nat.pow 25800409 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25800409 1)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25800409 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25800409 9)))
     (Tropic.Pack.spot (Nat.pow 25800409 11)))) (Tropic.Lin.plus _ _ _ _ _ q188 _ q192) 0 (@Tropic.checked q7 q23 _ 25800409 rfl rfl) q195 :) :); have q198 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q197) :);
     have q202 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 q23 _ _ (@Tropic.Mag.strong q7 q23 _ q41 q8 _ (Tropic.spot_intro q7 q23 0 q8 25800409 rfl rfl) _ _ q100 q135 q45) 64000) _ (@Tropic.Mag.plus q7 q23 _ _
     (@Tropic.Mag.times q7 q23 _ _ (@Tropic.Mag.weak q7 q23 _ q41 q14 _ (Tropic.spot_intro q7 q23 3 q14 25800409 rfl rfl) _ _ q105 q114 q117 (Tropic.Mag.twoMark q7 (Scale.v G))) 500) _ (@Tropic.Mag.weak q7 q23 _ q41 q13 _
     (Tropic.spot_intro q7 q23 5 q13 25800409 rfl rfl) q11 _ (Tropic.spot_intro q7 q23 9 q11 25800409 rfl rfl) q198 q119 (Tropic.Mag.twoMark q7 (Scale.v G)))) :); have q203 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q199 _ q201) _ q202 :); have q204 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q23 9 q11 25800409 rfl rfl) _ _ (Tropic.spot_intro q7 q23 0 q8 25800409 rfl rfl) q95
     (Tropic.Step.cmp_link _ q41 _ _ q198 q119) _ q203 (@Tropic.checked q7 q23 _ 25800409 rfl rfl) :); (Tropic.Mag.finish _ _ q204 :) :); have q206 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q7 q23 20 q2 25800409 rfl rfl) q205 :); have q210 := (fun (q38 : ¬Tropic.Promo q7 false q18 q22) => have q207 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q23 23 q22 25800409 rfl rfl) q38 :);
     have q208 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25800409 20))) q206 (Tropic.Pack.spot (Nat.pow 25800409 23)) q207 :); (Tropic.Lin.finish q7 q23 true q18 true (Tropic.Pack.spot (Nat.pow 25800409 15))
     (Tropic.spot_intro q7 q23 15 q18 25800409 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25800409 23)) (Tropic.Pack.spot (Nat.pow 25800409 15))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25800409 20))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25800409 20))) (Tropic.Pack.spot (Nat.pow 25800409 23)))) (Tropic.Lin.plus _ _ _ _ _ q39 _ q208) 0
     (@Tropic.checked q7 q23 _ 25800409 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q35) :) :); have q211 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q210) :); have q213 := (fun (q37 : ¬Tropic.Cmp q7 (Scale.v G) q8 q22) =>
     have q212 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q23 23 q22 25800409 rfl rfl) _ _ (Tropic.spot_intro q7 q23 0 q8 25800409 rfl rfl) q37 (Tropic.Step.cmp_link _ q41 _ _ q211 q71) _ (@Tropic.Mag.plus q7 q23 _ _ q57 _
     (@Tropic.Mag.plus q7 q23 _ _ q87 _ (@Tropic.Mag.weak q7 q23 _ q41 q18 _ (Tropic.spot_intro q7 q23 15 q18 25800409 rfl rfl) q22 _ (Tropic.spot_intro q7 q23 23 q22 25800409 rfl rfl) q211 q71 (Tropic.Mag.twoMark q7 (Scale.v G)))))
     (@Tropic.checked q7 q23 _ 25800409 rfl rfl) :); (Tropic.Mag.finish _ _ q212 :) :); have q215 := (fun (q36 : Tropic.Cmp q7 (Scale.v G) q2 q8) => @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q8 q22) (@Iff.refl _) (@Tropic.Op.impApp _ _
     (@Scale.res_approx G q2) q36) (Classical.byContradiction q213) :); have q233 := (fun (q231 : Tropic.Good q7 true true q2) => have q232 := (Tropic.Step.sign_zero q7 q2 (And.left (@Track.weight_bd p m)) q231 :);
     (Tropic.Step.cmp_z _ _ _ _ q215 q232 :) :); have q239 := (fun (q230 : ¬Tropic.Cmp q7 q41 q2 q21) => have q234 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q23 18 q21 25800409 rfl rfl) q230 :);
     have q235 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25800409 18))) q234 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25800409 19))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q63 q64) :);
     have q236 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q2 _ q61) _ q235 :); (Tropic.Lin.finish q7 q23 true q2 true (Tropic.Pack.spot (Nat.pow 25800409 20)) (Tropic.spot_intro q7 q23 20 q2 25800409 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25800409 17)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25800409 18)) 1))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25800409 19)) (Tropic.Pack.spot (Nat.pow 25800409 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25800409 20))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25800409 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25800409 19))))) q236 0 q237 q233 :) :); have q240 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q23 20 q2 25800409 rfl rfl) _ _
     (Tropic.spot_intro q7 q23 18 q21 25800409 rfl rfl) (Classical.byContradiction q239) (Tropic.Step.cmp_z _ _ _ _ q215) (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q241 := (Tropic.Mag.plus _ _ _ _ q240 _ (@Tropic.Mag.times q7 q23 _ _
     (@Tropic.Mag.weak q7 q23 _ q41 q13 _ (Tropic.spot_intro q7 q23 5 q13 25800409 rfl rfl) _ _ q24 q220 q119 (Tropic.Mag.twoMark q7 (Scale.v G))) 100) :); have q242 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 q23 _ _
     (@Tropic.Mag.weak q7 q23 _ q41 q14 _ (Tropic.spot_intro q7 q23 3 q14 25800409 rfl rfl) _ _ q105 q114 q117 (Tropic.Mag.twoMark q7 (Scale.v G))) 50000) _ q241 :); have q243 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q23 _ _
     (@Tropic.Mag.times q7 q23 _ _ q200 100) _ (@Tropic.Mag.times q7 q23 _ _ (@Tropic.Mag.strong q7 q23 _ q41 q8 _ (Tropic.spot_intro q7 q23 0 q8 25800409 rfl rfl) _ _ q100 q135 q45) 6400000)) _ q242 :);
     have q244 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q23 0 q8 25800409 rfl rfl) _ _ (Tropic.spot_intro q7 q23 20 q2 25800409 rfl rfl) q215 q45 _ (Tropic.Mag.plus _ _ _ _ q229 _ q243)
     (@Tropic.checked q7 q23 _ 25800409 rfl rfl) :); (Tropic.Mag.finish _ _ q244 :) :); have q246 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q23 15 q18 25800409 rfl rfl) q245 :); have q251 := (fun
     (q249 : Tropic.Good q7 true true q19) => q1 (@Iff.mpr _ _ (@RTrop.le G q3 q4) (@Iff.mpr _ _ (Tropic.Op.leSub q7 q18 q15) q249)) :); have q253 := (fun (q33 : ¬Tropic.Promo q7 false q19 q15) =>
     have q247 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q23 12 q15 25800409 rfl rfl) q33 :); have q248 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25800409 15))) q246 (Tropic.Pack.spot
     (Nat.pow 25800409 12)) q247 :); (Tropic.Lin.finish q7 q23 true q19 true (Tropic.Pack.spot (Nat.pow 25800409 14)) (Tropic.spot_intro q7 q23 14 q19 25800409 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 25800409 14)) (Tropic.Pack.spot (Nat.pow 25800409 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25800409 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25800409 15)))
     (Tropic.Pack.spot (Nat.pow 25800409 12)))) (Tropic.Lin.plus _ _ _ _ _ q34 _ q248) 0 (@Tropic.checked q7 q23 _ 25800409 rfl rfl) q251 :) :); have q254 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q253) :);
     have q256 := (fun (q32 : Tropic.Promo q7 true q17 q15) => Tropic.Step.promo_sign _ _ _ _ q32 (Tropic.Step.sign_cover _ _ q254) :); have q257 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q7 q23 12 q15 25800409 rfl rfl) q256 :); have q258 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q17 _ q31) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25800409 12))) q257 :); have q260 := (fun
     (q29 : ¬Tropic.Good q7 true true q17) => Tropic.Lin.finish q7 q23 true q17 true (Tropic.Pack.spot (Nat.pow 25800409 13)) (Tropic.spot_intro q7 q23 13 q17 25800409 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 25800409 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25800409 13)) 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25800409 12)))) q258 0
     (@Tropic.checked q7 q23 _ 25800409 rfl rfl) q29 :); have q261 := (Iff.mp (Tropic.Step.inv_good q7 q16 q17 rfl true true) (Classical.byContradiction q260) :); have q262 := (Iff.mp (Tropic.Step.pow_odd q7 q10 q16 49 rfl true) q261 :);
     have q263 := (fun (q28 : Tropic.Promo q7 true q13 q10) => Tropic.Step.promo_sign _ _ _ _ q28 q262 :); have q264 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q23 10 q10 25800409 rfl rfl) q263 :);
     have q265 := (Tropic.Lin.plus _ _ _ _ _ q27 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25800409 10))) q264 :); have q269 := (fun (q12 : ¬Tropic.Promo q7 true q13 q11) => have q266 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q7 q23 9 q11 25800409 rfl rfl) q12 :); have q267 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25800409 9))) q266 (Tropic.Pack.spot (Nat.pow 25800409 11))
     (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q190 q191) :); (Tropic.Lin.finish q7 q23 true q13 true (Tropic.Pack.spot (Nat.pow 25800409 5)) (@Tropic.spot_intro q7 _ 5 q13 25800409 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25800409 9)) (Tropic.Pack.spot (Nat.pow 25800409 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25800409 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 25800409 11)) (Tropic.Pack.spot (Nat.pow 25800409 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25800409 1)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25800409 10)))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25800409 9))) (Tropic.Pack.spot (Nat.pow 25800409 11)))) (Tropic.Lin.plus _ _ _ _ _ q265 _ q267) 0 (@Tropic.checked q7 q23 _ 25800409 rfl rfl) q195 :) :);
     have q270 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q269) :); have q271 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 q23 _ _ (@Tropic.Mag.strong q7 q23 _ q41 q8 _
     (Tropic.spot_intro q7 q23 0 q8 25800409 rfl rfl) _ _ q100 q135 q45) 64000) _ (@Tropic.Mag.plus q7 q23 _ _ (@Tropic.Mag.times q7 q23 _ _ (@Tropic.Mag.weak q7 q23 _ q41 q14 _
     (Tropic.spot_intro q7 q23 3 q14 25800409 rfl rfl) _ _ q105 q114 q117 (Tropic.Mag.twoMark q7 (Scale.v G))) 500) _ (@Tropic.Mag.weak q7 q23 _ q41 q13 _ (Tropic.spot_intro q7 q23 5 q13 25800409 rfl rfl) q11 _
     (Tropic.spot_intro q7 q23 9 q11 25800409 rfl rfl) q270 q119 (Tropic.Mag.twoMark q7 (Scale.v G)))) :); have q272 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q199 _ q201) _ q271 :); have q274 := (fun (q9 : ¬Tropic.Cmp q7
     (Scale.v G) q8 q11) => have q273 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 9 q11 25800409 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 0 q8 25800409 rfl rfl) q9 (Tropic.Step.cmp_link _ q41 _ _ q270 q119) _ q272
     (@Tropic.checked q7 q23 _ 25800409 rfl rfl) :); (Tropic.Mag.finish _ _ q273 :) :); have q276 := (fun (q5 : Tropic.Cmp q7 (Scale.v G) (Abar p) q8) => @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q8 q11) (@Iff.refl _) (@Tropic.Op.impApp _ _
     (@Scale.res_approx G _) q5) (Classical.byContradiction q274) :); have q304 := (Tropic.Mag.weak _ _ _ _ _ _ q24 _ _ (Tropic.spot_intro q7 q23 5 q13 25800409 rfl rfl) (Classical.byContradiction q303)
     (Tropic.Step.cmp_z _ _ _ _ q276) q294 :); have q305 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q295 500) _ q304 :); have q306 := (Tropic.Mag.plus _ _ _ _ q281 _ (Tropic.Mag.plus _ _ _ _ q285 _ q305) :);
     have q308 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q23 0 q8 25800409 rfl rfl) _ _ q24 q276 q45 _ q306 q307 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q308 q316) :)
   exact Classical.byContradiction q318)

set_option maxHeartbeats 4000000 in
theorem input_dim : (a.X f).obj.dim ≤ gap p G 62 := by
  let m : Masks p := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Step (delta% ρ.2)) (fun ρ => Mask (delta% (delta% ρ.1).2)) (fun ρ => Step.input (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Step
    (delta% ρ.2)) (Steps p) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) f) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Mask (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
    (fixed Stage) Transfer.Prog.empty p)) (by
                         (set_option backward.isDefEq.respectTransparency false in
                          have q16 := fun (q1 : ShelfModel.Stage) => have q14 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q11 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Step (q2 (q4.run i)))
                            (q6 : Rep q4.stage f q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                            have q8 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Mask ρ.2) _ _ q7 :); have q10 := (Transfer.Prog.fits _ (fun ρ =>
                            Mask ρ.1.2) (fun ρ => Step.input ρ.2) _ (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Mask ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) _ q8 q9 :);
                            (Transfer.doneBase q4.stage _ q10 :) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.rep_readType _
                            (fun ρ => Step ρ.2) _ _ q12 :); (Transfer.discharge _ _ _ _ _ q13 q11 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q14 :)
                          exact Transfer.doneClose _ _ q16))
  have h : weight m ≤ Abar p / Rows p := by
    unfold m; (suffices q0 : ∀ {p : Stage} (f : Step p), stake (Step.input f) ≤ Nat.cast (Stage.A p) / Nat.cast (Stage.rows p) from (by
                  set_option backward.isDefEq.respectTransparency false in
                  let q4 := fixed Stage
                  let q14 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Mask ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) q4 Transfer.Prog.empty p)
                  let q15 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Step ρ.2) (Steps p) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) q4 Transfer.Prog.empty p) f
                  have q31 := fun (q16 : ShelfModel.Stage) => have q29 := (fun (q17 : ShelfModel.Sample → Stage) (q18 : Rep q16 p q17) => have q26 := (fun (q19 : Reidx q16) (q20 : (i : ShelfModel.Sample) → Step (q17 (q19.run i)))
                    (q21 : Rep q19.stage f q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q17 (q19.run i)) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx q18 q19) :);
                    have q23 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ q20 q22 q21 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Mask ρ.2) _ _ q22 :); have q25 := (Transfer.Prog.fits _ (fun ρ =>
                    Mask ρ.1.2) (fun ρ => Step.input ρ.2) _ q14 _ q23 q24 :); (Transfer.doneBase q19.stage _ q25 :) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q17 (@Transfer.Prog.models_empty q16) q18 :);
                    have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q27 :); (Transfer.discharge _ _ _ _ _ q28 q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 Type Stage) q29 :)
                  have q32 := Transfer.doneClose _ _ q31
                  let q33 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Step ρ.2) (fun ρ => Mask ρ.1.2) (fun ρ => Step.input ρ.2) q15 q14 q32
                  have q42 := fun (q8 : ShelfModel.Stage) => have q40 := (fun (q9 : ShelfModel.Sample → Stage) (q10 : Rep q8 p q9) => have q37 := (fun (q11 : Reidx q8) (q12 : (i : ShelfModel.Sample) → Mask (q9 (q11.run i)))
                    (q13 : Rep q11.stage q33 q12) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q9 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q10 q11) :);
                    have q35 := (Transfer.Prog.models_push _ (fun ρ => Mask ρ.2) q14 _ q33 _ q12 q34 q13 :); have q36 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => stake ρ.2) _ (fixed ℝ) _ q35 (@Transfer.tr_std q11.stage Type ℝ) :);
                    (Transfer.doneBase q11.stage _ q36 :) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q9 (@Transfer.Prog.models_empty q8) q10 :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ =>
                    Mask ρ.2) _ _ q38 :); (Transfer.discharge _ _ _ _ _ q39 q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8 Type Stage) q40 :)
                  have q48 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (Abar p) (hnatCast (Rows p))
                  have q65 := fun (q1 : ShelfModel.Stage) => have q63 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q60 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Step (q2 (q5.run i)))
                    (q7 : Rep q5.stage f q6) => have q43 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :);
                    have q44 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ q6 q43 q7 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Mask ρ.2) q14 _ q33 _ (fun i => Step.input (q6 i)) q43
                    (Transfer.Prog.rep_read _ _ _ _ _ q32 _ q44) :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q42) _ q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (weight q33) _
                    (fun i => stake (Step.input (q6 i))) (@Transfer.Prog.models_empty q5.stage) q46 :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (Abar._proof_1 p) _ q43 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                    (fixed ℝ) _ (Abar p) _ (fun i => Nat.cast (Stage.A (q2 (q5.run i)))) (@Transfer.Prog.models_empty q5.stage) q49 :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (Rows._proof_1 p) _ q43 :);
                    have q52 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Rows p) _ (fun i => Stage.rows (q2 (q5.run i))) (@Transfer.Prog.models_empty q5.stage) q51 :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _
                    (@hnatCast._proof_1 ℝ Real.instNatCast (Rows p)) _ q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (Rows p)) _ (fun i => Nat.cast (Stage.rows (q2 (q5.run i)))) q50 q53 :);
                    have q55 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Abar p / hnatCast (Rows p)) _ (fun i => Nat.cast (Stage.A (q2 (q5.run i))) / Nat.cast (Stage.rows (q2 (q5.run i)))) q47
                    (Transfer.Prog.rep_read _ _ _ _ _ q48 _ q54) :); have q56 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q55 :); have q58 := (fun (q57 : ShelfModel.Sample) => @q0 (q2 (q5.run q57)) (q6 q57) :);
                    (Transfer.doneBase q5.stage _ (Transfer.finish _ _ q56 q58) :) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q62 := (Transfer.Prog.rep_readType _
                    (fun ρ => Step ρ.2) _ _ q61 :); (Transfer.discharge _ _ _ _ _ q62 q60 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q63 :)
                  exact Transfer.doneClose _ _ q65); rename_i qc0; clear p a f qc0 input_dim m; intro p f); exact f.input_stake
  rw [Sub.dim_obj, X, a.view_dim m (by unfold m; (suffices q0 : ∀ {x11 : Stage}, ∀ (x12 : Step x11), @Eq (Scope x11) (Seat (Step.input x12)) (Seat (Step.input x12)) from (by
                                                     set_option backward.isDefEq.respectTransparency false in
                                                     let q10 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
                                                     let q23 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Mask ρ.2) q10
                                                     have q28 := fun (q12 : ShelfModel.Stage) => have q26 := (fun (q13 : ShelfModel.Sample → Stage) (q14 : Rep q12 p q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                                                       (fixed Stage) _ p _ q13 (@Transfer.Prog.models_empty q12) q14 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q15 :); have q25 := (fun (q17 : Reidx q12)
                                                       (q18 : (i : ShelfModel.Sample) → Step (q13 (q17.run i))) (q19 : Rep q17.stage f q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q13
                                                       (q17.run i)) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q14 q17) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ q18 q20 q19 :);
                                                       have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Mask ρ.2) _ _ q20 :); have q24 := (Transfer.Prog.fits _ (fun ρ => Mask ρ.1.2) (fun ρ => Step.input ρ.2) _ q23 _ q21 q22 :);
                                                       (Transfer.doneBase q17.stage _ q24 :) :); (Transfer.discharge _ _ _ _ _ q16 q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 Type Stage) q26 :)
                                                     let q30 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Step ρ.2) (Steps p) q10 f
                                                     have q31 := Transfer.doneClose _ _ q28
                                                     have q42 := fun (q1 : ShelfModel.Stage) => have q40 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q37 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Step
                                                       (q2 (q4.run i))) (q6 : Rep q4.stage f q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                                       (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _
                                                       (@mouth._proof_1 p f) _ q8 :); have q11 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage)
                                                       (fun ρ => Scope ρ.2) q10) q10 (mouth f) (fun i => ⟨PUnit.unit, q2 (q4.run i)⟩) (fun i => Seat (Step.input (q5 i))) q7 q9 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _
                                                       (Transfer.doneClose _ _ q28) _ q8 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Mask ρ.1.2) q23 _ (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Step ρ.2) (fun ρ =>
                                                       Mask ρ.1.2) (fun ρ => Step.input ρ.2) q30 q23 q31) _ (fun i => Step.input (q5 i)) q11 q29 :); have q33 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 = Seat ρ.2) _ _ q32 :);
                                                       have q35 := (fun (q34 : ShelfModel.Sample) => @q0 (q2 (q4.run q34)) (q5 q34) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q33 q35) :) :);
                                                       have q38 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                       Step ρ.2) _ _ q38 :); (Transfer.discharge _ _ _ _ _ q39 q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q40 :)
                                                     exact Transfer.doneClose _ _ q42); rename_i qc0; clear p a f qc0 input_dim m h; intro p f); rfl)]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := weight m
   let q3 := Scale.res G q2
   let q4 := gap p G 62
   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
   let q8 := Tropic.Step.one q7
   have q11 := fun (q9 : Tropic.Good q7 false false q8) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q9)
   let q12 := Scale.R.val (Scale.res G (Abar p))
   let q13 := Abar p - q12
   let q14 : (NSA.Obj.El (fixed ℝ)) := hnatCast (SAM.Clock.q (meter p G)) ^ 128
   let q15 := Nbar p ^ 500
   let q16 := Scale.R.val q3
   let q17 := @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 1) (Scale.R.val (Scale.res G (Abar p) ^ 62))
   let q18 := Tropic.Op.sub q7 q16 q17
   let q19 := Abar p / hnatCast (Rows p)
   let q20 := Abar p ^ 64
   let q21 := q12 ^ 62
   let q22 := Tropic.Op.inv q7 q21
   let q23 : (Tropic.Basis q7) := { base := 16254267, env := Tropic.fork q7 10 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q13) fun h => q8) (Tropic.fork q7 2 (fun h => hnatCast (SAM.Clock.q (meter p G)))
                                      (Tropic.fork q7 3 (fun h => q14) fun h => Nbar p))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => q15) (Tropic.fork q7 6 (fun h => Abar p) fun h => q18)) (Tropic.fork q7 8 (fun h => hnatCast (Rows p))
                                      (Tropic.fork q7 9 (fun h => Tropic.Op.inv q7 (hnatCast (Rows p))) fun h => q19)))) (Tropic.fork q7 16 (Tropic.fork q7 13 (Tropic.fork q7 11 (fun h => q20) (Tropic.fork q7 12 (fun h => q16) fun h => q2))
     (Tropic.fork q7 14 (fun h => Tropic.Op.sub q7 (hnatCast (Rows p)) q20) (Tropic.fork q7 15 (fun h => Tropic.Op.sub q7 (Abar p) q15) fun h => Tropic.Op.sub q7 (Nbar p) q14))) (Tropic.fork q7 19 (Tropic.fork q7 17 (fun h => q17)
     (Tropic.fork q7 18 (fun h => q22) fun h => q2 - q16)) (Tropic.fork q7 20 (fun h => Tropic.Op.sub q7 q2 q19) (Tropic.fork q7 21 (fun h => q12) fun h => q21)))) }
   have q24 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q23 1 q8 16254267 rfl rfl)
   have q25 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q24) 64
   let q28 := Scale.R.val q4
   have q36 := Tropic.spot_intro q7 q23 8 (hnatCast (Rows p)) 16254267 rfl rfl
   have q37 := Tropic.spot_intro q7 q23 9 (Tropic.Op.inv q7 (hnatCast (Rows p))) 16254267 rfl rfl
   let q39 := Tropic.Step.two q7
   have q40 := Tropic.Lin.ofZero _ _ true q20 _ (@Tropic.Lin.rzNeg q7 q23 _ (@Tropic.Lin.radd q7 q23 _ _ (@Tropic.spot_intro q7 q23 14 _ 16254267 rfl rfl) q20 _ (Tropic.spot_intro q7 q23 11 q20 16254267 rfl rfl) _ _ q36
     (@Tropic.Op.subRow q7 _ q20)))
   have q41 := Tropic.spot_intro q7 q23 14 (Tropic.Op.sub q7 (hnatCast (Rows p)) q20) 16254267 rfl rfl
   have q42 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 _ q20) (@Track.rows_rule p))
   have q46 := Tropic.Lin.ofZero _ _ true q15 _ (@Tropic.Lin.rzNeg q7 q23 _ (@Tropic.Lin.radd q7 q23 _ _ (@Tropic.spot_intro q7 q23 15 _ 16254267 rfl rfl) q15 _ (Tropic.spot_intro q7 q23 5 q15 16254267 rfl rfl) _ _
     (@Tropic.spot_intro q7 q23 6 _ 16254267 rfl rfl) (@Tropic.Op.subRow q7 _ q15)))
   have q47 := Tropic.spot_intro q7 q23 6 (Abar p) 16254267 rfl rfl
   have q48 := Tropic.spot_intro q7 q23 15 (Tropic.Op.sub q7 (Abar p) q15) 16254267 rfl rfl
   have q49 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 _ q15) (@Track.A_rule p))
   have q53 := Tropic.Lin.ofZero _ _ true q14 _ (@Tropic.Lin.rzNeg q7 q23 _ (@Tropic.Lin.radd q7 q23 _ _ (@Tropic.spot_intro q7 q23 16 _ 16254267 rfl rfl) q14 _ (Tropic.spot_intro q7 q23 3 q14 16254267 rfl rfl) _ _
     (@Tropic.spot_intro q7 q23 4 _ 16254267 rfl rfl) (@Tropic.Op.subRow q7 _ q14)))
   have q54 := Tropic.spot_intro q7 q23 4 (Nbar p) 16254267 rfl rfl
   have q55 := Tropic.spot_intro q7 q23 16 (Tropic.Op.sub q7 (Nbar p) q14) 16254267 rfl rfl
   have q56 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 _ q14) (@Track.link p G _))
   have q60 := fun (q58 : Tropic.Good q7 true true q14) => Tropic.Step.cmp_z _ _ _ _ (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@SAM.Clock.q_trigger G _))) (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 _ q14 127 rfl)
     (@Tropic.Step.sign_zero q7 q14 (@Tropic.Step.pow_even q7 _ q14 64 rfl) q58))
   have q62 := fun (q52 : ¬Tropic.Promo q7 true q14 (Nbar p)) => have q57 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16254267 4))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q54 q52) (Tropic.Pack.spot
     (Nat.pow 16254267 16)) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q55 q56) :); (Tropic.Lin.finish q7 q23 true q14 true (Tropic.Pack.spot (Nat.pow 16254267 3)) (Tropic.spot_intro q7 q23 3 q14 16254267 rfl rfl) (Tropic.Pack.plus
                                                                               (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16254267 16)) (Tropic.Pack.spot (Nat.pow 16254267 3))) (Tropic.Pack.swap
                                                                               (Tropic.Pack.spot (Nat.pow 16254267 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16254267 4))) (Tropic.Pack.spot
                                                                               (Nat.pow 16254267 16)))) (Tropic.Lin.plus _ _ _ _ _ q53 _ q57) 0 (@Tropic.checked q7 q23 _ 16254267 rfl rfl) q60 :)
   have q63 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q62)
   have q66 := fun (q64 : Tropic.Good q7 false false q14) => Tropic.Step.cmp_z _ _ _ _ (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@SAM.Clock.q_trigger G _))) (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 _ q14 127 rfl) q64)
   have q68 := fun (q51 : Tropic.Good q7 true true q15) => Tropic.Step.cmp_link _ q39 _ _ q63 q66 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 _ q15 499 rfl) (@Tropic.Step.sign_zero q7 q15 (@Tropic.Step.pow_even q7 _ q15 250 rfl) q51))
   have q70 := fun (q45 : ¬Tropic.Promo q7 true q15 (Abar p)) => have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16254267 6))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q47 q45) (Tropic.Pack.spot
     (Nat.pow 16254267 15)) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q48 q49) :); (Tropic.Lin.finish q7 q23 true q15 true (Tropic.Pack.spot (Nat.pow 16254267 5)) (Tropic.spot_intro q7 q23 5 q15 16254267 rfl rfl) (Tropic.Pack.plus
                                                                               (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16254267 15)) (Tropic.Pack.spot (Nat.pow 16254267 5))) (Tropic.Pack.swap
                                                                               (Tropic.Pack.spot (Nat.pow 16254267 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16254267 6))) (Tropic.Pack.spot
                                                                               (Nat.pow 16254267 15)))) (Tropic.Lin.plus _ _ _ _ _ q46 _ q50) 0 (@Tropic.checked q7 q23 _ 16254267 rfl rfl) q68 :)
   have q71 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q70)
   have q74 := fun (q72 : Tropic.Good q7 false false q15) => Tropic.Step.cmp_link _ q39 _ _ q63 q66 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 _ q15 499 rfl) q72)
   have q76 := fun (q44 : Tropic.Good q7 true true q20) => Tropic.Step.cmp_link _ q39 _ _ q71 q74 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 _ q20 63 rfl) (@Tropic.Step.sign_zero q7 q20 (@Tropic.Step.pow_even q7 _ q20 32 rfl) q44))
   have q78 := fun (q38 : ¬Tropic.Cmp q7 q39 q20 (hnatCast (Rows p))) => have q43 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16254267 8))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q36 q38) (Tropic.Pack.spot
     (Nat.pow 16254267 14)) (Tropic.Lin.ofGood _ _ _ q20 _ _ _ q41 q42) :); (Tropic.Lin.finish q7 q23 true q20 true (Tropic.Pack.spot (Nat.pow 16254267 11)) (Tropic.spot_intro q7 q23 11 q20 16254267 rfl rfl) (Tropic.Pack.plus
                                                                               (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16254267 14)) (Tropic.Pack.spot (Nat.pow 16254267 11))) (Tropic.Pack.swap
                                                                               (Tropic.Pack.spot (Nat.pow 16254267 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16254267 8))) (Tropic.Pack.spot
                                                                               (Nat.pow 16254267 14)))) (Tropic.Lin.plus _ _ _ _ _ q40 _ q43) 0 (@Tropic.checked q7 q23 _ 16254267 rfl rfl) q76 :)
   have q81 := fun (q79 : Tropic.Good q7 false false q20) => Tropic.Step.cmp_link _ q39 _ _ q71 q74 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 _ q20 63 rfl) q79)
   have q82 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q78) q81
   have q83 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofInv _ _ _ _ q36 _ _ q37 rfl q82)
   have q86 := fun (q84 : Tropic.Good q7 false false (Tropic.Op.inv q7 (hnatCast (Rows p)))) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q78) q81 (@Iff.mp _ _ (@Tropic.Step.inv_good q7 _ _ rfl _ _) q84)
   have q87 := Tropic.Step.prod_nz q7 (Abar p) (Tropic.Op.inv q7 (hnatCast (Rows p))) q19 (Tropic.Op.divRow q7 (Abar p) (hnatCast (Rows p))) (Tropic.Step.cmp_link _ q39 _ _ q71 q74) q86
   have q88 := Tropic.Mag.ofMul _ _ _ _ q47 _ _ q37 _ _ (Tropic.spot_intro q7 q23 10 q19 16254267 rfl rfl) (Tropic.Op.divRow q7 (Abar p) (hnatCast (Rows p))) q87
   have q90 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ q83
   have q93 := Tropic.Op.scaleMul _ _ _ q17 _ _ (Tropic.Op.divRow q7 q8 q21) (Tropic.Op.oneRow q7)
   have q94 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q23 17 q17 16254267 rfl rfl) _ _ (Tropic.spot_intro q7 q23 18 q22 16254267 rfl rfl) _ _ q93
   have q95 := Tropic.Lin.rzPlus _ _ _ q94 _ (@Tropic.Lin.rzNeg q7 q23 _ (@Tropic.Lin.radd q7 q23 q18 _ (Tropic.spot_intro q7 q23 7 q18 16254267 rfl rfl) q17 _ (Tropic.spot_intro q7 q23 17 q17 16254267 rfl rfl) q16 _
     (Tropic.spot_intro q7 q23 12 q16 16254267 rfl rfl) (@Tropic.Op.subRow q7 q16 q17)))
   have q97 := Iff.mpr (Tropic.Step.inv_good q7 q21 q22 rfl true false) (Tropic.Step.pow_even q7 q12 q21 31 rfl)
   have q98 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q7 q23 18 q22 16254267 rfl rfl) q97
   have q113 := Tropic.Lin.ofZero _ _ true q16 _ (@Tropic.Lin.rzNeg q7 q23 _ (@Tropic.Lin.radd q7 q23 _ _ (@Tropic.spot_intro q7 q23 19 _ 16254267 rfl rfl) q16 _ (Tropic.spot_intro q7 q23 12 q16 16254267 rfl rfl) q2 _
     (Tropic.spot_intro q7 q23 13 q2 16254267 rfl rfl) (@Tropic.Op.subRow q7 q2 q16)))
   have q115 := Tropic.spot_intro q7 q23 19 (q2 - q16) 16254267 rfl rfl
   have q118 := Tropic.spot_intro q7 q23 2 (hnatCast (SAM.Clock.q (meter p G))) 16254267 rfl rfl
   have q119 := @Iff.mp _ (¬Tropic.Cmp q7 q39 (hnatCast (SAM.Clock.q (meter p G))) q8) (@Iff.refl _) (@And.right _ _ (@SAM.Clock.q_trigger G _))
   have q120 := Tropic.Mag.ofPow _ _ _ _ q118 _ _ (Tropic.spot_intro q7 q23 3 q14 16254267 rfl rfl) _ rfl (Tropic.Step.cmp_z _ _ _ _ q119)
   have q121 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q120)
   have q122 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (@Tropic.Mag.negUnit q7 q23 _ (@Tropic.Mag.ofPow q7 q23 _ _ q54 q15 _ (Tropic.spot_intro q7 q23 5 q15 16254267 rfl rfl) 500 rfl (@Tropic.Step.cmp_link q7 q39 q14 _ q63 q66)))
   have q123 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q121 31500) _ (Tropic.Mag.times _ _ _ _ q122 63)
   have q124 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ q88
   have q125 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q24) 4032001
   have q126 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q125 _ q90) _ (Tropic.Mag.plus _ _ _ _ q124 _ q123)
   have q127 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q23 _ _ (@Tropic.Mag.negUnit q7 q23 _ (@Tropic.Mag.ofPow q7 q23 _ _ q47 q20 _ (Tropic.spot_intro q7 q23 11 q20 16254267 rfl rfl) 64 rfl
     (Tropic.Step.cmp_link _ q39 _ _ q71 q74)))) _ (@Tropic.Mag.plus q7 q23 _ _ (@Tropic.Mag.times q7 q23 _ _ (@Tropic.Mag.strong q7 q23 _ q39 q8 _ (Tropic.spot_intro q7 q23 1 q8 16254267 rfl rfl) _ _ q118 q119 q11) 4032000) _
     (@Tropic.Mag.times q7 q23 _ _ (@Tropic.Mag.weak q7 q23 _ q39 q14 _ (Tropic.spot_intro q7 q23 3 q14 16254267 rfl rfl) _ _ q54 q63 q66 (Tropic.Mag.twoMark q7 (Scale.v G))) 31500))
   have q128 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q23 11 q20 16254267 rfl rfl) _ _ q36 (Classical.byContradiction q78) q81 (Tropic.Mag.twoMark q7 (Scale.v G))
   have q131 := Tropic.spot_intro q7 q23 20 (Tropic.Op.sub q7 q2 q19) 16254267 rfl rfl
   have q132 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q2 q19)) (Tropic.Op.leSub q7 q2 q19) h
   have q144 := fun (q117 : ¬Tropic.Cmp q7 (Scale.v G) q2 q8) => have q137 := (fun (q135 : Tropic.Good q7 true true q2) => have q136 := (Tropic.Step.sign_zero q7 q2 (And.left (@Track.weight_bd p m)) q135 :);
     (Tropic.Step.cmp_z _ _ _ _ q117 q136 :) :); have q139 := (fun (q129 : ¬Tropic.Cmp q7 q39 q2 q19) => have q130 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q23 10 q19 16254267 rfl rfl) q129 :);
     have q133 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16254267 10))) q130 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16254267 20))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q131 q132) :);
     have q134 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q23 _ q2 _ (@Tropic.Lin.radd q7 q23 _ _ (@Tropic.spot_intro q7 q23 20 _ 16254267 rfl rfl) q19 _ (Tropic.spot_intro q7 q23 10 q19 16254267 rfl rfl) q2 _
     (Tropic.spot_intro q7 q23 13 q2 16254267 rfl rfl) (@Tropic.Op.subRow q7 q2 q19))) _ q133 :); (Tropic.Lin.finish q7 q23 true q2 true (Tropic.Pack.spot (Nat.pow 16254267 13)) (Tropic.spot_intro q7 q23 13 q2 16254267 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16254267 20)) (Tropic.Pack.spot (Nat.pow 16254267 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16254267 13)))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 16254267 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16254267 20))))) q134 0 (@Tropic.checked q7 q23 _ 16254267 rfl rfl) q137 :) :); have q140 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q7 q23 13 q2 16254267 rfl rfl) _ _ (Tropic.spot_intro q7 q23 10 q19 16254267 rfl rfl) (Classical.byContradiction q139) (Tropic.Step.cmp_z _ _ _ _ q117) (Tropic.Mag.twoMark q7 (Scale.v G)) :);
     have q141 := (Tropic.Mag.plus _ _ _ _ q140 _ (@Tropic.Mag.times q7 q23 _ _ (@Tropic.Mag.weak q7 q23 _ q39 q15 _ (Tropic.spot_intro q7 q23 5 q15 16254267 rfl rfl) _ _ q47 q71 q74 (Tropic.Mag.twoMark q7 (Scale.v G))) 63) :);
     have q142 := (Tropic.Mag.plus _ _ _ _ q127 _ (Tropic.Mag.plus _ _ _ _ q128 _ q141) :); have q143 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q23 1 q8 16254267 rfl rfl) _ _
     (Tropic.spot_intro q7 q23 13 q2 16254267 rfl rfl) q117 q11 _ (Tropic.Mag.plus _ _ _ _ q126 _ q142) (@Tropic.checked q7 q23 _ 16254267 rfl rfl) :); (Tropic.Mag.finish _ _ q143 :)
   have q145 := Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q144)
   have q146 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q8 (q2 - q16)) (@Iff.refl _) q145
   have q177 := Tropic.Lin.ofZero _ _ true q12 _ (@Tropic.Lin.rzNeg q7 q23 _ (@Tropic.Lin.radd q7 q23 q13 _ (Tropic.spot_intro q7 q23 0 q13 16254267 rfl rfl) q12 _ (Tropic.spot_intro q7 q23 21 q12 16254267 rfl rfl) _ _ q47
     (@Tropic.Op.subRow q7 _ q12)))
   have q179 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q39 _ q24) 64000
   have q188 := Tropic.Mag.ofUnit _ _ q39 _ (@Tropic.Mag.negUnit q7 q23 _ (@Tropic.Mag.ofPow q7 q23 _ _ q54 q15 _ (Tropic.spot_intro q7 q23 5 q15 16254267 rfl rfl) 500 rfl (@Tropic.Step.cmp_link q7 q39 q14 _ q63 q66)))
   have q189 := Tropic.Mag.plus _ _ _ _ q188 _ (@Tropic.Mag.ofUnit q7 q23 q39 _ (@Tropic.Mag.negUnit q7 q23 _ (@Tropic.Mag.ofPow q7 q23 _ _ q47 q20 _ (Tropic.spot_intro q7 q23 11 q20 16254267 rfl rfl) 64 rfl
     (Tropic.Step.cmp_link _ q39 _ _ q71 q74))))
   have q190 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q23 q39 _ (@Tropic.Mag.ofUnit q7 q23 q39 _ q88) _ (@Tropic.Mag.times q7 q23 q39 _ (@Tropic.Mag.ofUnit q7 q23 q39 _ (Tropic.Mag.negUnit _ _ _ q120)) 500)) _ q189
   have q207 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q23 11 q20 16254267 rfl rfl) _ _ q36 (Classical.byContradiction q78) q81 (Tropic.Mag.rootMark q7 q39)
   have q209 := Tropic.Lin.ofZero _ _ true q17 _ (@Tropic.Lin.rzNeg q7 q23 _ (@Tropic.Lin.radd q7 q23 q18 _ (Tropic.spot_intro q7 q23 7 q18 16254267 rfl rfl) q17 _ (Tropic.spot_intro q7 q23 17 q17 16254267 rfl rfl) q16 _
     (Tropic.spot_intro q7 q23 12 q16 16254267 rfl rfl) (@Tropic.Op.subRow q7 q16 q17)))
   have q238 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q24)
   have q250 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q70)
   have q256 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q24) 63999
   have q257 := Tropic.Mag.plus _ _ _ _ q256 _ (@Tropic.Mag.plus q7 q23 _ _ (@Tropic.Mag.times q7 q23 _ _ q121 500) _ q122)
   have q259 := fun (q1 : ¬q3 ≤ q4) => have q31 := (fun (q27 : q16 = q28) => have q29 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q16 q17) q27) :); have q30 := (@Iff.mpr (q16 ≤ q28) (Tropic.Good q7 true true q18)
     (Tropic.Op.leSub q7 q16 q17) q29 :); (q1 (Iff.mpr (@RTrop.le G q3 q4) q30) :) :); have q32 := (Tropic.Op.impApp _ _ (@Scale.R.gap G q3 q4) (Iff.mpr (@Iff.refl _) q31) :); have q34 := (fun (q26 : ¬Tropic.Cmp q7 (Scale.v G) q8 q18) =>
     @Iff.mp _ (¬¬Grow (Scale.v G) 1 (q16 - q28)) (@Iff.refl _) q32 (@Iff.mpr _ _ (@Iff.refl _) q26) :); have q35 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q23 1 q8 16254267 rfl rfl) _ _
     (Tropic.spot_intro q7 q23 7 q18 16254267 rfl rfl) (Classical.byContradiction q34) q11 (Tropic.Mag.rootMark q7 (Scale.v G)) :); have q103 := (fun (q101 : Tropic.Good q7 true true q18) => q1 (@Iff.mpr _ _ (@RTrop.le G q3 q4)
     (@Iff.mpr _ _ (Tropic.Op.leSub q7 q16 q17) q101)) :); have q105 := (fun (q92 : ¬Tropic.Promo q7 true q18 q16) => have q96 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q23 12 q16 16254267 rfl rfl) q92 :);
     have q99 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16254267 12))) q96 (Tropic.Pack.spot (Nat.pow 16254267 18)) q98 :); have q100 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q18 _ q95) _ q99 :); (Tropic.Lin.finish q7 q23 true q18 true (Tropic.Pack.spot (Nat.pow 16254267 7)) (Tropic.spot_intro q7 q23 7 q18 16254267 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 16254267 17)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 16254267 18)) 1))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 16254267 7)) (Tropic.Pack.spot (Nat.pow 16254267 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16254267 12)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16254267 12))) (Tropic.Pack.spot
     (Nat.pow 16254267 18)))) q100 0 (@Tropic.checked q7 q23 _ 16254267 rfl rfl) q103 :) :); have q106 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q105) :); have q109 := (fun (q107 : Tropic.Good q7 false false q18) =>
     have q108 := (@Iff.mpr (q16 ≤ q28) (Tropic.Good q7 true true q18) (Tropic.Op.leSub q7 q16 q17) (Tropic.Step.of_zero _ _ true q107) :); (q1 (Iff.mpr (@RTrop.le G q3 q4) q108) :) :); have q110 := (Tropic.Mag.weak _ _ _ q39 _ _
     (Tropic.spot_intro q7 q23 7 q18 16254267 rfl rfl) _ _ (Tropic.spot_intro q7 q23 12 q16 16254267 rfl rfl) q106 q109 (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q111 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q23 _ _
     (@Tropic.Mag.negUnit q7 q23 _ (@Tropic.Mag.ofPow q7 q23 _ _ q47 q20 _ (Tropic.spot_intro q7 q23 11 q20 16254267 rfl rfl) 64 rfl (Tropic.Step.cmp_link _ q39 _ _ q71 q74)))) _ q110 :); have q149 := (fun (q116 : Tropic.Promo q7 false q16
     (q2 - q16)) => have q147 := (Tropic.Step.cmp_link _ q39 _ _ (Tropic.Step.promo_cmp _ _ _ _ q116) (Tropic.Step.cmp_link _ q39 _ _ q106 q109) :); have q148 := (Tropic.Mag.forceOut _ _ _ _ _ _ q115 _ _
     (Tropic.spot_intro q7 q23 1 q8 16254267 rfl rfl) q146 q147 _ (@Tropic.Mag.plus q7 q23 _ _ q35 _ (@Tropic.Mag.plus q7 q23 _ _ q110 _ (@Tropic.Mag.weak q7 q23 _ q39 q16 _ (Tropic.spot_intro q7 q23 12 q16 16254267 rfl rfl) _ _ q115
     (Tropic.Step.promo_cmp _ _ _ _ q116) (Tropic.Step.cmp_link _ q39 _ _ q106 q109) (Tropic.Mag.twoMark q7 (Scale.v G))))) (@Tropic.checked q7 q23 _ 16254267 rfl rfl) :); (Tropic.Mag.finish _ _ q148 :) :);
     have q151 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q105) :); have q153 := (fun (q112 : ¬Tropic.Cmp q7 q39 q16 q2) => have q114 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q7 q23 13 q2 16254267 rfl rfl) q112 :); have q150 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16254267 13))) q114 (Tropic.Pack.spot (Nat.pow 16254267 19))
     (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q115 q149) :); (Tropic.Lin.finish q7 q23 true q16 true (Tropic.Pack.spot (Nat.pow 16254267 12)) (Tropic.spot_intro q7 q23 12 q16 16254267 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16254267 19)) (Tropic.Pack.spot (Nat.pow 16254267 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16254267 13))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 16254267 13))) (Tropic.Pack.spot (Nat.pow 16254267 19)))) (Tropic.Lin.plus _ _ _ _ _ q113 _ q150) 0 (@Tropic.checked q7 q23 _ 16254267 rfl rfl) q151 :) :); have q154 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q7 q23 12 q16 16254267 rfl rfl) _ _ (Tropic.spot_intro q7 q23 13 q2 16254267 rfl rfl) (Classical.byContradiction q153) (Tropic.Step.cmp_link _ q39 _ _ q106 q109) (Tropic.Mag.twoMark q7 (Scale.v G)) :);
     have q162 := (fun (q159 : Tropic.Good q7 true true q2) => have q160 := (Tropic.Step.sign_zero q7 q2 (And.left (@Track.weight_bd p m)) q159 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q153)
     (Tropic.Step.cmp_link _ q39 _ _ q106 q109) q160 :) :); have q164 := (fun (q155 : ¬Tropic.Cmp q7 q39 q2 q19) => have q156 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q23 10 q19 16254267 rfl rfl) q155 :);
     have q157 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16254267 10))) q156 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16254267 20))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q131 q132) :);
     have q158 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q23 _ q2 _ (@Tropic.Lin.radd q7 q23 _ _ q131 q19 _ (Tropic.spot_intro q7 q23 10 q19 16254267 rfl rfl) q2 _ (Tropic.spot_intro q7 q23 13 q2 16254267 rfl rfl)
     (@Tropic.Op.subRow q7 q2 q19))) _ q157 :); (Tropic.Lin.finish q7 q23 true q2 true (Tropic.Pack.spot (Nat.pow 16254267 13)) (Tropic.spot_intro q7 q23 13 q2 16254267 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 16254267 20)) (Tropic.Pack.spot (Nat.pow 16254267 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16254267 13)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16254267 10)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16254267 20))))) q158 0 (@Tropic.checked q7 q23 _ 16254267 rfl rfl) q162 :) :); have q165 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q153)
     (Tropic.Step.cmp_link _ q39 _ _ q106 q109) :); have q166 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q23 13 q2 16254267 rfl rfl) _ _ (Tropic.spot_intro q7 q23 10 q19 16254267 rfl rfl) (Classical.byContradiction q164) q165
     (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q167 := (Tropic.Mag.plus _ _ _ _ q154 _ (Tropic.Mag.plus _ _ _ _ q128 _ q166) :); have q170 := (fun (q5 : ¬Tropic.Cmp q7 (Scale.v G) (Abar p) q8) => have q89 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q88) _ (@Tropic.Mag.times q7 q23 _ _ (@Tropic.Mag.strong q7 q23 _ _ q8 _ (Tropic.spot_intro q7 q23 1 q8 16254267 rfl rfl) _ _ q47 q5 q11) 62) :); have q91 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q25 _ q35) _ (Tropic.Mag.plus _ _ _ _ q90 _ q89) :); have q168 := (Tropic.Mag.plus _ _ _ _ q91 _ (Tropic.Mag.plus _ _ _ _ q111 _ q167) :); have q169 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q7 _ 1 q8 16254267 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 6 _ 16254267 rfl rfl) q5 q11 _ q168 (@Tropic.checked q7 q23 _ 16254267 rfl rfl) :); (Tropic.Mag.finish _ _ q169 :) :); have q171 := (Tropic.Op.impApp _ _
     (@Scale.res_approx G (Abar p)) (Classical.byContradiction q170) :); have q172 := (@Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q8 q13) (@Iff.refl _) q171 :); have q213 := (fun (q211 : ¬Tropic.Good q7 true false q18) => q1 (@Iff.mpr _ _
     (@RTrop.le G q3 q4) (@Iff.mpr _ _ (Tropic.Op.leSub q7 q16 q17) (@Tropic.Step.sign_cover q7 q18 q211))) :); have q214 := (Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q7 q23 7 q18 16254267 rfl rfl)
     (Classical.byContradiction q213) :); have q245 := (fun (q174 : Tropic.Promo q7 true (Abar p) q12) => have q180 := (Tropic.Step.cmp_link _ q39 _ _ (Tropic.Step.promo_cmp _ _ _ _ q174) (Tropic.Step.cmp_link _ q39 _ _ q71 q74) :);
     have q181 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q7 q23 21 q12 16254267 rfl rfl) _ _ (Tropic.spot_intro q7 q23 22 q21 16254267 rfl rfl) _ rfl q180 :); have q182 := (Tropic.Mag.plus _ _ _ _ q179 _
     (Tropic.Mag.ofUnit _ _ q39 _ q181) :); have q185 := (fun (q183 : Tropic.Good q7 false false q21) => Tropic.Step.cmp_link _ q39 _ _ (Tropic.Step.promo_cmp _ _ _ _ q174) (Tropic.Step.cmp_link _ q39 _ _ q71 q74) (@Iff.mp _ _
     (@Tropic.Step.pow_zero_link q7 q12 q21 61 rfl) q183) :); have q186 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q7 q23 22 q21 16254267 rfl rfl) _ _ (Tropic.spot_intro q7 q23 18 q22 16254267 rfl rfl) rfl q185 :);
     have q187 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q39 _ q186) _ (@Tropic.Mag.ofUnit q7 q23 q39 _ q83) :); have q191 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q182 _ q187) _ q190 :); have q199 := (fun
     (q196 : Tropic.Good q7 true true q22) => have q197 := (@Iff.mp (Tropic.Good q7 false false q21) (Tropic.Good q7 false false q12) (Tropic.Step.pow_zero_link q7 q12 q21 61 rfl) (@Iff.mp _ _ (@Tropic.Step.inv_good q7 q21 q22 rfl _ _)
     (@Tropic.Step.sign_zero q7 q22 q97 q196)) :); (Tropic.Step.cmp_link _ q39 _ _ (Tropic.Step.promo_cmp _ _ _ _ q174) (Tropic.Step.cmp_link _ q39 _ _ q71 q74) q197 :) :); have q201 := (fun (q195 : ¬Tropic.Promo q7 true q22 q17) =>
     Tropic.Lin.finish q7 q23 true q22 true (Tropic.Pack.spot (Nat.pow 16254267 18)) (Tropic.spot_intro q7 q23 18 q22 16254267 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 16254267 17)) 1)
     (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 16254267 18)) 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16254267 17)))) (@Tropic.Lin.plus q7 q23 _ q22 _ (@Tropic.Lin.ofZero q7 q23 _ q22 _ q94) _
     (@Tropic.Lin.ofNotPromo q7 q23 q22 _ q17 _ (Tropic.spot_intro q7 q23 17 q17 16254267 rfl rfl) q195)) 0 (@Tropic.checked q7 q23 _ 16254267 rfl rfl) q199 :); have q202 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q201) :); have q205 := (fun (q203 : Tropic.Good q7 false false q22) => Tropic.Step.cmp_link _ q39 _ _ (Tropic.Step.promo_cmp _ _ _ _ q174) (Tropic.Step.cmp_link _ q39 _ _ q71 q74) (@Iff.mp _ _
     (Tropic.Step.pow_zero_link q7 q12 q21 61 rfl) (@Iff.mp _ _ (@Tropic.Step.inv_good q7 q21 q22 rfl _ _) q203)) :); have q206 := (Tropic.Mag.weak _ _ _ q39 _ _ (Tropic.spot_intro q7 q23 18 q22 16254267 rfl rfl) _ _
     (Tropic.spot_intro q7 q23 17 q17 16254267 rfl rfl) q202 q205 (Tropic.Mag.rootMark q7 q39) :); have q216 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q201) :); have q218 := (fun (q208 : ¬Tropic.Cmp q7 q39 q17 q16) =>
     have q210 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q23 12 q16 16254267 rfl rfl) q208 :); have q215 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16254267 12))) q210 (Tropic.Pack.spot
     (Nat.pow 16254267 7)) q214 :); (Tropic.Lin.finish q7 q23 true q17 true (Tropic.Pack.spot (Nat.pow 16254267 17)) (Tropic.spot_intro q7 q23 17 q17 16254267 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 16254267 7)) (Tropic.Pack.spot (Nat.pow 16254267 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16254267 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16254267 12)))
     (Tropic.Pack.spot (Nat.pow 16254267 7)))) (Tropic.Lin.plus _ _ _ _ _ q209 _ q215) 0 (@Tropic.checked q7 q23 _ 16254267 rfl rfl) q216 :) :); have q219 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q7 q23 17 q17 16254267 rfl rfl) _ _ (Tropic.spot_intro q7 q23 12 q16 16254267 rfl rfl) (Classical.byContradiction q218) (Tropic.Step.cmp_link _ q39 _ _ q202 q205) (Tropic.Mag.rootMark q7 q39) :);
     have q220 := (Tropic.Mag.plus _ _ _ _ q219 _ (@Tropic.Mag.plus q7 q23 q39 _ (@Tropic.Mag.weak q7 q23 q39 q39 q2 _ (Tropic.spot_intro q7 q23 13 q2 16254267 rfl rfl) q19 _ (Tropic.spot_intro q7 q23 10 q19 16254267 rfl rfl)
     (Classical.byContradiction q164) q165 (Tropic.Mag.rootMark q7 q39)) _ (@Tropic.Mag.times q7 q23 q39 _ (@Tropic.Mag.weak q7 q23 q39 q39 q15 _ (Tropic.spot_intro q7 q23 5 q15 16254267 rfl rfl) _ _ q47 q71 q74
     (Tropic.Mag.rootMark q7 q39)) 63)) :); have q221 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q206 _ q207) _ q220 :); have q224 := (fun (q192 : ¬Tropic.Cmp q7 q39 q15 q12) => have q193 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.times q7 q23 q39 _ (@Tropic.Mag.weak q7 q23 q39 q39 q14 _ (Tropic.spot_intro q7 q23 3 q14 16254267 rfl rfl) _ _ q54 q63 q66 (@Tropic.Mag.rootMark q7 q39)) 500) _ (@Tropic.Mag.times q7 q23 q39 _
     (@Tropic.Mag.strong q7 q23 q39 q39 q12 _ (Tropic.spot_intro q7 q23 21 q12 16254267 rfl rfl) q15 _ (Tropic.spot_intro q7 q23 5 q15 16254267 rfl rfl) q192 q180) 62) :); have q194 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q23 q39 _
     (@Tropic.Mag.times q7 q23 q39 _ (@Tropic.Mag.strong q7 q23 q39 q39 q8 _ (Tropic.spot_intro q7 q23 1 q8 16254267 rfl rfl) _ _ q118 q119 q11) 63999) _ (@Tropic.Mag.weak q7 q23 q39 q39 q16 _
     (Tropic.spot_intro q7 q23 12 q16 16254267 rfl rfl) q2 _ (Tropic.spot_intro q7 q23 13 q2 16254267 rfl rfl) (Classical.byContradiction q153) (Tropic.Step.cmp_link _ q39 _ _ q106 q109) (@Tropic.Mag.rootMark q7 q39))) _ q193 :);
     have q222 := (Tropic.Mag.plus _ _ _ _ q191 _ (Tropic.Mag.plus _ _ _ _ q194 _ q221) :); have q223 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q23 1 q8 16254267 rfl rfl) _ _ q118 q119 q11 _ q222
     (@Tropic.checked q7 q23 _ 16254267 rfl rfl) :); (Tropic.Mag.finish _ _ q223 :) :); have q225 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q23 5 q15 16254267 rfl rfl) _ _ (Tropic.spot_intro q7 q23 21 q12 16254267 rfl rfl)
     (Classical.byContradiction q224) q74 (Tropic.Mag.rootMark q7 q39) :); have q226 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 q23 q39 _ (@Tropic.Mag.weak q7 q23 q39 q39 q14 _
     (Tropic.spot_intro q7 q23 3 q14 16254267 rfl rfl) _ _ q54 q63 q66 (@Tropic.Mag.rootMark q7 q39)) 500) _ q225 :); have q227 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q23 q39 _ (@Tropic.Mag.times q7 q23 q39 _
     (@Tropic.Mag.strong q7 q23 q39 q39 q8 _ (Tropic.spot_intro q7 q23 1 q8 16254267 rfl rfl) _ _ q118 q119 q11) 63999) _ (@Tropic.Mag.weak q7 q23 q39 q39 q16 _ (Tropic.spot_intro q7 q23 12 q16 16254267 rfl rfl) q2 _
     (Tropic.spot_intro q7 q23 13 q2 16254267 rfl rfl) (Classical.byContradiction q153) (Tropic.Step.cmp_link _ q39 _ _ q106 q109) (@Tropic.Mag.rootMark q7 q39))) _ q226 :); have q232 := (fun (q178 : Tropic.Promo q7 true q12 (Abar p)) =>
     have q228 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 q23 q39 _ (@Tropic.Mag.weak q7 q23 q39 q39 q12 _ (Tropic.spot_intro q7 q23 21 q12 16254267 rfl rfl) _ _ q47 (@Tropic.Step.promo_cmp q7 q12 _ _ q178) q180
     (Tropic.Mag.rootMark q7 q39)) 63) _ q206 :); have q229 := (Tropic.Mag.plus _ _ _ _ q228 _ (@Tropic.Mag.plus q7 q23 q39 _ q207 _ (@Tropic.Mag.plus q7 q23 q39 _ q219 _ (@Tropic.Mag.weak q7 q23 q39 q39 q2 _
     (Tropic.spot_intro q7 q23 13 q2 16254267 rfl rfl) q19 _ (Tropic.spot_intro q7 q23 10 q19 16254267 rfl rfl) (Classical.byContradiction q164) q165 (Tropic.Mag.rootMark q7 q39)))) :); have q230 := (Tropic.Mag.plus _ _ _ _ q191 _
     (Tropic.Mag.plus _ _ _ _ q227 _ q229) :); have q231 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q23 1 q8 16254267 rfl rfl) _ _ q118 q119 q11 _ q230 (@Tropic.checked q7 q23 _ 16254267 rfl rfl) :);
     (Tropic.Mag.finish _ _ q231 :) :); have q239 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q238 63) _ (@Tropic.Mag.ofUnit q7 q23 _ _ q181) :); have q240 := (Tropic.Mag.plus _ _ _ _ q239 _ (@Tropic.Mag.plus q7 q23 _ _
     (@Tropic.Mag.ofUnit q7 q23 _ _ q186) _ (@Tropic.Mag.weak q7 q23 _ _ q16 _ (Tropic.spot_intro q7 q23 12 q16 16254267 rfl rfl) q8 _ (Tropic.spot_intro q7 q23 1 q8 16254267 rfl rfl) (@Scale.R.mod G q3)
     (Tropic.Step.cmp_link _ q39 _ _ q106 q109) (Tropic.Mag.rootMark q7 (Scale.v G)))) :); have q243 := (fun (q175 : ¬Tropic.Good q7 true true q12) => have q236 := (fun (q176 : ¬Tropic.Promo q7 false q12 q13) =>
     have q233 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q23 0 q13 16254267 rfl rfl) q176 :); have q234 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16254267 6)))
     (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q47 q232) (Tropic.Pack.spot (Nat.pow 16254267 0)) q233 :); (Tropic.Lin.finish q7 q23 true q12 true (Tropic.Pack.spot (Nat.pow 16254267 21)) (Tropic.spot_intro q7 q23 21 q12 16254267 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16254267 0)) (Tropic.Pack.spot (Nat.pow 16254267 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16254267 6))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16254267 6))) (Tropic.Pack.spot (Nat.pow 16254267 0)))) (Tropic.Lin.plus _ _ _ _ _ q177 _ q234) 0 (@Tropic.checked q7 q23 _ 16254267 rfl rfl) q175 :) :);
     have q237 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q236) :); have q241 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q23 _ _ (@Tropic.Mag.times q7 q23 _ _ (@Tropic.Mag.strong q7 q23 _ _ q13 _
     (Tropic.spot_intro q7 q23 0 q13 16254267 rfl rfl) q8 _ (Tropic.spot_intro q7 q23 1 q8 16254267 rfl rfl) q172 (Tropic.Step.cmp_link _ q39 _ _ q237 q180)) 61) _ (@Tropic.Mag.times q7 q23 _ _ (@Tropic.Mag.weak q7 q23 _ q39 q12 _
     (Tropic.spot_intro q7 q23 21 q12 16254267 rfl rfl) q13 _ (Tropic.spot_intro q7 q23 0 q13 16254267 rfl rfl) q237 q180 (Tropic.Mag.twoMark q7 (Scale.v G))) 62)) _ (@Tropic.Mag.plus q7 q23 _ _ (@Tropic.Mag.weak q7 q23 _ q39 q22 _
     (Tropic.spot_intro q7 q23 18 q22 16254267 rfl rfl) q17 _ (Tropic.spot_intro q7 q23 17 q17 16254267 rfl rfl) q202 q205 (Tropic.Mag.twoMark q7 (Scale.v G))) _ (@Tropic.Mag.weak q7 q23 _ q39 q17 _
     (Tropic.spot_intro q7 q23 17 q17 16254267 rfl rfl) q16 _ (Tropic.spot_intro q7 q23 12 q16 16254267 rfl rfl) (Classical.byContradiction q218) (Tropic.Step.cmp_link _ q39 _ _ q202 q205) (Tropic.Mag.twoMark q7 (Scale.v G)))) :);
     have q242 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q23 0 q13 16254267 rfl rfl) _ _ (Tropic.spot_intro q7 q23 1 q8 16254267 rfl rfl) q172 (Tropic.Step.cmp_link _ q39 _ _ q237 q180) _
     (Tropic.Mag.plus _ _ _ _ q240 _ q241) (@Tropic.checked q7 q23 _ 16254267 rfl rfl) :); (Tropic.Mag.finish _ _ q242 :) :); (Tropic.Step.promo_sign _ _ _ _ q174 (Classical.byContradiction q243) :) :);
     have q246 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q23 21 q12 16254267 rfl rfl) q245 :); have q252 := (fun (q173 : ¬Tropic.Promo q7 true (Abar p) q13) => have q247 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q7 q23 0 q13 16254267 rfl rfl) q173 :); have q248 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16254267 21))) q246 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16254267 0))) q247 :);
     have q249 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q23 _ _ _ (@Tropic.Lin.radd q7 q23 q13 _ (@Tropic.spot_intro q7 q23 0 q13 16254267 rfl rfl) q12 _ (@Tropic.spot_intro q7 q23 21 q12 16254267 rfl rfl) _ _ q47
     (@Tropic.Op.subRow q7 _ q12))) _ q248 :); (Tropic.Lin.finish q7 q23 true (Abar p) true (Tropic.Pack.spot (Nat.pow 16254267 6)) q47 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16254267 0))
     (Tropic.Pack.spot (Nat.pow 16254267 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16254267 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16254267 21))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 16254267 0))))) q249 0 (@Tropic.checked q7 q23 _ 16254267 rfl rfl) q250 :) :); have q253 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q252) :); have q254 := (Tropic.Step.cmp_link _ q39 _ _ q253
     (Tropic.Step.cmp_link _ q39 _ _ q71 q74) :); have q255 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q23 _ _ (@Tropic.Mag.times q7 q23 _ _ (@Tropic.Mag.strong q7 q23 _ q39 q8 _
     (Tropic.spot_intro q7 q23 1 q8 16254267 rfl rfl) _ _ q118 q119 q11) 64000) _ (@Tropic.Mag.times q7 q23 _ _ (@Tropic.Mag.weak q7 q23 _ q39 q14 _ (Tropic.spot_intro q7 q23 3 q14 16254267 rfl rfl) _ _ q54 q63 q66 (Tropic.Mag.twoMark q7
     (Scale.v G))) 500)) _ (@Tropic.Mag.plus q7 q23 _ _ (@Tropic.Mag.weak q7 q23 _ q39 q15 _ (Tropic.spot_intro q7 q23 5 q15 16254267 rfl rfl) _ _ q47 q71 q74 (Tropic.Mag.twoMark q7 (Scale.v G))) _
     (@Tropic.Mag.weak q7 q23 _ q39 _ _ q47 q13 _ (Tropic.spot_intro q7 q23 0 q13 16254267 rfl rfl) q253 (Tropic.Step.cmp_link _ q39 _ _ q71 q74) (Tropic.Mag.twoMark q7 (Scale.v G)))) :); have q258 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro _ _ 0 _ 16254267 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 16254267 rfl rfl) q172 q254 _ (Tropic.Mag.plus _ _ _ _ q257 _ q255) (@Tropic.checked q7 q23 _ 16254267 rfl rfl) :); (Tropic.Mag.finish _ _ q258 :)
   exact Classical.byContradiction q259)

open IPred

/-- Each test retention gives monicity for bare on the retained mask. -/
private theorem laser_ker (d : Tests p) :
    a.zoom (mouth f) (keep f d) ⊓ ((a.rig f).bare d).ker = ⊥ := by
  let s : Notes p := iconst _ (0 : ℤˢ)
  have e : a.view (aperture (mouth f) (keep f d)) ⊓ (a.run (note f s fullP) f).ker = ⊥ := by
    apply a.test_ready
    unfold s; (suffices q0 : ∀ {x11 : Stage}, ∀ (x12 : Step x11), ∀ (x13 : Fin (Stage.tests x11)), @And (@Gate ((Stage.e x11).d) (Stage.stock x11) (@Recipe.table x11 (@Recipe.filter x11 (@Step.solo x11 x12 (fun (x14 : Flash x11) =>
                 @OfNat.ofNat ℤ (nat_lit 0) Zero.toOfNat0)) (fun x => True)) x12)) (@Exists (Stock.Table (Stage.stock x11)) (fun (g : Stock.Table (Stage.stock x11)) => @Exists (Scope x11) (fun (Q : Scope x11) => @And (Ready (Stage.e x11)
                 (Stage.stock x11) x11.L⁻¹ g) (@Eq (Stock.Table (Stage.stock x11)) (@onGate x11 Q (@Recipe.table x11 (@Recipe.filter x11 (@Step.solo x11 x12 (fun (x16 : Flash x11) => @OfNat.ofNat ℤ (nat_lit 0) Zero.toOfNat0)) (fun x =>
                 True)) x12) (focus (Seat (Step.input x12)) (Step.theta x12 x13))) (Stock.pre (Stage.stock x11) g (diag (focus (Seat (Step.input x12)) (Step.theta x12 x13)))))))) from (by
                  set_option backward.isDefEq.respectTransparency false in
                  let q15 : (NSA.Obj.El (Arr (Fuels p) (fixed ℤ))) := iconst (Fuels p) 0
                  let q16 := note f q15 fullP
                  let q22 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
                  let q27 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) q22
                  let q31 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q22
                  have q32 := @run._proof_1 p q16 f
                  let q34 := IPred (Points p)
                  have q35 := @aperture._proof_1 p (mouth f) (ieval (keep f) d)
                  let q37 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q22
                  have q65 := fun (q44 : ShelfModel.Stage) => have q63 := (fun (q45 : ShelfModel.Sample → Stage) (q46 : Rep q44 p q45) => have q47 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q45
                    (@Transfer.Prog.models_empty q44) q46 :); have q48 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q47 :); have q62 := (fun (q49 : Reidx q44) (q50 : (i : ShelfModel.Sample) → Step (q45 (q49.run i)))
                    (q51 : Rep q49.stage f q50) => have q52 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q45 (q49.run i)) (@Transfer.Prog.models_empty q49.stage) (Rep.reidx q46 q49) :);
                    have q53 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ q50 q52 q51 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Tests p) _ (fun i => Fin (Stage.tests
                    (q45 (q49.run i)))) (@Transfer.Prog.models_empty q49.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q49.stage)
                    (@Transfer.Prog.rep_read _ _ _ _ q22 _ (tests._proof_1 p) _ q52))) :); have q55 := (Transfer.Prog.rep_readType _ (fun ρ => Node ρ.2) _ _ q52 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type)
                    (GermKit.U.standard Type) _ (Points p) _ (fun i => Node (q45 (q49.run i))) (@Transfer.Prog.models_empty q49.stage) q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
                    (fixed Prop) _ (fun i => Prop) q56 (@Transfer.tr_std q49.stage Type Prop) :); have q58 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type)
                    (GermKit.U.standard Type) _ q34 _ (fun i => Node (q45 (q49.run i)) → Prop) q54 q58 :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q59 :); have q61 := (@Transfer.Prog.fits q49.stage
                    ((ρ : (_ : PUnit.{1}) × Stage) × Step ρ.2) (fun ρ => Fin (Stage.tests ρ.1.2) → Mask ρ.1.2) (fun ρ => Step.theta ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Step ρ.2) (Steps p) q22 f) (Arr (Tests p) q34)
                    (fun i => ⟨⟨PUnit.unit, q45 (q49.run i)⟩, q50 i⟩) q53 q60 :); (Transfer.doneBase q49.stage _ q61 :) :); (Transfer.discharge _ _ _ _ _ q48 q62 :) :);
                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q44 Type Stage) q63 :)
                  have q83 := fun (q1 : ShelfModel.Stage) => have q81 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q78 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Step (q2 (q4.run i)))
                    (q6 : Rep q4.stage f q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                    have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (tests._proof_1 p) _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (tests p) _ (fun i => Stage.tests (q2 (q4.run i)))
                    (@Transfer.Prog.models_empty q4.stage) q8 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q9 :); have q77 := (fun (q11 : Reidx q4.stage) (q12 : (i : ShelfModel.Sample) → Fin (Stage.tests (q2 (q4.run
                    (q11.run i))))) (q13 : Rep q11.stage d q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx
                    (Rep.reidx q3 q4) q11) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Fuels p) _ (fun i => Flash (q2 (q4.run (q11.run i)))) (@Transfer.Prog.models_empty q11.stage)
                    (@Transfer.Prog.rep_readType _ _ _ _ _ q14) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i => ℤ) q17 (@Transfer.tr_std q11.stage Type ℤ) :);
                    have q19 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) (fixed ℤ) _ 0 _ (fun i => 0) q18 (@Transfer.tr_std q11.stage ℤ 0) :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@iconst._proof_1 (fixed ℤ)
                    (Fuels p) 0) _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ (fun i => q5 (q11.run i)) q14 (Rep.reidx q6 q11) :); have q23 := (@Transfer.Prog.models_push q11.stage
                    ((ρ : (_ : PUnit.{1}) × Stage) × Step ρ.2) (fun ρ => Flash ρ.1.2 → ℤ) (Notes p) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Step ρ.2) (Steps p) q22 f) q15 (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q11.run i))⟩, q5
                    (q11.run i)⟩) (fun i x => 0) q21 q20 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@fullP._proof_1 (Fuels p)) _ q17 :); have q25 := (@Transfer.Prog.models_push q11.stage
                    ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Step ρ.2) × (Flash ρ.1.2 → ℤ)) (fun ρ => Flash ρ.1.1.2 → Prop) (IPred (Fuels p)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Step ρ.2) (fun ρ => Flash ρ.1.2 → ℤ) (Notes p)
                    (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Step ρ.2) (Steps p) q22 f) q15) fullP (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run i))⟩, q5 (q11.run i)⟩, fun x => 0⟩) (fun i x => True) q23 q24 :);
                    have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (@note._proof_1 p f q15 fullP) _ q25 :); have q28 := (@Transfer.Prog.models_push q11.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) q27 q22 q16 (fun i =>
                    ⟨PUnit.unit, q2 (q4.run (q11.run i))⟩) (fun i => Recipe.filter (Step.solo (q5 (q11.run i)) fun x => 0) fun x => True) q14 q26 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.1.2) (Steps p) _ f _ (fun i =>
                    q5 (q11.run i)) q28 (Rep.reidx q6 q11) :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@run._proof_1 p q16 f) _ q29 :); have q33 := (@Transfer.Prog.models_push q11.stage ((_ : PUnit.{1}) × Stage) (fun ρ =>
                    Gates ρ.2) q31 q22 (Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) × Step ρ.1.2) (fun ρ => Stock.Table (Stage.stock ρ.1.1.2)) (fun ρ => Recipe.table ρ.1.2 ρ.2) (Transfer.Prog.push
                    ((ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) (fun ρ => Step ρ.1.2) (Steps p) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) q27 q22 q16) f) q31 q32) (fun i => ⟨PUnit.unit, q2 (q4.run (q11.run i))⟩)
                    (fun i => Recipe.table (Recipe.filter (Step.solo (q5 (q11.run i)) fun x => 0) fun x => True) (q5 (q11.run i))) q14 q30 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@mouth._proof_1 p f) _ q21 :);
                    have q38 := (@Transfer.Prog.models_push q11.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q37 q22 (mouth f) (fun i => ⟨PUnit.unit, q2 (q4.run (q11.run i))⟩) (fun i => Seat (Step.input (q5
                    (q11.run i)))) q14 q36 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Tests p) _ (fun i => Fin (Stage.tests (q2 (q4.run (q11.run i))))) (@Transfer.Prog.models_empty q11.stage)
                    (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q11.stage) (@Transfer.Prog.rep_read _ _ _ _ q22 _ (tests._proof_1 p) _ q14))) :);
                    have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Points p) _ (fun i => Node (q2 (q4.run (q11.run i)))) (@Transfer.Prog.models_empty q11.stage)
                    (@Transfer.Prog.rep_readType _ _ _ q22 _ q14) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q40 (@Transfer.tr_std q11.stage Type Prop) :);
                    have q42 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q34 _ (fun i => Node (q2 (q4.run
                    (q11.run i))) → Prop) q39 q42 :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q65) _ q21 :); have q67 := (@Transfer.Prog.models_push q11.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
                    ρ.1.2 → ρ.2) (Arr (Tests p) q34) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty
                    (Tests p)) q34) (keep f) (fun i => ⟨⟨PUnit.unit, Fin (Stage.tests (q2 (q4.run (q11.run i))))⟩, Node (q2 (q4.run (q11.run i))) → Prop⟩) (fun i => Step.theta (q5 (q11.run i))) q43 q66 :);
                    have q68 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Tests p) _ d _ q12 q67 q13 :); have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (Tests p) q34 (keep f) d) _ q68 :);
                    have q70 := (@Transfer.Prog.models_push q11.stage ((ρ : (_ : PUnit.{1}) × Stage) × Scope ρ.2) (fun ρ => Node ρ.1.2 → Prop) q34 (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q37 q22 (mouth f)) (ieval
                    (keep f) d) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q11.run i))⟩, Seat (Step.input (q5 (q11.run i)))⟩) (fun i => Step.theta (q5 (q11.run i)) (q12 i)) q38 q69 :); have q71 := (@Transfer.Prog.models_push q11.stage
                    ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Scope ρ.1.2) q37 (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q31 q22 (Transfer.Prog.read
                    ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) × Step ρ.1.2) (fun ρ => Stock.Table (Stage.stock ρ.1.1.2)) (fun ρ => Recipe.table ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) (fun ρ =>
                    Step ρ.1.2) (Steps p) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) q27 q22 q16) f) q31 q32)) (aperture (mouth f) (ieval (keep f) d)) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q11.run i))⟩, Recipe.table
                    (Recipe.filter (Step.solo (q5 (q11.run i)) fun x => 0) fun x => True) (q5 (q11.run i))⟩) (fun i => focus (Seat (Step.input (q5 (q11.run i)))) (Step.theta (q5 (q11.run i)) (q12 i))) q33
                    (Transfer.Prog.rep_read _ _ _ _ _ q35 _ q70) :); have q72 := (@Transfer.Prog.tr_readProp q11.stage ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Scope ρ.1.2) (fun ρ => Gate (Stage.stock ρ.1.1.2) ρ.1.2 ∧ ∃ g Q, Ready
                    (Stage.e ρ.1.1.2) (Stage.stock ρ.1.1.2) ρ.1.1.2.L⁻¹ g ∧ onGate Q ρ.1.2 ρ.2 = Stock.pre (Stage.stock ρ.1.1.2) g (diag ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Scope ρ.1.2) q37
                    (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q31 q22 (Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) × Step ρ.1.2) (fun ρ => Stock.Table (Stage.stock ρ.1.1.2)) (fun ρ =>
                    Recipe.table ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) (fun ρ => Step ρ.1.2) (Steps p) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) q27 q22 q16) f) q31 q32))
                    (aperture (mouth f) (ieval (keep f) d))) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run i))⟩, Recipe.table (Recipe.filter (Step.solo (q5 (q11.run i)) fun x => 0) fun x => True) (q5
                    (q11.run i))⟩, focus (Seat (Step.input (q5 (q11.run i)))) (Step.theta (q5 (q11.run i)) (q12 i))⟩) q71 :); have q75 := (fun (q73 : ShelfModel.Sample) => @q0 (q2 (q4.run (q11.run q73))) (q5 (q11.run q73)) (q12 q73) :);
                    (Transfer.doneBase q11.stage _ (Transfer.finish _ _ q72 q75) :) :); (Transfer.discharge _ _ (Tests p) _ _ q10 q77 :) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
                    (@Transfer.Prog.models_empty q1) q3 :); have q80 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q79 :); (Transfer.discharge _ _ _ _ _ q80 q78 :) :);
                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q81 :)
                  exact Transfer.doneClose _ _ q83); rename_i qc0; clear p a f qc0 laser_ker d s; intro p f d)
    refine ⟨Recipe.gate .., ?_⟩
    rw [f.focus_theta]
    change ∃ g Q, Ready p.e p.stock p.L⁻¹ g ∧ onGate Q
      (((f.solo 0).filter (fun _ => True)).table f) _ = _
    rw [Recipe.full]
    exact f.test_gate _
  apply bot_unique; rw [Sub.le_iff]
  intro x hx
  rw [Sub.mem_bot, ← Sub.inc_eq_zero, ← Sub.mem_bot, ← e,Sub.mem_inf,Hom.mem_ker]
  rw [Sub.mem_inf,Hom.mem_ker,zoom,Hom.mem_preimage] at hx
  have k : a.shift f s fullP x = 0 := hx.2
  exact ⟨hx.1,by rw [← a.shift_inc,k,Hom.apply_zero]⟩

open scoped Stage in
set_option maxHeartbeats 4000000 in
/-- Laser input to amplification, with common small loss and coverage. -/
def laser : (a.rig f).Laser (reso p) (rate f) (gap p G 99) where
  bound_x := by
    change ∀ x i, |poseX f x i| ≤ _
    (suffices q0 : ∀ {x9 : Stage}, ∀ (x10 : Step x9), ∀ (x : Node x9), ∀ (i : Fin (Stage.e x9).d), @LE.le ℝ _ (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ (Step.posX x10 x i)) (Stage.precision x9) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q19 := fixed ℝ
        let q20 := Arr (Axes p) q19
        let q36 := GermKit.U.standard Type
        have q66 := fun (q1 : ShelfModel.Stage) => have q64 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q61 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Step (q2 (q4.run i))) (q6 : Rep q4.stage f q5) =>
          have q56 := (fun (q7 : NSA.Obj.El (Points p)) (q8 : Reidx q4.stage) (q9 : (i : ShelfModel.Sample) → Node (q2 (q4.run (q8.run i)))) (q10 : Rep q8.stage q7 q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Stage)
          (fixed Stage) _ p _ (fun i => q2 (q4.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q4) q8) :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (bands._proof_1 p) _ q11 :);
          have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (bands p) _ (fun i => (Stage.e (q2 (q4.run (q8.run i)))).d) (@Transfer.Prog.models_empty q8.stage) q12 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Fin ρ.2) _ _ q13 :); have q54 : (∀ (q15 : NSA.Obj.El (Axes p)) (q16 : Reidx q8.stage) (q17 : (i : ShelfModel.Sample) → Fin (Stage.e (q2 (q4.run (q8.run (q16.run i))))).d), Rep q16.stage (α := fun (i : ShelfModel.Sample) => Fin
                                 (Stage.e (q2 (q4.run (q8.run (q16.run i))))).d) q15 q17 → Transfer.Tr q16.stage (Transfer.Prog.readProp ((_ : (_ : Unit) × ℝ) × ℝ) (fun (ρ : (_ : (_ : Unit) × ℝ) × ℝ) => ρ.fst (β := fun
                                 (ρ : (_ : Unit) × ℝ) => ℝ).snd (β := fun (ρ : Unit) => ℝ) ≤ ρ.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ)) (Transfer.Prog.push ((_ : Unit) × ℝ) (fun (ρ : (_ : Unit) × ℝ) => ℝ) q19 (Transfer.Prog.push Unit (fun
                                 (ρ : Unit) => ℝ) q19 Transfer.Prog.empty |ieval (ieval (poseX f) q7) q15|) (reso p))) fun (i : ShelfModel.Sample) => LE.le (α := ℝ) (Sigma.snd (β := fun (ρ : Unit) => ℝ) (Sigma.fst (β := fun
                                 (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () |Step.posX (q5 (q8.run (q16.run i))) (q9 (q16.run i)) (q17 i)|) (Stage.precision (q2 (q4.run
                                 (q8.run (q16.run i))))))) : ℝ) (Sigma.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () |Step.posX (q5 (q8.run (q16.run i))) (q9
                                 (q16.run i)) (q17 i)|) (Stage.precision (q2 (q4.run (q8.run (q16.run i)))))) : ℝ)) := (fun (q15 : NSA.Obj.El (Axes p)) (q16 : Reidx q8.stage) (q17 : (i : ShelfModel.Sample) → Fin (Stage.e (q2 (q4.run (q8.run
          (q16.run i))))).d) (q18 : Rep q16.stage q15 q17) => let q21 := (ieval (ieval (poseX f) q7) q15 :); have q22 := (@internal_abs ℝ Real.linearOrder Real.instAddGroup q21 :); have q30 := (fun (q23 : ShelfModel.Stage) =>
          have q28 := (fun (q24 : ShelfModel.Sample → ℝ) (q25 : Rep q23 q21 q24) => have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q19 _ q21 _ q24 (@Transfer.Prog.models_empty q23) q25 :); have q27 := (Transfer.Prog.fits _ (fun ρ =>
          ℝ) (fun ρ => |ρ.2|) _ q19 _ q26 (@Transfer.tr_std q23 Type ℝ) :); (Transfer.doneBase q23 _ q27 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23 Type ℝ) q28 :) :); have q31 := (@ieval._proof_1 (Axes p) q19 (ieval
          (poseX f) q7) q15 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q8.run (q16.run i)))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q4) q8) q16) :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (bands._proof_1 p) _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (bands p) _ (fun i => (Stage.e (q2 (q4.run (q8.run
          (q16.run i))))).d) (@Transfer.Prog.models_empty q16.stage) q33 :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q34 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q36 _ (Axes p) _ (fun i => Fin
          (Stage.e (q2 (q4.run (q8.run (q16.run i))))).d) (@Transfer.Prog.models_empty q16.stage) q35 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q36 _ q19 _ (fun i => ℝ) q37 (@Transfer.tr_std q16.stage Type ℝ) :);
          have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (@poseX._proof_1 p f) _ (@Transfer.Prog.models_push _ _ _ _ _ f _ _ q32 (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f q5 q6 q8) q16)) :); have q40 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q36 _ (Points p) _ (fun i => Node (q2 (q4.run (q8.run (q16.run i))))) (@Transfer.Prog.models_empty q16.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q32) :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q38 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q36 _ q20 _ (fun i => Fin (Stage.e (q2 (q4.run (q8.run (q16.run i))))).d → ℝ) q40 q41 :); have q43 := (@Transfer.Prog.models_push q16.stage
          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (Points p) q20) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q36 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q36 Transfer.Prog.empty
          (Points p)) q20) (poseX f) (fun i => ⟨⟨PUnit.unit, Node (q2 (q4.run (q8.run (q16.run i))))⟩, Fin (Stage.e (q2 (q4.run (q8.run (q16.run i))))).d → ℝ⟩) (fun i => Step.posX (q5 (q8.run (q16.run i)))) q42 q39 :);
          have q44 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Points p) _ q7 _ (fun i => q9 (q16.run i)) q43 (Rep.reidx q10 q16) :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (Points p) q20
          (poseX f) q7) _ q44 :); have q46 := (@Transfer.Prog.models_push q16.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q20 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q36
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q36 Transfer.Prog.empty (Axes p)) q19) (ieval (poseX f) q7) (fun i => ⟨⟨PUnit.unit, Fin (Stage.e (q2 (q4.run (q8.run (q16.run i))))).d⟩, ℝ⟩) (fun i => Step.posX (q5 (q8.run
          (q16.run i))) (q9 (q16.run i))) q38 q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Axes p) _ q15 _ q17 q46 q18 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q19 _ q21 _ (fun i => Step.posX (q5
          (q8.run (q16.run i))) (q9 (q16.run i)) (q17 i)) (@Transfer.Prog.models_empty q16.stage) (Transfer.Prog.rep_read _ _ _ _ _ q31 _ q47) :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q30) _ q48 :);
          have q50 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q19 _ (|q21|) _ (fun i => |Step.posX (q5 (q8.run (q16.run i))) (q9 (q16.run i)) (q17 i)|) (@Transfer.Prog.models_empty q16.stage) (Transfer.rep_rewrite _ _ _ q22 _ _ q49) :);
          have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (reso._proof_1 p) _ q32 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q19 _ (reso p) _ (fun i => Stage.precision (q2 (q4.run (q8.run (q16.run i))))) q50 q51 :);
          (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q52 :) :); (@Transfer.tr_all q8.stage (Axes p) (fun i => Fin (Stage.e (q2 (q4.run (q8.run i)))).d) (fun i => |ieval (ieval (poseX f) q7) i| ≤ reso p) (fun i i_1 => |Step.posX
          (q5 (q8.run i)) (q9 i) i_1| ≤ Stage.precision (q2 (q4.run (q8.run i)))) q14 q54 :) :); have q57 := (Transfer.tr_all _ _ (fun x => ∀ (i : NSA.Obj.El (Axes p)), |ieval (ieval (poseX f) x) i| ≤ reso p) (fun i x => ∀ (i_1 : Fin
          (Stage.e (q2 (q4.run i))).d), |Step.posX (q5 i) x i_1| ≤ Stage.precision (q2 (q4.run i))) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty _)
          (@Rep.reidx q1 _ _ p q2 q3 q4))) q56 :); have q59 := (fun (q58 : ShelfModel.Sample) => @q0 (q2 (q4.run q58)) (q5 q58) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q57 q59) :) :); have q62 := (Transfer.Prog.models_push _
          (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q63 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q62 :); (Transfer.discharge _ _ _ _ _ q63 q61 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q64 :)
        exact Transfer.doneClose _ _ q66); rename_i qc0; clear p a f qc0 laser; intro p f)
    exact fun x i => (f.posX_bound x i).trans (by (set_option backward.isDefEq.respectTransparency false in
                                                   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 3)
                                                   let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                   let q5 := Cash.Proof.pre (Stage.precision p) 1 Cash.Proof.eps
                                                   let q6 := Cash.Proof.leaf ⟨1, 0, 0⟩ q5
                                                   let q7 := Cash.Proof.pre (Cash.L.Lg q6) 1 Cash.Proof.eps
                                                   let q8 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
                                                   have q9 := @Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)
                                                   have q10 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 5, 0⟩) (⟨5, 0, 0⟩) rfl
                                                   have q11 := Cash.Proof.left0 _ _ _ _ _ q10 (@Cash.Proof.azl ℝ q4 q6)
                                                   let q14 : ℝ := Nat.cast (Stage.A p)
                                                   let q15 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q14 4000 Cash.Proof.eps)
                                                   have q16 := Cash.Proof.preB q14 _ _ _ 2000 2000 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                   have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 rfl
                                                   let q19 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q14 2000 Cash.Proof.eps)
                                                   have q20 := Cash.Proof.preB q14 _ _ _ 1000 1000 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                   have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q20 rfl
                                                   let q23 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q14 1000 Cash.Proof.eps)
                                                   have q24 := Cash.Proof.preB q14 _ _ _ 500 500 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                   have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q24 rfl
                                                   let q27 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q14 500 Cash.Proof.eps)
                                                   have q28 := Cash.Proof.preB q14 _ _ _ 250 250 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                   have q29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q28 rfl
                                                   let q31 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q14 250 Cash.Proof.eps)
                                                   have q32 := Cash.Proof.preB q14 _ _ _ 125 125 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                   have q33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q32 rfl
                                                   let q35 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q14 125 Cash.Proof.eps)
                                                   have q36 := Cash.Proof.preB q14 _ _ _ 124 1 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                   have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q36 rfl
                                                   let q39 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q14 124 Cash.Proof.eps)
                                                   have q40 := Cash.Proof.preB q14 _ _ _ 62 62 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                   have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q40 rfl
                                                   let q43 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q14 62 Cash.Proof.eps)
                                                   have q44 := Cash.Proof.preB q14 _ _ _ 31 31 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                   have q45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q44 rfl
                                                   let q47 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q14 31 Cash.Proof.eps)
                                                   have q48 := Cash.Proof.preB q14 _ _ _ 30 1 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                   have q49 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q48 rfl
                                                   let q51 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q14 30 Cash.Proof.eps)
                                                   have q52 := Cash.Proof.preB q14 _ _ _ 15 15 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                   have q53 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q52 rfl
                                                   let q55 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q14 15 Cash.Proof.eps)
                                                   have q56 := Cash.Proof.preB q14 _ _ _ 14 1 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                   have q57 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q56 rfl
                                                   let q59 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q14 14 Cash.Proof.eps)
                                                   have q60 := Cash.Proof.preB q14 _ _ _ 7 7 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                   have q61 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q60 rfl
                                                   let q63 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q14 7 Cash.Proof.eps)
                                                   have q64 := Cash.Proof.preB q14 _ _ _ 6 1 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                   have q65 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q64 rfl
                                                   let q67 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q14 6 Cash.Proof.eps)
                                                   have q68 := Cash.Proof.preB q14 _ _ _ 3 3 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                   have q69 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q68 rfl
                                                   let q71 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q14 3 Cash.Proof.eps)
                                                   have q72 := Cash.Proof.preB q14 _ _ _ 2 1 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                   have q73 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q72 rfl
                                                   let q75 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q14 2 Cash.Proof.eps)
                                                   have q76 := Cash.Proof.preB q14 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                   have q77 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q76 rfl
                                                   let q79 := Cash.Proof.pre q14 1 Cash.Proof.eps
                                                   let q80 := Cash.Proof.leaf ⟨1, 0, 0⟩ q79
                                                   let q81 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 500 Cash.Proof.eps)
                                                   have q83 := Cash.Proof.preB (Stage.N p) _ _ _ 250 250 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                   have q84 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q83 rfl
                                                   let q86 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 250 Cash.Proof.eps)
                                                   have q87 := Cash.Proof.preB (Stage.N p) _ _ _ 125 125 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                   have q88 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q87 rfl
                                                   let q90 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 125 Cash.Proof.eps)
                                                   have q91 := Cash.Proof.preB (Stage.N p) _ _ _ 124 1 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                   have q92 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q91 rfl
                                                   let q94 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 124 Cash.Proof.eps)
                                                   have q95 := Cash.Proof.preB (Stage.N p) _ _ _ 62 62 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                   have q96 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q95 rfl
                                                   let q98 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 62 Cash.Proof.eps)
                                                   have q99 := Cash.Proof.preB (Stage.N p) _ _ _ 31 31 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                   have q100 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q99 rfl
                                                   let q102 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 31 Cash.Proof.eps)
                                                   have q103 := Cash.Proof.preB (Stage.N p) _ _ _ 30 1 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                   have q104 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q103 rfl
                                                   let q106 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 30 Cash.Proof.eps)
                                                   have q107 := Cash.Proof.preB (Stage.N p) _ _ _ 15 15 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                   have q108 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q107 rfl
                                                   let q110 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 15 Cash.Proof.eps)
                                                   have q111 := Cash.Proof.preB (Stage.N p) _ _ _ 14 1 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                   have q112 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q111 rfl
                                                   let q114 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 14 Cash.Proof.eps)
                                                   have q115 := Cash.Proof.preB (Stage.N p) _ _ _ 7 7 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                   have q116 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q115 rfl
                                                   let q118 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 7 Cash.Proof.eps)
                                                   have q119 := Cash.Proof.preB (Stage.N p) _ _ _ 6 1 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                   have q120 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q119 rfl
                                                   let q122 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 6 Cash.Proof.eps)
                                                   have q123 := Cash.Proof.preB (Stage.N p) _ _ _ 3 3 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                   have q124 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q123 rfl
                                                   let q126 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 3 Cash.Proof.eps)
                                                   have q127 := Cash.Proof.preB (Stage.N p) _ _ _ 2 1 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                   have q128 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q127 rfl
                                                   let q130 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 2 Cash.Proof.eps)
                                                   have q131 := Cash.Proof.preB (Stage.N p) _ _ _ 1 1 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                   have q132 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q131 rfl
                                                   let q134 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 1 Cash.Proof.eps)
                                                   let q136 : ℝ := Cash.Proof.pre (Nat.cast p.n) 1 Cash.Proof.eps
                                                   let q137 := Cash.Proof.leaf ⟨1, 0, 0⟩ q136
                                                   have q138 := @Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                                   have q139 := Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨2, 0, 0⟩) (⟨32, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                   have q140 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) rfl
                                                   have q141 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                   have q142 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                                                   have q143 := Cash.L.assemble _ _ _ _ _ _ (@Cash.L.assemble ℝ _ _ _ _ _ _ _ _ q138 q138 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl)
                                                     (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl) (@Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) (@Cash.L.assemble ℝ _ _ _ _ _ _ _ _ q138 q138 (@Cash.Proof.hpos ℝ q4
                                                     (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl) (@Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl))
                                                     (@Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl) q141 q142
                                                   have q144 := Cash.L.assemble _ _ _ _ _ _ q143 q138 (@Cash.Proof.hpos ℝ q4 (⟨16, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q139 q140
                                                   have q145 := Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (⟨1024, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                   have q146 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) (⟨10, 0, 0⟩) rfl
                                                   have q147 := Cash.L.assemble _ _ _ _ _ _ q144 q144 (@Cash.Proof.hpos ℝ q4 (⟨32, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨32, 0, 0⟩) rfl) q145 q146
                                                   have q148 := Cash.Proof.mLeaf _ _ _ (⟨1024, 0, 0⟩) (⟨1024, 0, 0⟩) (⟨1048576, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                   have q149 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨20, 0, 0⟩) rfl
                                                   have q150 := Cash.L.assemble _ _ _ _ _ _ q147 q147 (@Cash.Proof.hpos ℝ q4 (⟨1024, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨1024, 0, 0⟩) rfl) q148 q149
                                                   have q151 := Cash.Proof.mLeaf _ _ _ (⟨1048576, 0, 0⟩) (⟨1048576, 0, 0⟩) (⟨1099511627776, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                   have q152 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨20, 0, 0⟩) (⟨20, 0, 0⟩) (⟨40, 0, 0⟩) rfl
                                                   have q153 := Cash.L.assemble _ _ _ _ _ _ q150 q150 (@Cash.Proof.hpos ℝ q4 (⟨1048576, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨1048576, 0, 0⟩) rfl) q151 q152
                                                   have q154 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 1099511627776, 0⟩) (⟨1099511627776, 0, 0⟩) rfl
                                                   have q155 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ Cash.Proof.eps) q137 (Cash.Proof.leaf ⟨1099511627776, 0, 0⟩ Cash.Proof.eps) Cash.Proof.z q137 q154
                                                     (@Cash.Proof.azl ℝ q4 q137)
                                                   have q156 := @Cash.Proof.hpos ℝ q4 (⟨1099511627776, 0, 0⟩) rfl
                                                   have q157 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨1099511627776, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                   have q158 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl)
                                                   have q159 := @Cash.Proof.hpos ℝ q4 (⟨1, 0, 1099511627775⟩) rfl
                                                   have q160 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q4 2)
                                                   have q161 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                   have q162 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q160 q161) q141
                                                   have q163 := Cash.Proof.powSucc _ _ _ _ _ q162 (@Cash.Proof.normNat ℝ q4 2) q139
                                                   have q164 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q163 q145) q148
                                                   have q165 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) rfl
                                                   have q166 := Cash.Proof.normNeg _ _ _ (Cash.Proof.powDouble _ _ _ _ q164 q151) q165
                                                   have q167 := @Cash.Proof.ajs ℝ q4 q137 (Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ Cash.Proof.eps)
                                                   have q168 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast p.n)) q166 q167
                                                   have q169 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q168 (Stage.lower p)
                                                   have q170 := @Cash.Proof.cLeaf ℝ q4 q136 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q171 := Cash.Proof.both _ _ _ _ _ _ _ q154 q170 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q172 := Cash.Proof.mLeaf _ _ _ (⟨1099511627776, 0, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                   have q173 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨0, 1, 1099511627775⟩) (@Cash.Proof.epsR ℝ q4 q136) rfl
                                                   have q174 := Cash.Proof.mulL _ _ _ _ _ _ q172 q173 (@Cash.Proof.aj ℝ _ _ _)
                                                   have q175 := Cash.L.posScaleD _ _ _ 6 q159 q174 (Cash.L.negD _ _ 5 q171 (Cash.L.packD _ _ q169))
                                                   have q176 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q177 := @Cash.Proof.cLeaf ℝ q4 q136 (⟨0, 1, 1099511627775⟩) (⟨1, 0, 1099511627775⟩) rfl
                                                   have q178 := Cash.Proof.both _ _ _ _ _ _ _ q176 q177 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q179 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                   have q180 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1099511627775⟩) (⟨1099511627776, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q136) rfl
                                                   have q181 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ Cash.Proof.eps) q137
                                                   have q182 := Cash.L.posScaleD _ _ _ 5 q156 (Cash.Proof.mulL _ _ _ _ _ _ q179 q180 q181) (Cash.L.negD _ _ _ q178 q175)
                                                   have q183 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 40, 0⟩) (⟨40, 0, 0⟩) rfl
                                                   let q184 := Cash.Proof.pre (Cash.L.Lg q137) 1 Cash.Proof.eps
                                                   let q185 := Cash.Proof.leaf ⟨1, 0, 0⟩ q184
                                                   have q186 := Cash.Proof.left1 _ _ _ _ _ q183 (@Cash.Proof.azr ℝ q4 q185)
                                                   let q187 := Cash.Proof.node q185 (Cash.Proof.leaf ⟨0, 40, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                   have q189 := fun (q135 : Cash.L.D q137 (nat_lit 6)) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q137) q153 q155 q186 _ _ _ _ q135
                                                     (Cash.L.posScaleD _ _ _ 1 q156 q157 q158) q182 (@Cash.L.topD ℝ q4 q187) (@Eq.refl Bool true)
                                                   have q190 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Stage.N p) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q191 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (Stage.N p)) q190
                                                   have q192 := @Cash.Proof.ajs ℝ q4 q137 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Stage.N p) 1 Cash.Proof.eps))
                                                   have q193 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast p.n)) q191 q192
                                                   have q194 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q193 (Stage.cast_N p)
                                                   have q195 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Stage.N p) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q196 := Cash.Proof.both _ _ _ _ _ _ _ q195 q170 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q197 := @Cash.Proof.cLeaf ℝ q4 q136 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q198 := Cash.Proof.both _ _ _ _ _ _ _ q190 q197 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q199 := Cash.L.negD _ _ 4 q198 (Cash.L.negD _ _ 4 q196 (Cash.L.packD _ _ q194))
                                                   have q200 := Cash.Proof.left0 _ _ _ _ _ q195 (@Cash.Proof.azl ℝ q4 q137)
                                                   let q201 := Cash.Proof.pre (Cash.L.Lg q134) 1 Cash.Proof.eps
                                                   have q202 := @Cash.Proof.cLeaf ℝ q4 q201 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q203 := Cash.Proof.left1 _ _ _ _ _ q202 (@Cash.Proof.azr ℝ q4 q185)
                                                   let q204 := Cash.Proof.leaf ⟨0, 1, 0⟩ q201
                                                   let q205 := Cash.Proof.node q185 q204
                                                   have q207 := fun (q133 : Cash.L.D q134 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q137)
                                                     (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q134) q200 q203 _ _ 4 _ (Cash.L.refute _ _ q189) q133 q199 (@Cash.L.topD ℝ q4 q205) (@Eq.refl Bool true)
                                                   have q209 := fun (q129 : Cash.L.D q130 6) => Cash.L.Product.conflict _ _ _ q132 _ _ _ (Cash.L.refute _ _ q207) (Cash.L.refute _ _ q207) q129 rfl
                                                   have q211 := fun (q125 : Cash.L.D q126 6) => Cash.L.Product.conflict _ _ _ q128 _ _ _ (Cash.L.refute _ _ q209) (Cash.L.refute _ _ q207) q125 rfl
                                                   have q213 := fun (q121 : Cash.L.D q122 6) => Cash.L.Product.conflict _ _ _ q124 _ _ _ (Cash.L.refute _ _ q211) (Cash.L.refute _ _ q211) q121 rfl
                                                   have q215 := fun (q117 : Cash.L.D q118 6) => Cash.L.Product.conflict _ _ _ q120 _ _ _ (Cash.L.refute _ _ q213) (Cash.L.refute _ _ q207) q117 rfl
                                                   have q217 := fun (q113 : Cash.L.D q114 6) => Cash.L.Product.conflict _ _ _ q116 _ _ _ (Cash.L.refute _ _ q215) (Cash.L.refute _ _ q215) q113 rfl
                                                   have q219 := fun (q109 : Cash.L.D q110 6) => Cash.L.Product.conflict _ _ _ q112 _ _ _ (Cash.L.refute _ _ q217) (Cash.L.refute _ _ q207) q109 rfl
                                                   have q221 := fun (q105 : Cash.L.D q106 6) => Cash.L.Product.conflict _ _ _ q108 _ _ _ (Cash.L.refute _ _ q219) (Cash.L.refute _ _ q219) q105 rfl
                                                   have q223 := fun (q101 : Cash.L.D q102 6) => Cash.L.Product.conflict _ _ _ q104 _ _ _ (Cash.L.refute _ _ q221) (Cash.L.refute _ _ q207) q101 rfl
                                                   have q225 := fun (q97 : Cash.L.D q98 6) => Cash.L.Product.conflict _ _ _ q100 _ _ _ (Cash.L.refute _ _ q223) (Cash.L.refute _ _ q223) q97 rfl
                                                   have q227 := fun (q93 : Cash.L.D q94 6) => Cash.L.Product.conflict _ _ _ q96 _ _ _ (Cash.L.refute _ _ q225) (Cash.L.refute _ _ q225) q93 rfl
                                                   have q229 := fun (q89 : Cash.L.D q90 6) => Cash.L.Product.conflict _ _ _ q92 _ _ _ (Cash.L.refute _ _ q227) (Cash.L.refute _ _ q207) q89 rfl
                                                   have q231 := fun (q85 : Cash.L.D q86 6) => Cash.L.Product.conflict _ _ _ q88 _ _ _ (Cash.L.refute _ _ q229) (Cash.L.refute _ _ q229) q85 rfl
                                                   have q233 := fun (q82 : Cash.L.D q81 6) => Cash.L.Product.conflict _ _ _ q84 _ _ _ (Cash.L.refute _ _ q231) (Cash.L.refute _ _ q231) q82 rfl
                                                   have q234 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q4 (Stage.N p))
                                                   have q235 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q234 q132) (@Cash.Proof.normAtom ℝ q4 (Stage.N p)) q128
                                                   have q236 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q235 q124) (@Cash.Proof.normAtom ℝ q4 (Stage.N p)) q120
                                                   have q237 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q236 q116) (@Cash.Proof.normAtom ℝ q4 (Stage.N p)) q112
                                                   have q238 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q237 q108) (@Cash.Proof.normAtom ℝ q4 (Stage.N p)) q104
                                                   have q239 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q238 q100) q96
                                                   have q240 := Cash.Proof.powSucc _ _ _ _ _ q239 (@Cash.Proof.normAtom ℝ q4 (Stage.N p)) q92
                                                   have q241 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q240 q88) q84
                                                   have q242 := @Cash.Proof.cLeaf ℝ q4 q79 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q243 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q14) q242
                                                   have q244 := @Cash.Proof.aj ℝ q4 q81 (Cash.Proof.leaf ⟨0, 1, 0⟩ q79)
                                                   have q245 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q241 q243 q244) (Stage.cast_A p)
                                                   have q246 := @Cash.Proof.cLeaf ℝ q4 q79 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q247 := Cash.Proof.left1 _ _ _ _ _ q246 (@Cash.Proof.azr ℝ q4 q81)
                                                   let q248 := Cash.Proof.pre (Cash.L.Lg q80) 1 Cash.Proof.eps
                                                   have q249 := @Cash.Proof.cLeaf ℝ q4 q248 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   let q250 := Cash.Proof.pre (Cash.L.Lg q81) 1 Cash.Proof.eps
                                                   have q251 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q250)
                                                   have q252 := @Cash.Proof.cLeaf ℝ q4 q248 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q253 := @Cash.Proof.cLeaf ℝ q4 q250 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q254 := Cash.Proof.both _ _ _ _ _ _ _ q252 q253 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   let q255 := Cash.Proof.leaf ⟨1, 0, 0⟩ q248
                                                   let q256 := Cash.Proof.node q255 (Cash.Proof.leaf ⟨0, 1, 0⟩ q250)
                                                   have q258 := fun (q78 : Cash.L.D q80 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q81) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q80) q247
                                                     (Cash.Proof.left0 _ _ _ _ _ q249 q251) _ _ 4 7 (Cash.L.refute _ _ q233) q78 (Cash.L.packD _ _ q245) (Cash.L.negD _ _ _ q254 (@Cash.L.topD ℝ q4 q256)) (@Eq.refl Bool true)
                                                   have q260 := fun (q74 : Cash.L.D q75 6) => Cash.L.Product.conflict _ _ _ q77 _ _ _ (Cash.L.refute _ _ q258) (Cash.L.refute _ _ q258) q74 rfl
                                                   have q262 := fun (q70 : Cash.L.D q71 6) => Cash.L.Product.conflict _ _ _ q73 _ _ _ (Cash.L.refute _ _ q260) (Cash.L.refute _ _ q258) q70 rfl
                                                   have q264 := fun (q66 : Cash.L.D q67 6) => Cash.L.Product.conflict _ _ _ q69 _ _ _ (Cash.L.refute _ _ q262) (Cash.L.refute _ _ q262) q66 rfl
                                                   have q266 := fun (q62 : Cash.L.D q63 6) => Cash.L.Product.conflict _ _ _ q65 _ _ _ (Cash.L.refute _ _ q264) (Cash.L.refute _ _ q258) q62 rfl
                                                   have q268 := fun (q58 : Cash.L.D q59 6) => Cash.L.Product.conflict _ _ _ q61 _ _ _ (Cash.L.refute _ _ q266) (Cash.L.refute _ _ q266) q58 rfl
                                                   have q270 := fun (q54 : Cash.L.D q55 6) => Cash.L.Product.conflict _ _ _ q57 _ _ _ (Cash.L.refute _ _ q268) (Cash.L.refute _ _ q258) q54 rfl
                                                   have q272 := fun (q50 : Cash.L.D q51 6) => Cash.L.Product.conflict _ _ _ q53 _ _ _ (Cash.L.refute _ _ q270) (Cash.L.refute _ _ q270) q50 rfl
                                                   have q274 := fun (q46 : Cash.L.D q47 6) => Cash.L.Product.conflict _ _ _ q49 _ _ _ (Cash.L.refute _ _ q272) (Cash.L.refute _ _ q258) q46 rfl
                                                   have q276 := fun (q42 : Cash.L.D q43 6) => Cash.L.Product.conflict _ _ _ q45 _ _ _ (Cash.L.refute _ _ q274) (Cash.L.refute _ _ q274) q42 rfl
                                                   have q278 := fun (q38 : Cash.L.D q39 6) => Cash.L.Product.conflict _ _ _ q41 _ _ _ (Cash.L.refute _ _ q276) (Cash.L.refute _ _ q276) q38 rfl
                                                   have q280 := fun (q34 : Cash.L.D q35 6) => Cash.L.Product.conflict _ _ _ q37 _ _ _ (Cash.L.refute _ _ q278) (Cash.L.refute _ _ q258) q34 rfl
                                                   have q282 := fun (q30 : Cash.L.D q31 6) => Cash.L.Product.conflict _ _ _ q33 _ _ _ (Cash.L.refute _ _ q280) (Cash.L.refute _ _ q280) q30 rfl
                                                   have q284 := fun (q26 : Cash.L.D q27 6) => Cash.L.Product.conflict _ _ _ q29 _ _ _ (Cash.L.refute _ _ q282) (Cash.L.refute _ _ q282) q26 rfl
                                                   have q286 := fun (q22 : Cash.L.D q23 6) => Cash.L.Product.conflict _ _ _ q25 _ _ _ (Cash.L.refute _ _ q284) (Cash.L.refute _ _ q284) q22 rfl
                                                   have q288 := fun (q18 : Cash.L.D q19 6) => Cash.L.Product.conflict _ _ _ q21 _ _ _ (Cash.L.refute _ _ q286) (Cash.L.refute _ _ q286) q18 rfl
                                                   have q290 := fun (q13 : Cash.L.D q15 6) => Cash.L.Product.conflict _ _ _ q17 _ _ _ (Cash.L.refute _ _ q288) (Cash.L.refute _ _ q288) q13 rfl
                                                   have q291 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q4 q14)
                                                   have q292 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q291 q77) (@Cash.Proof.normAtom ℝ q4 q14) q73
                                                   have q293 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q292 q69) (@Cash.Proof.normAtom ℝ q4 q14) q65
                                                   have q294 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q293 q61) (@Cash.Proof.normAtom ℝ q4 q14) q57
                                                   have q295 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q294 q53) (@Cash.Proof.normAtom ℝ q4 q14) q49
                                                   have q296 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q295 q45) q41
                                                   have q297 := Cash.Proof.powSucc _ _ _ _ _ q296 (@Cash.Proof.normAtom ℝ q4 q14) q37
                                                   have q298 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q297 q33) q29
                                                   have q299 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q298 q25) q21
                                                   have q300 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q301 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (Stage.precision p)) q300
                                                   have q302 := @Cash.Proof.aj ℝ q4 q15 (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)
                                                   have q303 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q299 q17) q301 q302
                                                   have q304 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q303 (Stage.precision_eq p)
                                                   have q305 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q306 := @Cash.Proof.left1 ℝ _ q15 (Cash.Proof.leaf ⟨0, 1, 0⟩ q5) q6 Cash.Proof.z q15 q305 (@Cash.Proof.azr ℝ q4 q15)
                                                   have q307 := @Cash.Proof.cLeaf ℝ q4 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   let q308 := Cash.Proof.pre (Cash.L.Lg q15) 1 Cash.Proof.eps
                                                   let q309 := Cash.Proof.leaf ⟨1, 0, 0⟩ q308
                                                   have q310 := Cash.Proof.left1 _ _ _ _ _ q307 (@Cash.Proof.azr ℝ q4 q309)
                                                   let q311 := Cash.Proof.leaf ⟨0, 1, 0⟩ q7
                                                   let q312 := Cash.Proof.node q309 q311
                                                   have q314 := fun (q12 : Cash.L.D q6 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q15)
                                                     (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q6) q306 q310 _ _ 4 _ (Cash.L.refute _ _ q290) q12 (Cash.L.packD _ _ q304) (@Cash.L.topD ℝ q4 q312) (@Eq.refl Bool true)
                                                   have q315 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                   have q316 := @Cash.L.topD ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                                   have q317 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨5, 0, 0⟩) rfl) q315 q316
                                                   have q319 := Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨1, 0, 4⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                   have q320 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 4⟩) (⟨0, 1, 4⟩) (@Cash.Proof.epsR ℝ q4 q5) rfl
                                                   have q321 := Cash.Proof.mulL _ _ _ _ _ _ q319 q320 (@Cash.Proof.aj ℝ _ _ _)
                                                   have q323 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 1, 4⟩) (⟨1, 0, 4⟩) rfl
                                                   have q324 := Cash.Proof.both _ _ _ _ _ _ _ q176 q323 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q325 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨5, 0, 0⟩) (⟨0, 5, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                   have q326 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 4⟩) (⟨5, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q5) rfl
                                                   have q327 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 5, 0⟩ Cash.Proof.eps) q6
                                                   have q331 := @Cash.Proof.cLeaf ℝ q4 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q332 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q333 := Cash.Proof.both _ _ _ _ _ _ _ q331 q332 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q335 := @Cash.Proof.hpos ℝ q4 (⟨100000000, 0, 69314718⟩) rfl
                                                   have q336 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q337 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                                   have q338 := Cash.L.log2Upper _ _ q138 (Cash.Proof.left1 _ _ _ _ _ q336 q337)
                                                   have q339 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                   have q340 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                   have q341 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q340 rfl
                                                   have q342 := Cash.Proof.mulL _ _ _ _ _ _ q339 q341 (@Cash.Proof.aj ℝ _ _ _)
                                                   have q343 := Cash.L.posScaleD _ _ _ 1 q335 q342 (Cash.L.packD _ _ q338)
                                                   have q344 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q343
                                                   have q345 := @Cash.Proof.hpos ℝ q4 (⟨8007518071943790106502144613, 0, 2083324999999⟩) rfl
                                                   have q346 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8007518071943790106502144613, 0, 2083324999999⟩) (⟨8007518071943790106502144613, 0, 2083324999999⟩)
                                                     (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                   have q347 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨8007518071943790106502144613, 0, 2083324999999⟩) (⟨0, 462096258195537955308, 83332⟩) q340 rfl
                                                   have q348 := Cash.Proof.mulL _ _ _ _ _ _ q346 q347 (@Cash.Proof.aj ℝ _ _ _)
                                                   let q349 := Cash.Proof.pre (Cash.L.Lg q98) 1 Cash.Proof.eps
                                                   have q350 := @Cash.Proof.aLeaf ℝ q4 q349 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   have q351 := @Cash.Proof.cLeaf ℝ q4 q349 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   let q352 := Cash.Proof.pre (Cash.L.Lg q94) 1 Cash.Proof.eps
                                                   let q353 := Cash.Proof.leaf ⟨1, 0, 0⟩ q352
                                                   have q354 := Cash.Proof.left1 _ _ _ _ _ q351 (@Cash.Proof.azr ℝ q4 q353)
                                                   have q355 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q98) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q94) q96 q350 q354
                                                   have q356 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16000, 0, 0⟩) (⟨16000, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q352) (@Eq.refl Bool true)
                                                   have q357 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨16000, 0, 0⟩) (⟨0, 32000, 0⟩) (@Cash.Proof.epsR ℝ q4 q349) (@Eq.refl Bool true)
                                                   let q358 := Cash.Proof.leaf ⟨16000, 0, 0⟩ q352
                                                   let q359 := Cash.Proof.leaf ⟨0, 32000, 0⟩ q349
                                                   have q360 := Cash.Proof.mulL _ _ _ _ _ _ q356 q357 (@Cash.Proof.aj ℝ q4 q358 q359)
                                                   have q361 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q355)) q360
                                                   let q362 := Cash.Proof.pre (Cash.L.Lg q55) 1 Cash.Proof.eps
                                                   have q363 := @Cash.Proof.aLeaf ℝ q4 q362 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   have q364 := @Cash.Proof.cLeaf ℝ q4 q362 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   let q365 := Cash.Proof.pre (Cash.L.Lg q51) 1 Cash.Proof.eps
                                                   let q366 := Cash.Proof.leaf ⟨1, 0, 0⟩ q365
                                                   have q367 := Cash.Proof.left1 _ _ _ _ _ q364 (@Cash.Proof.azr ℝ q4 q366)
                                                   have q368 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q55) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q51) q53 q363 q367
                                                   have q369 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨128, 0, 0⟩) (⟨128, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q365) (@Eq.refl Bool true)
                                                   have q370 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨128, 0, 0⟩) (⟨0, 256, 0⟩) (@Cash.Proof.epsR ℝ q4 q362) (@Eq.refl Bool true)
                                                   let q371 := Cash.Proof.leaf ⟨128, 0, 0⟩ q365
                                                   let q372 := Cash.Proof.leaf ⟨0, 256, 0⟩ q362
                                                   have q373 := Cash.Proof.mulL _ _ _ _ _ _ q369 q370 (@Cash.Proof.aj ℝ q4 q371 q372)
                                                   have q374 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q368)) q373
                                                   have q375 := Cash.Proof.hadd _ _ _ _ _ q361 q374 (@Cash.Proof.left0 ℝ _ q358 q359 _ _ _ (@Cash.Proof.right0 ℝ _ q371 q372 q358 _ _ (@Cash.Proof.aj ℝ _ q358 q371)
                                                     (@Cash.Proof.aj ℝ _ _ q372)) (@Cash.Proof.aj ℝ _ _ q359))
                                                   let q377 := Cash.Proof.pre (Cash.L.Lg q126) 1 Cash.Proof.eps
                                                   let q378 := Cash.Proof.leaf ⟨1, 0, 0⟩ q377
                                                   let q379 := Cash.Proof.pre (Cash.L.Lg q130) 1 Cash.Proof.eps
                                                   let q380 := Cash.Proof.node q378 (Cash.Proof.node q204 (Cash.Proof.leaf ⟨0, 1, 0⟩ q379))
                                                   let q381 := Cash.Proof.leaf ⟨1, 0, 0⟩ q379
                                                   let q382 := Cash.Proof.leaf ⟨1, 0, 0⟩ q201
                                                   have q383 := @Cash.Proof.cLeaf ℝ q4 q379 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q384 := Cash.Proof.both _ _ _ _ _ _ _ q202 q383 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q385 := Cash.Proof.left1 _ _ _ _ _ q384 (@Cash.Proof.azr ℝ q4 q378)
                                                   have q386 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q130) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q134)
                                                     (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q126) q128 (@Cash.Proof.ajs ℝ q4 q381 q382) q385
                                                   have q387 := @Cash.L.weaken ℝ _ q126 1 3 rfl (Cash.L.refute _ _ q211)
                                                   have q388 := fun (q376 : Cash.L.D q380 3) => Cash.L.orClash _ _ _ _ q386 q387 q376
                                                   have q389 := @Cash.L.unpackD ℝ q4 q380 Cash.Proof.Kind.eq (Cash.L.refute _ _ q388)
                                                   have q390 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨512000, 0, 0⟩) (⟨512000, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q377) (@Eq.refl Bool true)
                                                   have q391 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨512000, 0, 0⟩) (⟨0, 512000, 0⟩) (@Cash.Proof.epsR ℝ q4 q201) rfl
                                                   have q392 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨512000, 0, 0⟩) (⟨0, 512000, 0⟩) (@Cash.Proof.epsR ℝ q4 q379) rfl
                                                   have q393 := Cash.Proof.mulL _ _ _ _ _ _ q391 q392 (@Cash.Proof.aj ℝ _ _ _)
                                                   let q394 := Cash.Proof.leaf ⟨512000, 0, 0⟩ q377
                                                   let q395 := Cash.Proof.leaf ⟨0, 512000, 0⟩ q201
                                                   let q396 := Cash.Proof.leaf ⟨0, 512000, 0⟩ q379
                                                   have q397 := @Cash.Proof.aj ℝ q4 q394 (Cash.Proof.node q395 q396)
                                                   have q398 := Cash.Proof.heqMul _ _ _ q389 (Cash.Proof.mulL _ _ _ _ _ _ q390 q393 q397)
                                                   let q399 := Cash.Proof.node q358 q371
                                                   let q400 := Cash.Proof.node q396 q372
                                                   have q401 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q372 q396) (@Cash.Proof.aj ℝ q4 q395 q400)
                                                   let q402 := Cash.Proof.node q399 q394
                                                   let q403 := Cash.Proof.node q395 q400
                                                   have q404 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q399 q394) q401 (@Cash.Proof.aj ℝ q4 q402 q403)
                                                   have q405 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q402 q403) q359
                                                   have q406 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q375 q398 (Cash.Proof.left0 _ _ _ _ _ q404 q405)
                                                   have q409 := fun (q407 : Cash.L.D q187 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q137) q153 q155 q186 _ _ _ _ (@Cash.L.topD ℝ q4 q137)
                                                     (Cash.L.posScaleD _ _ _ 1 q156 q157 q158) q182 q407 rfl
                                                   have q410 := @Cash.L.unpackD ℝ q4 q187 Cash.Proof.Kind.ge (Cash.L.refute _ _ q409)
                                                   have q411 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2000000, 0, 0⟩) (⟨2000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q184) (@Eq.refl Bool true)
                                                   have q412 := Cash.Proof.mLeaf _ _ _ (⟨0, 40, 0⟩) (⟨2000000, 0, 0⟩) (⟨0, 80000000, 0⟩) q340 rfl
                                                   let q413 := Cash.Proof.leaf ⟨2000000, 0, 0⟩ q184
                                                   have q414 := @Cash.Proof.aj ℝ q4 q413 (Cash.Proof.leaf ⟨0, 80000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                   have q415 := Cash.Proof.hmul _ _ _ _ _ q410 (@Cash.Proof.hpos ℝ q4 (⟨2000000, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q411 q412 q414)
                                                   let q416 := Cash.Proof.pre (Cash.L.Lg q31) 1 Cash.Proof.eps
                                                   have q417 := @Cash.Proof.aLeaf ℝ q4 q416 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   have q418 := @Cash.Proof.cLeaf ℝ q4 q416 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   let q419 := Cash.Proof.pre (Cash.L.Lg q27) 1 Cash.Proof.eps
                                                   let q420 := Cash.Proof.leaf ⟨1, 0, 0⟩ q419
                                                   have q421 := Cash.Proof.left1 _ _ _ _ _ q418 (@Cash.Proof.azr ℝ q4 q420)
                                                   have q422 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q31) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q27) q29 q417 q421
                                                   have q423 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q419) (@Eq.refl Bool true)
                                                   have q424 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨8, 0, 0⟩) (⟨0, 16, 0⟩) (@Cash.Proof.epsR ℝ q4 q416) (@Eq.refl Bool true)
                                                   let q425 := Cash.Proof.leaf ⟨8, 0, 0⟩ q419
                                                   have q426 := @Cash.Proof.aj ℝ q4 q425 (Cash.Proof.leaf ⟨0, 16, 0⟩ q416)
                                                   have q427 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q422)) (Cash.Proof.mulL _ _ _ _ _ _ q423 q424 q426)
                                                   let q428 := Cash.Proof.pre (Cash.L.Lg q35) 1 Cash.Proof.eps
                                                   have q429 := @Cash.Proof.aLeaf ℝ q4 q428 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   have q430 := @Cash.Proof.cLeaf ℝ q4 q428 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   have q431 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q416)
                                                   have q432 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q35) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q31) q33 q429 (Cash.Proof.left1 _ _ _ _ _ q430 q431)
                                                   have q433 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q416) rfl
                                                   have q434 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨16, 0, 0⟩) (⟨0, 32, 0⟩) (@Cash.Proof.epsR ℝ q4 q428) (@Eq.refl Bool true)
                                                   let q435 := Cash.Proof.leaf ⟨0, 32, 0⟩ q428
                                                   have q436 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨16, 0, 0⟩ q416) q435
                                                   have q437 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q432)) (Cash.Proof.mulL _ _ _ _ _ _ q433 q434 q436)
                                                   have q438 := Cash.Proof.hadd _ _ _ _ _ q427 q437 (@Cash.Proof.right0 ℝ _ _ q435 _ q425 _ (@Cash.Proof.left1 ℝ _ q425 _ _ _ q425 (@Cash.Proof.cLeaf ℝ _ q416 _ _ (@Eq.refl Bool true))
                                                     (@Cash.Proof.azr ℝ _ q425)) (@Cash.Proof.aj ℝ _ q425 q435))
                                                   have q439 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ q415 q438 (@Cash.Proof.both ℝ _ q413 _ q425 q435 _ _ _ (@Cash.Proof.aj ℝ _ q413 q425) (@Cash.Proof.aj ℝ _ _ q435)
                                                     (@Cash.Proof.aj ℝ _ _ _))
                                                   let q440 := Cash.Proof.node q413 q425
                                                   have q441 := @Cash.Proof.aj ℝ q4 q395 (Cash.Proof.leaf ⟨0, 80000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                   let q442 := Cash.Proof.node q435 q372
                                                   have q443 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q372 q435) (@Cash.Proof.aj ℝ q4 q396 q442)
                                                   let q444 := Cash.Proof.node q395 (Cash.Proof.leaf ⟨0, 80000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                   let q445 := Cash.Proof.node q396 q442
                                                   have q446 := Cash.Proof.both _ _ _ _ _ _ _ q441 q443 (@Cash.Proof.aj ℝ q4 q444 q445)
                                                   let q447 := Cash.Proof.node q402 q440
                                                   let q448 := Cash.Proof.node q444 q445
                                                   have q449 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q402 q440) q446 (@Cash.Proof.aj ℝ q4 q447 q448)
                                                   have q450 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q447 q448) q359
                                                   have q451 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ q406 q439 (Cash.Proof.left0 _ _ _ _ _ q449 q450)
                                                   have q452 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨8007518071943790106502144613, 0, 2083324999999⟩ Cash.Proof.eps) q447
                                                   have q453 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 462096258195537955308, 83332⟩) (⟨0, 80000000, 0⟩)
                                                     (⟨0, 462096264862177955308, 83332⟩) rfl
                                                   have q454 := @Cash.Proof.aj ℝ q4 q395 (Cash.Proof.leaf ⟨0, 462096264862177955308, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                   let q455 := Cash.Proof.node q395 (Cash.Proof.leaf ⟨0, 462096264862177955308, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                   have q456 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q453 q454) (@Cash.Proof.aj ℝ q4 q455 q445)
                                                   let q457 := Cash.Proof.node (Cash.Proof.leaf ⟨8007518071943790106502144613, 0, 2083324999999⟩ Cash.Proof.eps) q447
                                                   let q458 := Cash.Proof.node q455 q445
                                                   have q459 := Cash.Proof.both _ _ _ _ _ _ _ q452 q456 (@Cash.Proof.aj ℝ q4 q457 q458)
                                                   have q460 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q457 q458) q359
                                                   have q461 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ q344 q345 q348) q451 (Cash.Proof.right0 _ _ _ _ _ q459 q460)
                                                   let q462 := Cash.Proof.pre (Cash.L.Lg q118) 1 Cash.Proof.eps
                                                   have q463 := @Cash.Proof.aLeaf ℝ q4 q462 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   have q464 := @Cash.Proof.cLeaf ℝ q4 q462 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   let q465 := Cash.Proof.pre (Cash.L.Lg q114) 1 Cash.Proof.eps
                                                   let q466 := Cash.Proof.leaf ⟨1, 0, 0⟩ q465
                                                   have q467 := Cash.Proof.left1 _ _ _ _ _ q464 (@Cash.Proof.azr ℝ q4 q466)
                                                   have q468 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q118) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q114) q116 q463 q467
                                                   have q469 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨128000, 0, 0⟩) (⟨128000, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q465) (@Eq.refl Bool true)
                                                   have q470 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨128000, 0, 0⟩) (⟨0, 256000, 0⟩) (@Cash.Proof.epsR ℝ q4 q462) (@Eq.refl Bool true)
                                                   let q471 := Cash.Proof.leaf ⟨128000, 0, 0⟩ q465
                                                   let q472 := Cash.Proof.leaf ⟨0, 256000, 0⟩ q462
                                                   have q473 := Cash.Proof.mulL _ _ _ _ _ _ q469 q470 (@Cash.Proof.aj ℝ q4 q471 q472)
                                                   have q474 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q468)) q473
                                                   let q476 := Cash.Proof.pre (Cash.L.Lg q71) 1 Cash.Proof.eps
                                                   let q477 := Cash.Proof.leaf ⟨1, 0, 0⟩ q476
                                                   let q478 := Cash.Proof.leaf ⟨0, 1, 0⟩ q248
                                                   let q479 := Cash.Proof.pre (Cash.L.Lg q75) 1 Cash.Proof.eps
                                                   let q480 := Cash.Proof.node q477 (Cash.Proof.node q478 (Cash.Proof.leaf ⟨0, 1, 0⟩ q479))
                                                   let q481 := Cash.Proof.leaf ⟨1, 0, 0⟩ q479
                                                   have q482 := @Cash.Proof.cLeaf ℝ q4 q479 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q483 := Cash.Proof.both _ _ _ _ _ _ _ q249 q482 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q484 := Cash.Proof.left1 _ _ _ _ _ q483 (@Cash.Proof.azr ℝ q4 q477)
                                                   have q485 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q75) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q80)
                                                     (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q71) q73 (@Cash.Proof.ajs ℝ q4 q481 q255) q484
                                                   have q486 := @Cash.L.weaken ℝ _ q71 1 3 rfl (Cash.L.refute _ _ q262)
                                                   have q487 := fun (q475 : Cash.L.D q480 3) => Cash.L.orClash _ _ _ _ q485 q486 q475
                                                   have q488 := @Cash.L.unpackD ℝ q4 q480 Cash.Proof.Kind.eq (Cash.L.refute _ _ q487)
                                                   have q489 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1024, 0, 0⟩) (⟨1024, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q476) (@Eq.refl Bool true)
                                                   have q490 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1024, 0, 0⟩) (⟨0, 1024, 0⟩) (@Cash.Proof.epsR ℝ q4 q248) rfl
                                                   have q491 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1024, 0, 0⟩) (⟨0, 1024, 0⟩) (@Cash.Proof.epsR ℝ q4 q479) rfl
                                                   have q492 := Cash.Proof.mulL _ _ _ _ _ _ q490 q491 (@Cash.Proof.aj ℝ _ _ _)
                                                   let q493 := Cash.Proof.leaf ⟨1024, 0, 0⟩ q476
                                                   let q494 := Cash.Proof.leaf ⟨0, 1024, 0⟩ q479
                                                   have q495 := @Cash.Proof.aj ℝ q4 q493 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1024, 0⟩ q248) q494)
                                                   have q496 := Cash.Proof.heqMul _ _ _ q488 (Cash.Proof.mulL _ _ _ _ _ _ q489 q492 q495)
                                                   have q497 := Cash.Proof.hadd _ _ _ _ _ q474 q496 (@Cash.Proof.both ℝ _ q471 q472 q493 _ _ _ _ (@Cash.Proof.aj ℝ _ q471 q493) (@Cash.Proof.ajs ℝ _ q472 _) (@Cash.Proof.aj ℝ _ _ _))
                                                   have q498 := @Cash.Proof.aLeaf ℝ q4 q377 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   have q499 := @Cash.Proof.cLeaf ℝ q4 q377 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   let q500 := Cash.Proof.pre (Cash.L.Lg q122) 1 Cash.Proof.eps
                                                   let q501 := Cash.Proof.leaf ⟨1, 0, 0⟩ q500
                                                   have q502 := Cash.Proof.left0 _ _ _ _ _ q499 (@Cash.Proof.azl ℝ q4 q501)
                                                   have q503 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q126) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q122) q124 q498 q502
                                                   have q504 := @Cash.Proof.cLeaf ℝ q4 q500 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q505 := Cash.Proof.both _ _ _ _ _ _ _ q499 q504 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q506 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q377) rfl
                                                   have q507 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q500) rfl
                                                   let q508 := Cash.Proof.leaf ⟨0, 1, 1⟩ q500
                                                   have q509 := Cash.Proof.mulL _ _ _ _ _ _ q506 q507 (@Cash.Proof.aj ℝ q4 q378 q508)
                                                   have q510 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) q509 (Cash.L.negD _ _ 4 q505 (Cash.L.packD _ _ q503))
                                                   have q511 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node q378 q508) Cash.Proof.Kind.eq q510
                                                   have q512 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 512000, 0⟩) (⟨0, 512000, 0⟩) (@Cash.Proof.epsR ℝ q4 q377) rfl
                                                   have q513 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 512000, 0⟩) (⟨256000, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q500) rfl
                                                   let q514 := Cash.Proof.leaf ⟨0, 512000, 0⟩ q377
                                                   let q515 := Cash.Proof.leaf ⟨256000, 0, 0⟩ q500
                                                   have q516 := Cash.Proof.mulL _ _ _ _ _ _ q512 q513 (@Cash.Proof.aj ℝ q4 q514 q515)
                                                   have q519 := fun (q517 : Cash.L.D q205 3) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q137)
                                                     (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q134) q200 q203 _ _ 4 _ (@Cash.L.topD ℝ q4 q137) (@Cash.L.topD ℝ q4 q134) q199 q517 rfl
                                                   have q520 := @Cash.L.unpackD ℝ q4 q205 Cash.Proof.Kind.eq (Cash.L.refute _ _ q519)
                                                   have q521 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2000000, 0⟩) (⟨0, 2000000, 0⟩) (@Cash.Proof.epsR ℝ q4 q184) rfl
                                                   have q522 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2000000, 0⟩) (⟨2000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q201) rfl
                                                   let q523 := Cash.Proof.leaf ⟨0, 2000000, 0⟩ q184
                                                   let q524 := Cash.Proof.leaf ⟨2000000, 0, 0⟩ q201
                                                   have q525 := Cash.Proof.mulL _ _ _ _ _ _ q521 q522 (@Cash.Proof.aj ℝ q4 q523 q524)
                                                   have q526 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q511 q516) (Cash.Proof.heqMul _ _ _ q520 q525) (@Cash.Proof.both ℝ _ q514 q515 q523 q524 _ _ _ (@Cash.Proof.aj ℝ _ q514 q523)
                                                     (@Cash.Proof.aj ℝ _ q515 q524) (@Cash.Proof.aj ℝ _ _ _))
                                                   have q527 := @Cash.Proof.hpos ℝ q4 (⟨50000000, 0, 34657358⟩) rfl
                                                   have q528 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                                   have q529 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                   have q530 := Cash.L.log2Lower _ _ q138 (Cash.Proof.left0 _ _ _ _ _ q528 q529)
                                                   have q531 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q532 := Cash.Proof.both _ _ _ _ _ _ _ q528 q531 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q533 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                   have q534 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q340 rfl
                                                   have q535 := Cash.Proof.mulL _ _ _ _ _ _ q533 q534 (@Cash.Proof.aj ℝ _ _ _)
                                                   have q536 := Cash.L.posScaleD _ _ _ 2 q527 q535 (Cash.L.negD _ _ 1 q532 (Cash.L.packD _ _ q530))
                                                   have q537 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                                   have q538 := Cash.Proof.both _ _ _ _ _ _ _ q176 q537 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q539 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q538 q536)
                                                   have q540 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨8007518071943790106502144613, 0, 2083324999999⟩) (⟨0, 8007518071943790106502144613, 2083324999999⟩)
                                                     (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                   have q541 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨8007518071943790106502144613, 0, 2083324999999⟩) (⟨462096264862177761814, 0, 83332⟩) q340 rfl
                                                   have q542 := Cash.Proof.mulL _ _ _ _ _ _ q540 q541 (@Cash.Proof.aj ℝ _ _ _)
                                                   have q543 := @Cash.Proof.aLeaf ℝ q4 q419 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   have q544 := @Cash.Proof.cLeaf ℝ q4 q419 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   let q545 := Cash.Proof.pre (Cash.L.Lg q23) 1 Cash.Proof.eps
                                                   let q546 := Cash.Proof.leaf ⟨1, 0, 0⟩ q545
                                                   have q547 := Cash.Proof.left0 _ _ _ _ _ q544 (@Cash.Proof.azl ℝ q4 q546)
                                                   have q548 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q27) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q23) q25 q543 q547
                                                   have q549 := @Cash.Proof.cLeaf ℝ q4 q545 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q550 := Cash.Proof.both _ _ _ _ _ _ _ q544 q549 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q551 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q419) rfl
                                                   have q552 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q545) rfl
                                                   let q553 := Cash.Proof.leaf ⟨0, 1, 1⟩ q545
                                                   have q554 := Cash.Proof.mulL _ _ _ _ _ _ q551 q552 (@Cash.Proof.aj ℝ q4 q420 q553)
                                                   have q555 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) q554 (Cash.L.negD _ _ 4 q550 (Cash.L.packD _ _ q548))
                                                   have q556 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node q420 q553) Cash.Proof.Kind.eq q555
                                                   have q557 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@Cash.Proof.epsR ℝ q4 q419) rfl
                                                   have q558 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 8, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q545) rfl
                                                   let q559 := Cash.Proof.leaf ⟨0, 8, 0⟩ q419
                                                   let q560 := Cash.Proof.leaf ⟨4, 0, 0⟩ q545
                                                   have q561 := Cash.Proof.mulL _ _ _ _ _ _ q557 q558 (@Cash.Proof.aj ℝ q4 q559 q560)
                                                   have q562 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q539 q345 q542) (Cash.Proof.heqMul _ _ _ q556 q561) (@Cash.Proof.both ℝ _ _ _ q559 q560 _ _ _
                                                     (@Cash.Proof.aj ℝ _ _ q559) (@Cash.Proof.aj ℝ _ _ q560) (@Cash.Proof.aj ℝ _ _ _))
                                                   let q563 := Cash.Proof.node q523 q559
                                                   have q564 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q523 q559) (@Cash.Proof.aj ℝ q4 q514 q563)
                                                   let q565 := Cash.Proof.node q514 q563
                                                   have q566 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 8007518071943790106502144613, 2083324999999⟩ Cash.Proof.eps) q565
                                                   let q567 := Cash.Proof.node q515 q524
                                                   let q568 := Cash.Proof.node (Cash.Proof.leaf ⟨462096264862177761814, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q560
                                                   have q569 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 8007518071943790106502144613, 2083324999999⟩ Cash.Proof.eps) q565) (Cash.Proof.node q567 q568)
                                                   have q570 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q564 q566) (@Cash.Proof.aj ℝ q4 q567 q568) q569
                                                   have q571 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q526 q562 q570
                                                   have q572 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q497 q571 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _)
                                                     (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                                   let q573 := Cash.Proof.pre (Cash.L.Lg q110) 1 Cash.Proof.eps
                                                   have q574 := @Cash.Proof.aLeaf ℝ q4 q573 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   have q575 := @Cash.Proof.cLeaf ℝ q4 q573 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   let q576 := Cash.Proof.pre (Cash.L.Lg q106) 1 Cash.Proof.eps
                                                   let q577 := Cash.Proof.leaf ⟨1, 0, 0⟩ q576
                                                   have q578 := Cash.Proof.left1 _ _ _ _ _ q575 (@Cash.Proof.azr ℝ q4 q577)
                                                   have q579 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q110) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q106) q108 q574 q578
                                                   have q580 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨64000, 0, 0⟩) (⟨64000, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q576) (@Eq.refl Bool true)
                                                   have q581 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨64000, 0, 0⟩) (⟨0, 128000, 0⟩) (@Cash.Proof.epsR ℝ q4 q573) (@Eq.refl Bool true)
                                                   let q582 := Cash.Proof.leaf ⟨64000, 0, 0⟩ q576
                                                   let q583 := Cash.Proof.leaf ⟨0, 128000, 0⟩ q573
                                                   have q584 := Cash.Proof.mulL _ _ _ _ _ _ q580 q581 (@Cash.Proof.aj ℝ q4 q582 q583)
                                                   have q585 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q579)) q584
                                                   have q586 := @Cash.Proof.aLeaf ℝ q4 q201 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   have q587 := @Cash.Proof.cLeaf ℝ q4 q201 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   have q588 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q201) q381 (Cash.Proof.leaf ⟨2, 0, 0⟩ q201) Cash.Proof.z q381 q587 (@Cash.Proof.azl ℝ q4 q381)
                                                   have q589 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q134) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q130) q132 q586 q588
                                                   have q590 := @Cash.Proof.cLeaf ℝ q4 q379 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q591 := Cash.Proof.both _ _ _ _ _ _ _ q587 q590 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q592 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q201) rfl
                                                   have q593 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q379) rfl
                                                   have q594 := Cash.Proof.mulL _ _ _ _ _ _ q592 q593 (@Cash.Proof.aj ℝ _ q382 _)
                                                   have q595 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) q594 (Cash.L.negD _ _ 4 q591 (Cash.L.packD _ _ q589))
                                                   have q596 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node q382 (Cash.Proof.leaf ⟨0, 1, 1⟩ q379)) Cash.Proof.Kind.eq q595
                                                   have q597 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1024000, 0⟩) (⟨0, 1024000, 0⟩) (@Cash.Proof.epsR ℝ q4 q201) rfl
                                                   have q598 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1024000, 0⟩) (⟨512000, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q379) rfl
                                                   have q599 := Cash.Proof.mulL _ _ _ _ _ _ q597 q598 (@Cash.Proof.aj ℝ _ _ _)
                                                   let q601 := Cash.Proof.pre (Cash.L.Lg q47) 1 Cash.Proof.eps
                                                   let q602 := Cash.Proof.node (Cash.Proof.node q366 (Cash.Proof.leaf ⟨0, 1, 0⟩ q601)) q255
                                                   have q603 := @Cash.Proof.cLeaf ℝ q4 q365 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   let q604 := Cash.Proof.leaf ⟨1, 0, 0⟩ q601
                                                   have q605 := Cash.Proof.left0 _ _ _ _ _ q603 (@Cash.Proof.azl ℝ q4 q604)
                                                   have q606 := Cash.Proof.both _ _ _ _ _ _ _ q605 q249 (@Cash.Proof.azr ℝ q4 q604)
                                                   have q607 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q51) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q80)
                                                     (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q47) q49 (@Cash.Proof.aj ℝ q4 q366 q255) q606
                                                   have q608 := @Cash.L.weaken ℝ _ q47 1 3 rfl (Cash.L.refute _ _ q274)
                                                   have q609 := @Cash.Proof.cLeaf ℝ q4 q365 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q610 := @Cash.Proof.cLeaf ℝ q4 q601 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q611 := @Cash.Proof.both ℝ _ q366 (Cash.Proof.leaf ⟨0, 1, 0⟩ q601) (Cash.Proof.leaf ⟨0, 1, 0⟩ q365) q604 Cash.Proof.z Cash.Proof.z Cash.Proof.z q609 q610
                                                     (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q612 := Cash.Proof.both _ _ _ _ _ _ _ q611 q252 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q614 := fun (q600 : Cash.L.D q602 3) => Cash.L.orClash _ _ _ _ q607 q608 (Cash.L.negD _ _ _ q612 q600)
                                                   have q615 := @Cash.L.unpackD ℝ q4 q602 Cash.Proof.Kind.eq (Cash.L.refute _ _ q614)
                                                   have q616 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 128, 0⟩) (⟨0, 128, 0⟩) (@Cash.Proof.epsR ℝ q4 q248) rfl
                                                   have q617 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 128, 0⟩) (⟨0, 128, 0⟩) (@Cash.Proof.epsR ℝ q4 q365) rfl
                                                   have q618 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 128, 0⟩) (⟨128, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q601) rfl
                                                   let q619 := Cash.Proof.leaf ⟨0, 128, 0⟩ q365
                                                   let q620 := Cash.Proof.leaf ⟨128, 0, 0⟩ q601
                                                   have q621 := Cash.Proof.mulL _ _ _ _ _ _ q617 q618 (@Cash.Proof.aj ℝ q4 q619 q620)
                                                   let q622 := Cash.Proof.leaf ⟨0, 128, 0⟩ q248
                                                   have q623 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q619 q620) q622
                                                   have q624 := Cash.Proof.heqMul _ _ _ q615 (Cash.Proof.mulL _ _ _ _ _ _ q621 q616 q623)
                                                   let q625 := Cash.Proof.leaf ⟨512000, 0, 0⟩ q379
                                                   let q626 := Cash.Proof.leaf ⟨0, 1024000, 0⟩ q201
                                                   let q627 := Cash.Proof.node q625 q620
                                                   have q628 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q625 q620) (@Cash.Proof.aj ℝ q4 q626 q627)
                                                   let q629 := Cash.Proof.node q626 q627
                                                   have q630 := Cash.Proof.right1 _ _ _ _ _ q628 (@Cash.Proof.aj ℝ q4 q619 q629)
                                                   have q631 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q619 q629) q622
                                                   have q632 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q596 q599) q624 (Cash.Proof.right0 _ _ _ _ _ q630 q631)
                                                   let q633 := Cash.Proof.node q582 q627
                                                   have q634 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q582 q627) (@Cash.Proof.aj ℝ q4 q626 q633)
                                                   let q635 := Cash.Proof.node q626 q633
                                                   have q636 := Cash.Proof.right1 _ _ _ _ _ q634 (@Cash.Proof.aj ℝ q4 q619 q635)
                                                   have q637 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q619 q635) (Cash.Proof.node q583 q622)
                                                   have q638 := Cash.Proof.both _ _ _ _ _ _ _ q636 (@Cash.Proof.aj ℝ q4 q583 q622) q637
                                                   have q639 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q585 q632 q638
                                                   let q641 := Cash.Proof.leaf ⟨1, 0, 0⟩ q428
                                                   let q642 := Cash.Proof.pre (Cash.L.Lg q39) 1 Cash.Proof.eps
                                                   let q643 := Cash.Proof.node q641 (Cash.Proof.node q478 (Cash.Proof.leaf ⟨0, 1, 0⟩ q642))
                                                   let q644 := Cash.Proof.leaf ⟨1, 0, 0⟩ q642
                                                   have q645 := @Cash.Proof.cLeaf ℝ q4 q642 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q646 := Cash.Proof.both _ _ _ _ _ _ _ q249 q645 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q647 := Cash.Proof.left1 _ _ _ _ _ q646 (@Cash.Proof.azr ℝ q4 q641)
                                                   have q648 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q39) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q80)
                                                     (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q35) q37 (@Cash.Proof.ajs ℝ q4 q644 q255) q647
                                                   have q649 := @Cash.L.weaken ℝ _ q35 1 3 rfl (Cash.L.refute _ _ q280)
                                                   have q650 := fun (q640 : Cash.L.D q643 3) => Cash.L.orClash _ _ _ _ q648 q649 q640
                                                   have q651 := @Cash.L.unpackD ℝ q4 q643 Cash.Proof.Kind.eq (Cash.L.refute _ _ q650)
                                                   have q652 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q428) rfl
                                                   have q653 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) (@Cash.Proof.epsR ℝ q4 q248) rfl
                                                   have q654 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) (@Cash.Proof.epsR ℝ q4 q642) rfl
                                                   have q655 := Cash.Proof.mulL _ _ _ _ _ _ q653 q654 (@Cash.Proof.aj ℝ _ _ _)
                                                   let q656 := Cash.Proof.leaf ⟨32, 0, 0⟩ q428
                                                   let q657 := Cash.Proof.leaf ⟨0, 32, 0⟩ q642
                                                   have q658 := @Cash.Proof.aj ℝ q4 q656 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 32, 0⟩ q248) q657)
                                                   have q659 := Cash.Proof.heqMul _ _ _ q651 (Cash.Proof.mulL _ _ _ _ _ _ q652 q655 q658)
                                                   let q661 := Cash.Proof.leaf ⟨1, 0, 0⟩ q362
                                                   let q662 := Cash.Proof.pre (Cash.L.Lg q59) 1 Cash.Proof.eps
                                                   let q663 := Cash.Proof.node q661 (Cash.Proof.node q478 (Cash.Proof.leaf ⟨0, 1, 0⟩ q662))
                                                   let q664 := Cash.Proof.leaf ⟨1, 0, 0⟩ q662
                                                   have q665 := @Cash.Proof.cLeaf ℝ q4 q662 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q666 := Cash.Proof.both _ _ _ _ _ _ _ q249 q665 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q667 := Cash.Proof.left1 _ _ _ _ _ q666 (@Cash.Proof.azr ℝ q4 q661)
                                                   have q668 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q59) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q80)
                                                     (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q55) q57 (@Cash.Proof.ajs ℝ q4 q664 q255) q667
                                                   have q669 := @Cash.L.weaken ℝ _ q55 1 3 rfl (Cash.L.refute _ _ q270)
                                                   have q670 := fun (q660 : Cash.L.D q663 3) => Cash.L.orClash _ _ _ _ q668 q669 q660
                                                   have q671 := @Cash.L.unpackD ℝ q4 q663 Cash.Proof.Kind.eq (Cash.L.refute _ _ q670)
                                                   have q672 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨256, 0, 0⟩) (⟨256, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q362) rfl
                                                   have q673 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨256, 0, 0⟩) (⟨0, 256, 0⟩) (@Cash.Proof.epsR ℝ q4 q248) rfl
                                                   have q674 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨256, 0, 0⟩) (⟨0, 256, 0⟩) (@Cash.Proof.epsR ℝ q4 q662) rfl
                                                   have q675 := Cash.Proof.mulL _ _ _ _ _ _ q673 q674 (@Cash.Proof.aj ℝ _ _ _)
                                                   let q676 := Cash.Proof.leaf ⟨256, 0, 0⟩ q362
                                                   let q677 := Cash.Proof.leaf ⟨0, 256, 0⟩ q662
                                                   have q678 := @Cash.Proof.aj ℝ q4 q676 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 256, 0⟩ q248) q677)
                                                   have q679 := Cash.Proof.heqMul _ _ _ q671 (Cash.Proof.mulL _ _ _ _ _ _ q672 q675 q678)
                                                   have q680 := @Cash.Proof.aLeaf ℝ q4 q248 (⟨0, 32, 0⟩) (⟨0, 256, 0⟩) (⟨0, 288, 0⟩) rfl
                                                   let q681 := Cash.Proof.leaf ⟨0, 288, 0⟩ q248
                                                   let q682 := Cash.Proof.node q657 q677
                                                   have q683 := Cash.Proof.both _ _ _ _ _ _ _ q680 (@Cash.Proof.aj ℝ q4 q657 q677) (@Cash.Proof.aj ℝ q4 q681 q682)
                                                   let q684 := Cash.Proof.node q656 q676
                                                   have q685 := @Cash.Proof.aj ℝ q4 q684 (Cash.Proof.node q681 q682)
                                                   have q686 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q656 q676) q683 q685
                                                   let q688 := Cash.Proof.pre (Cash.L.Lg q63) 1 Cash.Proof.eps
                                                   let q689 := Cash.Proof.leaf ⟨1, 0, 0⟩ q688
                                                   let q690 := Cash.Proof.pre (Cash.L.Lg q67) 1 Cash.Proof.eps
                                                   let q691 := Cash.Proof.node q689 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q690) q478)
                                                   let q692 := Cash.Proof.leaf ⟨1, 0, 0⟩ q690
                                                   have q693 := @Cash.Proof.cLeaf ℝ q4 q690 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q694 := Cash.Proof.both _ _ _ _ _ _ _ q693 q249 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q695 := Cash.Proof.left1 _ _ _ _ _ q694 (@Cash.Proof.azr ℝ q4 q689)
                                                   have q696 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q67) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q80)
                                                     (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q63) q65 (@Cash.Proof.aj ℝ q4 q692 q255) q695
                                                   have q697 := @Cash.L.weaken ℝ _ q63 1 3 rfl (Cash.L.refute _ _ q266)
                                                   have q698 := fun (q687 : Cash.L.D q691 3) => Cash.L.orClash _ _ _ _ q696 q697 q687
                                                   have q699 := @Cash.L.unpackD ℝ q4 q691 Cash.Proof.Kind.eq (Cash.L.refute _ _ q698)
                                                   have q700 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨512, 0, 0⟩) (⟨512, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q688) (@Eq.refl Bool true)
                                                   have q701 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨512, 0, 0⟩) (⟨0, 512, 0⟩) (@Cash.Proof.epsR ℝ q4 q690) rfl
                                                   have q702 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨512, 0, 0⟩) (⟨0, 512, 0⟩) (@Cash.Proof.epsR ℝ q4 q248) rfl
                                                   have q703 := Cash.Proof.mulL _ _ _ _ _ _ q701 q702 (@Cash.Proof.aj ℝ _ _ _)
                                                   let q704 := Cash.Proof.leaf ⟨512, 0, 0⟩ q688
                                                   let q705 := Cash.Proof.leaf ⟨0, 512, 0⟩ q690
                                                   have q706 := @Cash.Proof.aj ℝ q4 q704 (Cash.Proof.node q705 (Cash.Proof.leaf ⟨0, 512, 0⟩ q248))
                                                   have q707 := Cash.Proof.heqMul _ _ _ q699 (Cash.Proof.mulL _ _ _ _ _ _ q700 q703 q706)
                                                   have q708 := @Cash.Proof.aLeaf ℝ q4 q248 (⟨0, 288, 0⟩) (⟨0, 512, 0⟩) (⟨0, 800, 0⟩) rfl
                                                   let q709 := Cash.Proof.leaf ⟨0, 800, 0⟩ q248
                                                   have q710 := Cash.Proof.right1 _ _ _ _ _ q708 (@Cash.Proof.aj ℝ q4 q705 q709)
                                                   let q711 := Cash.Proof.node q705 q709
                                                   have q712 := Cash.Proof.left0 _ _ _ _ _ q710 (@Cash.Proof.aj ℝ q4 q711 q682)
                                                   let q713 := Cash.Proof.node q684 q704
                                                   have q714 := @Cash.Proof.aj ℝ q4 q713 (Cash.Proof.node q711 q682)
                                                   have q715 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q684 q704) q712 q714
                                                   have q716 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ (Cash.Proof.hadd _ _ _ _ _ q659 q679 q686) q707 q715
                                                   let q717 := Cash.Proof.node q633 q713
                                                   have q718 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q633 q713) (@Cash.Proof.aj ℝ q4 q626 q717)
                                                   let q719 := Cash.Proof.node q626 q717
                                                   have q720 := Cash.Proof.left1 _ _ _ _ _ q718 (@Cash.Proof.aj ℝ q4 q619 q719)
                                                   have q721 := @Cash.Proof.aLeaf ℝ q4 q248 (⟨0, 128, 0⟩) (⟨0, 800, 0⟩) (⟨0, 928, 0⟩) rfl
                                                   let q722 := Cash.Proof.node q705 q583
                                                   let q723 := Cash.Proof.leaf ⟨0, 928, 0⟩ q248
                                                   have q724 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q583 q705) q721 (@Cash.Proof.aj ℝ q4 q722 q723)
                                                   let q725 := Cash.Proof.node q722 q723
                                                   have q726 := Cash.Proof.right0 _ _ _ _ _ q724 (@Cash.Proof.aj ℝ q4 q725 q682)
                                                   have q727 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q619 q719) (Cash.Proof.node q725 q682)
                                                   have q728 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q639 q716 (Cash.Proof.both _ _ _ _ _ _ _ q720 q726 q727)
                                                   have q729 := @Cash.Proof.aLeaf ℝ q4 q201 (⟨2000000, 0, 0⟩) (⟨0, 1024000, 0⟩) (⟨976000, 0, 0⟩) rfl
                                                   let q730 := Cash.Proof.leaf ⟨976000, 0, 0⟩ q201
                                                   have q731 := Cash.Proof.left1 _ _ _ _ _ q729 (@Cash.Proof.aj ℝ q4 q515 q730)
                                                   let q732 := Cash.Proof.node q515 q730
                                                   have q733 := Cash.Proof.left0 _ _ _ _ _ q731 (@Cash.Proof.aj ℝ q4 q732 q568)
                                                   let q734 := Cash.Proof.node q471 q493
                                                   let q735 := Cash.Proof.node q732 q568
                                                   have q736 := Cash.Proof.left1 _ _ _ _ _ q733 (@Cash.Proof.aj ℝ q4 q734 q735)
                                                   let q737 := Cash.Proof.node q734 q735
                                                   have q738 := Cash.Proof.right0 _ _ _ _ _ q736 (@Cash.Proof.aj ℝ q4 q737 q717)
                                                   let q739 := Cash.Proof.node q619 q514
                                                   have q740 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q514 q619) (@Cash.Proof.aj ℝ q4 q739 q563)
                                                   let q741 := Cash.Proof.node q739 q563
                                                   have q742 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 8007518071943790106502144613, 2083324999999⟩ Cash.Proof.eps) q741
                                                   have q743 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 8007518071943790106502144613, 2083324999999⟩ Cash.Proof.eps) q741) (Cash.Proof.node q737 q717)
                                                   have q744 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q740 q742) q738 q743
                                                   have q745 := @Cash.Proof.aLeaf ℝ q4 q248 (⟨0, 1024, 0⟩) (⟨0, 928, 0⟩) (⟨0, 1952, 0⟩) rfl
                                                   let q746 := Cash.Proof.leaf ⟨0, 1952, 0⟩ q248
                                                   have q747 := Cash.Proof.left0 _ _ _ _ _ q745 (@Cash.Proof.aj ℝ q4 q746 q494)
                                                   let q748 := Cash.Proof.node q746 q494
                                                   have q749 := Cash.Proof.right1 _ _ _ _ _ q747 (@Cash.Proof.aj ℝ q4 q722 q748)
                                                   let q750 := Cash.Proof.node q472 q677
                                                   have q751 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q472 q677) (@Cash.Proof.aj ℝ q4 q657 q750)
                                                   let q752 := Cash.Proof.node q657 q750
                                                   have q753 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q722 q748) q752
                                                   have q754 := Cash.Proof.both _ _ _ _ _ _ _ q744 (Cash.Proof.both _ _ _ _ _ _ _ q749 q751 q753) (@Cash.Proof.aj ℝ _ _ _)
                                                   have q755 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q572 q728 q754
                                                   have q756 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨8007518071943790106502144613, 0, 2083324999999⟩) (⟨0, 8007518071943790106502144613, 2083324999999⟩) rfl
                                                   have q757 := @Cash.Proof.cLeaf ℝ q4 q365 (⟨128, 0, 0⟩) (⟨0, 128, 0⟩) rfl
                                                   have q758 := @Cash.Proof.left1 ℝ _ q358 q371 q619 Cash.Proof.z q358 q757 (@Cash.Proof.azr ℝ q4 q358)
                                                   have q759 := @Cash.Proof.cLeaf ℝ q4 q377 (⟨512000, 0, 0⟩) (⟨0, 512000, 0⟩) rfl
                                                   have q760 := @Cash.Proof.both ℝ _ q399 q394 q619 q514 q358 Cash.Proof.z q358 q758 q759 (@Cash.Proof.azr ℝ q4 q358)
                                                   have q761 := @Cash.Proof.cLeaf ℝ q4 q184 (⟨2000000, 0, 0⟩) (⟨0, 2000000, 0⟩) rfl
                                                   have q762 := @Cash.Proof.cLeaf ℝ q4 q419 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
                                                   have q763 := @Cash.Proof.both ℝ _ q413 q425 q523 q559 Cash.Proof.z Cash.Proof.z Cash.Proof.z q761 q762 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q764 := @Cash.Proof.both ℝ _ q402 q440 q739 q563 q358 Cash.Proof.z q358 q760 q763 (@Cash.Proof.azr ℝ q4 q358)
                                                   have q765 := Cash.Proof.both _ _ _ _ _ _ _ q756 q764 (@Cash.Proof.azl ℝ q4 q358)
                                                   have q766 := @Cash.Proof.aLeaf ℝ q4 q201 (⟨0, 512000, 0⟩) (⟨976000, 0, 0⟩) (⟨464000, 0, 0⟩) rfl
                                                   let q767 := Cash.Proof.leaf ⟨464000, 0, 0⟩ q201
                                                   have q768 := Cash.Proof.right1 _ _ _ _ _ q766 (@Cash.Proof.aj ℝ q4 q515 q767)
                                                   have q769 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 462096264862177955308, 83332⟩)
                                                     (⟨462096264862177761814, 0, 83332⟩) (⟨0, 193494, 83332⟩) rfl
                                                   have q770 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 193494, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q560
                                                   let q771 := Cash.Proof.node q515 q767
                                                   let q772 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 193494, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q560
                                                   have q773 := Cash.Proof.both _ _ _ _ _ _ _ q768 (Cash.Proof.right0 _ _ _ _ _ q769 q770) (@Cash.Proof.aj ℝ q4 q771 q772)
                                                   have q774 := @Cash.Proof.aj ℝ q4 q734 (Cash.Proof.node q771 q772)
                                                   have q775 := @Cash.Proof.cLeaf ℝ q4 q428 (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                                                   have q776 := @Cash.Proof.cLeaf ℝ q4 q362 (⟨0, 256, 0⟩) (⟨256, 0, 0⟩) rfl
                                                   have q777 := @Cash.Proof.both ℝ _ q435 q372 q656 q676 Cash.Proof.z Cash.Proof.z Cash.Proof.z q775 q776 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q778 := @Cash.Proof.right0 ℝ _ q684 q704 q442 Cash.Proof.z q704 q777 (@Cash.Proof.azl ℝ q4 q704)
                                                   have q779 := @Cash.Proof.cLeaf ℝ q4 q379 (⟨0, 512000, 0⟩) (⟨512000, 0, 0⟩) rfl
                                                   have q780 := @Cash.Proof.right0 ℝ _ q625 q620 q396 Cash.Proof.z q620 q779 (@Cash.Proof.azl ℝ q4 q620)
                                                   have q781 := @Cash.Proof.right1 ℝ _ q582 q627 q396 q620 (Cash.Proof.node q582 q620) q780 (@Cash.Proof.aj ℝ q4 q582 q620)
                                                   have q782 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q582 q620) q704
                                                   have q783 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q773 q774) (Cash.Proof.both _ _ _ _ _ _ _ q781 q778 q782) (@Cash.Proof.aj ℝ _ _ _)
                                                   have q784 := Cash.Proof.both _ _ _ _ _ _ _ q765 q783 (@Cash.Proof.aj ℝ _ q358 _)
                                                   let q785 := Cash.Proof.node q359 q494
                                                   have q786 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q359 q494) (@Cash.Proof.aj ℝ q4 q746 q785)
                                                   let q787 := Cash.Proof.node q746 q785
                                                   have q788 := Cash.Proof.right1 _ _ _ _ _ q786 (@Cash.Proof.aj ℝ q4 q722 q787)
                                                   have q789 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q722 q787) q752
                                                   have q790 := Cash.Proof.both _ _ _ _ _ _ _ q784 (Cash.Proof.right0 _ _ _ _ _ q788 q789) (@Cash.Proof.aj ℝ _ _ _)
                                                   have q791 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q461 q755 q790
                                                   have q792 := @Cash.Proof.aLeaf ℝ q4 q476 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   have q793 := @Cash.Proof.cLeaf ℝ q4 q476 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   have q794 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q476) q692 (Cash.Proof.leaf ⟨2, 0, 0⟩ q476) Cash.Proof.z q692 q793 (@Cash.Proof.azl ℝ q4 q692)
                                                   have q795 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q71) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q67) q69 q792 q794
                                                   have q796 := @Cash.Proof.cLeaf ℝ q4 q690 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q797 := Cash.Proof.both _ _ _ _ _ _ _ q793 q796 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q798 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q476) rfl
                                                   have q799 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q690) rfl
                                                   let q800 := Cash.Proof.leaf ⟨0, 1, 1⟩ q690
                                                   have q801 := Cash.Proof.mulL _ _ _ _ _ _ q798 q799 (@Cash.Proof.aj ℝ q4 q477 q800)
                                                   have q802 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) q801 (Cash.L.negD _ _ 4 q797 (Cash.L.packD _ _ q795))
                                                   have q803 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node q477 q800) Cash.Proof.Kind.eq q802
                                                   have q804 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1024, 0⟩) (⟨0, 1024, 0⟩) (@Cash.Proof.epsR ℝ q4 q476) rfl
                                                   have q805 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1024, 0⟩) (⟨512, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q690) rfl
                                                   let q806 := Cash.Proof.leaf ⟨0, 1024, 0⟩ q476
                                                   let q807 := Cash.Proof.leaf ⟨512, 0, 0⟩ q690
                                                   have q808 := Cash.Proof.mulL _ _ _ _ _ _ q804 q805 (@Cash.Proof.aj ℝ q4 q806 q807)
                                                   have q809 := @Cash.Proof.aLeaf ℝ q4 q545 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   have q810 := @Cash.Proof.cLeaf ℝ q4 q545 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   let q811 := Cash.Proof.pre (Cash.L.Lg q19) 1 Cash.Proof.eps
                                                   let q812 := Cash.Proof.leaf ⟨1, 0, 0⟩ q811
                                                   have q813 := Cash.Proof.left0 _ _ _ _ _ q810 (@Cash.Proof.azl ℝ q4 q812)
                                                   have q814 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q23) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q19) q21 q809 q813
                                                   have q815 := @Cash.Proof.cLeaf ℝ q4 q811 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q816 := Cash.Proof.both _ _ _ _ _ _ _ q810 q815 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q817 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q545) rfl
                                                   have q818 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q811) rfl
                                                   have q819 := Cash.Proof.mulL _ _ _ _ _ _ q817 q818 (@Cash.Proof.aj ℝ _ q546 _)
                                                   have q820 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) q819 (Cash.L.negD _ _ 4 q816 (Cash.L.packD _ _ q814))
                                                   have q821 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node q546 (Cash.Proof.leaf ⟨0, 1, 1⟩ q811)) Cash.Proof.Kind.eq q820
                                                   have q822 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q4 q545) rfl
                                                   have q823 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 4, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q811) rfl
                                                   have q824 := Cash.Proof.mulL _ _ _ _ _ _ q822 q823 (@Cash.Proof.aj ℝ _ _ _)
                                                   have q825 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q803 q808) (Cash.Proof.heqMul _ _ _ q821 q824) (@Cash.Proof.both ℝ _ q806 q807 _ _ _ _ _ (@Cash.Proof.aj ℝ _ q806 _)
                                                     (@Cash.Proof.aj ℝ _ q807 _) (@Cash.Proof.aj ℝ _ _ _))
                                                   let q827 := Cash.Proof.node (Cash.Proof.node q466 q382) (Cash.Proof.leaf ⟨0, 1, 0⟩ q573)
                                                   have q828 := @Cash.Proof.cLeaf ℝ q4 q465 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q829 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q465) q204 q466 q382 Cash.Proof.z Cash.Proof.z Cash.Proof.z q828 q202 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q830 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q573)
                                                   have q831 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q114) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q134)
                                                     (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q110) q112 (@Cash.Proof.aj ℝ q4 q466 q382) (Cash.Proof.left0 _ _ _ _ _ q829 q830)
                                                   have q832 := @Cash.L.weaken ℝ _ q110 1 3 rfl (Cash.L.refute _ _ q219)
                                                   have q833 := @Cash.Proof.cLeaf ℝ q4 q573 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q834 := @Cash.Proof.cLeaf ℝ q4 q465 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q835 := @Cash.Proof.cLeaf ℝ q4 q201 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q836 := @Cash.Proof.both ℝ _ q466 q382 (Cash.Proof.leaf ⟨0, 1, 0⟩ q465) q204 Cash.Proof.z Cash.Proof.z Cash.Proof.z q834 q835 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q837 := Cash.Proof.both _ _ _ _ _ _ _ q836 q833 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q839 := fun (q826 : Cash.L.D q827 3) => Cash.L.orClash _ _ _ _ q831 q832 (Cash.L.negD _ _ _ q837 q826)
                                                   have q840 := @Cash.L.unpackD ℝ q4 q827 Cash.Proof.Kind.eq (Cash.L.refute _ _ q839)
                                                   have q841 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 128000, 0⟩) (⟨128000, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q573) rfl
                                                   have q842 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 128000, 0⟩) (⟨0, 128000, 0⟩) (@Cash.Proof.epsR ℝ q4 q465) rfl
                                                   have q843 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 128000, 0⟩) (⟨0, 128000, 0⟩) (@Cash.Proof.epsR ℝ q4 q201) rfl
                                                   let q844 := Cash.Proof.leaf ⟨0, 128000, 0⟩ q465
                                                   let q845 := Cash.Proof.leaf ⟨0, 128000, 0⟩ q201
                                                   have q846 := Cash.Proof.mulL _ _ _ _ _ _ q842 q843 (@Cash.Proof.aj ℝ q4 q844 q845)
                                                   let q847 := Cash.Proof.leaf ⟨128000, 0, 0⟩ q573
                                                   have q848 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q844 q845) q847
                                                   have q849 := Cash.Proof.heqMul _ _ _ q840 (Cash.Proof.mulL _ _ _ _ _ _ q846 q841 q848)
                                                   have q850 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q825 q849 (@Cash.Proof.both ℝ _ _ _ _ q847 _ _ _ (@Cash.Proof.both ℝ _ q806 _ q844 q845 _ _ _ (@Cash.Proof.ajs ℝ _ q806 q844)
                                                     (@Cash.Proof.ajs ℝ _ _ q845) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ q847) (@Cash.Proof.aj ℝ _ _ _))
                                                   have q851 := @Cash.Proof.aLeaf ℝ q4 q811 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   have q852 := @Cash.Proof.cLeaf ℝ q4 q811 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   let q853 := Cash.Proof.leaf ⟨0, 2, 0⟩ q811
                                                   have q854 := @Cash.Proof.left0 ℝ _ q853 q309 (Cash.Proof.leaf ⟨2, 0, 0⟩ q811) Cash.Proof.z q309 q852 (@Cash.Proof.azl ℝ q4 q309)
                                                   have q855 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q19) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q15) q17 q851 q854
                                                   have q856 := @Cash.Proof.cLeaf ℝ q4 q308 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q857 := Cash.Proof.both _ _ _ _ _ _ _ q852 q856 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q858 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q811) rfl
                                                   have q859 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q308) rfl
                                                   have q860 := Cash.Proof.mulL _ _ _ _ _ _ q858 q859 (@Cash.Proof.aj ℝ _ q812 _)
                                                   have q861 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) q860 (Cash.L.negD _ _ 4 q857 (Cash.L.packD _ _ q855))
                                                   have q862 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node q812 (Cash.Proof.leaf ⟨0, 1, 1⟩ q308)) Cash.Proof.Kind.eq q861
                                                   have q863 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q4 q811) rfl
                                                   have q864 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q308) rfl
                                                   have q865 := Cash.Proof.mulL _ _ _ _ _ _ q863 q864 (@Cash.Proof.aj ℝ q4 q853 q309)
                                                   have q868 := fun (q866 : Cash.L.D q256 3) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q81) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q80) q247
                                                     (Cash.Proof.left0 _ _ _ _ _ q249 q251) _ _ 4 3 (@Cash.L.topD ℝ q4 q81) (@Cash.L.topD ℝ q4 q80) (Cash.L.packD _ _ q245) (@Cash.L.negD ℝ _ q256 _ 3 q254 q866) rfl
                                                   have q869 := @Cash.L.unpackD ℝ q4 q256 Cash.Proof.Kind.eq (Cash.L.refute _ _ q868)
                                                   have q870 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4000, 0, 0⟩) (⟨4000, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q248) rfl
                                                   have q871 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4000, 0, 0⟩) (⟨0, 4000, 0⟩) (@Cash.Proof.epsR ℝ q4 q250) rfl
                                                   have q872 := Cash.Proof.mulL _ _ _ _ _ _ q870 q871 (@Cash.Proof.aj ℝ _ _ _)
                                                   let q873 := Cash.Proof.pre (Cash.L.Lg q90) 1 Cash.Proof.eps
                                                   have q874 := @Cash.Proof.aLeaf ℝ q4 q873 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   have q875 := @Cash.Proof.cLeaf ℝ q4 q873 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   let q876 := Cash.Proof.pre (Cash.L.Lg q86) 1 Cash.Proof.eps
                                                   let q877 := Cash.Proof.leaf ⟨1, 0, 0⟩ q876
                                                   have q878 := Cash.Proof.left1 _ _ _ _ _ q875 (@Cash.Proof.azr ℝ q4 q877)
                                                   have q879 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q90) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q86) q88 q874 q878
                                                   have q880 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8000, 0, 0⟩) (⟨8000, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q876) (@Eq.refl Bool true)
                                                   have q881 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨8000, 0, 0⟩) (⟨0, 16000, 0⟩) (@Cash.Proof.epsR ℝ q4 q873) (@Eq.refl Bool true)
                                                   let q882 := Cash.Proof.leaf ⟨8000, 0, 0⟩ q876
                                                   let q883 := Cash.Proof.leaf ⟨0, 16000, 0⟩ q873
                                                   have q884 := Cash.Proof.mulL _ _ _ _ _ _ q880 q881 (@Cash.Proof.aj ℝ q4 q882 q883)
                                                   have q885 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q879)) q884
                                                   have q886 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q869 q872) q885 (@Cash.Proof.both ℝ _ _ _ q882 q883 _ _ _ (@Cash.Proof.aj ℝ _ _ q882) (@Cash.Proof.ajs ℝ _ _ q883)
                                                     (@Cash.Proof.aj ℝ _ _ _))
                                                   have q887 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.Proof.heqMul _ _ _ q862 q865) q886 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ q853 q309 _ _ _
                                                     (@Cash.Proof.aj ℝ _ q309 _) (@Cash.Proof.aj ℝ _ q853 _)) (@Cash.Proof.aj ℝ _ _ _))
                                                   let q888 := Cash.Proof.pre (Cash.L.Lg q102) 1 Cash.Proof.eps
                                                   have q889 := @Cash.Proof.aLeaf ℝ q4 q888 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   have q890 := @Cash.Proof.cLeaf ℝ q4 q888 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   have q891 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q349)
                                                   have q892 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q102) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q98) q100 q889 (Cash.Proof.left1 _ _ _ _ _ q890 q891)
                                                   have q893 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32000, 0, 0⟩) (⟨32000, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q349) rfl
                                                   have q894 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨32000, 0, 0⟩) (⟨0, 64000, 0⟩) (@Cash.Proof.epsR ℝ q4 q888) (@Eq.refl Bool true)
                                                   let q895 := Cash.Proof.leaf ⟨32000, 0, 0⟩ q349
                                                   let q896 := Cash.Proof.leaf ⟨0, 64000, 0⟩ q888
                                                   have q897 := Cash.Proof.mulL _ _ _ _ _ _ q893 q894 (@Cash.Proof.aj ℝ q4 q895 q896)
                                                   have q898 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q892)) q897
                                                   have q899 := @Cash.Proof.aLeaf ℝ q4 q248 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   have q900 := @Cash.Proof.cLeaf ℝ q4 q248 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   have q901 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q248) q481 (Cash.Proof.leaf ⟨2, 0, 0⟩ q248) Cash.Proof.z q481 q900 (@Cash.Proof.azl ℝ q4 q481)
                                                   have q902 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q80) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q75) q77 q899 q901
                                                   have q903 := @Cash.Proof.cLeaf ℝ q4 q479 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q904 := Cash.Proof.both _ _ _ _ _ _ _ q900 q903 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q905 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q248) rfl
                                                   have q906 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q479) rfl
                                                   have q907 := Cash.Proof.mulL _ _ _ _ _ _ q905 q906 (@Cash.Proof.aj ℝ _ q255 _)
                                                   have q908 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) q907 (Cash.L.negD _ _ 4 q904 (Cash.L.packD _ _ q902))
                                                   have q909 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node q255 (Cash.Proof.leaf ⟨0, 1, 1⟩ q479)) Cash.Proof.Kind.eq q908
                                                   have q910 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2048, 0⟩) (⟨0, 2048, 0⟩) (@Cash.Proof.epsR ℝ q4 q248) rfl
                                                   have q911 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2048, 0⟩) (⟨1024, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q479) rfl
                                                   have q912 := Cash.Proof.mulL _ _ _ _ _ _ q910 q911 (@Cash.Proof.aj ℝ _ _ _)
                                                   have q913 := Cash.Proof.hadd _ _ _ _ _ q898 (Cash.Proof.heqMul _ _ _ q909 q912) (@Cash.Proof.left0 ℝ _ q895 q896 _ _ _ (@Cash.Proof.right1 ℝ _ _ _ q895 _ _ (@Cash.Proof.aj ℝ _ q895 _)
                                                     (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ q896))
                                                   have q914 := @Cash.Proof.aLeaf ℝ q4 q248 (⟨4000, 0, 0⟩) (⟨0, 2048, 0⟩) (⟨1952, 0, 0⟩) rfl
                                                   let q915 := Cash.Proof.leaf ⟨1952, 0, 0⟩ q248
                                                   have q916 := Cash.Proof.left0 _ _ _ _ _ q914 (@Cash.Proof.aj ℝ q4 q915 q882)
                                                   let q917 := Cash.Proof.node q915 q882
                                                   have q918 := Cash.Proof.left1 _ _ _ _ _ q916 (@Cash.Proof.aj ℝ q4 q309 q917)
                                                   let q919 := Cash.Proof.node q309 q917
                                                   let q920 := Cash.Proof.node q895 (Cash.Proof.leaf ⟨1024, 0, 0⟩ q479)
                                                   have q921 := Cash.Proof.right0 _ _ _ _ _ q918 (@Cash.Proof.aj ℝ q4 q919 q920)
                                                   let q922 := Cash.Proof.node q919 q920
                                                   have q923 := Cash.Proof.left1 _ _ _ _ _ q921 (@Cash.Proof.aj ℝ q4 q853 q922)
                                                   let q924 := Cash.Proof.node q883 q896
                                                   let q925 := Cash.Proof.leaf ⟨0, 4000, 0⟩ q250
                                                   have q926 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q883 q896) (@Cash.Proof.aj ℝ q4 q924 q925)
                                                   let q927 := Cash.Proof.node q924 q925
                                                   have q928 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q853 q922) q927
                                                   have q929 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q887 q913 (Cash.Proof.both _ _ _ _ _ _ _ q923 q926 q928)
                                                   have q930 := @Cash.Proof.cLeaf ℝ q4 q811 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                   have q931 := @Cash.Proof.left1 ℝ _ q807 (Cash.Proof.leaf ⟨2, 0, 0⟩ q811) q853 Cash.Proof.z q807 q930 (@Cash.Proof.azr ℝ q4 q807)
                                                   have q932 := Cash.Proof.left0 _ _ _ _ _ q931 (@Cash.Proof.aj ℝ q4 q807 q847)
                                                   let q933 := Cash.Proof.node q807 q847
                                                   have q934 := Cash.Proof.right0 _ _ _ _ _ q932 (@Cash.Proof.aj ℝ q4 q933 q922)
                                                   let q935 := Cash.Proof.node q933 q922
                                                   have q936 := Cash.Proof.right0 _ _ _ _ _ q934 (@Cash.Proof.aj ℝ q4 q935 q927)
                                                   let q937 := Cash.Proof.node q844 q806
                                                   let q938 := Cash.Proof.leaf ⟨0, 4, 0⟩ q545
                                                   have q939 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q937 (Cash.Proof.node q845 q938)) (Cash.Proof.node q935 q927)
                                                   have q940 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q850 q929 (Cash.Proof.left1 _ _ _ _ _ q936 q939)
                                                   let q942 := Cash.Proof.node (Cash.Proof.node q353 q382) (Cash.Proof.leaf ⟨0, 1, 0⟩ q873)
                                                   have q943 := @Cash.Proof.cLeaf ℝ q4 q352 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q944 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q352) q204 q353 q382 Cash.Proof.z Cash.Proof.z Cash.Proof.z q943 q202 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q945 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q873)
                                                   have q946 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q94) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q134)
                                                     (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q90) q92 (@Cash.Proof.aj ℝ q4 q353 q382) (Cash.Proof.left0 _ _ _ _ _ q944 q945)
                                                   have q947 := @Cash.L.weaken ℝ _ q90 1 3 rfl (Cash.L.refute _ _ q229)
                                                   have q948 := @Cash.Proof.cLeaf ℝ q4 q873 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q949 := @Cash.Proof.cLeaf ℝ q4 q352 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q950 := @Cash.Proof.both ℝ _ q353 q382 (Cash.Proof.leaf ⟨0, 1, 0⟩ q352) q204 Cash.Proof.z Cash.Proof.z Cash.Proof.z q949 q835 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q951 := Cash.Proof.both _ _ _ _ _ _ _ q950 q948 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q953 := fun (q941 : Cash.L.D q942 3) => Cash.L.orClash _ _ _ _ q946 q947 (Cash.L.negD _ _ _ q951 q941)
                                                   have q954 := @Cash.L.unpackD ℝ q4 q942 Cash.Proof.Kind.eq (Cash.L.refute _ _ q953)
                                                   have q955 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 16000, 0⟩) (⟨16000, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q873) rfl
                                                   have q956 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16000, 0⟩) (⟨0, 16000, 0⟩) (@Cash.Proof.epsR ℝ q4 q352) rfl
                                                   have q957 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16000, 0⟩) (⟨0, 16000, 0⟩) (@Cash.Proof.epsR ℝ q4 q201) rfl
                                                   let q958 := Cash.Proof.leaf ⟨0, 16000, 0⟩ q352
                                                   let q959 := Cash.Proof.leaf ⟨0, 16000, 0⟩ q201
                                                   have q960 := Cash.Proof.mulL _ _ _ _ _ _ q956 q957 (@Cash.Proof.aj ℝ q4 q958 q959)
                                                   let q961 := Cash.Proof.leaf ⟨16000, 0, 0⟩ q873
                                                   have q962 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q958 q959) q961
                                                   have q963 := Cash.Proof.heqMul _ _ _ q954 (Cash.Proof.mulL _ _ _ _ _ _ q960 q955 q962)
                                                   have q964 := @Cash.Proof.aLeaf ℝ q4 q601 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   have q965 := @Cash.Proof.cLeaf ℝ q4 q601 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   let q966 := Cash.Proof.pre (Cash.L.Lg q43) 1 Cash.Proof.eps
                                                   let q967 := Cash.Proof.leaf ⟨1, 0, 0⟩ q966
                                                   have q968 := Cash.Proof.left0 _ _ _ _ _ q965 (@Cash.Proof.azl ℝ q4 q967)
                                                   have q969 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q47) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q43) q45 q964 q968
                                                   have q970 := @Cash.Proof.cLeaf ℝ q4 q966 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q971 := Cash.Proof.both _ _ _ _ _ _ _ q965 q970 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q972 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q601) rfl
                                                   have q973 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q966) rfl
                                                   have q974 := Cash.Proof.mulL _ _ _ _ _ _ q972 q973 (@Cash.Proof.aj ℝ _ q604 _)
                                                   have q975 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) q974 (Cash.L.negD _ _ 4 q971 (Cash.L.packD _ _ q969))
                                                   have q976 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node q604 (Cash.Proof.leaf ⟨0, 1, 1⟩ q966)) Cash.Proof.Kind.eq q975
                                                   have q977 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 128, 0⟩) (⟨0, 128, 0⟩) (@Cash.Proof.epsR ℝ q4 q601) rfl
                                                   have q978 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 128, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q966) rfl
                                                   have q979 := Cash.Proof.mulL _ _ _ _ _ _ q977 q978 (@Cash.Proof.aj ℝ _ _ _)
                                                   let q981 := Cash.Proof.node (Cash.Proof.node q382 q577) (Cash.Proof.leaf ⟨0, 1, 0⟩ q888)
                                                   have q982 := @Cash.Proof.cLeaf ℝ q4 q576 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q983 := @Cash.Proof.both ℝ _ q204 (Cash.Proof.leaf ⟨0, 1, 0⟩ q576) q382 q577 Cash.Proof.z Cash.Proof.z Cash.Proof.z q202 q982 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q984 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q888)
                                                   have q985 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q106) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q134)
                                                     (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q102) q104 (@Cash.Proof.ajs ℝ q4 q577 q382) (Cash.Proof.left0 _ _ _ _ _ q983 q984)
                                                   have q986 := @Cash.L.weaken ℝ _ q102 1 3 rfl (Cash.L.refute _ _ q223)
                                                   have q987 := @Cash.Proof.cLeaf ℝ q4 q888 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q988 := @Cash.Proof.cLeaf ℝ q4 q576 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q989 := @Cash.Proof.both ℝ _ q382 q577 q204 (Cash.Proof.leaf ⟨0, 1, 0⟩ q576) Cash.Proof.z Cash.Proof.z Cash.Proof.z q835 q988 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q990 := Cash.Proof.both _ _ _ _ _ _ _ q989 q987 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q992 := fun (q980 : Cash.L.D q981 3) => Cash.L.orClash _ _ _ _ q985 q986 (Cash.L.negD _ _ _ q990 q980)
                                                   have q993 := @Cash.L.unpackD ℝ q4 q981 Cash.Proof.Kind.eq (Cash.L.refute _ _ q992)
                                                   have q994 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 64000, 0⟩) (⟨64000, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q888) rfl
                                                   have q995 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 64000, 0⟩) (⟨0, 64000, 0⟩) (@Cash.Proof.epsR ℝ q4 q201) rfl
                                                   have q996 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 64000, 0⟩) (⟨0, 64000, 0⟩) (@Cash.Proof.epsR ℝ q4 q576) rfl
                                                   let q997 := Cash.Proof.leaf ⟨0, 64000, 0⟩ q201
                                                   let q998 := Cash.Proof.leaf ⟨0, 64000, 0⟩ q576
                                                   have q999 := Cash.Proof.mulL _ _ _ _ _ _ q995 q996 (@Cash.Proof.aj ℝ q4 q997 q998)
                                                   let q1000 := Cash.Proof.leaf ⟨64000, 0, 0⟩ q888
                                                   have q1001 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q997 q998) q1000
                                                   have q1002 := Cash.Proof.heqMul _ _ _ q993 (Cash.Proof.mulL _ _ _ _ _ _ q999 q994 q1001)
                                                   have q1003 := @Cash.Proof.aLeaf ℝ q4 q966 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   have q1004 := @Cash.Proof.cLeaf ℝ q4 q966 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   have q1005 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q966) q644 (Cash.Proof.leaf ⟨2, 0, 0⟩ q966) Cash.Proof.z q644 q1004 (@Cash.Proof.azl ℝ q4 q644)
                                                   have q1006 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q43) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q39) q41 q1003 q1005
                                                   have q1007 := @Cash.Proof.cLeaf ℝ q4 q642 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q1008 := Cash.Proof.both _ _ _ _ _ _ _ q1004 q1007 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q1009 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q966) rfl
                                                   have q1010 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q642) rfl
                                                   have q1011 := Cash.Proof.mulL _ _ _ _ _ _ q1009 q1010 (@Cash.Proof.aj ℝ _ q967 _)
                                                   have q1012 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) q1011 (Cash.L.negD _ _ 4 q1008 (Cash.L.packD _ _ q1006))
                                                   have q1013 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node q967 (Cash.Proof.leaf ⟨0, 1, 1⟩ q642)) Cash.Proof.Kind.eq q1012
                                                   have q1014 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 64, 0⟩) (⟨0, 64, 0⟩) (@Cash.Proof.epsR ℝ q4 q966) rfl
                                                   have q1015 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 64, 0⟩) (⟨32, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q642) rfl
                                                   have q1016 := Cash.Proof.mulL _ _ _ _ _ _ q1014 q1015 (@Cash.Proof.aj ℝ _ _ _)
                                                   have q1017 := Cash.Proof.hadd _ _ _ _ _ q1002 (Cash.Proof.heqMul _ _ _ q1013 q1016) (@Cash.Proof.left1 ℝ _ _ q1000 _ _ _ (@Cash.Proof.right1 ℝ _ _ _ q1000 _ _ (@Cash.Proof.aj ℝ _ q1000 _)
                                                     (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                                   have q1018 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.Proof.heqMul _ _ _ q976 q979) q1017 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ q997 q998 _ _ _
                                                     (@Cash.Proof.ajs ℝ _ _ q998) (@Cash.Proof.aj ℝ _ q997 _)) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q966 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _))
                                                     (@Cash.Proof.aj ℝ _ _ _))
                                                   have q1019 := @Cash.Proof.aLeaf ℝ q4 q201 (⟨0, 16000, 0⟩) (⟨0, 64000, 0⟩) (⟨0, 80000, 0⟩) rfl
                                                   let q1020 := Cash.Proof.leaf ⟨0, 80000, 0⟩ q201
                                                   let q1021 := Cash.Proof.node q998 (Cash.Proof.leaf ⟨0, 128, 0⟩ q601)
                                                   have q1022 := Cash.Proof.right0 _ _ _ _ _ q1019 (@Cash.Proof.aj ℝ q4 q1020 q1021)
                                                   let q1023 := Cash.Proof.node q1020 q1021
                                                   have q1024 := Cash.Proof.left1 _ _ _ _ _ q1022 (@Cash.Proof.aj ℝ q4 q958 q1023)
                                                   let q1025 := Cash.Proof.leaf ⟨32, 0, 0⟩ q642
                                                   let q1026 := Cash.Proof.node q1000 q1025
                                                   let q1027 := Cash.Proof.node q961 q1026
                                                   have q1028 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q958 q1023) q1027
                                                   have q1029 := Cash.Proof.both _ _ _ _ _ _ _ q1024 (@Cash.Proof.aj ℝ q4 q961 q1026) q1028
                                                   have q1030 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q963 q1018 q1029
                                                   have q1033 := fun (q1031 : Cash.L.D q312 3) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q15)
                                                     (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q6) q306 q310 _ _ 4 _ (@Cash.L.topD ℝ q4 q15) (@Cash.L.topD ℝ q4 q6) (Cash.L.packD _ _ q304) q1031 rfl
                                                   have q1034 := @Cash.L.unpackD ℝ q4 q312 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1033)
                                                   have q1035 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q308) rfl
                                                   have q1036 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q7) rfl
                                                   have q1037 := Cash.Proof.mulL _ _ _ _ _ _ q1035 q1036 (@Cash.Proof.aj ℝ _ _ q8)
                                                   have q1038 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q1030 (Cash.Proof.heqMul _ _ _ q1034 q1037) (@Cash.Proof.left1 ℝ _ _ q1027 _ _ _ (@Cash.Proof.right1 ℝ _ _ q8 q1027 _ _
                                                     (@Cash.Proof.aj ℝ _ q1027 q8) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                                   have q1039 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                   have q1040 := Cash.Proof.mLeaf _ _ _ (⟨83333, 0, 0⟩) (⟨1, 0, 0⟩) (⟨83333, 0, 0⟩) q1039 rfl
                                                   have q1041 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                   have q1042 := Cash.Proof.mLeaf _ _ _ (⟨193494, 0, 0⟩) (⟨1, 0, 0⟩) (⟨193494, 0, 0⟩) q1041 rfl
                                                   have q1043 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 83333, 0⟩) (⟨83333, 0, 0⟩) rfl
                                                   have q1044 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨193494, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                   have q1045 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ q9 q138 (@Cash.Proof.hpos ℝ q4 (⟨5, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q1040 q1042 (Cash.Proof.left1 _ _ _ _ _ q1043 q1044)
                                                     (@Eq.refl Bool true)
                                                   have q1046 := Cash.Proof.mLeaf _ _ _ (⟨193494, 0, 0⟩) (⟨1, 0, 193493⟩) (⟨1, 0, 0⟩) q340 rfl
                                                   have q1047 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                   have q1048 := Cash.Proof.mLeaf _ _ _ (⟨0, 83333, 0⟩) (⟨1, 0, 193493⟩) (⟨0, 83333, 193493⟩) q1047 rfl
                                                   have q1049 := Cash.Proof.mulL _ _ _ _ _ _ q1046 q1048 (@Cash.Proof.aj ℝ _ _ _)
                                                   have q1050 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 193493⟩) rfl) q1049 (Cash.L.packD _ _ q1045)
                                                   have q1051 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                                     ⟨0, 83333, 193493⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q1050
                                                   have q1052 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨193494, 0, 83332⟩) (⟨193494, 0, 83332⟩) q340 rfl
                                                   have q1053 := Cash.Proof.mLeaf _ _ _ (⟨0, 83333, 193493⟩) (⟨193494, 0, 83332⟩) (⟨0, 1, 0⟩) q1047 rfl
                                                   have q1054 := Cash.Proof.mulL _ _ _ _ _ _ q1052 q1053 (@Cash.Proof.aj ℝ _ _ _)
                                                   have q1055 := Cash.Proof.hmul _ _ _ _ _ q1051 (@Cash.Proof.hpos ℝ q4 (⟨193494, 0, 83332⟩) rfl) q1054
                                                   let q1057 := Cash.Proof.node (Cash.Proof.node q501 q382) (Cash.Proof.leaf ⟨0, 1, 0⟩ q462)
                                                   have q1058 := @Cash.Proof.cLeaf ℝ q4 q500 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q1059 := Cash.Proof.both _ _ _ _ _ _ _ q1058 q202 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q1060 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q462)
                                                   have q1061 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q122) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q134)
                                                     (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q118) q120 (@Cash.Proof.aj ℝ q4 q501 q382) (Cash.Proof.left0 _ _ _ _ _ q1059 q1060)
                                                   have q1062 := @Cash.L.weaken ℝ _ q118 1 3 rfl (Cash.L.refute _ _ q215)
                                                   have q1064 := fun (q1056 : Cash.L.D q1057 3) => Cash.L.orClash _ _ _ _ q1061 q1062 (@Cash.L.negD ℝ _ q1057 _ 3 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                                     (@Cash.Proof.both ℝ _ q501 q382 _ q204 _ _ _ q504 q835 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.cLeaf ℝ _ q462 _ _ (@Eq.refl Bool true))
                                                     (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) q1056)
                                                   have q1065 := @Cash.L.unpackD ℝ q4 q1057 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1064)
                                                   have q1066 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 256000, 0⟩) (⟨256000, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q462) rfl
                                                   have q1067 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 256000, 0⟩) (⟨0, 256000, 0⟩) (@Cash.Proof.epsR ℝ q4 q500) rfl
                                                   have q1068 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 256000, 0⟩) (⟨0, 256000, 0⟩) (@Cash.Proof.epsR ℝ q4 q201) rfl
                                                   have q1069 := Cash.Proof.mulL _ _ _ _ _ _ q1067 q1068 (@Cash.Proof.aj ℝ _ _ _)
                                                   let q1070 := Cash.Proof.leaf ⟨0, 256000, 0⟩ q500
                                                   let q1071 := Cash.Proof.leaf ⟨256000, 0, 0⟩ q462
                                                   have q1072 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q1070 (Cash.Proof.leaf ⟨0, 256000, 0⟩ q201)) q1071
                                                   have q1073 := Cash.Proof.heqMul _ _ _ q1065 (Cash.Proof.mulL _ _ _ _ _ _ q1069 q1066 q1072)
                                                   have q1074 := @Cash.Proof.aLeaf ℝ q4 q688 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   have q1075 := @Cash.Proof.cLeaf ℝ q4 q688 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   have q1076 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q688) q664 (Cash.Proof.leaf ⟨2, 0, 0⟩ q688) Cash.Proof.z q664 q1075 (@Cash.Proof.azl ℝ q4 q664)
                                                   have q1077 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q63) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q59) q61 q1074 q1076
                                                   have q1078 := @Cash.Proof.cLeaf ℝ q4 q662 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q1079 := Cash.Proof.both _ _ _ _ _ _ _ q1075 q1078 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q1080 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q688) rfl
                                                   have q1081 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q662) rfl
                                                   let q1082 := Cash.Proof.leaf ⟨0, 1, 1⟩ q662
                                                   have q1083 := Cash.Proof.mulL _ _ _ _ _ _ q1080 q1081 (@Cash.Proof.aj ℝ q4 q689 q1082)
                                                   have q1084 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) q1083 (Cash.L.negD _ _ 4 q1079 (Cash.L.packD _ _ q1077))
                                                   have q1085 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node q689 q1082) Cash.Proof.Kind.eq q1084
                                                   have q1086 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 512, 0⟩) (⟨0, 512, 0⟩) (@Cash.Proof.epsR ℝ q4 q688) rfl
                                                   have q1087 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 512, 0⟩) (⟨256, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q662) rfl
                                                   let q1088 := Cash.Proof.leaf ⟨0, 512, 0⟩ q688
                                                   let q1089 := Cash.Proof.leaf ⟨256, 0, 0⟩ q662
                                                   have q1090 := Cash.Proof.mulL _ _ _ _ _ _ q1086 q1087 (@Cash.Proof.aj ℝ q4 q1088 q1089)
                                                   have q1091 := Cash.Proof.hadd _ _ _ _ _ q1073 (Cash.Proof.heqMul _ _ _ q1085 q1090) (@Cash.Proof.both ℝ _ _ q1071 q1088 q1089 _ _ _ (@Cash.Proof.aj ℝ _ _ q1088)
                                                     (@Cash.Proof.aj ℝ _ q1071 q1089) (@Cash.Proof.aj ℝ _ _ _))
                                                   have q1092 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q1055 q1091 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ q1088 _ _ _ (@Cash.Proof.ajs ℝ _ _ _)
                                                     (@Cash.Proof.aj ℝ _ _ q1088)) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                                   have q1093 := @Cash.Proof.aLeaf ℝ q4 q876 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   have q1094 := @Cash.Proof.cLeaf ℝ q4 q876 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   have q1095 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q876) (Cash.Proof.leaf ⟨1, 0, 0⟩ q250) (Cash.Proof.leaf ⟨2, 0, 0⟩ q876) Cash.Proof.z (Cash.Proof.leaf
                                                     ⟨1, 0, 0⟩ q250) q1094 q251
                                                   have q1096 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q86) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q81) q84 q1093 q1095
                                                   have q1097 := @Cash.Proof.cLeaf ℝ q4 q250 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q1098 := Cash.Proof.both _ _ _ _ _ _ _ q1094 q1097 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q1099 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q876) rfl
                                                   have q1100 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q250) rfl
                                                   let q1101 := Cash.Proof.leaf ⟨0, 1, 1⟩ q250
                                                   have q1102 := Cash.Proof.mulL _ _ _ _ _ _ q1099 q1100 (@Cash.Proof.aj ℝ q4 q877 q1101)
                                                   have q1103 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) q1102 (Cash.L.negD _ _ 4 q1098 (Cash.L.packD _ _ q1096))
                                                   have q1104 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node q877 q1101) Cash.Proof.Kind.eq q1103
                                                   have q1105 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8000, 0⟩) (⟨0, 8000, 0⟩) (@Cash.Proof.epsR ℝ q4 q876) rfl
                                                   have q1106 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 8000, 0⟩) (⟨4000, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q250) rfl
                                                   let q1107 := Cash.Proof.leaf ⟨0, 8000, 0⟩ q876
                                                   let q1108 := Cash.Proof.leaf ⟨4000, 0, 0⟩ q250
                                                   have q1109 := Cash.Proof.mulL _ _ _ _ _ _ q1105 q1106 (@Cash.Proof.aj ℝ q4 q1107 q1108)
                                                   have q1110 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q1092 (Cash.Proof.heqMul _ _ _ q1104 q1109) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ q1107 q1108 _ _ _
                                                     (@Cash.Proof.aj ℝ _ _ q1108) (@Cash.Proof.aj ℝ _ q1107 _)) (@Cash.Proof.aj ℝ _ _ _))
                                                   have q1111 := @Cash.Proof.aLeaf ℝ q4 q201 (⟨0, 80000, 0⟩) (⟨0, 256000, 0⟩) (⟨0, 336000, 0⟩) rfl
                                                   let q1112 := Cash.Proof.leaf ⟨0, 336000, 0⟩ q201
                                                   have q1113 := Cash.Proof.right1 _ _ _ _ _ q1111 (@Cash.Proof.aj ℝ q4 q1070 q1112)
                                                   let q1114 := Cash.Proof.node q1070 q1112
                                                   have q1115 := @Cash.Proof.aj ℝ q4 q1114 (Cash.Proof.leaf ⟨193494, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                   let q1116 := Cash.Proof.node q1114 (Cash.Proof.leaf ⟨193494, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                   let q1117 := Cash.Proof.node q1021 q1088
                                                   have q1118 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q1113 q1115) (@Cash.Proof.aj ℝ q4 q1021 q1088) (@Cash.Proof.aj ℝ q4 q1116 q1117)
                                                   let q1119 := Cash.Proof.node q1116 q1117
                                                   have q1120 := Cash.Proof.left1 _ _ _ _ _ q1118 (@Cash.Proof.aj ℝ q4 q958 q1119)
                                                   let q1121 := Cash.Proof.leaf ⟨0, 1, 0⟩ q308
                                                   let q1122 := Cash.Proof.node q1027 q8
                                                   let q1123 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node q1071 q1089)
                                                   let q1124 := Cash.Proof.node q1123 q1108
                                                   let q1125 := Cash.Proof.node q1121 q1107
                                                   let q1126 := Cash.Proof.node q1122 q1124
                                                   have q1127 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q1121 q1107) (@Cash.Proof.aj ℝ q4 q1122 q1124) (@Cash.Proof.aj ℝ q4 q1125 q1126)
                                                   have q1128 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q958 q1119) (Cash.Proof.node q1125 q1126)
                                                   have q1129 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q1038 q1110 (Cash.Proof.both _ _ _ _ _ _ _ q1120 q1127 q1128)
                                                   have q1130 := @Cash.Proof.aLeaf ℝ q4 q201 (⟨0, 128000, 0⟩) (⟨0, 336000, 0⟩) (⟨0, 464000, 0⟩) rfl
                                                   let q1131 := Cash.Proof.leaf ⟨0, 464000, 0⟩ q201
                                                   have q1132 := Cash.Proof.right1 _ _ _ _ _ q1130 (@Cash.Proof.aj ℝ q4 q1070 q1131)
                                                   have q1133 := @Cash.Proof.ajs ℝ q4 q938 (Cash.Proof.leaf ⟨193494, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                   let q1134 := Cash.Proof.node q1070 q1131
                                                   let q1135 := Cash.Proof.node (Cash.Proof.leaf ⟨193494, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q938
                                                   have q1136 := Cash.Proof.both _ _ _ _ _ _ _ q1132 q1133 (@Cash.Proof.aj ℝ q4 q1134 q1135)
                                                   let q1137 := Cash.Proof.node q1134 q1135
                                                   have q1138 := Cash.Proof.left1 _ _ _ _ _ q1136 (@Cash.Proof.aj ℝ q4 q937 q1137)
                                                   let q1139 := Cash.Proof.node q937 q1137
                                                   have q1140 := Cash.Proof.right0 _ _ _ _ _ q1138 (@Cash.Proof.aj ℝ q4 q1139 q1117)
                                                   have q1141 := @Cash.Proof.aj ℝ q4 q958 (Cash.Proof.node q1139 q1117)
                                                   have q1142 := @Cash.Proof.cLeaf ℝ q4 q876 (⟨8000, 0, 0⟩) (⟨0, 8000, 0⟩) rfl
                                                   have q1143 := @Cash.Proof.left1 ℝ _ q915 q882 q1107 Cash.Proof.z q915 q1142 (@Cash.Proof.azr ℝ q4 q915)
                                                   have q1144 := @Cash.Proof.both ℝ _ q309 q917 q1121 q1107 Cash.Proof.z q915 q915 q856 q1143 (@Cash.Proof.azl ℝ q4 q915)
                                                   have q1145 := @Cash.Proof.left0 ℝ _ q919 q920 q1125 q915 (Cash.Proof.node q915 q920) q1144 (@Cash.Proof.aj ℝ q4 q915 q920)
                                                   have q1146 := @Cash.Proof.aj ℝ q4 q933 (Cash.Proof.node q915 q920)
                                                   have q1147 := @Cash.Proof.cLeaf ℝ q4 q873 (⟨0, 16000, 0⟩) (⟨16000, 0, 0⟩) rfl
                                                   have q1148 := @Cash.Proof.cLeaf ℝ q4 q888 (⟨0, 64000, 0⟩) (⟨64000, 0, 0⟩) rfl
                                                   have q1149 := @Cash.Proof.right0 ℝ _ q1000 q1025 q896 Cash.Proof.z q1025 q1148 (@Cash.Proof.azl ℝ q4 q1025)
                                                   have q1150 := @Cash.Proof.both ℝ _ q883 q896 q961 q1026 Cash.Proof.z q1025 q1025 q1147 q1149 (@Cash.Proof.azl ℝ q4 q1025)
                                                   have q1151 := @Cash.Proof.right0 ℝ _ q1027 q8 q924 q1025 (Cash.Proof.node q1025 q8) q1150 (@Cash.Proof.aj ℝ q4 q1025 q8)
                                                   have q1152 := @Cash.Proof.cLeaf ℝ q4 q250 (⟨0, 4000, 0⟩) (⟨4000, 0, 0⟩) rfl
                                                   have q1153 := @Cash.Proof.right1 ℝ _ q1123 q1108 q925 Cash.Proof.z q1123 q1152 (@Cash.Proof.azr ℝ q4 q1123)
                                                   have q1154 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q1025 q8) q1123
                                                   have q1155 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q1145 q1146) (Cash.Proof.both _ _ _ _ _ _ _ q1151 q1153 q1154) (@Cash.Proof.aj ℝ _ _ _)
                                                   have q1156 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q1140 q1141) q1155 (@Cash.Proof.aj ℝ _ _ _)
                                                   have q1157 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q940 q1129 q1156
                                                   have q1158 := @Cash.Proof.cLeaf ℝ q4 q352 (⟨16000, 0, 0⟩) (⟨0, 16000, 0⟩) rfl
                                                   have q1159 := @Cash.Proof.cLeaf ℝ q4 q465 (⟨128000, 0, 0⟩) (⟨0, 128000, 0⟩) rfl
                                                   have q1160 := @Cash.Proof.cLeaf ℝ q4 q476 (⟨1024, 0, 0⟩) (⟨0, 1024, 0⟩) rfl
                                                   have q1161 := @Cash.Proof.both ℝ _ q471 q493 q844 q806 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1159 q1160 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q1162 := @Cash.Proof.cLeaf ℝ q4 q500 (⟨256000, 0, 0⟩) (⟨0, 256000, 0⟩) rfl
                                                   have q1163 := @Cash.Proof.cLeaf ℝ q4 q201 (⟨464000, 0, 0⟩) (⟨0, 464000, 0⟩) rfl
                                                   have q1164 := Cash.Proof.both _ _ _ _ _ _ _ q1162 q1163 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q1165 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 193494, 83332⟩) (⟨193494, 0, 83332⟩) rfl
                                                   have q1166 := @Cash.Proof.cLeaf ℝ q4 q545 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                                   have q1167 := Cash.Proof.both _ _ _ _ _ _ _ q1165 q1166 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q1168 := Cash.Proof.both _ _ _ _ _ _ _ q1164 q1167 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q1169 := @Cash.Proof.both ℝ _ q734 (Cash.Proof.node q771 q772) q937 q1137 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1161 q1168 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q1170 := @Cash.Proof.cLeaf ℝ q4 q688 (⟨512, 0, 0⟩) (⟨0, 512, 0⟩) rfl
                                                   have q1171 := @Cash.Proof.cLeaf ℝ q4 q576 (⟨64000, 0, 0⟩) (⟨0, 64000, 0⟩) rfl
                                                   have q1172 := @Cash.Proof.cLeaf ℝ q4 q601 (⟨128, 0, 0⟩) (⟨0, 128, 0⟩) rfl
                                                   have q1173 := @Cash.Proof.both ℝ _ q582 q620 q998 (Cash.Proof.leaf ⟨0, 128, 0⟩ q601) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1171 q1172 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q1174 := Cash.Proof.both _ _ _ _ _ _ _ q1173 q1170 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q1175 := Cash.Proof.both _ _ _ _ _ _ _ q1169 q1174 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q1176 := @Cash.Proof.both ℝ _ q358 (Cash.Proof.node (Cash.Proof.node q734 (Cash.Proof.node q771 q772)) (Cash.Proof.node (Cash.Proof.node q582 q620) q704)) q958
                                                     (Cash.Proof.node q1139 q1117) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1158 q1175 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q1177 := @Cash.Proof.cLeaf ℝ q4 q690 (⟨0, 512, 0⟩) (⟨512, 0, 0⟩) rfl
                                                   have q1178 := @Cash.Proof.cLeaf ℝ q4 q573 (⟨0, 128000, 0⟩) (⟨128000, 0, 0⟩) rfl
                                                   have q1179 := @Cash.Proof.both ℝ _ q705 q583 q807 q847 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1177 q1178 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q1180 := @Cash.Proof.cLeaf ℝ q4 q248 (⟨0, 1952, 0⟩) (⟨1952, 0, 0⟩) rfl
                                                   have q1181 := @Cash.Proof.cLeaf ℝ q4 q349 (⟨0, 32000, 0⟩) (⟨32000, 0, 0⟩) rfl
                                                   have q1182 := @Cash.Proof.cLeaf ℝ q4 q479 (⟨0, 1024, 0⟩) (⟨1024, 0, 0⟩) rfl
                                                   have q1183 := @Cash.Proof.both ℝ _ q359 q494 q895 (Cash.Proof.leaf ⟨1024, 0, 0⟩ q479) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1181 q1182 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q1184 := Cash.Proof.both _ _ _ _ _ _ _ q1180 q1183 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q1185 := @Cash.Proof.both ℝ _ q722 q787 q933 (Cash.Proof.node q915 q920) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1179 q1184 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q1186 := @Cash.Proof.cLeaf ℝ q4 q642 (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                                                   have q1187 := @Cash.Proof.right0 ℝ _ q1025 q8 q657 Cash.Proof.z q8 q1186 (@Cash.Proof.azl ℝ q4 q8)
                                                   have q1188 := @Cash.Proof.cLeaf ℝ q4 q462 (⟨0, 256000, 0⟩) (⟨256000, 0, 0⟩) rfl
                                                   have q1189 := @Cash.Proof.cLeaf ℝ q4 q662 (⟨0, 256, 0⟩) (⟨256, 0, 0⟩) rfl
                                                   have q1190 := @Cash.Proof.both ℝ _ q472 q677 q1071 q1089 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1188 q1189 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q1191 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                   have q1192 := @Cash.Proof.aj ℝ q4 q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                   have q1193 := Cash.Proof.both _ _ _ _ _ _ _ q1187 (Cash.Proof.right1 _ _ _ _ _ q1190 q1191) q1192
                                                   have q1194 := Cash.Proof.both _ _ _ _ _ _ _ q1185 q1193 (@Cash.Proof.azl ℝ _ _)
                                                   have q1195 := Cash.Proof.both _ _ _ _ _ _ _ q1176 q1194 (@Cash.Proof.azl ℝ _ _)
                                                   have q1196 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q791 q1157 q1195
                                                   have q1198 := fun (q1 : ¬5 ≤ Stage.precision p) => have q318 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normNat ℝ _ 5) q301
                                                     (@Cash.Proof.aj ℝ _ _ _)) (Cash.Proof.negLE _ _ _ q1) :); have q322 := (Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 4⟩) rfl) q321 (Cash.L.packD _ _ q318) :);
                                                     have q328 := (Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q4 (⟨5, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q325 q326 q327) (Cash.L.negD _ _ _ q324 q322) :); have q330 := (fun
                                                     (q3 : Cash.L.D (Cash.Proof.node q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) 5) =>
                                                     Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q6) q9 q11 (@Cash.Proof.left1 ℝ _ q8 _ _ _ q8 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                                     (@Cash.Proof.azr ℝ _ q8)) _ _ _ _ (Cash.L.refute _ _ q314) q317 q328 q3 rfl :); have q334 := (@Cash.L.unpackD ℝ q4 (Cash.Proof.node q311 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre
                                                     (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q333 (Cash.L.refute _ _ q330)) :);
                                                     have q1197 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q334 q1196 (@Cash.Proof.both ℝ _ q311 _ q8 _ _ _ _ q307 (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
                                                     (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q1197 :)
                                                   exact Classical.byContradiction q1198))
  bound_y := by
    change ∀ y i, |poseY p y i| ≤ _
    (suffices q0 : ∀ {x9 : Stage}, ∀ (y : Flash x9), ∀ (i : Fin (Stage.e x9).d), @LE.le ℝ _ (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ (posY y i)) (Stage.precision x9) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q16 := fixed ℝ
        let q17 := Arr (Axes p) q16
        let q33 := GermKit.U.standard Type
        have q60 := fun (q1 : ShelfModel.Stage) => have q58 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q52 := (fun (q4 : NSA.Obj.El (Fuels p)) (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Flash (q2 (q5.run i)))
          (q7 : Rep q5.stage q4 q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :);
          have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (bands._proof_1 p) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (bands p) _ (fun i => (Stage.e (q2 (q5.run i))).d)
          (@Transfer.Prog.models_empty q5.stage) q9 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q10 :);
          have q50 : (∀ (q12 : NSA.Obj.El (Axes p)) (q13 : Reidx q5.stage) (q14 : (i : ShelfModel.Sample) → Fin (Stage.e (q2 (q5.run (q13.run i)))).d), Rep q13.stage (α := fun (i : ShelfModel.Sample) => Fin (Stage.e (q2 (q5.run
            (q13.run i)))).d) q12 q14 → Transfer.Tr q13.stage (Transfer.Prog.readProp ((_ : (_ : Unit) × ℝ) × ℝ) (fun (ρ : (_ : (_ : Unit) × ℝ) × ℝ) => ρ.fst (β := fun (ρ : (_ : Unit) × ℝ) => ℝ).snd (β := fun (ρ : Unit) => ℝ) ≤ ρ.snd
            (β := fun (ρ : (_ : Unit) × ℝ) => ℝ)) (Transfer.Prog.push ((_ : Unit) × ℝ) (fun (ρ : (_ : Unit) × ℝ) => ℝ) q16 (Transfer.Prog.push Unit (fun (ρ : Unit) => ℝ) q16 Transfer.Prog.empty |ieval (ieval (poseY p) q4) q12|) (reso p)))
            fun (i : ShelfModel.Sample) => LE.le (α := ℝ) (Sigma.snd (β := fun (ρ : Unit) => ℝ) (Sigma.fst (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () |posY (q6
            (q13.run i)) (q14 i)|) (Stage.precision (q2 (q5.run (q13.run i)))))) : ℝ) (Sigma.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () |posY (q6
            (q13.run i)) (q14 i)|) (Stage.precision (q2 (q5.run (q13.run i))))) : ℝ)) := (fun (q12 : NSA.Obj.El (Axes p)) (q13 : Reidx q5.stage) (q14 : (i : ShelfModel.Sample) → Fin (Stage.e (q2 (q5.run (q13.run i)))).d)
          (q15 : Rep q13.stage q12 q14) => let q18 := (ieval (ieval (poseY p) q4) q12 :); have q19 := (@internal_abs ℝ Real.linearOrder Real.instAddGroup q18 :); have q27 := (fun (q20 : ShelfModel.Stage) => have q25 := (fun
          (q21 : ShelfModel.Sample → ℝ) (q22 : Rep q20 q18 q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ q18 _ q21 (@Transfer.Prog.models_empty q20) q22 :); have q24 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ =>
          |ρ.2|) _ q16 _ q23 (@Transfer.tr_std q20 Type ℝ) :); (Transfer.doneBase q20 _ q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20 Type ℝ) q25 :) :); have q28 := (@ieval._proof_1 (Axes p) q16 (ieval
          (poseY p) q4) q12 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q5.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q5) q13) :);
          have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (bands._proof_1 p) _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (bands p) _ (fun i => (Stage.e (q2 (q5.run (q13.run i)))).d)
          (@Transfer.Prog.models_empty q13.stage) q30 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q31 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q33 _ (Axes p) _ (fun i => Fin (Stage.e (q2 (q5.run
          (q13.run i)))).d) (@Transfer.Prog.models_empty q13.stage) q32 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q33 _ q16 _ (fun i => ℝ) q34 (@Transfer.tr_std q13.stage Type ℝ) :);
          have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (poseY._proof_1 p) _ q29 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q33 _ (Fuels p) _ (fun i => Flash (q2 (q5.run (q13.run i))))
          (@Transfer.Prog.models_empty q13.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q29) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q33 _ q17 _ (fun i => Fin (Stage.e (q2 (q5.run (q13.run i)))).d → ℝ) q37
          (@Transfer.Prog.rep_readType _ _ _ _ _ q35) :); have q39 := (@Transfer.Prog.models_push q13.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (Fuels p) q17) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
          (fun ρ => Type) q33 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q33 Transfer.Prog.empty (Fuels p)) q17) (poseY p) (fun i => ⟨⟨PUnit.unit, Flash (q2 (q5.run (q13.run i)))⟩, Fin (Stage.e (q2 (q5.run (q13.run i)))).d → ℝ⟩)
          (fun i => posY) q38 q36 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Fuels p) _ q4 _ (fun i => q6 (q13.run i)) q39 (Rep.reidx q7 q13) :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1
          (Fuels p) q17 (poseY p) q4) _ q40 :); have q42 := (@Transfer.Prog.models_push q13.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q17 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q33
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q33 Transfer.Prog.empty (Axes p)) q16) (ieval (poseY p) q4) (fun i => ⟨⟨PUnit.unit, Fin (Stage.e (q2 (q5.run (q13.run i)))).d⟩, ℝ⟩) (fun i => posY (q6 (q13.run i))) q35 q41 :);
          have q43 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Axes p) _ q12 _ q14 q42 q15 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ q18 _ (fun i => posY (q6 (q13.run i)) (q14 i))
          (@Transfer.Prog.models_empty q13.stage) (Transfer.Prog.rep_read _ _ _ _ _ q28 _ q43) :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q27) _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q16 _ (|q18|) _ (fun i => |posY (q6 (q13.run i)) (q14 i)|) (@Transfer.Prog.models_empty q13.stage) (Transfer.rep_rewrite _ _ _ q19 _ _ q45) :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (reso._proof_1 p) _ q29 :);
          have q48 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ (reso p) _ (fun i => Stage.precision (q2 (q5.run (q13.run i)))) q46 q47 :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q48 :) :); (@Transfer.tr_all q5.stage
          (Axes p) (fun i => Fin (Stage.e (q2 (q5.run i))).d) (fun i => |ieval (ieval (poseY p) q4) i| ≤ reso p) (fun i i_1 => |posY (q6 i) i_1| ≤ Stage.precision (q2 (q5.run i))) q11 q50 :) :); have q53 := (Transfer.Prog.models_push _
          (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => Flash ρ.2) _ _ q53 :); have q55 := (Transfer.tr_all _ _ (fun y => ∀ (i : NSA.Obj.El
          (Axes p)), |ieval (ieval (poseY p) y) i| ≤ reso p) (fun i y => ∀ (i_1 : Fin (Stage.e (q2 i)).d), |posY y i_1| ≤ Stage.precision (q2 i)) q54 q52 :); have q57 := (Transfer.finish _ _ q55 (fun (q56 : ShelfModel.Sample) => @q0
          (q2 q56)) :); (Transfer.doneBase q1 _ q57 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q58 :)
        exact Transfer.doneClose _ _ q60); rename_i qc0; clear p a f qc0 laser; intro p)
    exact fun y i => (posY_bound y i).trans (by (set_option backward.isDefEq.respectTransparency false in
                                                 let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                 let q4 : ℝ := Nat.cast (Stage.A p)
                                                 let q5 := Cash.Proof.pre q4 1 Cash.Proof.eps
                                                 let q6 := Cash.Proof.leaf ⟨1, 0, 0⟩ q5
                                                 let q7 := Cash.Proof.pre (Cash.L.Lg q6) 1 Cash.Proof.eps
                                                 let q8 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
                                                 have q9 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                 have q10 := Cash.Proof.left0 _ _ _ _ _ q9 (@Cash.Proof.azl ℝ q3 q6)
                                                 have q11 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl)
                                                 have q14 := @Cash.Proof.cLeaf ℝ q3 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 q4) q14
                                                 have q16 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)
                                                 have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q15 q16
                                                 let q20 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 500 Cash.Proof.eps)
                                                 have q22 := Cash.Proof.preB (Stage.N p) _ _ _ 250 250 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                                 have q23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q22 rfl
                                                 have q25 := Cash.Proof.preB (Stage.N p) _ _ _ 125 125 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                                 have q26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q25 rfl
                                                 have q28 := Cash.Proof.preB (Stage.N p) _ _ _ 124 1 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                                 have q29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q28 rfl
                                                 have q31 := Cash.Proof.preB (Stage.N p) _ _ _ 62 62 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                                 have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q31 rfl
                                                 have q34 := Cash.Proof.preB (Stage.N p) _ _ _ 31 31 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                                 have q35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q34 rfl
                                                 have q37 := Cash.Proof.preB (Stage.N p) _ _ _ 30 1 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                                 have q38 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q37 rfl
                                                 have q40 := Cash.Proof.preB (Stage.N p) _ _ _ 15 15 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                                 have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q40 rfl
                                                 have q43 := Cash.Proof.preB (Stage.N p) _ _ _ 14 1 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                                 have q44 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q43 rfl
                                                 have q46 := Cash.Proof.preB (Stage.N p) _ _ _ 7 7 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                                 have q47 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q46 rfl
                                                 have q49 := Cash.Proof.preB (Stage.N p) _ _ _ 6 1 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                                 have q50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q49 rfl
                                                 have q52 := Cash.Proof.preB (Stage.N p) _ _ _ 3 3 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                                 have q53 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q52 rfl
                                                 have q55 := Cash.Proof.preB (Stage.N p) _ _ _ 2 1 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                                 have q56 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q55 rfl
                                                 have q58 := Cash.Proof.preB (Stage.N p) _ _ _ 1 1 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                                 have q59 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q58 rfl
                                                 let q61 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 1 Cash.Proof.eps)
                                                 let q63 : ℝ := Cash.Proof.pre (Nat.cast p.n) 1 Cash.Proof.eps
                                                 let q64 := Cash.Proof.leaf ⟨1, 0, 0⟩ q63
                                                 have q65 := @Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                                 have q66 := Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨2, 0, 0⟩) (⟨32, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                 have q67 := @Cash.Proof.aLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) rfl
                                                 have q68 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                 have q69 := @Cash.Proof.aLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                                                 have q70 := Cash.L.assemble _ _ _ _ _ _ (@Cash.L.assemble ℝ _ _ _ _ _ _ _ _ q65 q65 (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl)
                                                   (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl) (@Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) (@Cash.L.assemble ℝ _ _ _ _ _ _ _ _ q65 q65 (@Cash.Proof.hpos ℝ q3
                                                   (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl) (@Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl))
                                                   (@Cash.Proof.hpos ℝ q3 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨4, 0, 0⟩) rfl) q68 q69
                                                 have q71 := Cash.L.assemble _ _ _ _ _ _ q70 q65 (@Cash.Proof.hpos ℝ q3 (⟨16, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl) q66 q67
                                                 have q72 := Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (⟨1024, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                 have q73 := @Cash.Proof.aLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) (⟨10, 0, 0⟩) rfl
                                                 have q74 := Cash.L.assemble _ _ _ _ _ _ q71 q71 (@Cash.Proof.hpos ℝ q3 (⟨32, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨32, 0, 0⟩) rfl) q72 q73
                                                 have q75 := Cash.Proof.mLeaf _ _ _ (⟨1024, 0, 0⟩) (⟨1024, 0, 0⟩) (⟨1048576, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                 have q76 := @Cash.Proof.aLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨20, 0, 0⟩) rfl
                                                 have q77 := Cash.L.assemble _ _ _ _ _ _ q74 q74 (@Cash.Proof.hpos ℝ q3 (⟨1024, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨1024, 0, 0⟩) rfl) q75 q76
                                                 have q78 := Cash.Proof.mLeaf _ _ _ (⟨1048576, 0, 0⟩) (⟨1048576, 0, 0⟩) (⟨1099511627776, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                 have q79 := @Cash.Proof.aLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨20, 0, 0⟩) (⟨20, 0, 0⟩) (⟨40, 0, 0⟩) rfl
                                                 have q80 := Cash.L.assemble _ _ _ _ _ _ q77 q77 (@Cash.Proof.hpos ℝ q3 (⟨1048576, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨1048576, 0, 0⟩) rfl) q78 q79
                                                 have q81 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1099511627776, 0⟩) (⟨1099511627776, 0, 0⟩) rfl
                                                 have q82 := Cash.Proof.left0 _ _ _ _ _ q81 (@Cash.Proof.azl ℝ q3 q64)
                                                 have q83 := @Cash.Proof.hpos ℝ q3 (⟨1099511627776, 0, 0⟩) rfl
                                                 have q84 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨1099511627776, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                 have q85 := @Cash.Proof.hpos ℝ q3 (⟨1, 0, 1099511627775⟩) rfl
                                                 have q86 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q3 2)
                                                 have q87 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                 have q88 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q86 q87) q68
                                                 have q89 := Cash.Proof.powSucc _ _ _ _ _ q88 (@Cash.Proof.normNat ℝ q3 2) q66
                                                 have q90 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q89 q72) q75
                                                 have q91 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) rfl
                                                 have q92 := Cash.Proof.normNeg _ _ _ (Cash.Proof.powDouble _ _ _ _ q90 q78) q91
                                                 have q93 := @Cash.Proof.ajs ℝ q3 q64 (Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ Cash.Proof.eps)
                                                 have q94 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast p.n)) q92 q93
                                                 have q95 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q94 (Stage.lower p)
                                                 have q96 := @Cash.Proof.cLeaf ℝ q3 q63 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q97 := Cash.Proof.both _ _ _ _ _ _ _ q81 q96 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                 have q98 := Cash.Proof.mLeaf _ _ _ (⟨1099511627776, 0, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                 have q99 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨0, 1, 1099511627775⟩) (@Cash.Proof.epsR ℝ q3 q63) rfl
                                                 have q100 := Cash.Proof.mulL _ _ _ _ _ _ q98 q99 (@Cash.Proof.aj ℝ _ _ _)
                                                 have q101 := Cash.L.posScaleD _ _ _ 6 q85 q100 (Cash.L.negD _ _ 5 q97 (Cash.L.packD _ _ q95))
                                                 have q102 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q103 := @Cash.Proof.cLeaf ℝ q3 q63 (⟨0, 1, 1099511627775⟩) (⟨1, 0, 1099511627775⟩) rfl
                                                 have q104 := Cash.Proof.both _ _ _ _ _ _ _ q102 q103 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                 have q105 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                 have q106 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1099511627775⟩) (⟨1099511627776, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q63) rfl
                                                 have q107 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ Cash.Proof.eps) q64
                                                 have q108 := Cash.L.posScaleD _ _ _ 5 q83 (Cash.Proof.mulL _ _ _ _ _ _ q105 q106 q107) (Cash.L.negD _ _ _ q104 q101)
                                                 have q109 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                 have q110 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨40, 0, 0⟩) (⟨0, 40, 0⟩) q109 rfl
                                                 let q111 := Cash.Proof.pre (Cash.L.Lg q64) 1 Cash.Proof.eps
                                                 have q112 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 39⟩) (⟨40, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q111) (@Eq.refl Bool true)
                                                 let q113 := Cash.Proof.leaf ⟨1, 0, 0⟩ q111
                                                 have q114 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 40, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q113
                                                 have q115 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q116 := @Cash.Proof.cLeaf ℝ q3 q111 (⟨0, 1, 39⟩) (⟨1, 0, 39⟩) rfl
                                                 have q117 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 39⟩ q111)
                                                   (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                                   ⟨1, 0, 39⟩ q111) Cash.Proof.z Cash.Proof.z Cash.Proof.z q115 q116 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                 have q118 := @Cash.L.topD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                                   ⟨0, 1, 39⟩ q111))
                                                 have q119 := Cash.L.posScaleD _ _ _ 7 (@Cash.Proof.hpos ℝ q3 (⟨40, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q110 q112 q114) (Cash.L.negD _ _ _ q117 q118)
                                                 have q121 := fun (q62 : Cash.L.D q64 (nat_lit 6)) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q64) q80 q82 (@Cash.Proof.left0 ℝ _ _ _ _ _ _
                                                   (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) _ _ _ _ q62 (Cash.L.posScaleD _ _ _ 1 q83 q84 q11) q108 q119 rfl
                                                 have q122 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Stage.N p) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q123 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (Stage.N p)) q122
                                                 have q124 := @Cash.Proof.ajs ℝ q3 q64 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Stage.N p) 1 Cash.Proof.eps))
                                                 have q125 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast p.n)) q123 q124
                                                 have q126 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q125 (Stage.cast_N p)
                                                 have q127 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Stage.N p) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                 have q128 := Cash.Proof.both _ _ _ _ _ _ _ q127 q96 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                 have q129 := @Cash.Proof.cLeaf ℝ q3 q63 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                 have q130 := Cash.Proof.both _ _ _ _ _ _ _ q122 q129 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                 have q131 := Cash.L.negD _ _ 4 q130 (Cash.L.negD _ _ 4 q128 (Cash.L.packD _ _ q126))
                                                 have q132 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Stage.N p) 1 Cash.Proof.eps)) q64 q61 Cash.Proof.z q64 q127 (@Cash.Proof.azl ℝ q3 q64)
                                                 let q133 := Cash.Proof.pre (Cash.L.Lg q61) 1 Cash.Proof.eps
                                                 have q134 := @Cash.Proof.cLeaf ℝ q3 q133 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                 have q135 := Cash.Proof.left0 _ _ _ _ _ q134 (@Cash.Proof.azl ℝ q3 q113)
                                                 have q136 := @Cash.Proof.cLeaf ℝ q3 q133 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q137 := @Cash.Proof.cLeaf ℝ q3 q111 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                 have q138 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q133) (Cash.Proof.leaf ⟨0, 1, 0⟩ q111) (Cash.Proof.leaf ⟨0, 1, 0⟩ q133) q113 Cash.Proof.z Cash.Proof.z Cash.Proof.z q136 q137
                                                   (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                 have q139 := @Cash.L.topD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q133) (Cash.Proof.leaf ⟨0, 1, 0⟩ q111))
                                                 have q141 := fun (q60 : Cash.L.D q61 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q64)
                                                   (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q61) q132 q135 _ _ 4 7 (Cash.L.refute _ _ q121) q60 q131 (Cash.L.negD _ _ _ q138 q139) (@Eq.refl Bool true)
                                                 have q143 := fun (q57 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 2 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ q59 _ _ _ (Cash.L.refute _ _ q141)
                                                   (Cash.L.refute _ _ q141) q57 rfl
                                                 have q145 := fun (q54 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 3 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ q56 _ _ _ (Cash.L.refute _ _ q143)
                                                   (Cash.L.refute _ _ q141) q54 rfl
                                                 have q147 := fun (q51 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 6 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ q53 _ _ _ (Cash.L.refute _ _ q145)
                                                   (Cash.L.refute _ _ q145) q51 rfl
                                                 have q149 := fun (q48 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 7 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ q50 _ _ _ (Cash.L.refute _ _ q147)
                                                   (Cash.L.refute _ _ q141) q48 rfl
                                                 have q151 := fun (q45 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 14 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ q47 _ _ _ (Cash.L.refute _ _ q149)
                                                   (Cash.L.refute _ _ q149) q45 rfl
                                                 have q153 := fun (q42 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 15 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ q44 _ _ _ (Cash.L.refute _ _ q151)
                                                   (Cash.L.refute _ _ q141) q42 rfl
                                                 have q155 := fun (q39 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 30 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ q41 _ _ _ (Cash.L.refute _ _ q153)
                                                   (Cash.L.refute _ _ q153) q39 rfl
                                                 have q157 := fun (q36 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 31 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ q38 _ _ _ (Cash.L.refute _ _ q155)
                                                   (Cash.L.refute _ _ q141) q36 rfl
                                                 have q159 := fun (q33 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 62 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ q35 _ _ _ (Cash.L.refute _ _ q157)
                                                   (Cash.L.refute _ _ q157) q33 rfl
                                                 have q161 := fun (q30 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 124 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ q32 _ _ _ (Cash.L.refute _ _ q159)
                                                   (Cash.L.refute _ _ q159) q30 rfl
                                                 have q163 := fun (q27 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 125 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ q29 _ _ _ (Cash.L.refute _ _ q161)
                                                   (Cash.L.refute _ _ q141) q27 rfl
                                                 have q165 := fun (q24 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 250 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ q26 _ _ _ (Cash.L.refute _ _ q163)
                                                   (Cash.L.refute _ _ q163) q24 rfl
                                                 have q167 := fun (q21 : Cash.L.D q20 6) => Cash.L.Product.conflict _ _ _ q23 _ _ _ (Cash.L.refute _ _ q165) (Cash.L.refute _ _ q165) q21 rfl
                                                 have q168 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q3 (Stage.N p))
                                                 have q169 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q168 q59) (@Cash.Proof.normAtom ℝ q3 (Stage.N p)) q56
                                                 have q170 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q169 q53) (@Cash.Proof.normAtom ℝ q3 (Stage.N p)) q50
                                                 have q171 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q170 q47) (@Cash.Proof.normAtom ℝ q3 (Stage.N p)) q44
                                                 have q172 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q171 q41) (@Cash.Proof.normAtom ℝ q3 (Stage.N p)) q38
                                                 have q173 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q172 q35) q32
                                                 have q174 := Cash.Proof.powSucc _ _ _ _ _ q173 (@Cash.Proof.normAtom ℝ q3 (Stage.N p)) q29
                                                 have q175 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q174 q26) q23
                                                 have q176 := Cash.Proof.normSub _ _ _ _ _ q175 q15 (@Cash.Proof.aj ℝ _ q20 _)
                                                 have q177 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q176 (Stage.cast_A p)
                                                 have q178 := @Cash.Proof.cLeaf ℝ q3 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                 have q179 := Cash.Proof.left1 _ _ _ _ _ q178 (@Cash.Proof.azr ℝ q3 q20)
                                                 have q180 := @Cash.Proof.cLeaf ℝ q3 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                 let q181 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q20) 1 Cash.Proof.eps)
                                                 have q182 := Cash.Proof.left1 _ _ _ _ _ q180 (@Cash.Proof.azr ℝ q3 q181)
                                                 let q183 := Cash.Proof.leaf ⟨0, 1, 0⟩ q7
                                                 have q185 := fun (q19 : Cash.L.D q6 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q20)
                                                   (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q6) q179 q182 _ _ 4 _ (Cash.L.refute _ _ q167) q19 (Cash.L.packD _ _ q177) (@Cash.L.topD ℝ q3 (Cash.Proof.node q181 q183)) (@Eq.refl Bool true)
                                                 have q186 := @Cash.L.weaken ℝ _ q6 1 3 rfl (Cash.L.refute _ _ q185)
                                                 have q188 := fun (q13 : q4 = 0) => have q18 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q17 q13 :); have q187 := (Cash.L.intersect _ 4 3 (Cash.L.packD _ _ q18)
                                                   (Cash.L.negD _ _ _ q14 q186) :); (Cash.L.botD _ q187 :)
                                                 have q194 := fun (q12 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)) 1) => have q192 := (fun (q189 : 1 ≤ q4) =>
                                                   have q190 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q4 _ q6 _ _ (@Cash.Proof.normAtom ℝ q3 q4) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) q102)
                                                   (@Cash.Proof.ajs ℝ _ q6 _)) q189 :); have q191 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q190) (@Cash.L.negD ℝ _ _ _ 1 (@Cash.Proof.both ℝ _ _ _ _ q6 _ _ _ q102 q178
                                                   (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) q12) :); (Cash.L.botD _ q191 :) :); (Or.elim (Cash.L.Rules.natGap (Stage.A p)) q188 q192 :)
                                                 have q195 := Cash.Proof.both _ _ _ _ _ _ _ q102 q178 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                 have q197 := fun (q2 : Cash.L.D q8 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q6) (@Cash.L.linkOne ℝ q3 Cash.L.Rules.realLaw) q10
                                                   (@Cash.Proof.azr ℝ q3 q8) _ 1 5 _ (@Cash.L.topD ℝ q3 q6) q11 (Cash.L.negD _ _ _ q195 (Cash.L.refute _ _ q194)) q2 rfl
                                                 have q198 := @Cash.L.unpackD ℝ q3 q8 Cash.Proof.Kind.ge (Cash.L.refute _ _ q197)
                                                 have q199 := Cash.Proof.preB q4 _ _ _ 31 31 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                                 have q200 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q199 rfl
                                                 let q201 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 31 Cash.Proof.eps)
                                                 let q202 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 62 Cash.Proof.eps)
                                                 let q203 := Cash.Proof.pre (Cash.L.Lg q201) 1 Cash.Proof.eps
                                                 have q204 := @Cash.Proof.aLeaf ℝ q3 q203 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                 have q205 := @Cash.Proof.cLeaf ℝ q3 q203 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                 let q206 := Cash.Proof.pre (Cash.L.Lg q202) 1 Cash.Proof.eps
                                                 let q207 := Cash.Proof.leaf ⟨1, 0, 0⟩ q206
                                                 have q208 := Cash.Proof.left0 _ _ _ _ _ q205 (@Cash.Proof.azl ℝ q3 q207)
                                                 have q209 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q201) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q202) q200 q204 q208
                                                 have q210 := @Cash.Proof.cLeaf ℝ q3 q206 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q211 := Cash.Proof.both _ _ _ _ _ _ _ q205 q210 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                 have q212 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q203) (@Eq.refl Bool true)
                                                 have q213 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q3 q206) rfl
                                                 let q214 := Cash.Proof.leaf ⟨1, 0, 0⟩ q203
                                                 let q215 := Cash.Proof.leaf ⟨0, 1, 1⟩ q206
                                                 have q216 := Cash.Proof.mulL _ _ _ _ _ _ q212 q213 (@Cash.Proof.aj ℝ q3 q214 q215)
                                                 have q217 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) q216 (Cash.L.negD _ _ 4 q211 (Cash.L.packD _ _ q209))
                                                 have q218 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node q214 q215) Cash.Proof.Kind.eq q217
                                                 have q219 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 124⟩) (⟨0, 4, 124⟩) (@Cash.Proof.epsR ℝ q3 q203) rfl
                                                 have q220 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 4, 124⟩) (⟨2, 0, 124⟩) (@Cash.Proof.epsR ℝ q3 q206) rfl
                                                 have q221 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 4, 124⟩ q203) (Cash.Proof.leaf ⟨2, 0, 124⟩ q206)
                                                 have q222 := Cash.Proof.heqMul _ _ _ q218 (Cash.Proof.mulL _ _ _ _ _ _ q219 q220 q221)
                                                 have q223 := Cash.Proof.preB q4 _ _ _ 1000 1000 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                                 have q224 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q223 rfl
                                                 let q225 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 1000 Cash.Proof.eps)
                                                 let q226 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 2000 Cash.Proof.eps)
                                                 let q227 := Cash.Proof.pre (Cash.L.Lg q225) 1 Cash.Proof.eps
                                                 have q228 := @Cash.Proof.aLeaf ℝ q3 q227 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                 have q229 := @Cash.Proof.cLeaf ℝ q3 q227 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                 let q230 := Cash.Proof.pre (Cash.L.Lg q226) 1 Cash.Proof.eps
                                                 let q231 := Cash.Proof.leaf ⟨1, 0, 0⟩ q230
                                                 have q232 := Cash.Proof.left0 _ _ _ _ _ q229 (@Cash.Proof.azl ℝ q3 q231)
                                                 have q233 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q225) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q226) q224 q228 q232
                                                 have q234 := @Cash.Proof.cLeaf ℝ q3 q230 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q235 := Cash.Proof.both _ _ _ _ _ _ _ q229 q234 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                 have q236 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q227) (@Eq.refl Bool true)
                                                 have q237 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q3 q230) rfl
                                                 let q238 := Cash.Proof.leaf ⟨1, 0, 0⟩ q227
                                                 let q239 := Cash.Proof.leaf ⟨0, 1, 1⟩ q230
                                                 have q240 := Cash.Proof.mulL _ _ _ _ _ _ q236 q237 (@Cash.Proof.aj ℝ q3 q238 q239)
                                                 have q241 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) q240 (Cash.L.negD _ _ 4 q235 (Cash.L.packD _ _ q233))
                                                 have q242 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node q238 q239) Cash.Proof.Kind.eq q241
                                                 have q243 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 999⟩) (⟨0, 1, 999⟩) (@Cash.Proof.epsR ℝ q3 q227) rfl
                                                 have q244 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 999⟩) (⟨1, 0, 1999⟩) (@Cash.Proof.epsR ℝ q3 q230) rfl
                                                 have q245 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 999⟩ q227) (Cash.Proof.leaf ⟨1, 0, 1999⟩ q230)
                                                 have q246 := Cash.Proof.heqMul _ _ _ q242 (Cash.Proof.mulL _ _ _ _ _ _ q243 q244 q245)
                                                 have q247 := Cash.Proof.preB q4 _ _ _ 500 500 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                                 have q248 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q247 rfl
                                                 let q249 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 500 Cash.Proof.eps)
                                                 let q250 := Cash.Proof.pre (Cash.L.Lg q249) 1 Cash.Proof.eps
                                                 have q251 := @Cash.Proof.aLeaf ℝ q3 q250 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                 have q252 := @Cash.Proof.cLeaf ℝ q3 q250 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                 have q253 := @Cash.Proof.left1 ℝ _ q238 (Cash.Proof.leaf ⟨0, 2, 0⟩ q250) (Cash.Proof.leaf ⟨2, 0, 0⟩ q250) Cash.Proof.z q238 q252 (@Cash.Proof.azr ℝ q3 q238)
                                                 have q254 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q249) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q225) q248 q251 q253
                                                 have q255 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999⟩) (⟨1, 0, 999⟩) (@Cash.Proof.epsR ℝ q3 q227) rfl
                                                 have q256 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 999⟩) (⟨0, 1, 499⟩) (@Cash.Proof.epsR ℝ q3 q250) (@Eq.refl Bool true)
                                                 have q257 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 999⟩ q227) (Cash.Proof.leaf ⟨0, 1, 499⟩ q250)
                                                 have q258 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q254)) (Cash.Proof.mulL _ _ _ _ _ _ q255 q256 q257)
                                                 have q259 := Cash.Proof.hadd _ _ _ _ _ q246 q258 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q227 _ _ (@Eq.refl Bool true))
                                                   (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                                 have q260 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q222 q259 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                                 let q262 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 6 Cash.Proof.eps)
                                                 let q263 := Cash.Proof.pre (Cash.L.Lg q262) 1 Cash.Proof.eps
                                                 let q264 := Cash.Proof.leaf ⟨1, 0, 0⟩ q263
                                                 let q265 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 7 Cash.Proof.eps)
                                                 let q266 := Cash.Proof.pre (Cash.L.Lg q265) 1 Cash.Proof.eps
                                                 let q267 := Cash.Proof.node q264 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q266) q8)
                                                 have q268 := Cash.Proof.preB q4 _ _ _ 6 1 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                                 have q269 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q268 rfl
                                                 have q270 := @Cash.Proof.cLeaf ℝ q3 q263 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                 let q271 := Cash.Proof.leaf ⟨1, 0, 0⟩ q266
                                                 have q272 := Cash.Proof.left1 _ _ _ _ _ q180 (@Cash.Proof.azr ℝ q3 q271)
                                                 have q273 := Cash.Proof.both _ _ _ _ _ _ _ q270 q272 (@Cash.Proof.azl ℝ q3 q271)
                                                 have q274 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q262) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q6)
                                                   (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q265) q269 (@Cash.Proof.aj ℝ q3 q264 q8) q273
                                                 have q277 := Cash.Proof.preB q4 _ _ _ 3 3 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                                 have q278 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q277 rfl
                                                 let q280 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 3 Cash.Proof.eps)
                                                 have q281 := Cash.Proof.preB q4 _ _ _ 2 1 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                                 have q282 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q281 rfl
                                                 let q284 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 2 Cash.Proof.eps)
                                                 have q285 := Cash.Proof.preB q4 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                                 have q286 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q285 rfl
                                                 have q288 := fun (q283 : Cash.L.D q284 6) => Cash.L.Product.conflict _ _ _ q286 _ _ _ (Cash.L.refute _ _ q185) (Cash.L.refute _ _ q185) q283 rfl
                                                 have q290 := fun (q279 : Cash.L.D q280 6) => Cash.L.Product.conflict _ _ _ q282 _ _ _ (Cash.L.refute _ _ q288) (Cash.L.refute _ _ q185) q279 rfl
                                                 have q292 := fun (q276 : Cash.L.D q262 6) => Cash.L.Product.conflict _ _ _ q278 _ _ _ (Cash.L.refute _ _ q290) (Cash.L.refute _ _ q290) q276 rfl
                                                 have q294 := fun (q275 : Cash.L.D q265 6) => Cash.L.Product.conflict _ _ _ q269 _ _ _ (Cash.L.refute _ _ q292) (Cash.L.refute _ _ q185) q275 rfl
                                                 have q295 := @Cash.L.weaken ℝ _ q265 1 3 rfl (Cash.L.refute _ _ q294)
                                                 have q296 := @Cash.Proof.cLeaf ℝ q3 q263 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q297 := @Cash.Proof.cLeaf ℝ q3 q266 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                 have q298 := @Cash.Proof.cLeaf ℝ q3 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q299 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q266) q8 q271 q183 Cash.Proof.z Cash.Proof.z Cash.Proof.z q297 q298 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                 have q300 := Cash.Proof.both _ _ _ _ _ _ _ q296 q299 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                 have q302 := fun (q261 : Cash.L.D q267 3) => Cash.L.orClash _ _ _ _ q274 q295 (Cash.L.negD _ _ _ q300 q261)
                                                 have q303 := @Cash.L.unpackD ℝ q3 q267 Cash.Proof.Kind.eq (Cash.L.refute _ _ q302)
                                                 have q304 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 124⟩) (⟨0, 16, 124⟩) (@Cash.Proof.epsR ℝ q3 q263) (@Eq.refl Bool true)
                                                 have q305 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 16, 124⟩) (⟨16, 0, 124⟩) (@Cash.Proof.epsR ℝ q3 q266) (@Eq.refl Bool true)
                                                 have q306 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 124⟩) (⟨0, 16, 124⟩) (@Cash.Proof.epsR ℝ q3 q7) rfl
                                                 let q307 := Cash.Proof.leaf ⟨16, 0, 124⟩ q266
                                                 let q308 := Cash.Proof.leaf ⟨0, 16, 124⟩ q7
                                                 have q309 := Cash.Proof.mulL _ _ _ _ _ _ q305 q306 (@Cash.Proof.aj ℝ q3 q307 q308)
                                                 let q310 := Cash.Proof.leaf ⟨0, 16, 124⟩ q263
                                                 have q311 := @Cash.Proof.aj ℝ q3 q310 (Cash.Proof.node q307 q308)
                                                 have q312 := Cash.Proof.heqMul _ _ _ q303 (Cash.Proof.mulL _ _ _ _ _ _ q304 q309 q311)
                                                 let q314 := Cash.Proof.pre (Stage.precision p) 1 Cash.Proof.eps
                                                 let q315 := Cash.Proof.leaf ⟨1, 0, 0⟩ q314
                                                 let q316 := Cash.Proof.pre (Cash.L.Lg q315) 1 Cash.Proof.eps
                                                 let q317 := Cash.Proof.leaf ⟨1, 0, 0⟩ q316
                                                 have q318 := Cash.Proof.left0 _ _ _ _ _ q9 (@Cash.Proof.azl ℝ q3 q315)
                                                 let q321 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 4000 Cash.Proof.eps)
                                                 have q322 := Cash.Proof.preB q4 _ _ _ 2000 2000 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                                 have q323 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q322 rfl
                                                 have q327 := Cash.Proof.preB q4 _ _ _ 250 250 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                                 have q328 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q327 rfl
                                                 let q330 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 250 Cash.Proof.eps)
                                                 have q331 := Cash.Proof.preB q4 _ _ _ 125 125 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                                 have q332 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q331 rfl
                                                 let q334 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 125 Cash.Proof.eps)
                                                 have q335 := Cash.Proof.preB q4 _ _ _ 124 1 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                                 have q336 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q335 rfl
                                                 let q338 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 124 Cash.Proof.eps)
                                                 have q339 := Cash.Proof.preB q4 _ _ _ 62 62 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                                 have q340 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q339 rfl
                                                 have q343 := Cash.Proof.preB q4 _ _ _ 30 1 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                                 have q344 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q343 rfl
                                                 let q346 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 30 Cash.Proof.eps)
                                                 have q347 := Cash.Proof.preB q4 _ _ _ 15 15 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                                 have q348 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q347 rfl
                                                 let q350 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 15 Cash.Proof.eps)
                                                 have q351 := Cash.Proof.preB q4 _ _ _ 14 1 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                                 have q352 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q351 rfl
                                                 let q354 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 14 Cash.Proof.eps)
                                                 have q355 := Cash.Proof.preB q4 _ _ _ 7 7 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
                                                 have q356 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q355 rfl
                                                 have q358 := fun (q353 : Cash.L.D q354 6) => Cash.L.Product.conflict _ _ _ q356 _ _ _ (Cash.L.refute _ _ q294) (Cash.L.refute _ _ q294) q353 rfl
                                                 have q360 := fun (q349 : Cash.L.D q350 6) => Cash.L.Product.conflict _ _ _ q352 _ _ _ (Cash.L.refute _ _ q358) (Cash.L.refute _ _ q185) q349 rfl
                                                 have q362 := fun (q345 : Cash.L.D q346 6) => Cash.L.Product.conflict _ _ _ q348 _ _ _ (Cash.L.refute _ _ q360) (Cash.L.refute _ _ q360) q345 rfl
                                                 have q364 := fun (q342 : Cash.L.D q201 6) => Cash.L.Product.conflict _ _ _ q344 _ _ _ (Cash.L.refute _ _ q362) (Cash.L.refute _ _ q185) q342 rfl
                                                 have q366 := fun (q341 : Cash.L.D q202 6) => Cash.L.Product.conflict _ _ _ q200 _ _ _ (Cash.L.refute _ _ q364) (Cash.L.refute _ _ q364) q341 rfl
                                                 have q368 := fun (q337 : Cash.L.D q338 6) => Cash.L.Product.conflict _ _ _ q340 _ _ _ (Cash.L.refute _ _ q366) (Cash.L.refute _ _ q366) q337 rfl
                                                 have q370 := fun (q333 : Cash.L.D q334 6) => Cash.L.Product.conflict _ _ _ q336 _ _ _ (Cash.L.refute _ _ q368) (Cash.L.refute _ _ q185) q333 rfl
                                                 have q372 := fun (q329 : Cash.L.D q330 6) => Cash.L.Product.conflict _ _ _ q332 _ _ _ (Cash.L.refute _ _ q370) (Cash.L.refute _ _ q370) q329 rfl
                                                 have q374 := fun (q326 : Cash.L.D q249 6) => Cash.L.Product.conflict _ _ _ q328 _ _ _ (Cash.L.refute _ _ q372) (Cash.L.refute _ _ q372) q326 rfl
                                                 have q376 := fun (q325 : Cash.L.D q225 6) => Cash.L.Product.conflict _ _ _ q248 _ _ _ (Cash.L.refute _ _ q374) (Cash.L.refute _ _ q374) q325 rfl
                                                 have q378 := fun (q324 : Cash.L.D q226 6) => Cash.L.Product.conflict _ _ _ q224 _ _ _ (Cash.L.refute _ _ q376) (Cash.L.refute _ _ q376) q324 rfl
                                                 have q380 := fun (q320 : Cash.L.D q321 6) => Cash.L.Product.conflict _ _ _ q323 _ _ _ (Cash.L.refute _ _ q378) (Cash.L.refute _ _ q378) q320 rfl
                                                 have q381 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q3 q4)
                                                 have q382 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q381 q286) (@Cash.Proof.normAtom ℝ q3 q4) q282
                                                 have q383 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q382 q278) (@Cash.Proof.normAtom ℝ q3 q4) q269
                                                 have q384 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q383 q356) (@Cash.Proof.normAtom ℝ q3 q4) q352
                                                 have q385 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q384 q348) (@Cash.Proof.normAtom ℝ q3 q4) q344
                                                 have q386 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q385 q200) q340
                                                 have q387 := Cash.Proof.powSucc _ _ _ _ _ q386 (@Cash.Proof.normAtom ℝ q3 q4) q336
                                                 have q388 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q387 q332) q328
                                                 have q389 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q388 q248) q224
                                                 have q390 := @Cash.Proof.cLeaf ℝ q3 q314 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q391 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (Stage.precision p)) q390
                                                 have q392 := @Cash.Proof.aj ℝ q3 q321 (Cash.Proof.leaf ⟨0, 1, 0⟩ q314)
                                                 have q393 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q389 q323) q391 q392
                                                 have q394 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q393 (Stage.precision_eq p)
                                                 have q395 := @Cash.Proof.cLeaf ℝ q3 q314 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                 have q396 := @Cash.Proof.left1 ℝ _ q321 (Cash.Proof.leaf ⟨0, 1, 0⟩ q314) q315 Cash.Proof.z q321 q395 (@Cash.Proof.azr ℝ q3 q321)
                                                 have q397 := @Cash.Proof.cLeaf ℝ q3 q316 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                 let q398 := Cash.Proof.pre (Cash.L.Lg q321) 1 Cash.Proof.eps
                                                 have q399 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q398)
                                                 have q400 := @Cash.Proof.cLeaf ℝ q3 q316 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q401 := @Cash.Proof.cLeaf ℝ q3 q398 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                 have q402 := Cash.Proof.both _ _ _ _ _ _ _ q400 q401 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                 let q403 := Cash.Proof.node q317 (Cash.Proof.leaf ⟨0, 1, 0⟩ q398)
                                                 have q405 := fun (q319 : Cash.L.D q315 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q321) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q315) q396
                                                   (Cash.Proof.left0 _ _ _ _ _ q397 q399) _ _ 4 7 (Cash.L.refute _ _ q380) q319 (Cash.L.packD _ _ q394) (Cash.L.negD _ _ _ q402 (@Cash.L.topD ℝ q3 q403)) (@Eq.refl Bool true)
                                                 have q406 := @Cash.L.topD ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                                 have q412 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3999⟩) (⟨0, 1, 3999⟩) (@Cash.Proof.epsR ℝ q3 q316) rfl
                                                 have q414 := @Cash.Proof.aLeaf ℝ q3 q230 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                 have q415 := @Cash.Proof.cLeaf ℝ q3 q230 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                 have q416 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q226) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q321) q323 q414 (Cash.Proof.left0 _ _ _ _ _ q415 q399)
                                                 have q417 := @Cash.Proof.cLeaf ℝ q3 q398 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q418 := Cash.Proof.both _ _ _ _ _ _ _ q415 q417 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                 have q419 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q230) rfl
                                                 have q420 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q3 q398) rfl
                                                 have q421 := Cash.Proof.mulL _ _ _ _ _ _ q419 q420 (@Cash.Proof.aj ℝ _ q231 _)
                                                 have q422 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) q421 (Cash.L.negD _ _ 4 q418 (Cash.L.packD _ _ q416))
                                                 have q423 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node q231 (Cash.Proof.leaf ⟨0, 1, 1⟩ q398)) Cash.Proof.Kind.eq q422
                                                 have q424 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1999⟩) (⟨0, 1, 1999⟩) (@Cash.Proof.epsR ℝ q3 q230) rfl
                                                 have q425 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 1999⟩) (⟨1, 0, 3999⟩) (@Cash.Proof.epsR ℝ q3 q398) rfl
                                                 have q426 := Cash.Proof.mulL _ _ _ _ _ _ q424 q425 (@Cash.Proof.aj ℝ _ _ _)
                                                 have q429 := @Cash.Proof.aLeaf ℝ q3 q206 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                 have q430 := @Cash.Proof.cLeaf ℝ q3 q206 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                 let q431 := Cash.Proof.pre (Cash.L.Lg q338) 1 Cash.Proof.eps
                                                 let q432 := Cash.Proof.leaf ⟨1, 0, 0⟩ q431
                                                 have q433 := Cash.Proof.left0 _ _ _ _ _ q430 (@Cash.Proof.azl ℝ q3 q432)
                                                 have q434 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q202) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q338) q340 q429 q433
                                                 have q435 := @Cash.Proof.cLeaf ℝ q3 q431 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q436 := Cash.Proof.both _ _ _ _ _ _ _ q430 q435 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                 have q437 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q206) rfl
                                                 have q438 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q3 q431) rfl
                                                 have q439 := Cash.Proof.mulL _ _ _ _ _ _ q437 q438 (@Cash.Proof.aj ℝ _ q207 _)
                                                 have q440 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) q439 (Cash.L.negD _ _ 4 q436 (Cash.L.packD _ _ q434))
                                                 have q441 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node q207 (Cash.Proof.leaf ⟨0, 1, 1⟩ q431)) Cash.Proof.Kind.eq q440
                                                 have q442 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 124⟩) (⟨0, 2, 124⟩) (@Cash.Proof.epsR ℝ q3 q206) rfl
                                                 have q443 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2, 124⟩) (⟨1, 0, 124⟩) (@Cash.Proof.epsR ℝ q3 q431) rfl
                                                 have q444 := Cash.Proof.mulL _ _ _ _ _ _ q442 q443 (@Cash.Proof.aj ℝ _ _ _)
                                                 let q445 := Cash.Proof.pre (Cash.L.Lg q330) 1 Cash.Proof.eps
                                                 have q446 := @Cash.Proof.aLeaf ℝ q3 q445 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                 have q447 := @Cash.Proof.cLeaf ℝ q3 q445 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                 have q448 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q250)
                                                 have q449 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q330) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q249) q328 q446 (Cash.Proof.left1 _ _ _ _ _ q447 q448)
                                                 have q450 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 499⟩) (⟨1, 0, 499⟩) (@Cash.Proof.epsR ℝ q3 q250) rfl
                                                 have q451 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 499⟩) (⟨0, 1, 249⟩) (@Cash.Proof.epsR ℝ q3 q445) (@Eq.refl Bool true)
                                                 let q452 := Cash.Proof.leaf ⟨1, 0, 499⟩ q250
                                                 let q453 := Cash.Proof.leaf ⟨0, 1, 249⟩ q445
                                                 have q454 := Cash.Proof.mulL _ _ _ _ _ _ q450 q451 (@Cash.Proof.aj ℝ q3 q452 q453)
                                                 have q455 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q449)) q454
                                                 let q457 := Cash.Proof.pre (Cash.L.Lg q346) 1 Cash.Proof.eps
                                                 let q458 := Cash.Proof.node (Cash.Proof.node q214 (Cash.Proof.leaf ⟨0, 1, 0⟩ q457)) q183
                                                 let q459 := Cash.Proof.leaf ⟨1, 0, 0⟩ q457
                                                 have q460 := @Cash.Proof.cLeaf ℝ q3 q457 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                 have q461 := @Cash.Proof.left1 ℝ _ q214 (Cash.Proof.leaf ⟨0, 1, 0⟩ q457) q459 Cash.Proof.z q214 q460 (@Cash.Proof.azr ℝ q3 q214)
                                                 have q462 := Cash.Proof.both _ _ _ _ _ _ _ q461 q180 (@Cash.Proof.azr ℝ q3 q214)
                                                 have q463 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q346) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q6)
                                                   (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q201) q344 (@Cash.Proof.aj ℝ q3 q459 q8) q462
                                                 have q464 := @Cash.L.weaken ℝ _ q201 1 3 rfl (Cash.L.refute _ _ q364)
                                                 have q465 := fun (q456 : Cash.L.D q458 3) => Cash.L.orClash _ _ _ _ q463 q464 q456
                                                 have q466 := @Cash.L.unpackD ℝ q3 q458 Cash.Proof.Kind.eq (Cash.L.refute _ _ q465)
                                                 have q467 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 124⟩) (⟨0, 4, 124⟩) (@Cash.Proof.epsR ℝ q3 q7) rfl
                                                 have q468 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 124⟩) (⟨4, 0, 124⟩) (@Cash.Proof.epsR ℝ q3 q203) rfl
                                                 have q469 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 124⟩) (⟨0, 4, 124⟩) (@Cash.Proof.epsR ℝ q3 q457) (@Eq.refl Bool true)
                                                 let q470 := Cash.Proof.leaf ⟨4, 0, 124⟩ q203
                                                 let q471 := Cash.Proof.leaf ⟨0, 4, 124⟩ q457
                                                 have q472 := Cash.Proof.mulL _ _ _ _ _ _ q468 q469 (@Cash.Proof.aj ℝ q3 q470 q471)
                                                 have q473 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q470 q471) (Cash.Proof.leaf ⟨0, 4, 124⟩ q7)
                                                 have q474 := Cash.Proof.heqMul _ _ _ q466 (Cash.Proof.mulL _ _ _ _ _ _ q472 q467 q473)
                                                 have q475 := Cash.Proof.hadd _ _ _ _ _ q455 q474 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ q452 q453 q470 q471 _ _ _ (@Cash.Proof.ajs ℝ _ q452 q470)
                                                   (@Cash.Proof.aj ℝ _ q453 q471) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                                 let q477 := Cash.Proof.pre (Cash.L.Lg q354) 1 Cash.Proof.eps
                                                 let q478 := Cash.Proof.leaf ⟨1, 0, 0⟩ q477
                                                 let q479 := Cash.Proof.pre (Cash.L.Lg q350) 1 Cash.Proof.eps
                                                 let q480 := Cash.Proof.node q478 (Cash.Proof.node q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ q479))
                                                 have q481 := @Cash.Proof.cLeaf ℝ q3 q477 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                 have q482 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q479)
                                                 have q483 := Cash.Proof.both _ _ _ _ _ _ _ q481 (Cash.Proof.left0 _ _ _ _ _ q180 q482) q482
                                                 have q484 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q354) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q6)
                                                   (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q350) q352 (@Cash.Proof.aj ℝ q3 q478 q8) q483
                                                 have q485 := @Cash.L.weaken ℝ _ q350 1 3 rfl (Cash.L.refute _ _ q360)
                                                 have q486 := @Cash.Proof.cLeaf ℝ q3 q477 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q487 := @Cash.Proof.cLeaf ℝ q3 q479 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                 have q488 := @Cash.Proof.both ℝ _ q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ q479) q183 (Cash.Proof.leaf ⟨1, 0, 0⟩ q479) Cash.Proof.z Cash.Proof.z Cash.Proof.z q298 q487
                                                   (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                 have q489 := Cash.Proof.both _ _ _ _ _ _ _ q486 q488 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                 have q491 := fun (q476 : Cash.L.D q480 3) => Cash.L.orClash _ _ _ _ q484 q485 (Cash.L.negD _ _ _ q489 q476)
                                                 have q492 := @Cash.L.unpackD ℝ q3 q480 Cash.Proof.Kind.eq (Cash.L.refute _ _ q491)
                                                 have q493 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 124⟩) (⟨0, 8, 124⟩) (@Cash.Proof.epsR ℝ q3 q477) (@Eq.refl Bool true)
                                                 have q494 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 124⟩) (⟨0, 8, 124⟩) (@Cash.Proof.epsR ℝ q3 q7) rfl
                                                 have q495 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 8, 124⟩) (⟨8, 0, 124⟩) (@Cash.Proof.epsR ℝ q3 q479) (@Eq.refl Bool true)
                                                 let q496 := Cash.Proof.leaf ⟨0, 8, 124⟩ q7
                                                 let q497 := Cash.Proof.leaf ⟨8, 0, 124⟩ q479
                                                 have q498 := Cash.Proof.mulL _ _ _ _ _ _ q494 q495 (@Cash.Proof.aj ℝ q3 q496 q497)
                                                 let q499 := Cash.Proof.leaf ⟨0, 8, 124⟩ q477
                                                 have q500 := @Cash.Proof.aj ℝ q3 q499 (Cash.Proof.node q496 q497)
                                                 have q501 := Cash.Proof.heqMul _ _ _ q492 (Cash.Proof.mulL _ _ _ _ _ _ q493 q498 q500)
                                                 let q502 := Cash.Proof.node q453 q471
                                                 let q503 := Cash.Proof.node q470 q452
                                                 let q504 := Cash.Proof.node q502 q499
                                                 have q505 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q3 q502 q499) (@Cash.Proof.aj ℝ q3 q503 q504)
                                                 have q506 := @Cash.Proof.aLeaf ℝ q3 q7 (⟨0, 4, 124⟩) (⟨0, 8, 124⟩) (⟨0, 12, 124⟩) rfl
                                                 let q507 := Cash.Proof.leaf ⟨0, 12, 124⟩ q7
                                                 have q508 := Cash.Proof.right0 _ _ _ _ _ q506 (@Cash.Proof.aj ℝ q3 q507 q497)
                                                 have q509 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q503 q504) (Cash.Proof.node q507 q497)
                                                 have q510 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q475 q501 (Cash.Proof.both _ _ _ _ _ _ _ q505 q508 q509)
                                                 have q511 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.Proof.heqMul _ _ _ q441 q444) q510 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ q503 q504 _ _ _
                                                   (@Cash.Proof.aj ℝ _ _ q504) (@Cash.Proof.aj ℝ _ q503 _)) (@Cash.Proof.right0 ℝ _ q507 q497 _ _ _ (@Cash.Proof.aj ℝ _ _ q507) (@Cash.Proof.aj ℝ _ _ q497)) (@Cash.Proof.aj ℝ _ _ _))
                                                 have q512 := @Cash.Proof.aLeaf ℝ q3 q7 (⟨0, 16, 124⟩) (⟨0, 12, 124⟩) (⟨0, 28, 124⟩) rfl
                                                 let q513 := Cash.Proof.leaf ⟨1, 0, 124⟩ q431
                                                 let q514 := Cash.Proof.leaf ⟨0, 28, 124⟩ q7
                                                 have q515 := Cash.Proof.right1 _ _ _ _ _ q512 (@Cash.Proof.aj ℝ q3 q513 q514)
                                                 let q516 := Cash.Proof.node q513 q514
                                                 have q517 := Cash.Proof.right0 _ _ _ _ _ q515 (@Cash.Proof.aj ℝ q3 q516 q497)
                                                 let q518 := Cash.Proof.node q307 (Cash.Proof.leaf ⟨1, 0, 3999⟩ q398)
                                                 let q519 := Cash.Proof.node q516 q497
                                                 have q520 := Cash.Proof.left1 _ _ _ _ _ q517 (@Cash.Proof.aj ℝ q3 q518 q519)
                                                 let q521 := Cash.Proof.leaf ⟨0, 1, 3999⟩ q316
                                                 let q522 := Cash.Proof.node q310 (Cash.Proof.node q521 (Cash.Proof.leaf ⟨0, 1, 1999⟩ q230))
                                                 let q523 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 124⟩ q206) q504
                                                 let q524 := Cash.Proof.node q522 q523
                                                 have q525 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q3 q522 q523) (@Cash.Proof.aj ℝ q3 q503 q524)
                                                 let q526 := Cash.Proof.node q518 q519
                                                 have q527 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q503 q524) q526
                                                 have q529 := @Cash.Proof.cLeaf ℝ q3 q230 (⟨1, 0, 1999⟩) (⟨0, 1, 1999⟩) rfl
                                                 have q530 := @Cash.Proof.right1 ℝ _ q521 (Cash.Proof.leaf ⟨0, 1, 1999⟩ q230) (Cash.Proof.leaf ⟨1, 0, 1999⟩ q230) Cash.Proof.z q521 q529 (@Cash.Proof.azr ℝ q3 q521)
                                                 have q531 := Cash.Proof.right1 _ _ _ _ _ q530 (@Cash.Proof.aj ℝ q3 q310 q521)
                                                 have q532 := @Cash.Proof.cLeaf ℝ q3 q206 (⟨2, 0, 124⟩) (⟨0, 2, 124⟩) rfl
                                                 have q533 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 124⟩ q206) q504 (Cash.Proof.leaf ⟨2, 0, 124⟩ q206) Cash.Proof.z q504 q532 (@Cash.Proof.azl ℝ q3 q504)
                                                 let q534 := Cash.Proof.node q310 q521
                                                 have q535 := Cash.Proof.both _ _ _ _ _ _ _ q531 q533 (@Cash.Proof.aj ℝ q3 q534 q504)
                                                 have q536 := @Cash.Proof.cLeaf ℝ q3 q203 (⟨0, 4, 124⟩) (⟨4, 0, 124⟩) rfl
                                                 have q537 := @Cash.Proof.cLeaf ℝ q3 q250 (⟨0, 1, 499⟩) (⟨1, 0, 499⟩) rfl
                                                 have q538 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 4, 124⟩ q203) (Cash.Proof.leaf ⟨0, 1, 499⟩ q250) q470 q452 Cash.Proof.z Cash.Proof.z Cash.Proof.z q536 q537
                                                   (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                 let q539 := Cash.Proof.node q534 q504
                                                 have q540 := Cash.Proof.both _ _ _ _ _ _ _ q538 q535 (@Cash.Proof.azl ℝ q3 q539)
                                                 have q541 := @Cash.Proof.right0 ℝ _ (Cash.Proof.node q503 q524) q526 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 4, 124⟩ q203) (Cash.Proof.leaf ⟨0, 1, 499⟩ q250)) (Cash.Proof.node
                                                   (Cash.Proof.leaf ⟨1, 0, 1999⟩ q230) (Cash.Proof.leaf ⟨2, 0, 124⟩ q206))) q539 (Cash.Proof.node q539 q526) q540 (@Cash.Proof.aj ℝ q3 q539 q526)
                                                 have q543 := @Cash.Proof.aLeaf ℝ q3 q266 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                 have q544 := @Cash.Proof.cLeaf ℝ q3 q266 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                 have q545 := @Cash.Proof.left1 ℝ _ q478 (Cash.Proof.leaf ⟨0, 2, 0⟩ q266) (Cash.Proof.leaf ⟨2, 0, 0⟩ q266) Cash.Proof.z q478 q544 (@Cash.Proof.azr ℝ q3 q478)
                                                 have q546 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q265) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q354) q356 q543 q545
                                                 have q547 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 124⟩) (⟨8, 0, 124⟩) (@Cash.Proof.epsR ℝ q3 q477) rfl
                                                 have q548 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨8, 0, 124⟩) (⟨0, 16, 124⟩) (@Cash.Proof.epsR ℝ q3 q266) rfl
                                                 let q549 := Cash.Proof.leaf ⟨8, 0, 124⟩ q477
                                                 let q550 := Cash.Proof.leaf ⟨0, 16, 124⟩ q266
                                                 have q551 := Cash.Proof.mulL _ _ _ _ _ _ q547 q548 (@Cash.Proof.aj ℝ q3 q549 q550)
                                                 have q552 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q546)) q551
                                                 have q555 := fun (q553 : Cash.L.D q403 3) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q321) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q315) q396
                                                   (Cash.Proof.left0 _ _ _ _ _ q397 q399) _ _ 4 3 (@Cash.L.topD ℝ q3 q321) (@Cash.L.topD ℝ q3 q315) (Cash.L.packD _ _ q394) (@Cash.L.negD ℝ _ q403 _ 3 q402 q553) rfl
                                                 have q556 := @Cash.L.unpackD ℝ q3 q403 Cash.Proof.Kind.eq (Cash.L.refute _ _ q555)
                                                 have q557 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3999⟩) (⟨1, 0, 3999⟩) (@Cash.Proof.epsR ℝ q3 q316) rfl
                                                 have q558 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3999⟩) (⟨0, 1, 3999⟩) (@Cash.Proof.epsR ℝ q3 q398) rfl
                                                 have q559 := Cash.Proof.mulL _ _ _ _ _ _ q557 q558 (@Cash.Proof.aj ℝ _ _ _)
                                                 have q560 := Cash.Proof.hadd _ _ _ _ _ q552 (Cash.Proof.heqMul _ _ _ q556 q559) (@Cash.Proof.both ℝ _ q549 q550 _ _ _ _ _ (@Cash.Proof.ajs ℝ _ q549 _) (@Cash.Proof.aj ℝ _ q550 _)
                                                   (@Cash.Proof.aj ℝ _ _ _))
                                                 let q562 := Cash.Proof.pre (Cash.L.Lg q284) 1 Cash.Proof.eps
                                                 let q563 := Cash.Proof.leaf ⟨1, 0, 0⟩ q562
                                                 let q564 := Cash.Proof.pre (Cash.L.Lg q280) 1 Cash.Proof.eps
                                                 let q565 := Cash.Proof.node (Cash.Proof.node q563 (Cash.Proof.leaf ⟨0, 1, 0⟩ q564)) q8
                                                 have q566 := @Cash.Proof.cLeaf ℝ q3 q562 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                 let q567 := Cash.Proof.leaf ⟨1, 0, 0⟩ q564
                                                 have q568 := Cash.Proof.left0 _ _ _ _ _ q566 (@Cash.Proof.azl ℝ q3 q567)
                                                 have q569 := Cash.Proof.both _ _ _ _ _ _ _ q568 q180 (@Cash.Proof.azr ℝ q3 q567)
                                                 have q570 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q284) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q6)
                                                   (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q280) q282 (@Cash.Proof.aj ℝ q3 q563 q8) q569
                                                 have q571 := @Cash.L.weaken ℝ _ q280 1 3 rfl (Cash.L.refute _ _ q290)
                                                 have q572 := @Cash.Proof.cLeaf ℝ q3 q562 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q573 := @Cash.Proof.cLeaf ℝ q3 q564 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                 have q574 := @Cash.Proof.both ℝ _ q563 (Cash.Proof.leaf ⟨0, 1, 0⟩ q564) (Cash.Proof.leaf ⟨0, 1, 0⟩ q562) q567 Cash.Proof.z Cash.Proof.z Cash.Proof.z q572 q573
                                                   (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                 have q575 := Cash.Proof.both _ _ _ _ _ _ _ q574 q298 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                 have q577 := fun (q561 : Cash.L.D q565 3) => Cash.L.orClash _ _ _ _ q570 q571 (Cash.L.negD _ _ _ q575 q561)
                                                 have q578 := @Cash.L.unpackD ℝ q3 q565 Cash.Proof.Kind.eq (Cash.L.refute _ _ q577)
                                                 have q579 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32, 124⟩) (⟨0, 32, 124⟩) (@Cash.Proof.epsR ℝ q3 q7) rfl
                                                 have q580 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32, 124⟩) (⟨0, 32, 124⟩) (@Cash.Proof.epsR ℝ q3 q562) (@Eq.refl Bool true)
                                                 have q581 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 32, 124⟩) (⟨32, 0, 124⟩) (@Cash.Proof.epsR ℝ q3 q564) (@Eq.refl Bool true)
                                                 let q582 := Cash.Proof.leaf ⟨0, 32, 124⟩ q562
                                                 let q583 := Cash.Proof.leaf ⟨32, 0, 124⟩ q564
                                                 have q584 := Cash.Proof.mulL _ _ _ _ _ _ q580 q581 (@Cash.Proof.aj ℝ q3 q582 q583)
                                                 let q585 := Cash.Proof.leaf ⟨0, 32, 124⟩ q7
                                                 have q586 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q582 q583) q585
                                                 have q587 := Cash.Proof.heqMul _ _ _ q578 (Cash.Proof.mulL _ _ _ _ _ _ q584 q579 q586)
                                                 have q588 := @Cash.Proof.aLeaf ℝ q3 q564 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                 have q589 := @Cash.Proof.cLeaf ℝ q3 q564 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                 have q590 := @Cash.Proof.left1 ℝ _ q264 (Cash.Proof.leaf ⟨0, 2, 0⟩ q564) (Cash.Proof.leaf ⟨2, 0, 0⟩ q564) Cash.Proof.z q264 q589 (@Cash.Proof.azr ℝ q3 q264)
                                                 have q591 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q280) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q262) q278 q588 q590
                                                 have q592 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 124⟩) (⟨16, 0, 124⟩) (@Cash.Proof.epsR ℝ q3 q263) rfl
                                                 have q593 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨16, 0, 124⟩) (⟨0, 32, 124⟩) (@Cash.Proof.epsR ℝ q3 q564) rfl
                                                 let q594 := Cash.Proof.leaf ⟨16, 0, 124⟩ q263
                                                 have q595 := @Cash.Proof.aj ℝ q3 q594 (Cash.Proof.leaf ⟨0, 32, 124⟩ q564)
                                                 have q596 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q591)) (Cash.Proof.mulL _ _ _ _ _ _ q592 q593 q595)
                                                 have q597 := @Cash.Proof.cLeaf ℝ q3 q564 (⟨32, 0, 124⟩) (⟨0, 32, 124⟩) rfl
                                                 have q598 := @Cash.Proof.left1 ℝ _ q582 q583 (Cash.Proof.leaf ⟨0, 32, 124⟩ q564) Cash.Proof.z q582 q597 (@Cash.Proof.azr ℝ q3 q582)
                                                 have q599 := Cash.Proof.left0 _ _ _ _ _ q598 (@Cash.Proof.aj ℝ q3 q582 q585)
                                                 have q600 := @Cash.Proof.aj ℝ q3 q594 (Cash.Proof.node q582 q585)
                                                 have q601 := Cash.Proof.hadd _ _ _ _ _ q587 q596 (Cash.Proof.right1 _ _ _ _ _ q599 q600)
                                                 have q602 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q560 q601 (@Cash.Proof.both ℝ _ _ _ q594 _ _ _ _ (@Cash.Proof.left0 ℝ _ _ q549 q594 _ _ (@Cash.Proof.ajs ℝ _ _ q594)
                                                   (@Cash.Proof.aj ℝ _ _ q549)) (@Cash.Proof.right0 ℝ _ q582 q585 _ _ _ (@Cash.Proof.aj ℝ _ _ q582) (@Cash.Proof.aj ℝ _ _ q585)) (@Cash.Proof.aj ℝ _ _ _))
                                                 let q604 := Cash.Proof.pre (Cash.L.Lg q334) 1 Cash.Proof.eps
                                                 let q605 := Cash.Proof.node (Cash.Proof.node q432 (Cash.Proof.leaf ⟨0, 1, 0⟩ q604)) q8
                                                 have q606 := @Cash.Proof.cLeaf ℝ q3 q431 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                 let q607 := Cash.Proof.leaf ⟨1, 0, 0⟩ q604
                                                 have q608 := Cash.Proof.left0 _ _ _ _ _ q606 (@Cash.Proof.azl ℝ q3 q607)
                                                 have q609 := Cash.Proof.both _ _ _ _ _ _ _ q608 q180 (@Cash.Proof.azr ℝ q3 q607)
                                                 have q610 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q338) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q6)
                                                   (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q334) q336 (@Cash.Proof.aj ℝ q3 q432 q8) q609
                                                 have q611 := @Cash.L.weaken ℝ _ q334 1 3 rfl (Cash.L.refute _ _ q370)
                                                 have q612 := @Cash.Proof.cLeaf ℝ q3 q604 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                 have q613 := @Cash.Proof.both ℝ _ q432 (Cash.Proof.leaf ⟨0, 1, 0⟩ q604) (Cash.Proof.leaf ⟨0, 1, 0⟩ q431) q607 Cash.Proof.z Cash.Proof.z Cash.Proof.z q435 q612
                                                   (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                 have q614 := Cash.Proof.both _ _ _ _ _ _ _ q613 q298 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                 have q616 := fun (q603 : Cash.L.D q605 3) => Cash.L.orClash _ _ _ _ q610 q611 (Cash.L.negD _ _ _ q614 q603)
                                                 have q617 := @Cash.L.unpackD ℝ q3 q605 Cash.Proof.Kind.eq (Cash.L.refute _ _ q616)
                                                 have q618 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 124⟩) (⟨0, 1, 124⟩) (@Cash.Proof.epsR ℝ q3 q7) rfl
                                                 have q619 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 124⟩) (⟨0, 1, 124⟩) (@Cash.Proof.epsR ℝ q3 q431) rfl
                                                 have q620 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 124⟩) (⟨1, 0, 124⟩) (@Cash.Proof.epsR ℝ q3 q604) (@Eq.refl Bool true)
                                                 let q621 := Cash.Proof.leaf ⟨0, 1, 124⟩ q431
                                                 let q622 := Cash.Proof.leaf ⟨1, 0, 124⟩ q604
                                                 have q623 := Cash.Proof.mulL _ _ _ _ _ _ q619 q620 (@Cash.Proof.aj ℝ q3 q621 q622)
                                                 let q624 := Cash.Proof.leaf ⟨0, 1, 124⟩ q7
                                                 have q625 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q621 q622) q624
                                                 have q626 := Cash.Proof.heqMul _ _ _ q617 (Cash.Proof.mulL _ _ _ _ _ _ q623 q618 q625)
                                                 have q627 := @Cash.Proof.aLeaf ℝ q3 q604 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                 have q628 := @Cash.Proof.cLeaf ℝ q3 q604 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                 have q629 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q445)
                                                 have q630 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q334) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q330) q332 q627 (Cash.Proof.left1 _ _ _ _ _ q628 q629)
                                                 have q631 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 249⟩) (⟨1, 0, 249⟩) (@Cash.Proof.epsR ℝ q3 q445) rfl
                                                 have q632 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 249⟩) (⟨0, 1, 124⟩) (@Cash.Proof.epsR ℝ q3 q604) rfl
                                                 let q633 := Cash.Proof.leaf ⟨1, 0, 249⟩ q445
                                                 have q634 := @Cash.Proof.aj ℝ q3 q633 (Cash.Proof.leaf ⟨0, 1, 124⟩ q604)
                                                 have q635 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q630)) (Cash.Proof.mulL _ _ _ _ _ _ q631 q632 q634)
                                                 have q636 := @Cash.Proof.cLeaf ℝ q3 q604 (⟨1, 0, 124⟩) (⟨0, 1, 124⟩) rfl
                                                 have q637 := @Cash.Proof.left1 ℝ _ q621 q622 (Cash.Proof.leaf ⟨0, 1, 124⟩ q604) Cash.Proof.z q621 q636 (@Cash.Proof.azr ℝ q3 q621)
                                                 have q638 := Cash.Proof.left0 _ _ _ _ _ q637 (@Cash.Proof.aj ℝ q3 q621 q624)
                                                 have q639 := @Cash.Proof.aj ℝ q3 q633 (Cash.Proof.node q621 q624)
                                                 have q640 := Cash.Proof.hadd _ _ _ _ _ q626 q635 (Cash.Proof.right1 _ _ _ _ _ q638 q639)
                                                 have q641 := @Cash.Proof.aLeaf ℝ q3 q7 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                 have q642 := @Cash.Proof.cLeaf ℝ q3 q7 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                 have q643 := @Cash.Proof.left1 ℝ _ q563 (Cash.Proof.leaf ⟨0, 2, 0⟩ q7) (Cash.Proof.leaf ⟨2, 0, 0⟩ q7) Cash.Proof.z q563 q642 (@Cash.Proof.azr ℝ q3 q563)
                                                 have q644 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q6) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q284) q286 q641 q643
                                                 have q645 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 124⟩) (⟨32, 0, 124⟩) (@Cash.Proof.epsR ℝ q3 q562) rfl
                                                 have q646 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨32, 0, 124⟩) (⟨0, 64, 124⟩) (@Cash.Proof.epsR ℝ q3 q7) rfl
                                                 let q647 := Cash.Proof.leaf ⟨32, 0, 124⟩ q562
                                                 have q648 := @Cash.Proof.aj ℝ q3 q647 (Cash.Proof.leaf ⟨0, 64, 124⟩ q7)
                                                 have q649 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q644)) (Cash.Proof.mulL _ _ _ _ _ _ q645 q646 q648)
                                                 have q650 := @Cash.Proof.aLeaf ℝ q3 q7 (⟨0, 1, 124⟩) (⟨0, 64, 124⟩) (⟨0, 13, 24⟩) rfl
                                                 let q651 := Cash.Proof.leaf ⟨0, 13, 24⟩ q7
                                                 have q652 := Cash.Proof.left1 _ _ _ _ _ q650 (@Cash.Proof.aj ℝ q3 q621 q651)
                                                 let q653 := Cash.Proof.node q621 q651
                                                 have q654 := Cash.Proof.right1 _ _ _ _ _ q652 (@Cash.Proof.aj ℝ q3 q647 q653)
                                                 have q655 := @Cash.Proof.aj ℝ q3 q633 (Cash.Proof.node q647 q653)
                                                 have q656 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q640 q649 (Cash.Proof.left1 _ _ _ _ _ q654 q655)
                                                 have q657 := @Cash.Proof.aLeaf ℝ q3 q479 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                 have q658 := @Cash.Proof.cLeaf ℝ q3 q479 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                 have q659 := @Cash.Proof.left1 ℝ _ q459 (Cash.Proof.leaf ⟨0, 2, 0⟩ q479) (Cash.Proof.leaf ⟨2, 0, 0⟩ q479) Cash.Proof.z q459 q658 (@Cash.Proof.azr ℝ q3 q459)
                                                 have q660 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q350) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q346) q348 q657 q659
                                                 have q661 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 124⟩) (⟨4, 0, 124⟩) (@Cash.Proof.epsR ℝ q3 q457) rfl
                                                 have q662 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨4, 0, 124⟩) (⟨0, 8, 124⟩) (@Cash.Proof.epsR ℝ q3 q479) rfl
                                                 let q663 := Cash.Proof.leaf ⟨4, 0, 124⟩ q457
                                                 let q664 := Cash.Proof.leaf ⟨0, 8, 124⟩ q479
                                                 have q665 := Cash.Proof.mulL _ _ _ _ _ _ q661 q662 (@Cash.Proof.aj ℝ q3 q663 q664)
                                                 have q666 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q660)) q665
                                                 have q667 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q656 q666 (@Cash.Proof.both ℝ _ q633 _ q663 q664 _ _ _ (@Cash.Proof.aj ℝ _ q633 q663) (@Cash.Proof.left1 ℝ _ q647 q653 q664 _ _
                                                   (@Cash.Proof.aj ℝ _ q653 q664) (@Cash.Proof.aj ℝ _ q647 _)) (@Cash.Proof.aj ℝ _ _ _))
                                                 have q668 := @Cash.Proof.cLeaf ℝ q3 q562 (⟨0, 32, 124⟩) (⟨32, 0, 124⟩) rfl
                                                 let q669 := Cash.Proof.node q550 (Cash.Proof.leaf ⟨0, 1, 3999⟩ q398)
                                                 have q670 := Cash.Proof.left1 _ _ _ _ _ q668 (@Cash.Proof.azr ℝ q3 q669)
                                                 have q671 := @Cash.Proof.aLeaf ℝ q3 q7 (⟨0, 32, 124⟩) (⟨0, 13, 24⟩) (⟨0, 97, 124⟩) rfl
                                                 let q672 := Cash.Proof.leaf ⟨0, 97, 124⟩ q7
                                                 have q673 := Cash.Proof.right1 _ _ _ _ _ q671 (@Cash.Proof.aj ℝ q3 q621 q672)
                                                 let q674 := Cash.Proof.node q621 q672
                                                 have q675 := Cash.Proof.right0 _ _ _ _ _ q673 (@Cash.Proof.aj ℝ q3 q674 q664)
                                                 let q676 := Cash.Proof.node q674 q664
                                                 have q677 := Cash.Proof.both _ _ _ _ _ _ _ q670 q675 (@Cash.Proof.aj ℝ q3 q669 q676)
                                                 let q678 := Cash.Proof.node q633 q663
                                                 let q679 := Cash.Proof.node q594 (Cash.Proof.leaf ⟨1, 0, 3999⟩ q316)
                                                 let q680 := Cash.Proof.node q678 q549
                                                 have q681 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q3 q549 q678) (@Cash.Proof.aj ℝ q3 q679 q680)
                                                 have q682 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q679 q680) (Cash.Proof.node q669 q676)
                                                 have q683 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q602 q667 (Cash.Proof.both _ _ _ _ _ _ _ q681 q677 q682)
                                                 have q684 := @Cash.Proof.cLeaf ℝ q3 q445 (⟨0, 1, 249⟩) (⟨1, 0, 249⟩) rfl
                                                 have q685 := @Cash.Proof.cLeaf ℝ q3 q457 (⟨0, 4, 124⟩) (⟨4, 0, 124⟩) rfl
                                                 have q686 := @Cash.Proof.both ℝ _ q453 q471 q633 q663 Cash.Proof.z Cash.Proof.z Cash.Proof.z q684 q685 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                 have q687 := @Cash.Proof.cLeaf ℝ q3 q477 (⟨0, 8, 124⟩) (⟨8, 0, 124⟩) rfl
                                                 have q688 := @Cash.Proof.both ℝ _ q502 q499 q678 q549 Cash.Proof.z Cash.Proof.z Cash.Proof.z q686 q687 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                 have q689 := @Cash.Proof.cLeaf ℝ q3 q263 (⟨0, 16, 124⟩) (⟨16, 0, 124⟩) rfl
                                                 have q690 := @Cash.Proof.cLeaf ℝ q3 q316 (⟨0, 1, 3999⟩) (⟨1, 0, 3999⟩) rfl
                                                 have q691 := @Cash.Proof.both ℝ _ q310 q521 q594 (Cash.Proof.leaf ⟨1, 0, 3999⟩ q316) Cash.Proof.z Cash.Proof.z Cash.Proof.z q689 q690 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                 have q692 := Cash.Proof.both _ _ _ _ _ _ _ q691 q688 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                 have q693 := @Cash.Proof.cLeaf ℝ q3 q431 (⟨1, 0, 124⟩) (⟨0, 1, 124⟩) rfl
                                                 have q694 := @Cash.Proof.aLeaf ℝ q3 q7 (⟨0, 28, 124⟩) (⟨0, 97, 124⟩) (⟨0, 1, 0⟩) rfl
                                                 have q695 := Cash.Proof.both _ _ _ _ _ _ _ q693 q694 (@Cash.Proof.azl ℝ q3 q183)
                                                 have q696 := @Cash.Proof.cLeaf ℝ q3 q479 (⟨8, 0, 124⟩) (⟨0, 8, 124⟩) rfl
                                                 have q697 := @Cash.Proof.both ℝ _ q516 q497 q674 q664 q183 Cash.Proof.z q183 q695 q696 (@Cash.Proof.azr ℝ q3 q183)
                                                 have q698 := @Cash.Proof.cLeaf ℝ q3 q266 (⟨16, 0, 124⟩) (⟨0, 16, 124⟩) rfl
                                                 have q699 := @Cash.Proof.cLeaf ℝ q3 q398 (⟨1, 0, 3999⟩) (⟨0, 1, 3999⟩) rfl
                                                 have q700 := @Cash.Proof.both ℝ _ q307 (Cash.Proof.leaf ⟨1, 0, 3999⟩ q398) q550 (Cash.Proof.leaf ⟨0, 1, 3999⟩ q398) Cash.Proof.z Cash.Proof.z Cash.Proof.z q698 q699
                                                   (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                 have q701 := Cash.Proof.both _ _ _ _ _ _ _ q700 q697 (@Cash.Proof.azl ℝ q3 q183)
                                                 have q702 := Cash.Proof.both _ _ _ _ _ _ _ q692 q701 (@Cash.Proof.azl ℝ q3 q183)
                                                 have q705 := fun (q1 : ¬1 ≤ Stage.precision p) => have q407 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normOne ℝ _) q391
                                                   (@Cash.Proof.aj ℝ _ _ _)) (Cash.Proof.negLE _ _ _ q1) :); have q408 := (Cash.L.negD _ _ 1 (@Cash.Proof.both ℝ _ _ _ _ q315 _ _ _ q102 q395 (@Cash.Proof.azl ℝ q3 Cash.Proof.z))
                                                   (Cash.L.packD _ _ q407) :); have q410 := (fun (q313 : Cash.L.D q317 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q315)
                                                   (@Cash.L.linkOne ℝ q3 Cash.L.Rules.realLaw) q318 (@Cash.Proof.azr ℝ q3 q317) _ _ 2 _ (Cash.L.refute _ _ q405) q406 q408 q313 rfl :); have q411 := (@Cash.L.unpackD ℝ q3 (Cash.Proof.leaf
                                                   ⟨0, 1, 0⟩ q316) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q400 (Cash.L.refute _ _ q410)) :); have q413 := (Cash.Proof.hmul _ _ _ _ _ q411 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 3999⟩) rfl) q412 :);
                                                   have q427 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q413 (Cash.Proof.heqMul _ _ _ q423 q426) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) :);
                                                   have q428 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q312 q427 (@Cash.Proof.both ℝ _ q310 _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ q310 _) (@Cash.Proof.left0 ℝ _ q307 q308 _ _ _
                                                   (@Cash.Proof.aj ℝ _ q307 _) (@Cash.Proof.aj ℝ _ _ q308)) (@Cash.Proof.aj ℝ _ _ _)) :); have q528 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q428 q511
                                                   (Cash.Proof.both _ _ _ _ _ _ _ q525 q520 q527) :); have q542 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q260 q528 q541 :);
                                                   have q703 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q542 q683 q702 :); have q704 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q198 q703 q298 :);
                                                   (Cash.Proof.hfalse q704 :)
                                                 exact Classical.byContradiction q705))
  bound_z := by
    change ∀ z i, |poseZ f z i| ≤ _
    (suffices q0 : ∀ {x9 : Stage}, ∀ (x10 : Step x9), ∀ (z : Node x9), ∀ (i : Fin (Stage.e x9).d), @LE.le ℝ _ (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ (Step.posZ x10 z i)) (Stage.precision x9) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q19 := fixed ℝ
        let q20 := Arr (Axes p) q19
        let q36 := GermKit.U.standard Type
        have q66 := fun (q1 : ShelfModel.Stage) => have q64 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q61 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Step (q2 (q4.run i))) (q6 : Rep q4.stage f q5) =>
          have q56 := (fun (q7 : NSA.Obj.El (Points p)) (q8 : Reidx q4.stage) (q9 : (i : ShelfModel.Sample) → Node (q2 (q4.run (q8.run i)))) (q10 : Rep q8.stage q7 q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Stage)
          (fixed Stage) _ p _ (fun i => q2 (q4.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q4) q8) :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (bands._proof_1 p) _ q11 :);
          have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (bands p) _ (fun i => (Stage.e (q2 (q4.run (q8.run i)))).d) (@Transfer.Prog.models_empty q8.stage) q12 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Fin ρ.2) _ _ q13 :); have q54 : (∀ (q15 : NSA.Obj.El (Axes p)) (q16 : Reidx q8.stage) (q17 : (i : ShelfModel.Sample) → Fin (Stage.e (q2 (q4.run (q8.run (q16.run i))))).d), Rep q16.stage (α := fun (i : ShelfModel.Sample) => Fin
                                 (Stage.e (q2 (q4.run (q8.run (q16.run i))))).d) q15 q17 → Transfer.Tr q16.stage (Transfer.Prog.readProp ((_ : (_ : Unit) × ℝ) × ℝ) (fun (ρ : (_ : (_ : Unit) × ℝ) × ℝ) => ρ.fst (β := fun
                                 (ρ : (_ : Unit) × ℝ) => ℝ).snd (β := fun (ρ : Unit) => ℝ) ≤ ρ.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ)) (Transfer.Prog.push ((_ : Unit) × ℝ) (fun (ρ : (_ : Unit) × ℝ) => ℝ) q19 (Transfer.Prog.push Unit (fun
                                 (ρ : Unit) => ℝ) q19 Transfer.Prog.empty |ieval (ieval (poseZ f) q7) q15|) (reso p))) fun (i : ShelfModel.Sample) => LE.le (α := ℝ) (Sigma.snd (β := fun (ρ : Unit) => ℝ) (Sigma.fst (β := fun
                                 (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () |Step.posZ (q5 (q8.run (q16.run i))) (q9 (q16.run i)) (q17 i)|) (Stage.precision (q2 (q4.run
                                 (q8.run (q16.run i))))))) : ℝ) (Sigma.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () |Step.posZ (q5 (q8.run (q16.run i))) (q9
                                 (q16.run i)) (q17 i)|) (Stage.precision (q2 (q4.run (q8.run (q16.run i)))))) : ℝ)) := (fun (q15 : NSA.Obj.El (Axes p)) (q16 : Reidx q8.stage) (q17 : (i : ShelfModel.Sample) → Fin (Stage.e (q2 (q4.run (q8.run
          (q16.run i))))).d) (q18 : Rep q16.stage q15 q17) => let q21 := (ieval (ieval (poseZ f) q7) q15 :); have q22 := (@internal_abs ℝ Real.linearOrder Real.instAddGroup q21 :); have q30 := (fun (q23 : ShelfModel.Stage) =>
          have q28 := (fun (q24 : ShelfModel.Sample → ℝ) (q25 : Rep q23 q21 q24) => have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q19 _ q21 _ q24 (@Transfer.Prog.models_empty q23) q25 :); have q27 := (Transfer.Prog.fits _ (fun ρ =>
          ℝ) (fun ρ => |ρ.2|) _ q19 _ q26 (@Transfer.tr_std q23 Type ℝ) :); (Transfer.doneBase q23 _ q27 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23 Type ℝ) q28 :) :); have q31 := (@ieval._proof_1 (Axes p) q19 (ieval
          (poseZ f) q7) q15 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q8.run (q16.run i)))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q4) q8) q16) :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (bands._proof_1 p) _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (bands p) _ (fun i => (Stage.e (q2 (q4.run (q8.run
          (q16.run i))))).d) (@Transfer.Prog.models_empty q16.stage) q33 :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q34 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q36 _ (Axes p) _ (fun i => Fin
          (Stage.e (q2 (q4.run (q8.run (q16.run i))))).d) (@Transfer.Prog.models_empty q16.stage) q35 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q36 _ q19 _ (fun i => ℝ) q37 (@Transfer.tr_std q16.stage Type ℝ) :);
          have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (@poseZ._proof_1 p f) _ (@Transfer.Prog.models_push _ _ _ _ _ f _ _ q32 (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f q5 q6 q8) q16)) :); have q40 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q36 _ (Points p) _ (fun i => Node (q2 (q4.run (q8.run (q16.run i))))) (@Transfer.Prog.models_empty q16.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q32) :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q38 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q36 _ q20 _ (fun i => Fin (Stage.e (q2 (q4.run (q8.run (q16.run i))))).d → ℝ) q40 q41 :); have q43 := (@Transfer.Prog.models_push q16.stage
          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (Points p) q20) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q36 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q36 Transfer.Prog.empty
          (Points p)) q20) (poseZ f) (fun i => ⟨⟨PUnit.unit, Node (q2 (q4.run (q8.run (q16.run i))))⟩, Fin (Stage.e (q2 (q4.run (q8.run (q16.run i))))).d → ℝ⟩) (fun i => Step.posZ (q5 (q8.run (q16.run i)))) q42 q39 :);
          have q44 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Points p) _ q7 _ (fun i => q9 (q16.run i)) q43 (Rep.reidx q10 q16) :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (Points p) q20
          (poseZ f) q7) _ q44 :); have q46 := (@Transfer.Prog.models_push q16.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q20 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q36
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q36 Transfer.Prog.empty (Axes p)) q19) (ieval (poseZ f) q7) (fun i => ⟨⟨PUnit.unit, Fin (Stage.e (q2 (q4.run (q8.run (q16.run i))))).d⟩, ℝ⟩) (fun i => Step.posZ (q5 (q8.run
          (q16.run i))) (q9 (q16.run i))) q38 q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Axes p) _ q15 _ q17 q46 q18 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q19 _ q21 _ (fun i => Step.posZ (q5
          (q8.run (q16.run i))) (q9 (q16.run i)) (q17 i)) (@Transfer.Prog.models_empty q16.stage) (Transfer.Prog.rep_read _ _ _ _ _ q31 _ q47) :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q30) _ q48 :);
          have q50 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q19 _ (|q21|) _ (fun i => |Step.posZ (q5 (q8.run (q16.run i))) (q9 (q16.run i)) (q17 i)|) (@Transfer.Prog.models_empty q16.stage) (Transfer.rep_rewrite _ _ _ q22 _ _ q49) :);
          have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (reso._proof_1 p) _ q32 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q19 _ (reso p) _ (fun i => Stage.precision (q2 (q4.run (q8.run (q16.run i))))) q50 q51 :);
          (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q52 :) :); (@Transfer.tr_all q8.stage (Axes p) (fun i => Fin (Stage.e (q2 (q4.run (q8.run i)))).d) (fun i => |ieval (ieval (poseZ f) q7) i| ≤ reso p) (fun i i_1 => |Step.posZ
          (q5 (q8.run i)) (q9 i) i_1| ≤ Stage.precision (q2 (q4.run (q8.run i)))) q14 q54 :) :); have q57 := (Transfer.tr_all _ _ (fun z => ∀ (i : NSA.Obj.El (Axes p)), |ieval (ieval (poseZ f) z) i| ≤ reso p) (fun i z => ∀ (i_1 : Fin
          (Stage.e (q2 (q4.run i))).d), |Step.posZ (q5 i) z i_1| ≤ Stage.precision (q2 (q4.run i))) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty _)
          (@Rep.reidx q1 _ _ p q2 q3 q4))) q56 :); have q59 := (fun (q58 : ShelfModel.Sample) => @q0 (q2 (q4.run q58)) (q5 q58) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q57 q59) :) :); have q62 := (Transfer.Prog.models_push _
          (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q63 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q62 :); (Transfer.discharge _ _ _ _ _ q63 q61 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q64 :)
        exact Transfer.doneClose _ _ q66); rename_i qc0; clear p a f qc0 laser; intro p f)
    exact fun z i => (f.posZ_bound z i).trans (by (set_option backward.isDefEq.respectTransparency false in
                                                   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 3)
                                                   let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                   let q5 := Cash.Proof.pre (Stage.precision p) 1 Cash.Proof.eps
                                                   let q6 := Cash.Proof.leaf ⟨1, 0, 0⟩ q5
                                                   let q7 := Cash.Proof.pre (Cash.L.Lg q6) 1 Cash.Proof.eps
                                                   let q8 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
                                                   have q9 := @Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)
                                                   have q10 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 5, 0⟩) (⟨5, 0, 0⟩) rfl
                                                   have q11 := Cash.Proof.left0 _ _ _ _ _ q10 (@Cash.Proof.azl ℝ q4 q6)
                                                   let q14 : ℝ := Nat.cast (Stage.A p)
                                                   let q15 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q14 4000 Cash.Proof.eps)
                                                   have q16 := Cash.Proof.preB q14 _ _ _ 2000 2000 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                   have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 rfl
                                                   let q19 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q14 2000 Cash.Proof.eps)
                                                   have q20 := Cash.Proof.preB q14 _ _ _ 1000 1000 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                   have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q20 rfl
                                                   let q23 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q14 1000 Cash.Proof.eps)
                                                   have q24 := Cash.Proof.preB q14 _ _ _ 500 500 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                   have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q24 rfl
                                                   let q27 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q14 500 Cash.Proof.eps)
                                                   have q28 := Cash.Proof.preB q14 _ _ _ 250 250 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                   have q29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q28 rfl
                                                   let q31 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q14 250 Cash.Proof.eps)
                                                   have q32 := Cash.Proof.preB q14 _ _ _ 125 125 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                   have q33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q32 rfl
                                                   let q35 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q14 125 Cash.Proof.eps)
                                                   have q36 := Cash.Proof.preB q14 _ _ _ 124 1 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                   have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q36 rfl
                                                   let q39 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q14 124 Cash.Proof.eps)
                                                   have q40 := Cash.Proof.preB q14 _ _ _ 62 62 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                   have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q40 rfl
                                                   let q43 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q14 62 Cash.Proof.eps)
                                                   have q44 := Cash.Proof.preB q14 _ _ _ 31 31 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                   have q45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q44 rfl
                                                   let q47 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q14 31 Cash.Proof.eps)
                                                   have q48 := Cash.Proof.preB q14 _ _ _ 30 1 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                   have q49 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q48 rfl
                                                   let q51 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q14 30 Cash.Proof.eps)
                                                   have q52 := Cash.Proof.preB q14 _ _ _ 15 15 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                   have q53 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q52 rfl
                                                   let q55 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q14 15 Cash.Proof.eps)
                                                   have q56 := Cash.Proof.preB q14 _ _ _ 14 1 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                   have q57 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q56 rfl
                                                   let q59 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q14 14 Cash.Proof.eps)
                                                   have q60 := Cash.Proof.preB q14 _ _ _ 7 7 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                   have q61 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q60 rfl
                                                   let q63 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q14 7 Cash.Proof.eps)
                                                   have q64 := Cash.Proof.preB q14 _ _ _ 6 1 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                   have q65 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q64 rfl
                                                   let q67 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q14 6 Cash.Proof.eps)
                                                   have q68 := Cash.Proof.preB q14 _ _ _ 3 3 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                   have q69 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q68 rfl
                                                   let q71 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q14 3 Cash.Proof.eps)
                                                   have q72 := Cash.Proof.preB q14 _ _ _ 2 1 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                   have q73 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q72 rfl
                                                   let q75 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q14 2 Cash.Proof.eps)
                                                   have q76 := Cash.Proof.preB q14 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                   have q77 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q76 rfl
                                                   let q79 := Cash.Proof.pre q14 1 Cash.Proof.eps
                                                   let q80 := Cash.Proof.leaf ⟨1, 0, 0⟩ q79
                                                   let q81 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 500 Cash.Proof.eps)
                                                   have q83 := Cash.Proof.preB (Stage.N p) _ _ _ 250 250 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                   have q84 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q83 rfl
                                                   let q86 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 250 Cash.Proof.eps)
                                                   have q87 := Cash.Proof.preB (Stage.N p) _ _ _ 125 125 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                   have q88 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q87 rfl
                                                   let q90 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 125 Cash.Proof.eps)
                                                   have q91 := Cash.Proof.preB (Stage.N p) _ _ _ 124 1 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                   have q92 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q91 rfl
                                                   let q94 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 124 Cash.Proof.eps)
                                                   have q95 := Cash.Proof.preB (Stage.N p) _ _ _ 62 62 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                   have q96 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q95 rfl
                                                   let q98 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 62 Cash.Proof.eps)
                                                   have q99 := Cash.Proof.preB (Stage.N p) _ _ _ 31 31 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                   have q100 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q99 rfl
                                                   let q102 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 31 Cash.Proof.eps)
                                                   have q103 := Cash.Proof.preB (Stage.N p) _ _ _ 30 1 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                   have q104 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q103 rfl
                                                   let q106 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 30 Cash.Proof.eps)
                                                   have q107 := Cash.Proof.preB (Stage.N p) _ _ _ 15 15 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                   have q108 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q107 rfl
                                                   let q110 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 15 Cash.Proof.eps)
                                                   have q111 := Cash.Proof.preB (Stage.N p) _ _ _ 14 1 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                   have q112 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q111 rfl
                                                   let q114 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 14 Cash.Proof.eps)
                                                   have q115 := Cash.Proof.preB (Stage.N p) _ _ _ 7 7 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                   have q116 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q115 rfl
                                                   let q118 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 7 Cash.Proof.eps)
                                                   have q119 := Cash.Proof.preB (Stage.N p) _ _ _ 6 1 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                   have q120 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q119 rfl
                                                   let q122 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 6 Cash.Proof.eps)
                                                   have q123 := Cash.Proof.preB (Stage.N p) _ _ _ 3 3 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                   have q124 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q123 rfl
                                                   let q126 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 3 Cash.Proof.eps)
                                                   have q127 := Cash.Proof.preB (Stage.N p) _ _ _ 2 1 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                   have q128 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q127 rfl
                                                   let q130 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 2 Cash.Proof.eps)
                                                   have q131 := Cash.Proof.preB (Stage.N p) _ _ _ 1 1 (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps)
                                                   have q132 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q131 rfl
                                                   let q134 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Stage.N p) 1 Cash.Proof.eps)
                                                   let q136 : ℝ := Cash.Proof.pre (Nat.cast p.n) 1 Cash.Proof.eps
                                                   let q137 := Cash.Proof.leaf ⟨1, 0, 0⟩ q136
                                                   have q138 := @Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                                   have q139 := Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨2, 0, 0⟩) (⟨32, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                   have q140 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) rfl
                                                   have q141 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                   have q142 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                                                   have q143 := Cash.L.assemble _ _ _ _ _ _ (@Cash.L.assemble ℝ _ _ _ _ _ _ _ _ q138 q138 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl)
                                                     (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl) (@Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) (@Cash.L.assemble ℝ _ _ _ _ _ _ _ _ q138 q138 (@Cash.Proof.hpos ℝ q4
                                                     (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl) (@Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl))
                                                     (@Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl) q141 q142
                                                   have q144 := Cash.L.assemble _ _ _ _ _ _ q143 q138 (@Cash.Proof.hpos ℝ q4 (⟨16, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q139 q140
                                                   have q145 := Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (⟨1024, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                   have q146 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) (⟨10, 0, 0⟩) rfl
                                                   have q147 := Cash.L.assemble _ _ _ _ _ _ q144 q144 (@Cash.Proof.hpos ℝ q4 (⟨32, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨32, 0, 0⟩) rfl) q145 q146
                                                   have q148 := Cash.Proof.mLeaf _ _ _ (⟨1024, 0, 0⟩) (⟨1024, 0, 0⟩) (⟨1048576, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                   have q149 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨20, 0, 0⟩) rfl
                                                   have q150 := Cash.L.assemble _ _ _ _ _ _ q147 q147 (@Cash.Proof.hpos ℝ q4 (⟨1024, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨1024, 0, 0⟩) rfl) q148 q149
                                                   have q151 := Cash.Proof.mLeaf _ _ _ (⟨1048576, 0, 0⟩) (⟨1048576, 0, 0⟩) (⟨1099511627776, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                   have q152 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨20, 0, 0⟩) (⟨20, 0, 0⟩) (⟨40, 0, 0⟩) rfl
                                                   have q153 := Cash.L.assemble _ _ _ _ _ _ q150 q150 (@Cash.Proof.hpos ℝ q4 (⟨1048576, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨1048576, 0, 0⟩) rfl) q151 q152
                                                   have q154 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 1099511627776, 0⟩) (⟨1099511627776, 0, 0⟩) rfl
                                                   have q155 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ Cash.Proof.eps) q137 (Cash.Proof.leaf ⟨1099511627776, 0, 0⟩ Cash.Proof.eps) Cash.Proof.z q137 q154
                                                     (@Cash.Proof.azl ℝ q4 q137)
                                                   have q156 := @Cash.Proof.hpos ℝ q4 (⟨1099511627776, 0, 0⟩) rfl
                                                   have q157 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨1099511627776, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                   have q158 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl)
                                                   have q159 := @Cash.Proof.hpos ℝ q4 (⟨1, 0, 1099511627775⟩) rfl
                                                   have q160 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q4 2)
                                                   have q161 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                   have q162 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q160 q161) q141
                                                   have q163 := Cash.Proof.powSucc _ _ _ _ _ q162 (@Cash.Proof.normNat ℝ q4 2) q139
                                                   have q164 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q163 q145) q148
                                                   have q165 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) rfl
                                                   have q166 := Cash.Proof.normNeg _ _ _ (Cash.Proof.powDouble _ _ _ _ q164 q151) q165
                                                   have q167 := @Cash.Proof.ajs ℝ q4 q137 (Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ Cash.Proof.eps)
                                                   have q168 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast p.n)) q166 q167
                                                   have q169 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q168 (Stage.lower p)
                                                   have q170 := @Cash.Proof.cLeaf ℝ q4 q136 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q171 := Cash.Proof.both _ _ _ _ _ _ _ q154 q170 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q172 := Cash.Proof.mLeaf _ _ _ (⟨1099511627776, 0, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                   have q173 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨0, 1, 1099511627775⟩) (@Cash.Proof.epsR ℝ q4 q136) rfl
                                                   have q174 := Cash.Proof.mulL _ _ _ _ _ _ q172 q173 (@Cash.Proof.aj ℝ _ _ _)
                                                   have q175 := Cash.L.posScaleD _ _ _ 6 q159 q174 (Cash.L.negD _ _ 5 q171 (Cash.L.packD _ _ q169))
                                                   have q176 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q177 := @Cash.Proof.cLeaf ℝ q4 q136 (⟨0, 1, 1099511627775⟩) (⟨1, 0, 1099511627775⟩) rfl
                                                   have q178 := Cash.Proof.both _ _ _ _ _ _ _ q176 q177 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q179 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                   have q180 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1099511627775⟩) (⟨1099511627776, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q136) rfl
                                                   have q181 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ Cash.Proof.eps) q137
                                                   have q182 := Cash.L.posScaleD _ _ _ 5 q156 (Cash.Proof.mulL _ _ _ _ _ _ q179 q180 q181) (Cash.L.negD _ _ _ q178 q175)
                                                   have q183 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 40, 0⟩) (⟨40, 0, 0⟩) rfl
                                                   let q184 := Cash.Proof.pre (Cash.L.Lg q137) 1 Cash.Proof.eps
                                                   let q185 := Cash.Proof.leaf ⟨1, 0, 0⟩ q184
                                                   have q186 := Cash.Proof.left1 _ _ _ _ _ q183 (@Cash.Proof.azr ℝ q4 q185)
                                                   let q187 := Cash.Proof.node q185 (Cash.Proof.leaf ⟨0, 40, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                   have q189 := fun (q135 : Cash.L.D q137 (nat_lit 6)) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q137) q153 q155 q186 _ _ _ _ q135
                                                     (Cash.L.posScaleD _ _ _ 1 q156 q157 q158) q182 (@Cash.L.topD ℝ q4 q187) (@Eq.refl Bool true)
                                                   have q190 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Stage.N p) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q191 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (Stage.N p)) q190
                                                   have q192 := @Cash.Proof.ajs ℝ q4 q137 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Stage.N p) 1 Cash.Proof.eps))
                                                   have q193 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast p.n)) q191 q192
                                                   have q194 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q193 (Stage.cast_N p)
                                                   have q195 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Stage.N p) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q196 := Cash.Proof.both _ _ _ _ _ _ _ q195 q170 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q197 := @Cash.Proof.cLeaf ℝ q4 q136 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q198 := Cash.Proof.both _ _ _ _ _ _ _ q190 q197 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q199 := Cash.L.negD _ _ 4 q198 (Cash.L.negD _ _ 4 q196 (Cash.L.packD _ _ q194))
                                                   have q200 := Cash.Proof.left0 _ _ _ _ _ q195 (@Cash.Proof.azl ℝ q4 q137)
                                                   let q201 := Cash.Proof.pre (Cash.L.Lg q134) 1 Cash.Proof.eps
                                                   have q202 := @Cash.Proof.cLeaf ℝ q4 q201 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q203 := Cash.Proof.left1 _ _ _ _ _ q202 (@Cash.Proof.azr ℝ q4 q185)
                                                   let q204 := Cash.Proof.leaf ⟨0, 1, 0⟩ q201
                                                   let q205 := Cash.Proof.node q185 q204
                                                   have q207 := fun (q133 : Cash.L.D q134 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q137)
                                                     (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q134) q200 q203 _ _ 4 _ (Cash.L.refute _ _ q189) q133 q199 (@Cash.L.topD ℝ q4 q205) (@Eq.refl Bool true)
                                                   have q209 := fun (q129 : Cash.L.D q130 6) => Cash.L.Product.conflict _ _ _ q132 _ _ _ (Cash.L.refute _ _ q207) (Cash.L.refute _ _ q207) q129 rfl
                                                   have q211 := fun (q125 : Cash.L.D q126 6) => Cash.L.Product.conflict _ _ _ q128 _ _ _ (Cash.L.refute _ _ q209) (Cash.L.refute _ _ q207) q125 rfl
                                                   have q213 := fun (q121 : Cash.L.D q122 6) => Cash.L.Product.conflict _ _ _ q124 _ _ _ (Cash.L.refute _ _ q211) (Cash.L.refute _ _ q211) q121 rfl
                                                   have q215 := fun (q117 : Cash.L.D q118 6) => Cash.L.Product.conflict _ _ _ q120 _ _ _ (Cash.L.refute _ _ q213) (Cash.L.refute _ _ q207) q117 rfl
                                                   have q217 := fun (q113 : Cash.L.D q114 6) => Cash.L.Product.conflict _ _ _ q116 _ _ _ (Cash.L.refute _ _ q215) (Cash.L.refute _ _ q215) q113 rfl
                                                   have q219 := fun (q109 : Cash.L.D q110 6) => Cash.L.Product.conflict _ _ _ q112 _ _ _ (Cash.L.refute _ _ q217) (Cash.L.refute _ _ q207) q109 rfl
                                                   have q221 := fun (q105 : Cash.L.D q106 6) => Cash.L.Product.conflict _ _ _ q108 _ _ _ (Cash.L.refute _ _ q219) (Cash.L.refute _ _ q219) q105 rfl
                                                   have q223 := fun (q101 : Cash.L.D q102 6) => Cash.L.Product.conflict _ _ _ q104 _ _ _ (Cash.L.refute _ _ q221) (Cash.L.refute _ _ q207) q101 rfl
                                                   have q225 := fun (q97 : Cash.L.D q98 6) => Cash.L.Product.conflict _ _ _ q100 _ _ _ (Cash.L.refute _ _ q223) (Cash.L.refute _ _ q223) q97 rfl
                                                   have q227 := fun (q93 : Cash.L.D q94 6) => Cash.L.Product.conflict _ _ _ q96 _ _ _ (Cash.L.refute _ _ q225) (Cash.L.refute _ _ q225) q93 rfl
                                                   have q229 := fun (q89 : Cash.L.D q90 6) => Cash.L.Product.conflict _ _ _ q92 _ _ _ (Cash.L.refute _ _ q227) (Cash.L.refute _ _ q207) q89 rfl
                                                   have q231 := fun (q85 : Cash.L.D q86 6) => Cash.L.Product.conflict _ _ _ q88 _ _ _ (Cash.L.refute _ _ q229) (Cash.L.refute _ _ q229) q85 rfl
                                                   have q233 := fun (q82 : Cash.L.D q81 6) => Cash.L.Product.conflict _ _ _ q84 _ _ _ (Cash.L.refute _ _ q231) (Cash.L.refute _ _ q231) q82 rfl
                                                   have q234 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q4 (Stage.N p))
                                                   have q235 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q234 q132) (@Cash.Proof.normAtom ℝ q4 (Stage.N p)) q128
                                                   have q236 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q235 q124) (@Cash.Proof.normAtom ℝ q4 (Stage.N p)) q120
                                                   have q237 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q236 q116) (@Cash.Proof.normAtom ℝ q4 (Stage.N p)) q112
                                                   have q238 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q237 q108) (@Cash.Proof.normAtom ℝ q4 (Stage.N p)) q104
                                                   have q239 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q238 q100) q96
                                                   have q240 := Cash.Proof.powSucc _ _ _ _ _ q239 (@Cash.Proof.normAtom ℝ q4 (Stage.N p)) q92
                                                   have q241 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q240 q88) q84
                                                   have q242 := @Cash.Proof.cLeaf ℝ q4 q79 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q243 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q14) q242
                                                   have q244 := @Cash.Proof.aj ℝ q4 q81 (Cash.Proof.leaf ⟨0, 1, 0⟩ q79)
                                                   have q245 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q241 q243 q244) (Stage.cast_A p)
                                                   have q246 := @Cash.Proof.cLeaf ℝ q4 q79 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q247 := Cash.Proof.left1 _ _ _ _ _ q246 (@Cash.Proof.azr ℝ q4 q81)
                                                   let q248 := Cash.Proof.pre (Cash.L.Lg q80) 1 Cash.Proof.eps
                                                   have q249 := @Cash.Proof.cLeaf ℝ q4 q248 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   let q250 := Cash.Proof.pre (Cash.L.Lg q81) 1 Cash.Proof.eps
                                                   have q251 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q250)
                                                   have q252 := @Cash.Proof.cLeaf ℝ q4 q248 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q253 := @Cash.Proof.cLeaf ℝ q4 q250 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q254 := Cash.Proof.both _ _ _ _ _ _ _ q252 q253 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   let q255 := Cash.Proof.leaf ⟨1, 0, 0⟩ q248
                                                   let q256 := Cash.Proof.node q255 (Cash.Proof.leaf ⟨0, 1, 0⟩ q250)
                                                   have q258 := fun (q78 : Cash.L.D q80 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q81) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q80) q247
                                                     (Cash.Proof.left0 _ _ _ _ _ q249 q251) _ _ 4 7 (Cash.L.refute _ _ q233) q78 (Cash.L.packD _ _ q245) (Cash.L.negD _ _ _ q254 (@Cash.L.topD ℝ q4 q256)) (@Eq.refl Bool true)
                                                   have q260 := fun (q74 : Cash.L.D q75 6) => Cash.L.Product.conflict _ _ _ q77 _ _ _ (Cash.L.refute _ _ q258) (Cash.L.refute _ _ q258) q74 rfl
                                                   have q262 := fun (q70 : Cash.L.D q71 6) => Cash.L.Product.conflict _ _ _ q73 _ _ _ (Cash.L.refute _ _ q260) (Cash.L.refute _ _ q258) q70 rfl
                                                   have q264 := fun (q66 : Cash.L.D q67 6) => Cash.L.Product.conflict _ _ _ q69 _ _ _ (Cash.L.refute _ _ q262) (Cash.L.refute _ _ q262) q66 rfl
                                                   have q266 := fun (q62 : Cash.L.D q63 6) => Cash.L.Product.conflict _ _ _ q65 _ _ _ (Cash.L.refute _ _ q264) (Cash.L.refute _ _ q258) q62 rfl
                                                   have q268 := fun (q58 : Cash.L.D q59 6) => Cash.L.Product.conflict _ _ _ q61 _ _ _ (Cash.L.refute _ _ q266) (Cash.L.refute _ _ q266) q58 rfl
                                                   have q270 := fun (q54 : Cash.L.D q55 6) => Cash.L.Product.conflict _ _ _ q57 _ _ _ (Cash.L.refute _ _ q268) (Cash.L.refute _ _ q258) q54 rfl
                                                   have q272 := fun (q50 : Cash.L.D q51 6) => Cash.L.Product.conflict _ _ _ q53 _ _ _ (Cash.L.refute _ _ q270) (Cash.L.refute _ _ q270) q50 rfl
                                                   have q274 := fun (q46 : Cash.L.D q47 6) => Cash.L.Product.conflict _ _ _ q49 _ _ _ (Cash.L.refute _ _ q272) (Cash.L.refute _ _ q258) q46 rfl
                                                   have q276 := fun (q42 : Cash.L.D q43 6) => Cash.L.Product.conflict _ _ _ q45 _ _ _ (Cash.L.refute _ _ q274) (Cash.L.refute _ _ q274) q42 rfl
                                                   have q278 := fun (q38 : Cash.L.D q39 6) => Cash.L.Product.conflict _ _ _ q41 _ _ _ (Cash.L.refute _ _ q276) (Cash.L.refute _ _ q276) q38 rfl
                                                   have q280 := fun (q34 : Cash.L.D q35 6) => Cash.L.Product.conflict _ _ _ q37 _ _ _ (Cash.L.refute _ _ q278) (Cash.L.refute _ _ q258) q34 rfl
                                                   have q282 := fun (q30 : Cash.L.D q31 6) => Cash.L.Product.conflict _ _ _ q33 _ _ _ (Cash.L.refute _ _ q280) (Cash.L.refute _ _ q280) q30 rfl
                                                   have q284 := fun (q26 : Cash.L.D q27 6) => Cash.L.Product.conflict _ _ _ q29 _ _ _ (Cash.L.refute _ _ q282) (Cash.L.refute _ _ q282) q26 rfl
                                                   have q286 := fun (q22 : Cash.L.D q23 6) => Cash.L.Product.conflict _ _ _ q25 _ _ _ (Cash.L.refute _ _ q284) (Cash.L.refute _ _ q284) q22 rfl
                                                   have q288 := fun (q18 : Cash.L.D q19 6) => Cash.L.Product.conflict _ _ _ q21 _ _ _ (Cash.L.refute _ _ q286) (Cash.L.refute _ _ q286) q18 rfl
                                                   have q290 := fun (q13 : Cash.L.D q15 6) => Cash.L.Product.conflict _ _ _ q17 _ _ _ (Cash.L.refute _ _ q288) (Cash.L.refute _ _ q288) q13 rfl
                                                   have q291 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q4 q14)
                                                   have q292 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q291 q77) (@Cash.Proof.normAtom ℝ q4 q14) q73
                                                   have q293 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q292 q69) (@Cash.Proof.normAtom ℝ q4 q14) q65
                                                   have q294 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q293 q61) (@Cash.Proof.normAtom ℝ q4 q14) q57
                                                   have q295 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q294 q53) (@Cash.Proof.normAtom ℝ q4 q14) q49
                                                   have q296 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q295 q45) q41
                                                   have q297 := Cash.Proof.powSucc _ _ _ _ _ q296 (@Cash.Proof.normAtom ℝ q4 q14) q37
                                                   have q298 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q297 q33) q29
                                                   have q299 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q298 q25) q21
                                                   have q300 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q301 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (Stage.precision p)) q300
                                                   have q302 := @Cash.Proof.aj ℝ q4 q15 (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)
                                                   have q303 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q299 q17) q301 q302
                                                   have q304 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q303 (Stage.precision_eq p)
                                                   have q305 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q306 := @Cash.Proof.left1 ℝ _ q15 (Cash.Proof.leaf ⟨0, 1, 0⟩ q5) q6 Cash.Proof.z q15 q305 (@Cash.Proof.azr ℝ q4 q15)
                                                   have q307 := @Cash.Proof.cLeaf ℝ q4 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   let q308 := Cash.Proof.pre (Cash.L.Lg q15) 1 Cash.Proof.eps
                                                   let q309 := Cash.Proof.leaf ⟨1, 0, 0⟩ q308
                                                   have q310 := Cash.Proof.left1 _ _ _ _ _ q307 (@Cash.Proof.azr ℝ q4 q309)
                                                   let q311 := Cash.Proof.leaf ⟨0, 1, 0⟩ q7
                                                   let q312 := Cash.Proof.node q309 q311
                                                   have q314 := fun (q12 : Cash.L.D q6 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q15)
                                                     (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q6) q306 q310 _ _ 4 _ (Cash.L.refute _ _ q290) q12 (Cash.L.packD _ _ q304) (@Cash.L.topD ℝ q4 q312) (@Eq.refl Bool true)
                                                   have q315 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                   have q316 := @Cash.L.topD ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                                   have q317 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨5, 0, 0⟩) rfl) q315 q316
                                                   have q319 := Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨1, 0, 4⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                   have q320 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 4⟩) (⟨0, 1, 4⟩) (@Cash.Proof.epsR ℝ q4 q5) rfl
                                                   have q321 := Cash.Proof.mulL _ _ _ _ _ _ q319 q320 (@Cash.Proof.aj ℝ _ _ _)
                                                   have q323 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 1, 4⟩) (⟨1, 0, 4⟩) rfl
                                                   have q324 := Cash.Proof.both _ _ _ _ _ _ _ q176 q323 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q325 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨5, 0, 0⟩) (⟨0, 5, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                   have q326 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 4⟩) (⟨5, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q5) rfl
                                                   have q327 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 5, 0⟩ Cash.Proof.eps) q6
                                                   have q331 := @Cash.Proof.cLeaf ℝ q4 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q332 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q333 := Cash.Proof.both _ _ _ _ _ _ _ q331 q332 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q335 := @Cash.Proof.hpos ℝ q4 (⟨100000000, 0, 69314718⟩) rfl
                                                   have q336 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q337 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                                   have q338 := Cash.L.log2Upper _ _ q138 (Cash.Proof.left1 _ _ _ _ _ q336 q337)
                                                   have q339 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                   have q340 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                   have q341 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q340 rfl
                                                   have q342 := Cash.Proof.mulL _ _ _ _ _ _ q339 q341 (@Cash.Proof.aj ℝ _ _ _)
                                                   have q343 := Cash.L.posScaleD _ _ _ 1 q335 q342 (Cash.L.packD _ _ q338)
                                                   have q344 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q343
                                                   have q345 := @Cash.Proof.hpos ℝ q4 (⟨8007518071943790106502144613, 0, 2083324999999⟩) rfl
                                                   have q346 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8007518071943790106502144613, 0, 2083324999999⟩) (⟨8007518071943790106502144613, 0, 2083324999999⟩)
                                                     (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                   have q347 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨8007518071943790106502144613, 0, 2083324999999⟩) (⟨0, 462096258195537955308, 83332⟩) q340 rfl
                                                   have q348 := Cash.Proof.mulL _ _ _ _ _ _ q346 q347 (@Cash.Proof.aj ℝ _ _ _)
                                                   let q349 := Cash.Proof.pre (Cash.L.Lg q98) 1 Cash.Proof.eps
                                                   have q350 := @Cash.Proof.aLeaf ℝ q4 q349 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   have q351 := @Cash.Proof.cLeaf ℝ q4 q349 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   let q352 := Cash.Proof.pre (Cash.L.Lg q94) 1 Cash.Proof.eps
                                                   let q353 := Cash.Proof.leaf ⟨1, 0, 0⟩ q352
                                                   have q354 := Cash.Proof.left1 _ _ _ _ _ q351 (@Cash.Proof.azr ℝ q4 q353)
                                                   have q355 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q98) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q94) q96 q350 q354
                                                   have q356 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16000, 0, 0⟩) (⟨16000, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q352) (@Eq.refl Bool true)
                                                   have q357 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨16000, 0, 0⟩) (⟨0, 32000, 0⟩) (@Cash.Proof.epsR ℝ q4 q349) (@Eq.refl Bool true)
                                                   let q358 := Cash.Proof.leaf ⟨16000, 0, 0⟩ q352
                                                   let q359 := Cash.Proof.leaf ⟨0, 32000, 0⟩ q349
                                                   have q360 := Cash.Proof.mulL _ _ _ _ _ _ q356 q357 (@Cash.Proof.aj ℝ q4 q358 q359)
                                                   have q361 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q355)) q360
                                                   let q362 := Cash.Proof.pre (Cash.L.Lg q55) 1 Cash.Proof.eps
                                                   have q363 := @Cash.Proof.aLeaf ℝ q4 q362 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   have q364 := @Cash.Proof.cLeaf ℝ q4 q362 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   let q365 := Cash.Proof.pre (Cash.L.Lg q51) 1 Cash.Proof.eps
                                                   let q366 := Cash.Proof.leaf ⟨1, 0, 0⟩ q365
                                                   have q367 := Cash.Proof.left1 _ _ _ _ _ q364 (@Cash.Proof.azr ℝ q4 q366)
                                                   have q368 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q55) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q51) q53 q363 q367
                                                   have q369 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨128, 0, 0⟩) (⟨128, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q365) (@Eq.refl Bool true)
                                                   have q370 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨128, 0, 0⟩) (⟨0, 256, 0⟩) (@Cash.Proof.epsR ℝ q4 q362) (@Eq.refl Bool true)
                                                   let q371 := Cash.Proof.leaf ⟨128, 0, 0⟩ q365
                                                   let q372 := Cash.Proof.leaf ⟨0, 256, 0⟩ q362
                                                   have q373 := Cash.Proof.mulL _ _ _ _ _ _ q369 q370 (@Cash.Proof.aj ℝ q4 q371 q372)
                                                   have q374 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q368)) q373
                                                   have q375 := Cash.Proof.hadd _ _ _ _ _ q361 q374 (@Cash.Proof.left0 ℝ _ q358 q359 _ _ _ (@Cash.Proof.right0 ℝ _ q371 q372 q358 _ _ (@Cash.Proof.aj ℝ _ q358 q371)
                                                     (@Cash.Proof.aj ℝ _ _ q372)) (@Cash.Proof.aj ℝ _ _ q359))
                                                   let q377 := Cash.Proof.pre (Cash.L.Lg q126) 1 Cash.Proof.eps
                                                   let q378 := Cash.Proof.leaf ⟨1, 0, 0⟩ q377
                                                   let q379 := Cash.Proof.pre (Cash.L.Lg q130) 1 Cash.Proof.eps
                                                   let q380 := Cash.Proof.node q378 (Cash.Proof.node q204 (Cash.Proof.leaf ⟨0, 1, 0⟩ q379))
                                                   let q381 := Cash.Proof.leaf ⟨1, 0, 0⟩ q379
                                                   let q382 := Cash.Proof.leaf ⟨1, 0, 0⟩ q201
                                                   have q383 := @Cash.Proof.cLeaf ℝ q4 q379 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q384 := Cash.Proof.both _ _ _ _ _ _ _ q202 q383 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q385 := Cash.Proof.left1 _ _ _ _ _ q384 (@Cash.Proof.azr ℝ q4 q378)
                                                   have q386 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q130) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q134)
                                                     (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q126) q128 (@Cash.Proof.ajs ℝ q4 q381 q382) q385
                                                   have q387 := @Cash.L.weaken ℝ _ q126 1 3 rfl (Cash.L.refute _ _ q211)
                                                   have q388 := fun (q376 : Cash.L.D q380 3) => Cash.L.orClash _ _ _ _ q386 q387 q376
                                                   have q389 := @Cash.L.unpackD ℝ q4 q380 Cash.Proof.Kind.eq (Cash.L.refute _ _ q388)
                                                   have q390 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨512000, 0, 0⟩) (⟨512000, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q377) (@Eq.refl Bool true)
                                                   have q391 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨512000, 0, 0⟩) (⟨0, 512000, 0⟩) (@Cash.Proof.epsR ℝ q4 q201) rfl
                                                   have q392 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨512000, 0, 0⟩) (⟨0, 512000, 0⟩) (@Cash.Proof.epsR ℝ q4 q379) rfl
                                                   have q393 := Cash.Proof.mulL _ _ _ _ _ _ q391 q392 (@Cash.Proof.aj ℝ _ _ _)
                                                   let q394 := Cash.Proof.leaf ⟨512000, 0, 0⟩ q377
                                                   let q395 := Cash.Proof.leaf ⟨0, 512000, 0⟩ q201
                                                   let q396 := Cash.Proof.leaf ⟨0, 512000, 0⟩ q379
                                                   have q397 := @Cash.Proof.aj ℝ q4 q394 (Cash.Proof.node q395 q396)
                                                   have q398 := Cash.Proof.heqMul _ _ _ q389 (Cash.Proof.mulL _ _ _ _ _ _ q390 q393 q397)
                                                   let q399 := Cash.Proof.node q358 q371
                                                   let q400 := Cash.Proof.node q396 q372
                                                   have q401 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q372 q396) (@Cash.Proof.aj ℝ q4 q395 q400)
                                                   let q402 := Cash.Proof.node q399 q394
                                                   let q403 := Cash.Proof.node q395 q400
                                                   have q404 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q399 q394) q401 (@Cash.Proof.aj ℝ q4 q402 q403)
                                                   have q405 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q402 q403) q359
                                                   have q406 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q375 q398 (Cash.Proof.left0 _ _ _ _ _ q404 q405)
                                                   have q409 := fun (q407 : Cash.L.D q187 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q137) q153 q155 q186 _ _ _ _ (@Cash.L.topD ℝ q4 q137)
                                                     (Cash.L.posScaleD _ _ _ 1 q156 q157 q158) q182 q407 rfl
                                                   have q410 := @Cash.L.unpackD ℝ q4 q187 Cash.Proof.Kind.ge (Cash.L.refute _ _ q409)
                                                   have q411 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2000000, 0, 0⟩) (⟨2000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q184) (@Eq.refl Bool true)
                                                   have q412 := Cash.Proof.mLeaf _ _ _ (⟨0, 40, 0⟩) (⟨2000000, 0, 0⟩) (⟨0, 80000000, 0⟩) q340 rfl
                                                   let q413 := Cash.Proof.leaf ⟨2000000, 0, 0⟩ q184
                                                   have q414 := @Cash.Proof.aj ℝ q4 q413 (Cash.Proof.leaf ⟨0, 80000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                   have q415 := Cash.Proof.hmul _ _ _ _ _ q410 (@Cash.Proof.hpos ℝ q4 (⟨2000000, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q411 q412 q414)
                                                   let q416 := Cash.Proof.pre (Cash.L.Lg q31) 1 Cash.Proof.eps
                                                   have q417 := @Cash.Proof.aLeaf ℝ q4 q416 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   have q418 := @Cash.Proof.cLeaf ℝ q4 q416 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   let q419 := Cash.Proof.pre (Cash.L.Lg q27) 1 Cash.Proof.eps
                                                   let q420 := Cash.Proof.leaf ⟨1, 0, 0⟩ q419
                                                   have q421 := Cash.Proof.left1 _ _ _ _ _ q418 (@Cash.Proof.azr ℝ q4 q420)
                                                   have q422 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q31) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q27) q29 q417 q421
                                                   have q423 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q419) (@Eq.refl Bool true)
                                                   have q424 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨8, 0, 0⟩) (⟨0, 16, 0⟩) (@Cash.Proof.epsR ℝ q4 q416) (@Eq.refl Bool true)
                                                   let q425 := Cash.Proof.leaf ⟨8, 0, 0⟩ q419
                                                   have q426 := @Cash.Proof.aj ℝ q4 q425 (Cash.Proof.leaf ⟨0, 16, 0⟩ q416)
                                                   have q427 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q422)) (Cash.Proof.mulL _ _ _ _ _ _ q423 q424 q426)
                                                   let q428 := Cash.Proof.pre (Cash.L.Lg q35) 1 Cash.Proof.eps
                                                   have q429 := @Cash.Proof.aLeaf ℝ q4 q428 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   have q430 := @Cash.Proof.cLeaf ℝ q4 q428 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   have q431 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q416)
                                                   have q432 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q35) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q31) q33 q429 (Cash.Proof.left1 _ _ _ _ _ q430 q431)
                                                   have q433 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q416) rfl
                                                   have q434 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨16, 0, 0⟩) (⟨0, 32, 0⟩) (@Cash.Proof.epsR ℝ q4 q428) (@Eq.refl Bool true)
                                                   let q435 := Cash.Proof.leaf ⟨0, 32, 0⟩ q428
                                                   have q436 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨16, 0, 0⟩ q416) q435
                                                   have q437 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q432)) (Cash.Proof.mulL _ _ _ _ _ _ q433 q434 q436)
                                                   have q438 := Cash.Proof.hadd _ _ _ _ _ q427 q437 (@Cash.Proof.right0 ℝ _ _ q435 _ q425 _ (@Cash.Proof.left1 ℝ _ q425 _ _ _ q425 (@Cash.Proof.cLeaf ℝ _ q416 _ _ (@Eq.refl Bool true))
                                                     (@Cash.Proof.azr ℝ _ q425)) (@Cash.Proof.aj ℝ _ q425 q435))
                                                   have q439 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ q415 q438 (@Cash.Proof.both ℝ _ q413 _ q425 q435 _ _ _ (@Cash.Proof.aj ℝ _ q413 q425) (@Cash.Proof.aj ℝ _ _ q435)
                                                     (@Cash.Proof.aj ℝ _ _ _))
                                                   let q440 := Cash.Proof.node q413 q425
                                                   have q441 := @Cash.Proof.aj ℝ q4 q395 (Cash.Proof.leaf ⟨0, 80000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                   let q442 := Cash.Proof.node q435 q372
                                                   have q443 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q372 q435) (@Cash.Proof.aj ℝ q4 q396 q442)
                                                   let q444 := Cash.Proof.node q395 (Cash.Proof.leaf ⟨0, 80000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                   let q445 := Cash.Proof.node q396 q442
                                                   have q446 := Cash.Proof.both _ _ _ _ _ _ _ q441 q443 (@Cash.Proof.aj ℝ q4 q444 q445)
                                                   let q447 := Cash.Proof.node q402 q440
                                                   let q448 := Cash.Proof.node q444 q445
                                                   have q449 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q402 q440) q446 (@Cash.Proof.aj ℝ q4 q447 q448)
                                                   have q450 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q447 q448) q359
                                                   have q451 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ q406 q439 (Cash.Proof.left0 _ _ _ _ _ q449 q450)
                                                   have q452 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨8007518071943790106502144613, 0, 2083324999999⟩ Cash.Proof.eps) q447
                                                   have q453 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 462096258195537955308, 83332⟩) (⟨0, 80000000, 0⟩)
                                                     (⟨0, 462096264862177955308, 83332⟩) rfl
                                                   have q454 := @Cash.Proof.aj ℝ q4 q395 (Cash.Proof.leaf ⟨0, 462096264862177955308, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                   let q455 := Cash.Proof.node q395 (Cash.Proof.leaf ⟨0, 462096264862177955308, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                   have q456 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q453 q454) (@Cash.Proof.aj ℝ q4 q455 q445)
                                                   let q457 := Cash.Proof.node (Cash.Proof.leaf ⟨8007518071943790106502144613, 0, 2083324999999⟩ Cash.Proof.eps) q447
                                                   let q458 := Cash.Proof.node q455 q445
                                                   have q459 := Cash.Proof.both _ _ _ _ _ _ _ q452 q456 (@Cash.Proof.aj ℝ q4 q457 q458)
                                                   have q460 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q457 q458) q359
                                                   have q461 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ q344 q345 q348) q451 (Cash.Proof.right0 _ _ _ _ _ q459 q460)
                                                   let q462 := Cash.Proof.pre (Cash.L.Lg q118) 1 Cash.Proof.eps
                                                   have q463 := @Cash.Proof.aLeaf ℝ q4 q462 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   have q464 := @Cash.Proof.cLeaf ℝ q4 q462 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   let q465 := Cash.Proof.pre (Cash.L.Lg q114) 1 Cash.Proof.eps
                                                   let q466 := Cash.Proof.leaf ⟨1, 0, 0⟩ q465
                                                   have q467 := Cash.Proof.left1 _ _ _ _ _ q464 (@Cash.Proof.azr ℝ q4 q466)
                                                   have q468 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q118) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q114) q116 q463 q467
                                                   have q469 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨128000, 0, 0⟩) (⟨128000, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q465) (@Eq.refl Bool true)
                                                   have q470 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨128000, 0, 0⟩) (⟨0, 256000, 0⟩) (@Cash.Proof.epsR ℝ q4 q462) (@Eq.refl Bool true)
                                                   let q471 := Cash.Proof.leaf ⟨128000, 0, 0⟩ q465
                                                   let q472 := Cash.Proof.leaf ⟨0, 256000, 0⟩ q462
                                                   have q473 := Cash.Proof.mulL _ _ _ _ _ _ q469 q470 (@Cash.Proof.aj ℝ q4 q471 q472)
                                                   have q474 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q468)) q473
                                                   let q476 := Cash.Proof.pre (Cash.L.Lg q71) 1 Cash.Proof.eps
                                                   let q477 := Cash.Proof.leaf ⟨1, 0, 0⟩ q476
                                                   let q478 := Cash.Proof.leaf ⟨0, 1, 0⟩ q248
                                                   let q479 := Cash.Proof.pre (Cash.L.Lg q75) 1 Cash.Proof.eps
                                                   let q480 := Cash.Proof.node q477 (Cash.Proof.node q478 (Cash.Proof.leaf ⟨0, 1, 0⟩ q479))
                                                   let q481 := Cash.Proof.leaf ⟨1, 0, 0⟩ q479
                                                   have q482 := @Cash.Proof.cLeaf ℝ q4 q479 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q483 := Cash.Proof.both _ _ _ _ _ _ _ q249 q482 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q484 := Cash.Proof.left1 _ _ _ _ _ q483 (@Cash.Proof.azr ℝ q4 q477)
                                                   have q485 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q75) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q80)
                                                     (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q71) q73 (@Cash.Proof.ajs ℝ q4 q481 q255) q484
                                                   have q486 := @Cash.L.weaken ℝ _ q71 1 3 rfl (Cash.L.refute _ _ q262)
                                                   have q487 := fun (q475 : Cash.L.D q480 3) => Cash.L.orClash _ _ _ _ q485 q486 q475
                                                   have q488 := @Cash.L.unpackD ℝ q4 q480 Cash.Proof.Kind.eq (Cash.L.refute _ _ q487)
                                                   have q489 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1024, 0, 0⟩) (⟨1024, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q476) (@Eq.refl Bool true)
                                                   have q490 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1024, 0, 0⟩) (⟨0, 1024, 0⟩) (@Cash.Proof.epsR ℝ q4 q248) rfl
                                                   have q491 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1024, 0, 0⟩) (⟨0, 1024, 0⟩) (@Cash.Proof.epsR ℝ q4 q479) rfl
                                                   have q492 := Cash.Proof.mulL _ _ _ _ _ _ q490 q491 (@Cash.Proof.aj ℝ _ _ _)
                                                   let q493 := Cash.Proof.leaf ⟨1024, 0, 0⟩ q476
                                                   let q494 := Cash.Proof.leaf ⟨0, 1024, 0⟩ q479
                                                   have q495 := @Cash.Proof.aj ℝ q4 q493 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1024, 0⟩ q248) q494)
                                                   have q496 := Cash.Proof.heqMul _ _ _ q488 (Cash.Proof.mulL _ _ _ _ _ _ q489 q492 q495)
                                                   have q497 := Cash.Proof.hadd _ _ _ _ _ q474 q496 (@Cash.Proof.both ℝ _ q471 q472 q493 _ _ _ _ (@Cash.Proof.aj ℝ _ q471 q493) (@Cash.Proof.ajs ℝ _ q472 _) (@Cash.Proof.aj ℝ _ _ _))
                                                   have q498 := @Cash.Proof.aLeaf ℝ q4 q377 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   have q499 := @Cash.Proof.cLeaf ℝ q4 q377 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   let q500 := Cash.Proof.pre (Cash.L.Lg q122) 1 Cash.Proof.eps
                                                   let q501 := Cash.Proof.leaf ⟨1, 0, 0⟩ q500
                                                   have q502 := Cash.Proof.left0 _ _ _ _ _ q499 (@Cash.Proof.azl ℝ q4 q501)
                                                   have q503 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q126) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q122) q124 q498 q502
                                                   have q504 := @Cash.Proof.cLeaf ℝ q4 q500 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q505 := Cash.Proof.both _ _ _ _ _ _ _ q499 q504 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q506 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q377) rfl
                                                   have q507 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q500) rfl
                                                   let q508 := Cash.Proof.leaf ⟨0, 1, 1⟩ q500
                                                   have q509 := Cash.Proof.mulL _ _ _ _ _ _ q506 q507 (@Cash.Proof.aj ℝ q4 q378 q508)
                                                   have q510 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) q509 (Cash.L.negD _ _ 4 q505 (Cash.L.packD _ _ q503))
                                                   have q511 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node q378 q508) Cash.Proof.Kind.eq q510
                                                   have q512 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 512000, 0⟩) (⟨0, 512000, 0⟩) (@Cash.Proof.epsR ℝ q4 q377) rfl
                                                   have q513 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 512000, 0⟩) (⟨256000, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q500) rfl
                                                   let q514 := Cash.Proof.leaf ⟨0, 512000, 0⟩ q377
                                                   let q515 := Cash.Proof.leaf ⟨256000, 0, 0⟩ q500
                                                   have q516 := Cash.Proof.mulL _ _ _ _ _ _ q512 q513 (@Cash.Proof.aj ℝ q4 q514 q515)
                                                   have q519 := fun (q517 : Cash.L.D q205 3) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q137)
                                                     (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q134) q200 q203 _ _ 4 _ (@Cash.L.topD ℝ q4 q137) (@Cash.L.topD ℝ q4 q134) q199 q517 rfl
                                                   have q520 := @Cash.L.unpackD ℝ q4 q205 Cash.Proof.Kind.eq (Cash.L.refute _ _ q519)
                                                   have q521 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2000000, 0⟩) (⟨0, 2000000, 0⟩) (@Cash.Proof.epsR ℝ q4 q184) rfl
                                                   have q522 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2000000, 0⟩) (⟨2000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q201) rfl
                                                   let q523 := Cash.Proof.leaf ⟨0, 2000000, 0⟩ q184
                                                   let q524 := Cash.Proof.leaf ⟨2000000, 0, 0⟩ q201
                                                   have q525 := Cash.Proof.mulL _ _ _ _ _ _ q521 q522 (@Cash.Proof.aj ℝ q4 q523 q524)
                                                   have q526 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q511 q516) (Cash.Proof.heqMul _ _ _ q520 q525) (@Cash.Proof.both ℝ _ q514 q515 q523 q524 _ _ _ (@Cash.Proof.aj ℝ _ q514 q523)
                                                     (@Cash.Proof.aj ℝ _ q515 q524) (@Cash.Proof.aj ℝ _ _ _))
                                                   have q527 := @Cash.Proof.hpos ℝ q4 (⟨50000000, 0, 34657358⟩) rfl
                                                   have q528 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                                   have q529 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                   have q530 := Cash.L.log2Lower _ _ q138 (Cash.Proof.left0 _ _ _ _ _ q528 q529)
                                                   have q531 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q532 := Cash.Proof.both _ _ _ _ _ _ _ q528 q531 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q533 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                   have q534 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q340 rfl
                                                   have q535 := Cash.Proof.mulL _ _ _ _ _ _ q533 q534 (@Cash.Proof.aj ℝ _ _ _)
                                                   have q536 := Cash.L.posScaleD _ _ _ 2 q527 q535 (Cash.L.negD _ _ 1 q532 (Cash.L.packD _ _ q530))
                                                   have q537 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                                   have q538 := Cash.Proof.both _ _ _ _ _ _ _ q176 q537 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q539 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q538 q536)
                                                   have q540 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨8007518071943790106502144613, 0, 2083324999999⟩) (⟨0, 8007518071943790106502144613, 2083324999999⟩)
                                                     (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                   have q541 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨8007518071943790106502144613, 0, 2083324999999⟩) (⟨462096264862177761814, 0, 83332⟩) q340 rfl
                                                   have q542 := Cash.Proof.mulL _ _ _ _ _ _ q540 q541 (@Cash.Proof.aj ℝ _ _ _)
                                                   have q543 := @Cash.Proof.aLeaf ℝ q4 q419 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   have q544 := @Cash.Proof.cLeaf ℝ q4 q419 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   let q545 := Cash.Proof.pre (Cash.L.Lg q23) 1 Cash.Proof.eps
                                                   let q546 := Cash.Proof.leaf ⟨1, 0, 0⟩ q545
                                                   have q547 := Cash.Proof.left0 _ _ _ _ _ q544 (@Cash.Proof.azl ℝ q4 q546)
                                                   have q548 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q27) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q23) q25 q543 q547
                                                   have q549 := @Cash.Proof.cLeaf ℝ q4 q545 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q550 := Cash.Proof.both _ _ _ _ _ _ _ q544 q549 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q551 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q419) rfl
                                                   have q552 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q545) rfl
                                                   let q553 := Cash.Proof.leaf ⟨0, 1, 1⟩ q545
                                                   have q554 := Cash.Proof.mulL _ _ _ _ _ _ q551 q552 (@Cash.Proof.aj ℝ q4 q420 q553)
                                                   have q555 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) q554 (Cash.L.negD _ _ 4 q550 (Cash.L.packD _ _ q548))
                                                   have q556 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node q420 q553) Cash.Proof.Kind.eq q555
                                                   have q557 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@Cash.Proof.epsR ℝ q4 q419) rfl
                                                   have q558 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 8, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q545) rfl
                                                   let q559 := Cash.Proof.leaf ⟨0, 8, 0⟩ q419
                                                   let q560 := Cash.Proof.leaf ⟨4, 0, 0⟩ q545
                                                   have q561 := Cash.Proof.mulL _ _ _ _ _ _ q557 q558 (@Cash.Proof.aj ℝ q4 q559 q560)
                                                   have q562 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q539 q345 q542) (Cash.Proof.heqMul _ _ _ q556 q561) (@Cash.Proof.both ℝ _ _ _ q559 q560 _ _ _
                                                     (@Cash.Proof.aj ℝ _ _ q559) (@Cash.Proof.aj ℝ _ _ q560) (@Cash.Proof.aj ℝ _ _ _))
                                                   let q563 := Cash.Proof.node q523 q559
                                                   have q564 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q523 q559) (@Cash.Proof.aj ℝ q4 q514 q563)
                                                   let q565 := Cash.Proof.node q514 q563
                                                   have q566 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 8007518071943790106502144613, 2083324999999⟩ Cash.Proof.eps) q565
                                                   let q567 := Cash.Proof.node q515 q524
                                                   let q568 := Cash.Proof.node (Cash.Proof.leaf ⟨462096264862177761814, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q560
                                                   have q569 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 8007518071943790106502144613, 2083324999999⟩ Cash.Proof.eps) q565) (Cash.Proof.node q567 q568)
                                                   have q570 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q564 q566) (@Cash.Proof.aj ℝ q4 q567 q568) q569
                                                   have q571 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q526 q562 q570
                                                   have q572 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q497 q571 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _)
                                                     (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                                   let q573 := Cash.Proof.pre (Cash.L.Lg q110) 1 Cash.Proof.eps
                                                   have q574 := @Cash.Proof.aLeaf ℝ q4 q573 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   have q575 := @Cash.Proof.cLeaf ℝ q4 q573 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   let q576 := Cash.Proof.pre (Cash.L.Lg q106) 1 Cash.Proof.eps
                                                   let q577 := Cash.Proof.leaf ⟨1, 0, 0⟩ q576
                                                   have q578 := Cash.Proof.left1 _ _ _ _ _ q575 (@Cash.Proof.azr ℝ q4 q577)
                                                   have q579 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q110) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q106) q108 q574 q578
                                                   have q580 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨64000, 0, 0⟩) (⟨64000, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q576) (@Eq.refl Bool true)
                                                   have q581 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨64000, 0, 0⟩) (⟨0, 128000, 0⟩) (@Cash.Proof.epsR ℝ q4 q573) (@Eq.refl Bool true)
                                                   let q582 := Cash.Proof.leaf ⟨64000, 0, 0⟩ q576
                                                   let q583 := Cash.Proof.leaf ⟨0, 128000, 0⟩ q573
                                                   have q584 := Cash.Proof.mulL _ _ _ _ _ _ q580 q581 (@Cash.Proof.aj ℝ q4 q582 q583)
                                                   have q585 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q579)) q584
                                                   have q586 := @Cash.Proof.aLeaf ℝ q4 q201 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   have q587 := @Cash.Proof.cLeaf ℝ q4 q201 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   have q588 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q201) q381 (Cash.Proof.leaf ⟨2, 0, 0⟩ q201) Cash.Proof.z q381 q587 (@Cash.Proof.azl ℝ q4 q381)
                                                   have q589 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q134) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q130) q132 q586 q588
                                                   have q590 := @Cash.Proof.cLeaf ℝ q4 q379 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q591 := Cash.Proof.both _ _ _ _ _ _ _ q587 q590 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q592 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q201) rfl
                                                   have q593 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q379) rfl
                                                   have q594 := Cash.Proof.mulL _ _ _ _ _ _ q592 q593 (@Cash.Proof.aj ℝ _ q382 _)
                                                   have q595 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) q594 (Cash.L.negD _ _ 4 q591 (Cash.L.packD _ _ q589))
                                                   have q596 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node q382 (Cash.Proof.leaf ⟨0, 1, 1⟩ q379)) Cash.Proof.Kind.eq q595
                                                   have q597 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1024000, 0⟩) (⟨0, 1024000, 0⟩) (@Cash.Proof.epsR ℝ q4 q201) rfl
                                                   have q598 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1024000, 0⟩) (⟨512000, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q379) rfl
                                                   have q599 := Cash.Proof.mulL _ _ _ _ _ _ q597 q598 (@Cash.Proof.aj ℝ _ _ _)
                                                   let q601 := Cash.Proof.pre (Cash.L.Lg q47) 1 Cash.Proof.eps
                                                   let q602 := Cash.Proof.node (Cash.Proof.node q366 (Cash.Proof.leaf ⟨0, 1, 0⟩ q601)) q255
                                                   have q603 := @Cash.Proof.cLeaf ℝ q4 q365 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   let q604 := Cash.Proof.leaf ⟨1, 0, 0⟩ q601
                                                   have q605 := Cash.Proof.left0 _ _ _ _ _ q603 (@Cash.Proof.azl ℝ q4 q604)
                                                   have q606 := Cash.Proof.both _ _ _ _ _ _ _ q605 q249 (@Cash.Proof.azr ℝ q4 q604)
                                                   have q607 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q51) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q80)
                                                     (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q47) q49 (@Cash.Proof.aj ℝ q4 q366 q255) q606
                                                   have q608 := @Cash.L.weaken ℝ _ q47 1 3 rfl (Cash.L.refute _ _ q274)
                                                   have q609 := @Cash.Proof.cLeaf ℝ q4 q365 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q610 := @Cash.Proof.cLeaf ℝ q4 q601 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q611 := @Cash.Proof.both ℝ _ q366 (Cash.Proof.leaf ⟨0, 1, 0⟩ q601) (Cash.Proof.leaf ⟨0, 1, 0⟩ q365) q604 Cash.Proof.z Cash.Proof.z Cash.Proof.z q609 q610
                                                     (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q612 := Cash.Proof.both _ _ _ _ _ _ _ q611 q252 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q614 := fun (q600 : Cash.L.D q602 3) => Cash.L.orClash _ _ _ _ q607 q608 (Cash.L.negD _ _ _ q612 q600)
                                                   have q615 := @Cash.L.unpackD ℝ q4 q602 Cash.Proof.Kind.eq (Cash.L.refute _ _ q614)
                                                   have q616 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 128, 0⟩) (⟨0, 128, 0⟩) (@Cash.Proof.epsR ℝ q4 q248) rfl
                                                   have q617 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 128, 0⟩) (⟨0, 128, 0⟩) (@Cash.Proof.epsR ℝ q4 q365) rfl
                                                   have q618 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 128, 0⟩) (⟨128, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q601) rfl
                                                   let q619 := Cash.Proof.leaf ⟨0, 128, 0⟩ q365
                                                   let q620 := Cash.Proof.leaf ⟨128, 0, 0⟩ q601
                                                   have q621 := Cash.Proof.mulL _ _ _ _ _ _ q617 q618 (@Cash.Proof.aj ℝ q4 q619 q620)
                                                   let q622 := Cash.Proof.leaf ⟨0, 128, 0⟩ q248
                                                   have q623 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q619 q620) q622
                                                   have q624 := Cash.Proof.heqMul _ _ _ q615 (Cash.Proof.mulL _ _ _ _ _ _ q621 q616 q623)
                                                   let q625 := Cash.Proof.leaf ⟨512000, 0, 0⟩ q379
                                                   let q626 := Cash.Proof.leaf ⟨0, 1024000, 0⟩ q201
                                                   let q627 := Cash.Proof.node q625 q620
                                                   have q628 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q625 q620) (@Cash.Proof.aj ℝ q4 q626 q627)
                                                   let q629 := Cash.Proof.node q626 q627
                                                   have q630 := Cash.Proof.right1 _ _ _ _ _ q628 (@Cash.Proof.aj ℝ q4 q619 q629)
                                                   have q631 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q619 q629) q622
                                                   have q632 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q596 q599) q624 (Cash.Proof.right0 _ _ _ _ _ q630 q631)
                                                   let q633 := Cash.Proof.node q582 q627
                                                   have q634 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q582 q627) (@Cash.Proof.aj ℝ q4 q626 q633)
                                                   let q635 := Cash.Proof.node q626 q633
                                                   have q636 := Cash.Proof.right1 _ _ _ _ _ q634 (@Cash.Proof.aj ℝ q4 q619 q635)
                                                   have q637 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q619 q635) (Cash.Proof.node q583 q622)
                                                   have q638 := Cash.Proof.both _ _ _ _ _ _ _ q636 (@Cash.Proof.aj ℝ q4 q583 q622) q637
                                                   have q639 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q585 q632 q638
                                                   let q641 := Cash.Proof.leaf ⟨1, 0, 0⟩ q428
                                                   let q642 := Cash.Proof.pre (Cash.L.Lg q39) 1 Cash.Proof.eps
                                                   let q643 := Cash.Proof.node q641 (Cash.Proof.node q478 (Cash.Proof.leaf ⟨0, 1, 0⟩ q642))
                                                   let q644 := Cash.Proof.leaf ⟨1, 0, 0⟩ q642
                                                   have q645 := @Cash.Proof.cLeaf ℝ q4 q642 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q646 := Cash.Proof.both _ _ _ _ _ _ _ q249 q645 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q647 := Cash.Proof.left1 _ _ _ _ _ q646 (@Cash.Proof.azr ℝ q4 q641)
                                                   have q648 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q39) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q80)
                                                     (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q35) q37 (@Cash.Proof.ajs ℝ q4 q644 q255) q647
                                                   have q649 := @Cash.L.weaken ℝ _ q35 1 3 rfl (Cash.L.refute _ _ q280)
                                                   have q650 := fun (q640 : Cash.L.D q643 3) => Cash.L.orClash _ _ _ _ q648 q649 q640
                                                   have q651 := @Cash.L.unpackD ℝ q4 q643 Cash.Proof.Kind.eq (Cash.L.refute _ _ q650)
                                                   have q652 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q428) rfl
                                                   have q653 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) (@Cash.Proof.epsR ℝ q4 q248) rfl
                                                   have q654 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) (@Cash.Proof.epsR ℝ q4 q642) rfl
                                                   have q655 := Cash.Proof.mulL _ _ _ _ _ _ q653 q654 (@Cash.Proof.aj ℝ _ _ _)
                                                   let q656 := Cash.Proof.leaf ⟨32, 0, 0⟩ q428
                                                   let q657 := Cash.Proof.leaf ⟨0, 32, 0⟩ q642
                                                   have q658 := @Cash.Proof.aj ℝ q4 q656 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 32, 0⟩ q248) q657)
                                                   have q659 := Cash.Proof.heqMul _ _ _ q651 (Cash.Proof.mulL _ _ _ _ _ _ q652 q655 q658)
                                                   let q661 := Cash.Proof.leaf ⟨1, 0, 0⟩ q362
                                                   let q662 := Cash.Proof.pre (Cash.L.Lg q59) 1 Cash.Proof.eps
                                                   let q663 := Cash.Proof.node q661 (Cash.Proof.node q478 (Cash.Proof.leaf ⟨0, 1, 0⟩ q662))
                                                   let q664 := Cash.Proof.leaf ⟨1, 0, 0⟩ q662
                                                   have q665 := @Cash.Proof.cLeaf ℝ q4 q662 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q666 := Cash.Proof.both _ _ _ _ _ _ _ q249 q665 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q667 := Cash.Proof.left1 _ _ _ _ _ q666 (@Cash.Proof.azr ℝ q4 q661)
                                                   have q668 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q59) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q80)
                                                     (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q55) q57 (@Cash.Proof.ajs ℝ q4 q664 q255) q667
                                                   have q669 := @Cash.L.weaken ℝ _ q55 1 3 rfl (Cash.L.refute _ _ q270)
                                                   have q670 := fun (q660 : Cash.L.D q663 3) => Cash.L.orClash _ _ _ _ q668 q669 q660
                                                   have q671 := @Cash.L.unpackD ℝ q4 q663 Cash.Proof.Kind.eq (Cash.L.refute _ _ q670)
                                                   have q672 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨256, 0, 0⟩) (⟨256, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q362) rfl
                                                   have q673 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨256, 0, 0⟩) (⟨0, 256, 0⟩) (@Cash.Proof.epsR ℝ q4 q248) rfl
                                                   have q674 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨256, 0, 0⟩) (⟨0, 256, 0⟩) (@Cash.Proof.epsR ℝ q4 q662) rfl
                                                   have q675 := Cash.Proof.mulL _ _ _ _ _ _ q673 q674 (@Cash.Proof.aj ℝ _ _ _)
                                                   let q676 := Cash.Proof.leaf ⟨256, 0, 0⟩ q362
                                                   let q677 := Cash.Proof.leaf ⟨0, 256, 0⟩ q662
                                                   have q678 := @Cash.Proof.aj ℝ q4 q676 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 256, 0⟩ q248) q677)
                                                   have q679 := Cash.Proof.heqMul _ _ _ q671 (Cash.Proof.mulL _ _ _ _ _ _ q672 q675 q678)
                                                   have q680 := @Cash.Proof.aLeaf ℝ q4 q248 (⟨0, 32, 0⟩) (⟨0, 256, 0⟩) (⟨0, 288, 0⟩) rfl
                                                   let q681 := Cash.Proof.leaf ⟨0, 288, 0⟩ q248
                                                   let q682 := Cash.Proof.node q657 q677
                                                   have q683 := Cash.Proof.both _ _ _ _ _ _ _ q680 (@Cash.Proof.aj ℝ q4 q657 q677) (@Cash.Proof.aj ℝ q4 q681 q682)
                                                   let q684 := Cash.Proof.node q656 q676
                                                   have q685 := @Cash.Proof.aj ℝ q4 q684 (Cash.Proof.node q681 q682)
                                                   have q686 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q656 q676) q683 q685
                                                   let q688 := Cash.Proof.pre (Cash.L.Lg q63) 1 Cash.Proof.eps
                                                   let q689 := Cash.Proof.leaf ⟨1, 0, 0⟩ q688
                                                   let q690 := Cash.Proof.pre (Cash.L.Lg q67) 1 Cash.Proof.eps
                                                   let q691 := Cash.Proof.node q689 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q690) q478)
                                                   let q692 := Cash.Proof.leaf ⟨1, 0, 0⟩ q690
                                                   have q693 := @Cash.Proof.cLeaf ℝ q4 q690 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q694 := Cash.Proof.both _ _ _ _ _ _ _ q693 q249 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q695 := Cash.Proof.left1 _ _ _ _ _ q694 (@Cash.Proof.azr ℝ q4 q689)
                                                   have q696 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q67) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q80)
                                                     (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q63) q65 (@Cash.Proof.aj ℝ q4 q692 q255) q695
                                                   have q697 := @Cash.L.weaken ℝ _ q63 1 3 rfl (Cash.L.refute _ _ q266)
                                                   have q698 := fun (q687 : Cash.L.D q691 3) => Cash.L.orClash _ _ _ _ q696 q697 q687
                                                   have q699 := @Cash.L.unpackD ℝ q4 q691 Cash.Proof.Kind.eq (Cash.L.refute _ _ q698)
                                                   have q700 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨512, 0, 0⟩) (⟨512, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q688) (@Eq.refl Bool true)
                                                   have q701 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨512, 0, 0⟩) (⟨0, 512, 0⟩) (@Cash.Proof.epsR ℝ q4 q690) rfl
                                                   have q702 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨512, 0, 0⟩) (⟨0, 512, 0⟩) (@Cash.Proof.epsR ℝ q4 q248) rfl
                                                   have q703 := Cash.Proof.mulL _ _ _ _ _ _ q701 q702 (@Cash.Proof.aj ℝ _ _ _)
                                                   let q704 := Cash.Proof.leaf ⟨512, 0, 0⟩ q688
                                                   let q705 := Cash.Proof.leaf ⟨0, 512, 0⟩ q690
                                                   have q706 := @Cash.Proof.aj ℝ q4 q704 (Cash.Proof.node q705 (Cash.Proof.leaf ⟨0, 512, 0⟩ q248))
                                                   have q707 := Cash.Proof.heqMul _ _ _ q699 (Cash.Proof.mulL _ _ _ _ _ _ q700 q703 q706)
                                                   have q708 := @Cash.Proof.aLeaf ℝ q4 q248 (⟨0, 288, 0⟩) (⟨0, 512, 0⟩) (⟨0, 800, 0⟩) rfl
                                                   let q709 := Cash.Proof.leaf ⟨0, 800, 0⟩ q248
                                                   have q710 := Cash.Proof.right1 _ _ _ _ _ q708 (@Cash.Proof.aj ℝ q4 q705 q709)
                                                   let q711 := Cash.Proof.node q705 q709
                                                   have q712 := Cash.Proof.left0 _ _ _ _ _ q710 (@Cash.Proof.aj ℝ q4 q711 q682)
                                                   let q713 := Cash.Proof.node q684 q704
                                                   have q714 := @Cash.Proof.aj ℝ q4 q713 (Cash.Proof.node q711 q682)
                                                   have q715 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q684 q704) q712 q714
                                                   have q716 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ (Cash.Proof.hadd _ _ _ _ _ q659 q679 q686) q707 q715
                                                   let q717 := Cash.Proof.node q633 q713
                                                   have q718 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q633 q713) (@Cash.Proof.aj ℝ q4 q626 q717)
                                                   let q719 := Cash.Proof.node q626 q717
                                                   have q720 := Cash.Proof.left1 _ _ _ _ _ q718 (@Cash.Proof.aj ℝ q4 q619 q719)
                                                   have q721 := @Cash.Proof.aLeaf ℝ q4 q248 (⟨0, 128, 0⟩) (⟨0, 800, 0⟩) (⟨0, 928, 0⟩) rfl
                                                   let q722 := Cash.Proof.node q705 q583
                                                   let q723 := Cash.Proof.leaf ⟨0, 928, 0⟩ q248
                                                   have q724 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q583 q705) q721 (@Cash.Proof.aj ℝ q4 q722 q723)
                                                   let q725 := Cash.Proof.node q722 q723
                                                   have q726 := Cash.Proof.right0 _ _ _ _ _ q724 (@Cash.Proof.aj ℝ q4 q725 q682)
                                                   have q727 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q619 q719) (Cash.Proof.node q725 q682)
                                                   have q728 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q639 q716 (Cash.Proof.both _ _ _ _ _ _ _ q720 q726 q727)
                                                   have q729 := @Cash.Proof.aLeaf ℝ q4 q201 (⟨2000000, 0, 0⟩) (⟨0, 1024000, 0⟩) (⟨976000, 0, 0⟩) rfl
                                                   let q730 := Cash.Proof.leaf ⟨976000, 0, 0⟩ q201
                                                   have q731 := Cash.Proof.left1 _ _ _ _ _ q729 (@Cash.Proof.aj ℝ q4 q515 q730)
                                                   let q732 := Cash.Proof.node q515 q730
                                                   have q733 := Cash.Proof.left0 _ _ _ _ _ q731 (@Cash.Proof.aj ℝ q4 q732 q568)
                                                   let q734 := Cash.Proof.node q471 q493
                                                   let q735 := Cash.Proof.node q732 q568
                                                   have q736 := Cash.Proof.left1 _ _ _ _ _ q733 (@Cash.Proof.aj ℝ q4 q734 q735)
                                                   let q737 := Cash.Proof.node q734 q735
                                                   have q738 := Cash.Proof.right0 _ _ _ _ _ q736 (@Cash.Proof.aj ℝ q4 q737 q717)
                                                   let q739 := Cash.Proof.node q619 q514
                                                   have q740 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q514 q619) (@Cash.Proof.aj ℝ q4 q739 q563)
                                                   let q741 := Cash.Proof.node q739 q563
                                                   have q742 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 8007518071943790106502144613, 2083324999999⟩ Cash.Proof.eps) q741
                                                   have q743 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 8007518071943790106502144613, 2083324999999⟩ Cash.Proof.eps) q741) (Cash.Proof.node q737 q717)
                                                   have q744 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q740 q742) q738 q743
                                                   have q745 := @Cash.Proof.aLeaf ℝ q4 q248 (⟨0, 1024, 0⟩) (⟨0, 928, 0⟩) (⟨0, 1952, 0⟩) rfl
                                                   let q746 := Cash.Proof.leaf ⟨0, 1952, 0⟩ q248
                                                   have q747 := Cash.Proof.left0 _ _ _ _ _ q745 (@Cash.Proof.aj ℝ q4 q746 q494)
                                                   let q748 := Cash.Proof.node q746 q494
                                                   have q749 := Cash.Proof.right1 _ _ _ _ _ q747 (@Cash.Proof.aj ℝ q4 q722 q748)
                                                   let q750 := Cash.Proof.node q472 q677
                                                   have q751 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q472 q677) (@Cash.Proof.aj ℝ q4 q657 q750)
                                                   let q752 := Cash.Proof.node q657 q750
                                                   have q753 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q722 q748) q752
                                                   have q754 := Cash.Proof.both _ _ _ _ _ _ _ q744 (Cash.Proof.both _ _ _ _ _ _ _ q749 q751 q753) (@Cash.Proof.aj ℝ _ _ _)
                                                   have q755 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q572 q728 q754
                                                   have q756 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨8007518071943790106502144613, 0, 2083324999999⟩) (⟨0, 8007518071943790106502144613, 2083324999999⟩) rfl
                                                   have q757 := @Cash.Proof.cLeaf ℝ q4 q365 (⟨128, 0, 0⟩) (⟨0, 128, 0⟩) rfl
                                                   have q758 := @Cash.Proof.left1 ℝ _ q358 q371 q619 Cash.Proof.z q358 q757 (@Cash.Proof.azr ℝ q4 q358)
                                                   have q759 := @Cash.Proof.cLeaf ℝ q4 q377 (⟨512000, 0, 0⟩) (⟨0, 512000, 0⟩) rfl
                                                   have q760 := @Cash.Proof.both ℝ _ q399 q394 q619 q514 q358 Cash.Proof.z q358 q758 q759 (@Cash.Proof.azr ℝ q4 q358)
                                                   have q761 := @Cash.Proof.cLeaf ℝ q4 q184 (⟨2000000, 0, 0⟩) (⟨0, 2000000, 0⟩) rfl
                                                   have q762 := @Cash.Proof.cLeaf ℝ q4 q419 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
                                                   have q763 := @Cash.Proof.both ℝ _ q413 q425 q523 q559 Cash.Proof.z Cash.Proof.z Cash.Proof.z q761 q762 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q764 := @Cash.Proof.both ℝ _ q402 q440 q739 q563 q358 Cash.Proof.z q358 q760 q763 (@Cash.Proof.azr ℝ q4 q358)
                                                   have q765 := Cash.Proof.both _ _ _ _ _ _ _ q756 q764 (@Cash.Proof.azl ℝ q4 q358)
                                                   have q766 := @Cash.Proof.aLeaf ℝ q4 q201 (⟨0, 512000, 0⟩) (⟨976000, 0, 0⟩) (⟨464000, 0, 0⟩) rfl
                                                   let q767 := Cash.Proof.leaf ⟨464000, 0, 0⟩ q201
                                                   have q768 := Cash.Proof.right1 _ _ _ _ _ q766 (@Cash.Proof.aj ℝ q4 q515 q767)
                                                   have q769 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 462096264862177955308, 83332⟩)
                                                     (⟨462096264862177761814, 0, 83332⟩) (⟨0, 193494, 83332⟩) rfl
                                                   have q770 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 193494, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q560
                                                   let q771 := Cash.Proof.node q515 q767
                                                   let q772 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 193494, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q560
                                                   have q773 := Cash.Proof.both _ _ _ _ _ _ _ q768 (Cash.Proof.right0 _ _ _ _ _ q769 q770) (@Cash.Proof.aj ℝ q4 q771 q772)
                                                   have q774 := @Cash.Proof.aj ℝ q4 q734 (Cash.Proof.node q771 q772)
                                                   have q775 := @Cash.Proof.cLeaf ℝ q4 q428 (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                                                   have q776 := @Cash.Proof.cLeaf ℝ q4 q362 (⟨0, 256, 0⟩) (⟨256, 0, 0⟩) rfl
                                                   have q777 := @Cash.Proof.both ℝ _ q435 q372 q656 q676 Cash.Proof.z Cash.Proof.z Cash.Proof.z q775 q776 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q778 := @Cash.Proof.right0 ℝ _ q684 q704 q442 Cash.Proof.z q704 q777 (@Cash.Proof.azl ℝ q4 q704)
                                                   have q779 := @Cash.Proof.cLeaf ℝ q4 q379 (⟨0, 512000, 0⟩) (⟨512000, 0, 0⟩) rfl
                                                   have q780 := @Cash.Proof.right0 ℝ _ q625 q620 q396 Cash.Proof.z q620 q779 (@Cash.Proof.azl ℝ q4 q620)
                                                   have q781 := @Cash.Proof.right1 ℝ _ q582 q627 q396 q620 (Cash.Proof.node q582 q620) q780 (@Cash.Proof.aj ℝ q4 q582 q620)
                                                   have q782 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q582 q620) q704
                                                   have q783 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q773 q774) (Cash.Proof.both _ _ _ _ _ _ _ q781 q778 q782) (@Cash.Proof.aj ℝ _ _ _)
                                                   have q784 := Cash.Proof.both _ _ _ _ _ _ _ q765 q783 (@Cash.Proof.aj ℝ _ q358 _)
                                                   let q785 := Cash.Proof.node q359 q494
                                                   have q786 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q359 q494) (@Cash.Proof.aj ℝ q4 q746 q785)
                                                   let q787 := Cash.Proof.node q746 q785
                                                   have q788 := Cash.Proof.right1 _ _ _ _ _ q786 (@Cash.Proof.aj ℝ q4 q722 q787)
                                                   have q789 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q722 q787) q752
                                                   have q790 := Cash.Proof.both _ _ _ _ _ _ _ q784 (Cash.Proof.right0 _ _ _ _ _ q788 q789) (@Cash.Proof.aj ℝ _ _ _)
                                                   have q791 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q461 q755 q790
                                                   have q792 := @Cash.Proof.aLeaf ℝ q4 q476 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   have q793 := @Cash.Proof.cLeaf ℝ q4 q476 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   have q794 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q476) q692 (Cash.Proof.leaf ⟨2, 0, 0⟩ q476) Cash.Proof.z q692 q793 (@Cash.Proof.azl ℝ q4 q692)
                                                   have q795 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q71) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q67) q69 q792 q794
                                                   have q796 := @Cash.Proof.cLeaf ℝ q4 q690 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q797 := Cash.Proof.both _ _ _ _ _ _ _ q793 q796 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q798 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q476) rfl
                                                   have q799 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q690) rfl
                                                   let q800 := Cash.Proof.leaf ⟨0, 1, 1⟩ q690
                                                   have q801 := Cash.Proof.mulL _ _ _ _ _ _ q798 q799 (@Cash.Proof.aj ℝ q4 q477 q800)
                                                   have q802 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) q801 (Cash.L.negD _ _ 4 q797 (Cash.L.packD _ _ q795))
                                                   have q803 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node q477 q800) Cash.Proof.Kind.eq q802
                                                   have q804 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1024, 0⟩) (⟨0, 1024, 0⟩) (@Cash.Proof.epsR ℝ q4 q476) rfl
                                                   have q805 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1024, 0⟩) (⟨512, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q690) rfl
                                                   let q806 := Cash.Proof.leaf ⟨0, 1024, 0⟩ q476
                                                   let q807 := Cash.Proof.leaf ⟨512, 0, 0⟩ q690
                                                   have q808 := Cash.Proof.mulL _ _ _ _ _ _ q804 q805 (@Cash.Proof.aj ℝ q4 q806 q807)
                                                   have q809 := @Cash.Proof.aLeaf ℝ q4 q545 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   have q810 := @Cash.Proof.cLeaf ℝ q4 q545 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   let q811 := Cash.Proof.pre (Cash.L.Lg q19) 1 Cash.Proof.eps
                                                   let q812 := Cash.Proof.leaf ⟨1, 0, 0⟩ q811
                                                   have q813 := Cash.Proof.left0 _ _ _ _ _ q810 (@Cash.Proof.azl ℝ q4 q812)
                                                   have q814 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q23) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q19) q21 q809 q813
                                                   have q815 := @Cash.Proof.cLeaf ℝ q4 q811 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q816 := Cash.Proof.both _ _ _ _ _ _ _ q810 q815 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q817 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q545) rfl
                                                   have q818 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q811) rfl
                                                   have q819 := Cash.Proof.mulL _ _ _ _ _ _ q817 q818 (@Cash.Proof.aj ℝ _ q546 _)
                                                   have q820 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) q819 (Cash.L.negD _ _ 4 q816 (Cash.L.packD _ _ q814))
                                                   have q821 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node q546 (Cash.Proof.leaf ⟨0, 1, 1⟩ q811)) Cash.Proof.Kind.eq q820
                                                   have q822 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q4 q545) rfl
                                                   have q823 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 4, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q811) rfl
                                                   have q824 := Cash.Proof.mulL _ _ _ _ _ _ q822 q823 (@Cash.Proof.aj ℝ _ _ _)
                                                   have q825 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q803 q808) (Cash.Proof.heqMul _ _ _ q821 q824) (@Cash.Proof.both ℝ _ q806 q807 _ _ _ _ _ (@Cash.Proof.aj ℝ _ q806 _)
                                                     (@Cash.Proof.aj ℝ _ q807 _) (@Cash.Proof.aj ℝ _ _ _))
                                                   let q827 := Cash.Proof.node (Cash.Proof.node q466 q382) (Cash.Proof.leaf ⟨0, 1, 0⟩ q573)
                                                   have q828 := @Cash.Proof.cLeaf ℝ q4 q465 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q829 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q465) q204 q466 q382 Cash.Proof.z Cash.Proof.z Cash.Proof.z q828 q202 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q830 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q573)
                                                   have q831 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q114) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q134)
                                                     (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q110) q112 (@Cash.Proof.aj ℝ q4 q466 q382) (Cash.Proof.left0 _ _ _ _ _ q829 q830)
                                                   have q832 := @Cash.L.weaken ℝ _ q110 1 3 rfl (Cash.L.refute _ _ q219)
                                                   have q833 := @Cash.Proof.cLeaf ℝ q4 q573 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q834 := @Cash.Proof.cLeaf ℝ q4 q465 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q835 := @Cash.Proof.cLeaf ℝ q4 q201 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q836 := @Cash.Proof.both ℝ _ q466 q382 (Cash.Proof.leaf ⟨0, 1, 0⟩ q465) q204 Cash.Proof.z Cash.Proof.z Cash.Proof.z q834 q835 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q837 := Cash.Proof.both _ _ _ _ _ _ _ q836 q833 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q839 := fun (q826 : Cash.L.D q827 3) => Cash.L.orClash _ _ _ _ q831 q832 (Cash.L.negD _ _ _ q837 q826)
                                                   have q840 := @Cash.L.unpackD ℝ q4 q827 Cash.Proof.Kind.eq (Cash.L.refute _ _ q839)
                                                   have q841 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 128000, 0⟩) (⟨128000, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q573) rfl
                                                   have q842 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 128000, 0⟩) (⟨0, 128000, 0⟩) (@Cash.Proof.epsR ℝ q4 q465) rfl
                                                   have q843 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 128000, 0⟩) (⟨0, 128000, 0⟩) (@Cash.Proof.epsR ℝ q4 q201) rfl
                                                   let q844 := Cash.Proof.leaf ⟨0, 128000, 0⟩ q465
                                                   let q845 := Cash.Proof.leaf ⟨0, 128000, 0⟩ q201
                                                   have q846 := Cash.Proof.mulL _ _ _ _ _ _ q842 q843 (@Cash.Proof.aj ℝ q4 q844 q845)
                                                   let q847 := Cash.Proof.leaf ⟨128000, 0, 0⟩ q573
                                                   have q848 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q844 q845) q847
                                                   have q849 := Cash.Proof.heqMul _ _ _ q840 (Cash.Proof.mulL _ _ _ _ _ _ q846 q841 q848)
                                                   have q850 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q825 q849 (@Cash.Proof.both ℝ _ _ _ _ q847 _ _ _ (@Cash.Proof.both ℝ _ q806 _ q844 q845 _ _ _ (@Cash.Proof.ajs ℝ _ q806 q844)
                                                     (@Cash.Proof.ajs ℝ _ _ q845) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ q847) (@Cash.Proof.aj ℝ _ _ _))
                                                   have q851 := @Cash.Proof.aLeaf ℝ q4 q811 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   have q852 := @Cash.Proof.cLeaf ℝ q4 q811 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   let q853 := Cash.Proof.leaf ⟨0, 2, 0⟩ q811
                                                   have q854 := @Cash.Proof.left0 ℝ _ q853 q309 (Cash.Proof.leaf ⟨2, 0, 0⟩ q811) Cash.Proof.z q309 q852 (@Cash.Proof.azl ℝ q4 q309)
                                                   have q855 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q19) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q15) q17 q851 q854
                                                   have q856 := @Cash.Proof.cLeaf ℝ q4 q308 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q857 := Cash.Proof.both _ _ _ _ _ _ _ q852 q856 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q858 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q811) rfl
                                                   have q859 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q308) rfl
                                                   have q860 := Cash.Proof.mulL _ _ _ _ _ _ q858 q859 (@Cash.Proof.aj ℝ _ q812 _)
                                                   have q861 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) q860 (Cash.L.negD _ _ 4 q857 (Cash.L.packD _ _ q855))
                                                   have q862 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node q812 (Cash.Proof.leaf ⟨0, 1, 1⟩ q308)) Cash.Proof.Kind.eq q861
                                                   have q863 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q4 q811) rfl
                                                   have q864 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q308) rfl
                                                   have q865 := Cash.Proof.mulL _ _ _ _ _ _ q863 q864 (@Cash.Proof.aj ℝ q4 q853 q309)
                                                   have q868 := fun (q866 : Cash.L.D q256 3) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q81) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q80) q247
                                                     (Cash.Proof.left0 _ _ _ _ _ q249 q251) _ _ 4 3 (@Cash.L.topD ℝ q4 q81) (@Cash.L.topD ℝ q4 q80) (Cash.L.packD _ _ q245) (@Cash.L.negD ℝ _ q256 _ 3 q254 q866) rfl
                                                   have q869 := @Cash.L.unpackD ℝ q4 q256 Cash.Proof.Kind.eq (Cash.L.refute _ _ q868)
                                                   have q870 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4000, 0, 0⟩) (⟨4000, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q248) rfl
                                                   have q871 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4000, 0, 0⟩) (⟨0, 4000, 0⟩) (@Cash.Proof.epsR ℝ q4 q250) rfl
                                                   have q872 := Cash.Proof.mulL _ _ _ _ _ _ q870 q871 (@Cash.Proof.aj ℝ _ _ _)
                                                   let q873 := Cash.Proof.pre (Cash.L.Lg q90) 1 Cash.Proof.eps
                                                   have q874 := @Cash.Proof.aLeaf ℝ q4 q873 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   have q875 := @Cash.Proof.cLeaf ℝ q4 q873 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   let q876 := Cash.Proof.pre (Cash.L.Lg q86) 1 Cash.Proof.eps
                                                   let q877 := Cash.Proof.leaf ⟨1, 0, 0⟩ q876
                                                   have q878 := Cash.Proof.left1 _ _ _ _ _ q875 (@Cash.Proof.azr ℝ q4 q877)
                                                   have q879 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q90) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q86) q88 q874 q878
                                                   have q880 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8000, 0, 0⟩) (⟨8000, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q876) (@Eq.refl Bool true)
                                                   have q881 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨8000, 0, 0⟩) (⟨0, 16000, 0⟩) (@Cash.Proof.epsR ℝ q4 q873) (@Eq.refl Bool true)
                                                   let q882 := Cash.Proof.leaf ⟨8000, 0, 0⟩ q876
                                                   let q883 := Cash.Proof.leaf ⟨0, 16000, 0⟩ q873
                                                   have q884 := Cash.Proof.mulL _ _ _ _ _ _ q880 q881 (@Cash.Proof.aj ℝ q4 q882 q883)
                                                   have q885 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q879)) q884
                                                   have q886 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q869 q872) q885 (@Cash.Proof.both ℝ _ _ _ q882 q883 _ _ _ (@Cash.Proof.aj ℝ _ _ q882) (@Cash.Proof.ajs ℝ _ _ q883)
                                                     (@Cash.Proof.aj ℝ _ _ _))
                                                   have q887 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.Proof.heqMul _ _ _ q862 q865) q886 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ q853 q309 _ _ _
                                                     (@Cash.Proof.aj ℝ _ q309 _) (@Cash.Proof.aj ℝ _ q853 _)) (@Cash.Proof.aj ℝ _ _ _))
                                                   let q888 := Cash.Proof.pre (Cash.L.Lg q102) 1 Cash.Proof.eps
                                                   have q889 := @Cash.Proof.aLeaf ℝ q4 q888 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   have q890 := @Cash.Proof.cLeaf ℝ q4 q888 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   have q891 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q349)
                                                   have q892 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q102) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q98) q100 q889 (Cash.Proof.left1 _ _ _ _ _ q890 q891)
                                                   have q893 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32000, 0, 0⟩) (⟨32000, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q349) rfl
                                                   have q894 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨32000, 0, 0⟩) (⟨0, 64000, 0⟩) (@Cash.Proof.epsR ℝ q4 q888) (@Eq.refl Bool true)
                                                   let q895 := Cash.Proof.leaf ⟨32000, 0, 0⟩ q349
                                                   let q896 := Cash.Proof.leaf ⟨0, 64000, 0⟩ q888
                                                   have q897 := Cash.Proof.mulL _ _ _ _ _ _ q893 q894 (@Cash.Proof.aj ℝ q4 q895 q896)
                                                   have q898 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q892)) q897
                                                   have q899 := @Cash.Proof.aLeaf ℝ q4 q248 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   have q900 := @Cash.Proof.cLeaf ℝ q4 q248 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   have q901 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q248) q481 (Cash.Proof.leaf ⟨2, 0, 0⟩ q248) Cash.Proof.z q481 q900 (@Cash.Proof.azl ℝ q4 q481)
                                                   have q902 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q80) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q75) q77 q899 q901
                                                   have q903 := @Cash.Proof.cLeaf ℝ q4 q479 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q904 := Cash.Proof.both _ _ _ _ _ _ _ q900 q903 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q905 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q248) rfl
                                                   have q906 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q479) rfl
                                                   have q907 := Cash.Proof.mulL _ _ _ _ _ _ q905 q906 (@Cash.Proof.aj ℝ _ q255 _)
                                                   have q908 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) q907 (Cash.L.negD _ _ 4 q904 (Cash.L.packD _ _ q902))
                                                   have q909 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node q255 (Cash.Proof.leaf ⟨0, 1, 1⟩ q479)) Cash.Proof.Kind.eq q908
                                                   have q910 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2048, 0⟩) (⟨0, 2048, 0⟩) (@Cash.Proof.epsR ℝ q4 q248) rfl
                                                   have q911 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2048, 0⟩) (⟨1024, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q479) rfl
                                                   have q912 := Cash.Proof.mulL _ _ _ _ _ _ q910 q911 (@Cash.Proof.aj ℝ _ _ _)
                                                   have q913 := Cash.Proof.hadd _ _ _ _ _ q898 (Cash.Proof.heqMul _ _ _ q909 q912) (@Cash.Proof.left0 ℝ _ q895 q896 _ _ _ (@Cash.Proof.right1 ℝ _ _ _ q895 _ _ (@Cash.Proof.aj ℝ _ q895 _)
                                                     (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ q896))
                                                   have q914 := @Cash.Proof.aLeaf ℝ q4 q248 (⟨4000, 0, 0⟩) (⟨0, 2048, 0⟩) (⟨1952, 0, 0⟩) rfl
                                                   let q915 := Cash.Proof.leaf ⟨1952, 0, 0⟩ q248
                                                   have q916 := Cash.Proof.left0 _ _ _ _ _ q914 (@Cash.Proof.aj ℝ q4 q915 q882)
                                                   let q917 := Cash.Proof.node q915 q882
                                                   have q918 := Cash.Proof.left1 _ _ _ _ _ q916 (@Cash.Proof.aj ℝ q4 q309 q917)
                                                   let q919 := Cash.Proof.node q309 q917
                                                   let q920 := Cash.Proof.node q895 (Cash.Proof.leaf ⟨1024, 0, 0⟩ q479)
                                                   have q921 := Cash.Proof.right0 _ _ _ _ _ q918 (@Cash.Proof.aj ℝ q4 q919 q920)
                                                   let q922 := Cash.Proof.node q919 q920
                                                   have q923 := Cash.Proof.left1 _ _ _ _ _ q921 (@Cash.Proof.aj ℝ q4 q853 q922)
                                                   let q924 := Cash.Proof.node q883 q896
                                                   let q925 := Cash.Proof.leaf ⟨0, 4000, 0⟩ q250
                                                   have q926 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q883 q896) (@Cash.Proof.aj ℝ q4 q924 q925)
                                                   let q927 := Cash.Proof.node q924 q925
                                                   have q928 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q853 q922) q927
                                                   have q929 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q887 q913 (Cash.Proof.both _ _ _ _ _ _ _ q923 q926 q928)
                                                   have q930 := @Cash.Proof.cLeaf ℝ q4 q811 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                   have q931 := @Cash.Proof.left1 ℝ _ q807 (Cash.Proof.leaf ⟨2, 0, 0⟩ q811) q853 Cash.Proof.z q807 q930 (@Cash.Proof.azr ℝ q4 q807)
                                                   have q932 := Cash.Proof.left0 _ _ _ _ _ q931 (@Cash.Proof.aj ℝ q4 q807 q847)
                                                   let q933 := Cash.Proof.node q807 q847
                                                   have q934 := Cash.Proof.right0 _ _ _ _ _ q932 (@Cash.Proof.aj ℝ q4 q933 q922)
                                                   let q935 := Cash.Proof.node q933 q922
                                                   have q936 := Cash.Proof.right0 _ _ _ _ _ q934 (@Cash.Proof.aj ℝ q4 q935 q927)
                                                   let q937 := Cash.Proof.node q844 q806
                                                   let q938 := Cash.Proof.leaf ⟨0, 4, 0⟩ q545
                                                   have q939 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q937 (Cash.Proof.node q845 q938)) (Cash.Proof.node q935 q927)
                                                   have q940 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q850 q929 (Cash.Proof.left1 _ _ _ _ _ q936 q939)
                                                   let q942 := Cash.Proof.node (Cash.Proof.node q353 q382) (Cash.Proof.leaf ⟨0, 1, 0⟩ q873)
                                                   have q943 := @Cash.Proof.cLeaf ℝ q4 q352 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q944 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q352) q204 q353 q382 Cash.Proof.z Cash.Proof.z Cash.Proof.z q943 q202 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q945 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q873)
                                                   have q946 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q94) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q134)
                                                     (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q90) q92 (@Cash.Proof.aj ℝ q4 q353 q382) (Cash.Proof.left0 _ _ _ _ _ q944 q945)
                                                   have q947 := @Cash.L.weaken ℝ _ q90 1 3 rfl (Cash.L.refute _ _ q229)
                                                   have q948 := @Cash.Proof.cLeaf ℝ q4 q873 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q949 := @Cash.Proof.cLeaf ℝ q4 q352 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q950 := @Cash.Proof.both ℝ _ q353 q382 (Cash.Proof.leaf ⟨0, 1, 0⟩ q352) q204 Cash.Proof.z Cash.Proof.z Cash.Proof.z q949 q835 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q951 := Cash.Proof.both _ _ _ _ _ _ _ q950 q948 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q953 := fun (q941 : Cash.L.D q942 3) => Cash.L.orClash _ _ _ _ q946 q947 (Cash.L.negD _ _ _ q951 q941)
                                                   have q954 := @Cash.L.unpackD ℝ q4 q942 Cash.Proof.Kind.eq (Cash.L.refute _ _ q953)
                                                   have q955 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 16000, 0⟩) (⟨16000, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q873) rfl
                                                   have q956 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16000, 0⟩) (⟨0, 16000, 0⟩) (@Cash.Proof.epsR ℝ q4 q352) rfl
                                                   have q957 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16000, 0⟩) (⟨0, 16000, 0⟩) (@Cash.Proof.epsR ℝ q4 q201) rfl
                                                   let q958 := Cash.Proof.leaf ⟨0, 16000, 0⟩ q352
                                                   let q959 := Cash.Proof.leaf ⟨0, 16000, 0⟩ q201
                                                   have q960 := Cash.Proof.mulL _ _ _ _ _ _ q956 q957 (@Cash.Proof.aj ℝ q4 q958 q959)
                                                   let q961 := Cash.Proof.leaf ⟨16000, 0, 0⟩ q873
                                                   have q962 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q958 q959) q961
                                                   have q963 := Cash.Proof.heqMul _ _ _ q954 (Cash.Proof.mulL _ _ _ _ _ _ q960 q955 q962)
                                                   have q964 := @Cash.Proof.aLeaf ℝ q4 q601 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   have q965 := @Cash.Proof.cLeaf ℝ q4 q601 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   let q966 := Cash.Proof.pre (Cash.L.Lg q43) 1 Cash.Proof.eps
                                                   let q967 := Cash.Proof.leaf ⟨1, 0, 0⟩ q966
                                                   have q968 := Cash.Proof.left0 _ _ _ _ _ q965 (@Cash.Proof.azl ℝ q4 q967)
                                                   have q969 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q47) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q43) q45 q964 q968
                                                   have q970 := @Cash.Proof.cLeaf ℝ q4 q966 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q971 := Cash.Proof.both _ _ _ _ _ _ _ q965 q970 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q972 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q601) rfl
                                                   have q973 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q966) rfl
                                                   have q974 := Cash.Proof.mulL _ _ _ _ _ _ q972 q973 (@Cash.Proof.aj ℝ _ q604 _)
                                                   have q975 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) q974 (Cash.L.negD _ _ 4 q971 (Cash.L.packD _ _ q969))
                                                   have q976 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node q604 (Cash.Proof.leaf ⟨0, 1, 1⟩ q966)) Cash.Proof.Kind.eq q975
                                                   have q977 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 128, 0⟩) (⟨0, 128, 0⟩) (@Cash.Proof.epsR ℝ q4 q601) rfl
                                                   have q978 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 128, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q966) rfl
                                                   have q979 := Cash.Proof.mulL _ _ _ _ _ _ q977 q978 (@Cash.Proof.aj ℝ _ _ _)
                                                   let q981 := Cash.Proof.node (Cash.Proof.node q382 q577) (Cash.Proof.leaf ⟨0, 1, 0⟩ q888)
                                                   have q982 := @Cash.Proof.cLeaf ℝ q4 q576 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q983 := @Cash.Proof.both ℝ _ q204 (Cash.Proof.leaf ⟨0, 1, 0⟩ q576) q382 q577 Cash.Proof.z Cash.Proof.z Cash.Proof.z q202 q982 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q984 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q888)
                                                   have q985 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q106) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q134)
                                                     (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q102) q104 (@Cash.Proof.ajs ℝ q4 q577 q382) (Cash.Proof.left0 _ _ _ _ _ q983 q984)
                                                   have q986 := @Cash.L.weaken ℝ _ q102 1 3 rfl (Cash.L.refute _ _ q223)
                                                   have q987 := @Cash.Proof.cLeaf ℝ q4 q888 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q988 := @Cash.Proof.cLeaf ℝ q4 q576 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q989 := @Cash.Proof.both ℝ _ q382 q577 q204 (Cash.Proof.leaf ⟨0, 1, 0⟩ q576) Cash.Proof.z Cash.Proof.z Cash.Proof.z q835 q988 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q990 := Cash.Proof.both _ _ _ _ _ _ _ q989 q987 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q992 := fun (q980 : Cash.L.D q981 3) => Cash.L.orClash _ _ _ _ q985 q986 (Cash.L.negD _ _ _ q990 q980)
                                                   have q993 := @Cash.L.unpackD ℝ q4 q981 Cash.Proof.Kind.eq (Cash.L.refute _ _ q992)
                                                   have q994 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 64000, 0⟩) (⟨64000, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q888) rfl
                                                   have q995 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 64000, 0⟩) (⟨0, 64000, 0⟩) (@Cash.Proof.epsR ℝ q4 q201) rfl
                                                   have q996 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 64000, 0⟩) (⟨0, 64000, 0⟩) (@Cash.Proof.epsR ℝ q4 q576) rfl
                                                   let q997 := Cash.Proof.leaf ⟨0, 64000, 0⟩ q201
                                                   let q998 := Cash.Proof.leaf ⟨0, 64000, 0⟩ q576
                                                   have q999 := Cash.Proof.mulL _ _ _ _ _ _ q995 q996 (@Cash.Proof.aj ℝ q4 q997 q998)
                                                   let q1000 := Cash.Proof.leaf ⟨64000, 0, 0⟩ q888
                                                   have q1001 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q997 q998) q1000
                                                   have q1002 := Cash.Proof.heqMul _ _ _ q993 (Cash.Proof.mulL _ _ _ _ _ _ q999 q994 q1001)
                                                   have q1003 := @Cash.Proof.aLeaf ℝ q4 q966 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   have q1004 := @Cash.Proof.cLeaf ℝ q4 q966 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   have q1005 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q966) q644 (Cash.Proof.leaf ⟨2, 0, 0⟩ q966) Cash.Proof.z q644 q1004 (@Cash.Proof.azl ℝ q4 q644)
                                                   have q1006 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q43) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q39) q41 q1003 q1005
                                                   have q1007 := @Cash.Proof.cLeaf ℝ q4 q642 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q1008 := Cash.Proof.both _ _ _ _ _ _ _ q1004 q1007 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q1009 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q966) rfl
                                                   have q1010 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q642) rfl
                                                   have q1011 := Cash.Proof.mulL _ _ _ _ _ _ q1009 q1010 (@Cash.Proof.aj ℝ _ q967 _)
                                                   have q1012 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) q1011 (Cash.L.negD _ _ 4 q1008 (Cash.L.packD _ _ q1006))
                                                   have q1013 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node q967 (Cash.Proof.leaf ⟨0, 1, 1⟩ q642)) Cash.Proof.Kind.eq q1012
                                                   have q1014 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 64, 0⟩) (⟨0, 64, 0⟩) (@Cash.Proof.epsR ℝ q4 q966) rfl
                                                   have q1015 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 64, 0⟩) (⟨32, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q642) rfl
                                                   have q1016 := Cash.Proof.mulL _ _ _ _ _ _ q1014 q1015 (@Cash.Proof.aj ℝ _ _ _)
                                                   have q1017 := Cash.Proof.hadd _ _ _ _ _ q1002 (Cash.Proof.heqMul _ _ _ q1013 q1016) (@Cash.Proof.left1 ℝ _ _ q1000 _ _ _ (@Cash.Proof.right1 ℝ _ _ _ q1000 _ _ (@Cash.Proof.aj ℝ _ q1000 _)
                                                     (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                                   have q1018 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.Proof.heqMul _ _ _ q976 q979) q1017 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ q997 q998 _ _ _
                                                     (@Cash.Proof.ajs ℝ _ _ q998) (@Cash.Proof.aj ℝ _ q997 _)) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q966 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _))
                                                     (@Cash.Proof.aj ℝ _ _ _))
                                                   have q1019 := @Cash.Proof.aLeaf ℝ q4 q201 (⟨0, 16000, 0⟩) (⟨0, 64000, 0⟩) (⟨0, 80000, 0⟩) rfl
                                                   let q1020 := Cash.Proof.leaf ⟨0, 80000, 0⟩ q201
                                                   let q1021 := Cash.Proof.node q998 (Cash.Proof.leaf ⟨0, 128, 0⟩ q601)
                                                   have q1022 := Cash.Proof.right0 _ _ _ _ _ q1019 (@Cash.Proof.aj ℝ q4 q1020 q1021)
                                                   let q1023 := Cash.Proof.node q1020 q1021
                                                   have q1024 := Cash.Proof.left1 _ _ _ _ _ q1022 (@Cash.Proof.aj ℝ q4 q958 q1023)
                                                   let q1025 := Cash.Proof.leaf ⟨32, 0, 0⟩ q642
                                                   let q1026 := Cash.Proof.node q1000 q1025
                                                   let q1027 := Cash.Proof.node q961 q1026
                                                   have q1028 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q958 q1023) q1027
                                                   have q1029 := Cash.Proof.both _ _ _ _ _ _ _ q1024 (@Cash.Proof.aj ℝ q4 q961 q1026) q1028
                                                   have q1030 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q963 q1018 q1029
                                                   have q1033 := fun (q1031 : Cash.L.D q312 3) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q15)
                                                     (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q6) q306 q310 _ _ 4 _ (@Cash.L.topD ℝ q4 q15) (@Cash.L.topD ℝ q4 q6) (Cash.L.packD _ _ q304) q1031 rfl
                                                   have q1034 := @Cash.L.unpackD ℝ q4 q312 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1033)
                                                   have q1035 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q308) rfl
                                                   have q1036 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q7) rfl
                                                   have q1037 := Cash.Proof.mulL _ _ _ _ _ _ q1035 q1036 (@Cash.Proof.aj ℝ _ _ q8)
                                                   have q1038 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q1030 (Cash.Proof.heqMul _ _ _ q1034 q1037) (@Cash.Proof.left1 ℝ _ _ q1027 _ _ _ (@Cash.Proof.right1 ℝ _ _ q8 q1027 _ _
                                                     (@Cash.Proof.aj ℝ _ q1027 q8) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                                   have q1039 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                   have q1040 := Cash.Proof.mLeaf _ _ _ (⟨83333, 0, 0⟩) (⟨1, 0, 0⟩) (⟨83333, 0, 0⟩) q1039 rfl
                                                   have q1041 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                   have q1042 := Cash.Proof.mLeaf _ _ _ (⟨193494, 0, 0⟩) (⟨1, 0, 0⟩) (⟨193494, 0, 0⟩) q1041 rfl
                                                   have q1043 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 83333, 0⟩) (⟨83333, 0, 0⟩) rfl
                                                   have q1044 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨193494, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                   have q1045 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ q9 q138 (@Cash.Proof.hpos ℝ q4 (⟨5, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q1040 q1042 (Cash.Proof.left1 _ _ _ _ _ q1043 q1044)
                                                     (@Eq.refl Bool true)
                                                   have q1046 := Cash.Proof.mLeaf _ _ _ (⟨193494, 0, 0⟩) (⟨1, 0, 193493⟩) (⟨1, 0, 0⟩) q340 rfl
                                                   have q1047 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                   have q1048 := Cash.Proof.mLeaf _ _ _ (⟨0, 83333, 0⟩) (⟨1, 0, 193493⟩) (⟨0, 83333, 193493⟩) q1047 rfl
                                                   have q1049 := Cash.Proof.mulL _ _ _ _ _ _ q1046 q1048 (@Cash.Proof.aj ℝ _ _ _)
                                                   have q1050 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 193493⟩) rfl) q1049 (Cash.L.packD _ _ q1045)
                                                   have q1051 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                                     ⟨0, 83333, 193493⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q1050
                                                   have q1052 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨193494, 0, 83332⟩) (⟨193494, 0, 83332⟩) q340 rfl
                                                   have q1053 := Cash.Proof.mLeaf _ _ _ (⟨0, 83333, 193493⟩) (⟨193494, 0, 83332⟩) (⟨0, 1, 0⟩) q1047 rfl
                                                   have q1054 := Cash.Proof.mulL _ _ _ _ _ _ q1052 q1053 (@Cash.Proof.aj ℝ _ _ _)
                                                   have q1055 := Cash.Proof.hmul _ _ _ _ _ q1051 (@Cash.Proof.hpos ℝ q4 (⟨193494, 0, 83332⟩) rfl) q1054
                                                   let q1057 := Cash.Proof.node (Cash.Proof.node q501 q382) (Cash.Proof.leaf ⟨0, 1, 0⟩ q462)
                                                   have q1058 := @Cash.Proof.cLeaf ℝ q4 q500 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q1059 := Cash.Proof.both _ _ _ _ _ _ _ q1058 q202 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q1060 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q462)
                                                   have q1061 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q122) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q134)
                                                     (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q118) q120 (@Cash.Proof.aj ℝ q4 q501 q382) (Cash.Proof.left0 _ _ _ _ _ q1059 q1060)
                                                   have q1062 := @Cash.L.weaken ℝ _ q118 1 3 rfl (Cash.L.refute _ _ q215)
                                                   have q1064 := fun (q1056 : Cash.L.D q1057 3) => Cash.L.orClash _ _ _ _ q1061 q1062 (@Cash.L.negD ℝ _ q1057 _ 3 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                                     (@Cash.Proof.both ℝ _ q501 q382 _ q204 _ _ _ q504 q835 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.cLeaf ℝ _ q462 _ _ (@Eq.refl Bool true))
                                                     (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) q1056)
                                                   have q1065 := @Cash.L.unpackD ℝ q4 q1057 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1064)
                                                   have q1066 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 256000, 0⟩) (⟨256000, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q462) rfl
                                                   have q1067 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 256000, 0⟩) (⟨0, 256000, 0⟩) (@Cash.Proof.epsR ℝ q4 q500) rfl
                                                   have q1068 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 256000, 0⟩) (⟨0, 256000, 0⟩) (@Cash.Proof.epsR ℝ q4 q201) rfl
                                                   have q1069 := Cash.Proof.mulL _ _ _ _ _ _ q1067 q1068 (@Cash.Proof.aj ℝ _ _ _)
                                                   let q1070 := Cash.Proof.leaf ⟨0, 256000, 0⟩ q500
                                                   let q1071 := Cash.Proof.leaf ⟨256000, 0, 0⟩ q462
                                                   have q1072 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q1070 (Cash.Proof.leaf ⟨0, 256000, 0⟩ q201)) q1071
                                                   have q1073 := Cash.Proof.heqMul _ _ _ q1065 (Cash.Proof.mulL _ _ _ _ _ _ q1069 q1066 q1072)
                                                   have q1074 := @Cash.Proof.aLeaf ℝ q4 q688 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   have q1075 := @Cash.Proof.cLeaf ℝ q4 q688 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   have q1076 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q688) q664 (Cash.Proof.leaf ⟨2, 0, 0⟩ q688) Cash.Proof.z q664 q1075 (@Cash.Proof.azl ℝ q4 q664)
                                                   have q1077 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q63) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q59) q61 q1074 q1076
                                                   have q1078 := @Cash.Proof.cLeaf ℝ q4 q662 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q1079 := Cash.Proof.both _ _ _ _ _ _ _ q1075 q1078 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q1080 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q688) rfl
                                                   have q1081 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q662) rfl
                                                   let q1082 := Cash.Proof.leaf ⟨0, 1, 1⟩ q662
                                                   have q1083 := Cash.Proof.mulL _ _ _ _ _ _ q1080 q1081 (@Cash.Proof.aj ℝ q4 q689 q1082)
                                                   have q1084 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) q1083 (Cash.L.negD _ _ 4 q1079 (Cash.L.packD _ _ q1077))
                                                   have q1085 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node q689 q1082) Cash.Proof.Kind.eq q1084
                                                   have q1086 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 512, 0⟩) (⟨0, 512, 0⟩) (@Cash.Proof.epsR ℝ q4 q688) rfl
                                                   have q1087 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 512, 0⟩) (⟨256, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q662) rfl
                                                   let q1088 := Cash.Proof.leaf ⟨0, 512, 0⟩ q688
                                                   let q1089 := Cash.Proof.leaf ⟨256, 0, 0⟩ q662
                                                   have q1090 := Cash.Proof.mulL _ _ _ _ _ _ q1086 q1087 (@Cash.Proof.aj ℝ q4 q1088 q1089)
                                                   have q1091 := Cash.Proof.hadd _ _ _ _ _ q1073 (Cash.Proof.heqMul _ _ _ q1085 q1090) (@Cash.Proof.both ℝ _ _ q1071 q1088 q1089 _ _ _ (@Cash.Proof.aj ℝ _ _ q1088)
                                                     (@Cash.Proof.aj ℝ _ q1071 q1089) (@Cash.Proof.aj ℝ _ _ _))
                                                   have q1092 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q1055 q1091 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ q1088 _ _ _ (@Cash.Proof.ajs ℝ _ _ _)
                                                     (@Cash.Proof.aj ℝ _ _ q1088)) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                                   have q1093 := @Cash.Proof.aLeaf ℝ q4 q876 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   have q1094 := @Cash.Proof.cLeaf ℝ q4 q876 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                   have q1095 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q876) (Cash.Proof.leaf ⟨1, 0, 0⟩ q250) (Cash.Proof.leaf ⟨2, 0, 0⟩ q876) Cash.Proof.z (Cash.Proof.leaf
                                                     ⟨1, 0, 0⟩ q250) q1094 q251
                                                   have q1096 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q86) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q81) q84 q1093 q1095
                                                   have q1097 := @Cash.Proof.cLeaf ℝ q4 q250 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q1098 := Cash.Proof.both _ _ _ _ _ _ _ q1094 q1097 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q1099 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q876) rfl
                                                   have q1100 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q250) rfl
                                                   let q1101 := Cash.Proof.leaf ⟨0, 1, 1⟩ q250
                                                   have q1102 := Cash.Proof.mulL _ _ _ _ _ _ q1099 q1100 (@Cash.Proof.aj ℝ q4 q877 q1101)
                                                   have q1103 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) q1102 (Cash.L.negD _ _ 4 q1098 (Cash.L.packD _ _ q1096))
                                                   have q1104 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node q877 q1101) Cash.Proof.Kind.eq q1103
                                                   have q1105 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8000, 0⟩) (⟨0, 8000, 0⟩) (@Cash.Proof.epsR ℝ q4 q876) rfl
                                                   have q1106 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 8000, 0⟩) (⟨4000, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q250) rfl
                                                   let q1107 := Cash.Proof.leaf ⟨0, 8000, 0⟩ q876
                                                   let q1108 := Cash.Proof.leaf ⟨4000, 0, 0⟩ q250
                                                   have q1109 := Cash.Proof.mulL _ _ _ _ _ _ q1105 q1106 (@Cash.Proof.aj ℝ q4 q1107 q1108)
                                                   have q1110 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q1092 (Cash.Proof.heqMul _ _ _ q1104 q1109) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ q1107 q1108 _ _ _
                                                     (@Cash.Proof.aj ℝ _ _ q1108) (@Cash.Proof.aj ℝ _ q1107 _)) (@Cash.Proof.aj ℝ _ _ _))
                                                   have q1111 := @Cash.Proof.aLeaf ℝ q4 q201 (⟨0, 80000, 0⟩) (⟨0, 256000, 0⟩) (⟨0, 336000, 0⟩) rfl
                                                   let q1112 := Cash.Proof.leaf ⟨0, 336000, 0⟩ q201
                                                   have q1113 := Cash.Proof.right1 _ _ _ _ _ q1111 (@Cash.Proof.aj ℝ q4 q1070 q1112)
                                                   let q1114 := Cash.Proof.node q1070 q1112
                                                   have q1115 := @Cash.Proof.aj ℝ q4 q1114 (Cash.Proof.leaf ⟨193494, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                   let q1116 := Cash.Proof.node q1114 (Cash.Proof.leaf ⟨193494, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                   let q1117 := Cash.Proof.node q1021 q1088
                                                   have q1118 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q1113 q1115) (@Cash.Proof.aj ℝ q4 q1021 q1088) (@Cash.Proof.aj ℝ q4 q1116 q1117)
                                                   let q1119 := Cash.Proof.node q1116 q1117
                                                   have q1120 := Cash.Proof.left1 _ _ _ _ _ q1118 (@Cash.Proof.aj ℝ q4 q958 q1119)
                                                   let q1121 := Cash.Proof.leaf ⟨0, 1, 0⟩ q308
                                                   let q1122 := Cash.Proof.node q1027 q8
                                                   let q1123 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node q1071 q1089)
                                                   let q1124 := Cash.Proof.node q1123 q1108
                                                   let q1125 := Cash.Proof.node q1121 q1107
                                                   let q1126 := Cash.Proof.node q1122 q1124
                                                   have q1127 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q1121 q1107) (@Cash.Proof.aj ℝ q4 q1122 q1124) (@Cash.Proof.aj ℝ q4 q1125 q1126)
                                                   have q1128 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q958 q1119) (Cash.Proof.node q1125 q1126)
                                                   have q1129 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q1038 q1110 (Cash.Proof.both _ _ _ _ _ _ _ q1120 q1127 q1128)
                                                   have q1130 := @Cash.Proof.aLeaf ℝ q4 q201 (⟨0, 128000, 0⟩) (⟨0, 336000, 0⟩) (⟨0, 464000, 0⟩) rfl
                                                   let q1131 := Cash.Proof.leaf ⟨0, 464000, 0⟩ q201
                                                   have q1132 := Cash.Proof.right1 _ _ _ _ _ q1130 (@Cash.Proof.aj ℝ q4 q1070 q1131)
                                                   have q1133 := @Cash.Proof.ajs ℝ q4 q938 (Cash.Proof.leaf ⟨193494, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                   let q1134 := Cash.Proof.node q1070 q1131
                                                   let q1135 := Cash.Proof.node (Cash.Proof.leaf ⟨193494, 0, 83332⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q938
                                                   have q1136 := Cash.Proof.both _ _ _ _ _ _ _ q1132 q1133 (@Cash.Proof.aj ℝ q4 q1134 q1135)
                                                   let q1137 := Cash.Proof.node q1134 q1135
                                                   have q1138 := Cash.Proof.left1 _ _ _ _ _ q1136 (@Cash.Proof.aj ℝ q4 q937 q1137)
                                                   let q1139 := Cash.Proof.node q937 q1137
                                                   have q1140 := Cash.Proof.right0 _ _ _ _ _ q1138 (@Cash.Proof.aj ℝ q4 q1139 q1117)
                                                   have q1141 := @Cash.Proof.aj ℝ q4 q958 (Cash.Proof.node q1139 q1117)
                                                   have q1142 := @Cash.Proof.cLeaf ℝ q4 q876 (⟨8000, 0, 0⟩) (⟨0, 8000, 0⟩) rfl
                                                   have q1143 := @Cash.Proof.left1 ℝ _ q915 q882 q1107 Cash.Proof.z q915 q1142 (@Cash.Proof.azr ℝ q4 q915)
                                                   have q1144 := @Cash.Proof.both ℝ _ q309 q917 q1121 q1107 Cash.Proof.z q915 q915 q856 q1143 (@Cash.Proof.azl ℝ q4 q915)
                                                   have q1145 := @Cash.Proof.left0 ℝ _ q919 q920 q1125 q915 (Cash.Proof.node q915 q920) q1144 (@Cash.Proof.aj ℝ q4 q915 q920)
                                                   have q1146 := @Cash.Proof.aj ℝ q4 q933 (Cash.Proof.node q915 q920)
                                                   have q1147 := @Cash.Proof.cLeaf ℝ q4 q873 (⟨0, 16000, 0⟩) (⟨16000, 0, 0⟩) rfl
                                                   have q1148 := @Cash.Proof.cLeaf ℝ q4 q888 (⟨0, 64000, 0⟩) (⟨64000, 0, 0⟩) rfl
                                                   have q1149 := @Cash.Proof.right0 ℝ _ q1000 q1025 q896 Cash.Proof.z q1025 q1148 (@Cash.Proof.azl ℝ q4 q1025)
                                                   have q1150 := @Cash.Proof.both ℝ _ q883 q896 q961 q1026 Cash.Proof.z q1025 q1025 q1147 q1149 (@Cash.Proof.azl ℝ q4 q1025)
                                                   have q1151 := @Cash.Proof.right0 ℝ _ q1027 q8 q924 q1025 (Cash.Proof.node q1025 q8) q1150 (@Cash.Proof.aj ℝ q4 q1025 q8)
                                                   have q1152 := @Cash.Proof.cLeaf ℝ q4 q250 (⟨0, 4000, 0⟩) (⟨4000, 0, 0⟩) rfl
                                                   have q1153 := @Cash.Proof.right1 ℝ _ q1123 q1108 q925 Cash.Proof.z q1123 q1152 (@Cash.Proof.azr ℝ q4 q1123)
                                                   have q1154 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q1025 q8) q1123
                                                   have q1155 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q1145 q1146) (Cash.Proof.both _ _ _ _ _ _ _ q1151 q1153 q1154) (@Cash.Proof.aj ℝ _ _ _)
                                                   have q1156 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q1140 q1141) q1155 (@Cash.Proof.aj ℝ _ _ _)
                                                   have q1157 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q940 q1129 q1156
                                                   have q1158 := @Cash.Proof.cLeaf ℝ q4 q352 (⟨16000, 0, 0⟩) (⟨0, 16000, 0⟩) rfl
                                                   have q1159 := @Cash.Proof.cLeaf ℝ q4 q465 (⟨128000, 0, 0⟩) (⟨0, 128000, 0⟩) rfl
                                                   have q1160 := @Cash.Proof.cLeaf ℝ q4 q476 (⟨1024, 0, 0⟩) (⟨0, 1024, 0⟩) rfl
                                                   have q1161 := @Cash.Proof.both ℝ _ q471 q493 q844 q806 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1159 q1160 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q1162 := @Cash.Proof.cLeaf ℝ q4 q500 (⟨256000, 0, 0⟩) (⟨0, 256000, 0⟩) rfl
                                                   have q1163 := @Cash.Proof.cLeaf ℝ q4 q201 (⟨464000, 0, 0⟩) (⟨0, 464000, 0⟩) rfl
                                                   have q1164 := Cash.Proof.both _ _ _ _ _ _ _ q1162 q1163 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q1165 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 193494, 83332⟩) (⟨193494, 0, 83332⟩) rfl
                                                   have q1166 := @Cash.Proof.cLeaf ℝ q4 q545 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                                   have q1167 := Cash.Proof.both _ _ _ _ _ _ _ q1165 q1166 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q1168 := Cash.Proof.both _ _ _ _ _ _ _ q1164 q1167 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q1169 := @Cash.Proof.both ℝ _ q734 (Cash.Proof.node q771 q772) q937 q1137 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1161 q1168 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q1170 := @Cash.Proof.cLeaf ℝ q4 q688 (⟨512, 0, 0⟩) (⟨0, 512, 0⟩) rfl
                                                   have q1171 := @Cash.Proof.cLeaf ℝ q4 q576 (⟨64000, 0, 0⟩) (⟨0, 64000, 0⟩) rfl
                                                   have q1172 := @Cash.Proof.cLeaf ℝ q4 q601 (⟨128, 0, 0⟩) (⟨0, 128, 0⟩) rfl
                                                   have q1173 := @Cash.Proof.both ℝ _ q582 q620 q998 (Cash.Proof.leaf ⟨0, 128, 0⟩ q601) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1171 q1172 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q1174 := Cash.Proof.both _ _ _ _ _ _ _ q1173 q1170 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q1175 := Cash.Proof.both _ _ _ _ _ _ _ q1169 q1174 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q1176 := @Cash.Proof.both ℝ _ q358 (Cash.Proof.node (Cash.Proof.node q734 (Cash.Proof.node q771 q772)) (Cash.Proof.node (Cash.Proof.node q582 q620) q704)) q958
                                                     (Cash.Proof.node q1139 q1117) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1158 q1175 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q1177 := @Cash.Proof.cLeaf ℝ q4 q690 (⟨0, 512, 0⟩) (⟨512, 0, 0⟩) rfl
                                                   have q1178 := @Cash.Proof.cLeaf ℝ q4 q573 (⟨0, 128000, 0⟩) (⟨128000, 0, 0⟩) rfl
                                                   have q1179 := @Cash.Proof.both ℝ _ q705 q583 q807 q847 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1177 q1178 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q1180 := @Cash.Proof.cLeaf ℝ q4 q248 (⟨0, 1952, 0⟩) (⟨1952, 0, 0⟩) rfl
                                                   have q1181 := @Cash.Proof.cLeaf ℝ q4 q349 (⟨0, 32000, 0⟩) (⟨32000, 0, 0⟩) rfl
                                                   have q1182 := @Cash.Proof.cLeaf ℝ q4 q479 (⟨0, 1024, 0⟩) (⟨1024, 0, 0⟩) rfl
                                                   have q1183 := @Cash.Proof.both ℝ _ q359 q494 q895 (Cash.Proof.leaf ⟨1024, 0, 0⟩ q479) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1181 q1182 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q1184 := Cash.Proof.both _ _ _ _ _ _ _ q1180 q1183 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q1185 := @Cash.Proof.both ℝ _ q722 q787 q933 (Cash.Proof.node q915 q920) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1179 q1184 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q1186 := @Cash.Proof.cLeaf ℝ q4 q642 (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                                                   have q1187 := @Cash.Proof.right0 ℝ _ q1025 q8 q657 Cash.Proof.z q8 q1186 (@Cash.Proof.azl ℝ q4 q8)
                                                   have q1188 := @Cash.Proof.cLeaf ℝ q4 q462 (⟨0, 256000, 0⟩) (⟨256000, 0, 0⟩) rfl
                                                   have q1189 := @Cash.Proof.cLeaf ℝ q4 q662 (⟨0, 256, 0⟩) (⟨256, 0, 0⟩) rfl
                                                   have q1190 := @Cash.Proof.both ℝ _ q472 q677 q1071 q1089 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1188 q1189 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                   have q1191 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                   have q1192 := @Cash.Proof.aj ℝ q4 q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                   have q1193 := Cash.Proof.both _ _ _ _ _ _ _ q1187 (Cash.Proof.right1 _ _ _ _ _ q1190 q1191) q1192
                                                   have q1194 := Cash.Proof.both _ _ _ _ _ _ _ q1185 q1193 (@Cash.Proof.azl ℝ _ _)
                                                   have q1195 := Cash.Proof.both _ _ _ _ _ _ _ q1176 q1194 (@Cash.Proof.azl ℝ _ _)
                                                   have q1196 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q791 q1157 q1195
                                                   have q1198 := fun (q1 : ¬5 ≤ Stage.precision p) => have q318 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normNat ℝ _ 5) q301
                                                     (@Cash.Proof.aj ℝ _ _ _)) (Cash.Proof.negLE _ _ _ q1) :); have q322 := (Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 4⟩) rfl) q321 (Cash.L.packD _ _ q318) :);
                                                     have q328 := (Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q4 (⟨5, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q325 q326 q327) (Cash.L.negD _ _ _ q324 q322) :); have q330 := (fun
                                                     (q3 : Cash.L.D (Cash.Proof.node q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) 5) =>
                                                     Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q6) q9 q11 (@Cash.Proof.left1 ℝ _ q8 _ _ _ q8 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                                     (@Cash.Proof.azr ℝ _ q8)) _ _ _ _ (Cash.L.refute _ _ q314) q317 q328 q3 rfl :); have q334 := (@Cash.L.unpackD ℝ q4 (Cash.Proof.node q311 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre
                                                     (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q333 (Cash.L.refute _ _ q330)) :);
                                                     have q1197 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q334 q1196 (@Cash.Proof.both ℝ _ q311 _ q8 _ _ _ _ q307 (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
                                                     (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q1197 :)
                                                   exact Classical.byContradiction q1198))
  dim_x := (a.input_dim f).trans (by (set_option backward.isDefEq.respectTransparency false in
                                      rename_i qi1
                                      let q2 := gap p G 62
                                      let q3 := Scale.res G (reso p)
                                      have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                      let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                      let q7 := Tropic.Step.one q6
                                      let q9 := Scale.R.val q3
                                      let q10 := reso p - q9
                                      let q12 := Abar p ^ 4000
                                      let q13 : (Hy ℝ) := hnatCast (SAM.Clock.q (meter p G))
                                      let q14 := q13 ^ 128
                                      let q15 := Nbar p ^ 500
                                      let q16 := @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 1) (Scale.R.val (Scale.res G (Abar p) ^ 62))
                                      let q17 := Tropic.Op.sub q6 q16 q9
                                      let q18 := Scale.R.val (Scale.res G (Abar p))
                                      let q19 := q18 ^ 62
                                      let q20 := Tropic.Op.inv q6 q19
                                      let q21 := Abar p - q18
                                      let q22 : (Tropic.Basis q6) := { base := 1048012387, env := Tropic.fork q6 10 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => reso p) (Tropic.fork q6 2 (fun h => Abar p)
                                                                         (Tropic.fork q6 3 (fun h => q12) fun h => q10))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => q13) (Tropic.fork q6 6 (fun h => q14) fun h => Nbar p))
                                                                         (Tropic.fork q6 8 (fun h => q15) (Tropic.fork q6 9 (fun h => q9) fun h => Tropic.Op.sub q6 (reso p) q12)))) (Tropic.fork q6 15 (Tropic.fork q6 12 (Tropic.fork q6 11
                                        (fun h => q17) fun h => q16) (Tropic.fork q6 13 (fun h => Tropic.Op.sub q6 (Nbar p) q14) (Tropic.fork q6 14 (fun h => q20) fun h => Tropic.Op.sub q6 (Abar p) q15))) (Tropic.fork q6 18
                                        (Tropic.fork q6 16 (fun h => q18) (Tropic.fork q6 17 (fun h => q19) fun h => q21)) (Tropic.fork q6 19 (fun h => Tropic.Step.cost q6 q13) (Tropic.fork q6 20 (fun h => Scale.v G) fun h =>
                                        Tropic.Step.cost q6 (Scale.v G))))) }
                                      have q23 := Tropic.spot_intro q6 q22 4 q10 1048012387 rfl rfl
                                      have q24 := Tropic.spot_intro q6 q22 1 (reso p) 1048012387 rfl rfl
                                      have q25 := Tropic.Lin.radd _ _ _ _ q23 _ _ (Tropic.spot_intro q6 q22 9 q9 1048012387 rfl rfl) _ _ q24 (Tropic.Op.subRow q6 (reso p) q9)
                                      have q26 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q6 q22 _ _ (@Tropic.spot_intro q6 q22 10 _ 1048012387 rfl rfl) q12 _ (@Tropic.spot_intro q6 q22 3 q12 1048012387 rfl rfl) _ _ q24
                                        (@Tropic.Op.subRow q6 _ q12))
                                      have q27 := Tropic.Lin.ofZero _ _ true q12 _ (Tropic.Lin.rzPlus _ _ _ q25 _ q26)
                                      have q30 := Tropic.spot_intro q6 q22 11 q17 1048012387 rfl rfl
                                      have q31 := Tropic.Lin.ofZero _ _ true q17 _ (@Tropic.Lin.rzNeg q6 q22 _ (@Tropic.Lin.radd q6 q22 q17 _ q30 q9 _ (Tropic.spot_intro q6 q22 9 q9 1048012387 rfl rfl) q16 _
                                        (@Tropic.spot_intro q6 q22 12 q16 1048012387 rfl rfl) (@Tropic.Op.subRow q6 q16 q9)))
                                      have q32 := Tropic.spot_intro q6 q22 12 q16 1048012387 rfl rfl
                                      have q34 := Tropic.spot_intro q6 q22 2 (Abar p) 1048012387 rfl rfl
                                      have q37 := Tropic.spot_intro q6 q22 18 q21 1048012387 rfl rfl
                                      have q39 := Tropic.spot_intro q6 q22 16 q18 1048012387 rfl rfl
                                      have q44 := Tropic.spot_intro q6 q22 3 q12 1048012387 rfl rfl
                                      have q49 := fun (q47 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q47)
                                      have q50 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q22 0 q7 1048012387 rfl rfl)
                                      have q51 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q50) 3999
                                      let q53 := Scale.R.val q2
                                      let q56 := Tropic.Step.two q6
                                      have q61 := Tropic.spot_intro q6 q22 8 q15 1048012387 rfl rfl
                                      have q62 := Tropic.Lin.ofZero _ _ true q15 _ (@Tropic.Lin.rzNeg q6 q22 _ (@Tropic.Lin.radd q6 q22 _ _ (@Tropic.spot_intro q6 q22 15 _ 1048012387 rfl rfl) q15 _ q61 _ _ q34 (@Tropic.Op.subRow q6 _ q15)))
                                      have q63 := Tropic.spot_intro q6 q22 15 (Tropic.Op.sub q6 (Abar p) q15) 1048012387 rfl rfl
                                      have q64 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ q15) (@Track.A_rule p))
                                      have q68 := Tropic.spot_intro q6 q22 6 q14 1048012387 rfl rfl
                                      have q69 := Tropic.Lin.ofZero _ _ true q14 _ (@Tropic.Lin.rzNeg q6 q22 _ (@Tropic.Lin.radd q6 q22 _ _ (@Tropic.spot_intro q6 q22 13 _ 1048012387 rfl rfl) q14 _ q68 _ _
                                        (@Tropic.spot_intro q6 q22 7 _ 1048012387 rfl rfl) (@Tropic.Op.subRow q6 _ q14)))
                                      have q70 := Tropic.spot_intro q6 q22 7 (Nbar p) 1048012387 rfl rfl
                                      have q71 := Tropic.spot_intro q6 q22 13 (Tropic.Op.sub q6 (Nbar p) q14) 1048012387 rfl rfl
                                      have q72 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ q14) (@Track.link p G _))
                                      have q75 := @Iff.mp _ (¬Tropic.Cmp q6 q56 q13 q7) (@Iff.refl _) (@And.right _ _ (@SAM.Clock.q_trigger G _))
                                      have q78 := fun (q74 : Tropic.Good q6 true true q14) => have q76 := (Tropic.Step.sign_zero _ _ (Tropic.Step.pow_even q6 q13 q14 64 rfl) q74 :); have q77 := (@Iff.mp (Tropic.Good q6 false false q14)
                                        (Tropic.Good q6 false false q13) (Tropic.Step.pow_zero_link q6 q13 q14 127 rfl) q76 :); (Tropic.Step.cmp_z _ _ _ _ q75 q77 :)
                                      have q80 := fun (q67 : ¬Tropic.Promo q6 true q14 (Nbar p)) => have q73 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 7)))
                                        (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q70 q67) (Tropic.Pack.spot (Nat.pow 1048012387 13)) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q71 q72) :);
                                        (Tropic.Lin.finish q6 q22 true q14 true (Tropic.Pack.spot (Nat.pow 1048012387 6)) q68 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1048012387 13))
                                           (Tropic.Pack.spot (Nat.pow 1048012387 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 7)))
                                           (Tropic.Pack.spot (Nat.pow 1048012387 13)))) (Tropic.Lin.plus _ _ _ _ _ q69 _ q73) 0 (@Tropic.checked q6 q22 _ 1048012387 rfl rfl) q78 :)
                                      have q81 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q80)
                                      have q84 := fun (q82 : Tropic.Good q6 false false q14) => Tropic.Step.cmp_z _ _ _ _ q75 (@Iff.mp _ _ (Tropic.Step.pow_zero_link q6 q13 q14 127 rfl) q82)
                                      have q86 := fun (q66 : Tropic.Good q6 true true q15) => Tropic.Step.cmp_link _ q56 _ _ q81 q84 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 _ q15 499 rfl) (@Tropic.Step.sign_zero q6 q15
                                        (@Tropic.Step.pow_even q6 _ q15 250 rfl) q66))
                                      have q88 := fun (q60 : ¬Tropic.Promo q6 true q15 (Abar p)) => have q65 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 2)))
                                        (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q34 q60) (Tropic.Pack.spot (Nat.pow 1048012387 15)) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q63 q64) :);
                                        (Tropic.Lin.finish q6 q22 true q15 true (Tropic.Pack.spot (Nat.pow 1048012387 8)) q61 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1048012387 15))
                                           (Tropic.Pack.spot (Nat.pow 1048012387 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 2)))
                                           (Tropic.Pack.spot (Nat.pow 1048012387 15)))) (Tropic.Lin.plus _ _ _ _ _ q62 _ q65) 0 (@Tropic.checked q6 q22 _ 1048012387 rfl rfl) q86 :)
                                      have q89 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q88)
                                      have q92 := fun (q90 : Tropic.Good q6 false false q15) => Tropic.Step.cmp_link _ q56 _ _ q81 q84 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 _ q15 499 rfl) q90)
                                      have q93 := Tropic.Mag.ofPow _ _ _ _ q34 _ _ q44 _ rfl (Tropic.Step.cmp_link _ q56 _ _ q89 q92)
                                      have q94 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q93)
                                      have q97 := fun (q95 : Tropic.Good q6 false false q12) => Tropic.Step.cmp_link _ q56 _ _ q89 q92 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 _ q12 3999 rfl) q95)
                                      have q100 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzNeg q6 q22 _ (@Tropic.Lin.radd q6 q22 q17 _ q30 q9 _ (Tropic.spot_intro q6 q22 9 q9 1048012387 rfl rfl) q16 _ q32
                                        (@Tropic.Op.subRow q6 q16 q9)))
                                      have q118 := Tropic.spot_intro q6 q22 5 q13 1048012387 rfl rfl
                                      have q119 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q56 _ q50) 259968000
                                      have q120 := Tropic.spot_intro q6 q22 17 q19 1048012387 rfl rfl
                                      have q123 := Tropic.spot_intro q6 q22 14 q20 1048012387 rfl rfl
                                      have q124 := Tropic.Op.scaleMul _ _ _ q16 _ _ (Tropic.Op.divRow q6 q7 q19) (Tropic.Op.oneRow q6)
                                      have q125 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q32 _ _ q123 _ _ q124)
                                      have q139 := Tropic.Mag.ofUnit _ _ q56 _ (@Tropic.Mag.negUnit q6 q22 _ (@Tropic.Mag.ofPow q6 q22 q13 _ q118 q14 _ q68 128 rfl (@Tropic.Step.cmp_z q6 q56 q13 q7 q75)))
                                      have q140 := Tropic.Mag.ofUnit _ _ q56 _ (@Tropic.Mag.negUnit q6 q22 _ (@Tropic.Mag.ofPow q6 q22 _ _ q70 q15 _ q61 500 rfl (@Tropic.Step.cmp_link q6 q56 q14 _ q81 q84)))
                                      have q141 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 q22 q56 _ (@Tropic.Mag.strong q6 q22 q56 q56 q7 _ (Tropic.spot_intro q6 q22 0 q7 1048012387 rfl rfl) q13 _ q118 q75 q49) 259967999) _
                                        (Tropic.Mag.times _ _ _ _ q140 4062)
                                      have q142 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q139 2031000) _ q141
                                      have q151 := Tropic.checked q6 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1048012387 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 0)))) (Tropic.Pack.plus
                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1048012387 0)) 259968000) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                        (Nat.pow 1048012387 16)) 62) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 17))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1048012387 17)) (Tropic.Pack.spot
                                        (Nat.pow 1048012387 14)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1048012387 5)) 128) (Tropic.Pack.swap
                                        (Tropic.Pack.spot (Nat.pow 1048012387 6))))) 2031000) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1048012387 5)) (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 1048012387 0)))) 259967999) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1048012387 7)) 500) (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 1048012387 8))))) 4062)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1048012387 2)) 4000) (Tropic.Pack.swap
                                        (Tropic.Pack.spot (Nat.pow 1048012387 3))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1048012387 7)) (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 1048012387 6)))) 2031000) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1048012387 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 12)))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1048012387 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 8)))) 4062) (Tropic.Pack.plus (Tropic.Pack.spot
                                        (Nat.pow 1048012387 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 3))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1048012387 16))
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 2)))) 62) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1048012387 12)) (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 1048012387 9))))))))) 1048012387 rfl rfl
                                      have q156 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q88)
                                      have q161 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q50) 63999
                                      have q162 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (@Tropic.Mag.negUnit q6 q22 _ (@Tropic.Mag.ofPow q6 q22 q13 _ q118 q14 _ q68 128 rfl (@Tropic.Step.cmp_z q6 q56 q13 q7 q75)))
                                      have q163 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q162 500) _ (@Tropic.Mag.times q6 q22 _ _ (@Tropic.Mag.strong q6 q22 _ q56 q7 _
                                        (Tropic.spot_intro q6 q22 0 q7 1048012387 rfl rfl) q13 _ q118 q75 q49) 64000)
                                      have q164 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (@Tropic.Mag.negUnit q6 q22 _ (@Tropic.Mag.ofPow q6 q22 _ _ q70 q15 _ q61 500 rfl (@Tropic.Step.cmp_link q6 q56 q14 _ q81 q84)))
                                      have q165 := Tropic.Mag.plus _ _ _ _ q164 _ (@Tropic.Mag.times q6 q22 _ _ (@Tropic.Mag.weak q6 q22 _ q56 q14 _ q68 _ _ q70 q81 q84 (Tropic.Mag.twoMark q6 (Scale.v G))) 500)
                                      have q172 := Tropic.spot_intro q6 q22 10 (Tropic.Op.sub q6 (reso p) q12) 1048012387 rfl rfl
                                      have q173 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ q12) (@Track.reso_rule p))
                                      have q177 := fun (q175 : Tropic.Good q6 true true q12) => Tropic.Step.cmp_link _ q56 _ _ q89 q92 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 _ q12 3999 rfl) (@Tropic.Step.sign_zero q6 q12
                                        (@Tropic.Step.pow_even q6 _ q12 2000 rfl) q175))
                                      have q181 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q50) 255999999
                                      have q182 := Tropic.Mag.plus _ _ _ _ q181 _ (@Tropic.Mag.times q6 q22 _ _ q162 2000000)
                                      have q183 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 q22 _ _ (@Tropic.Mag.strong q6 q22 _ q56 q7 _ (Tropic.spot_intro q6 q22 0 q7 1048012387 rfl rfl) q13 _ q118 q75 q49) 256000000) _
                                        (@Tropic.Mag.times q6 q22 _ _ q164 4000)
                                      have q201 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q50) 2031
                                      have q204 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ q12) (@Track.reso_rule p))
                                      have q213 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q22 q56 _ (Tropic.Mag.times _ _ _ _ q139 2031000) _ (@Tropic.Mag.times q6 q22 q56 _ (@Tropic.Mag.strong q6 q22 q56 q56 q7 _
                                        (Tropic.spot_intro q6 q22 0 q7 1048012387 rfl rfl) q13 _ q118 q75 q49) 259967999)) _ (@Tropic.Mag.plus q6 q22 q56 _ (Tropic.Mag.times _ _ _ _ q140 4062) _ (@Tropic.Mag.ofUnit q6 q22 q56 _
                                        (Tropic.Mag.negUnit _ _ _ q93)))
                                      have q277 := Tropic.Mag.ofPow _ _ _ _ q118 _ _ q68 _ rfl (Tropic.Step.cmp_z q6 q56 q13 q7 q75)
                                      let q278 := Tropic.Mag.join q6 (Scale.v G) q13
                                      have q279 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q278 _ q277) 500
                                      have q280 := Tropic.Mag.rightMark q6 q278 (Scale.v G) q13 (Tropic.Mag.rootMark q6 q278)
                                      have q281 := Tropic.spot_intro q6 q22 19 (Tropic.Step.cost q6 q13) 1048012387 rfl rfl
                                      have q282 := Tropic.Mag.times q6 q22 q278 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 19))) (Tropic.Mag.marked _ _ _ _ _ q281 q280) 64000
                                      have q283 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q22 _ _ q50) _ (Tropic.Mag.plus _ _ _ _ q279 _ q282)
                                      have q284 := Tropic.Mag.weak q6 q22 q278 q56 q13 (Tropic.Pack.spot (Nat.pow 1048012387 5)) q118 (Tropic.Step.cost q6 q13) (Tropic.Pack.spot (Nat.pow 1048012387 19)) q281 (Tropic.Step.cost_lb q6 q13)
                                        (Tropic.Step.cmp_z q6 q56 q13 q7 q75) (Tropic.Mag.twoMark q6 q278)
                                      have q285 := Tropic.Mag.ofPow _ _ _ _ q70 _ _ q61 _ rfl (Tropic.Step.cmp_link _ q56 _ _ q81 q84)
                                      have q286 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q284 64000) _ (Tropic.Mag.ofUnit _ _ q278 _ q285)
                                      have q288 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ q14) (@Track.link p G _))
                                      have q291 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q80)
                                      have q293 := fun (q287 : ¬Tropic.Cmp q6 q56 (Nbar p) q14) => have q289 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 6)))
                                        (Tropic.Lin.ofSmall _ _ true _ true _ _ q68 q287) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 13))) (Tropic.Lin.ofGood _ _ _ (Nbar p) _ _ _ q71 q288) :);
                                        have q290 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q22 _ _ _ (@Tropic.Lin.radd q6 q22 _ _ q71 q14 _ q68 _ _ q70 (@Tropic.Op.subRow q6 _ q14))) _ q289 :);
                                        (Tropic.Lin.finish q6 q22 true (Nbar p) true (Tropic.Pack.spot (Nat.pow 1048012387 7)) q70 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1048012387 13))
                                           (Tropic.Pack.spot (Nat.pow 1048012387 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 6)))
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 13))))) q290 0 (@Tropic.checked q6 q22 _ 1048012387 rfl rfl) q291 :)
                                      have q294 := Tropic.Mag.weak _ _ _ _ _ _ q70 _ _ q68 (Classical.byContradiction q293) (Tropic.Step.cmp_link _ q56 _ _ q81 q84) (Tropic.Mag.twoMark q6 q278)
                                      have q296 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ q15) (@Track.A_rule p))
                                      have q300 := fun (q295 : ¬Tropic.Cmp q6 q56 (Abar p) q15) => have q297 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 8)))
                                        (Tropic.Lin.ofSmall _ _ true _ true _ _ q61 q295) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 15))) (Tropic.Lin.ofGood _ _ _ (Abar p) _ _ _ q63 q296) :);
                                        have q298 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q22 _ _ _ (@Tropic.Lin.radd q6 q22 _ _ q63 q15 _ q61 _ _ q34 (@Tropic.Op.subRow q6 _ q15))) _ q297 :);
                                        (Tropic.Lin.finish q6 q22 true (Abar p) true (Tropic.Pack.spot (Nat.pow 1048012387 2)) q34 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1048012387 15))
                                           (Tropic.Pack.spot (Nat.pow 1048012387 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 8)))
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 15))))) q298 0 (@Tropic.checked q6 q22 _ 1048012387 rfl rfl) q156 :)
                                      have q301 := Tropic.Mag.weak _ _ _ _ _ _ q34 _ _ q61 (Classical.byContradiction q300) (Tropic.Step.cmp_link _ q56 _ _ q89 q92) (Tropic.Mag.twoMark q6 q278)
                                      have q302 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q294 500) _ q301
                                      have q303 := Tropic.Mag.plus _ _ _ _ q283 _ (Tropic.Mag.plus _ _ _ _ q286 _ q302)
                                      have q305 := Tropic.spot_intro q6 q22 20 (Scale.v G) 1048012387 rfl rfl
                                      have q306 := Tropic.spot_intro q6 q22 21 (Tropic.Step.cost q6 (Scale.v G)) 1048012387 rfl rfl
                                      have q307 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q278)
                                      have q308 := @Iff.mp _ (¬Tropic.Cmp q6 q13 (Scale.v G) q7) (@Iff.refl _) (@And.left _ _ (@SAM.Clock.q_trigger G _))
                                      have q309 := Tropic.Mag.weak _ _ _ q56 _ _ q305 _ _ q306 (Tropic.Step.cost_lb q6 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q308) (Tropic.Mag.twoMark q6 q278)
                                      have q310 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q306 q307) _ q309
                                      have q311 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q278 _ q50) _ q310
                                      have q312 := Tropic.checked q6 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1048012387 20)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 0)))) (Tropic.Pack.plus
                                        (Tropic.Pack.spot (Nat.pow 1048012387 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 21))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1048012387 21)) (Tropic.Pack.swap
                                        (Tropic.Pack.spot (Nat.pow 1048012387 20))))))) 1048012387 rfl rfl
                                      have q313 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q22 0 q7 1048012387 rfl rfl) _ _ q305 q308 q49 _ q311 q312
                                      have q338 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q50)
                                      have q341 := fun (q339 : ¬Tropic.Cmp q6 (Scale.v G) (Abar p) q7) => have q340 := (Tropic.Mag.joinOut _ _ _ _ (@Tropic.Mag.forceOut q6 q22 q278 _ q7 _
                                        (Tropic.spot_intro q6 q22 0 q7 1048012387 rfl rfl) _ _ q34 q339 q49 _ q303 (@Tropic.checked q6 q22 _ 1048012387 rfl rfl)) q313 :); (Tropic.Mag.finish _ _ q340 :)
                                      have q342 := Tropic.Mag.weak _ _ _ _ _ _ q34 _ _ (Tropic.spot_intro q6 q22 0 q7 1048012387 rfl rfl) (Classical.byContradiction q341) (Tropic.Step.cmp_link _ q56 _ _ q89 q92) (Tropic.Mag.rootMark q6
                                        (Scale.v G))
                                      have q343 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q338 3999) _ (Tropic.Mag.times _ _ _ _ q342 4000)
                                      have q349 := fun (q347 : ¬Tropic.Promo q6 true q12 (reso p)) => Tropic.Lin.finish q6 q22 true q12 true (Tropic.Pack.spot (Nat.pow 1048012387 3)) q44 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1048012387 10)) (Tropic.Pack.spot (Nat.pow 1048012387 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 1))))) (Tropic.Pack.plus
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 1))) (Tropic.Pack.spot (Nat.pow 1048012387 10)))) (@Tropic.Lin.plus q6 q22 _ q12 _ (@Tropic.Lin.ofZero q6 q22 _ q12 _ q26) _
                                        (@Tropic.Lin.plus q6 q22 _ q12 _ (@Tropic.Lin.ofNotPromo q6 q22 q12 _ _ _ q24 q347) _ (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q172 q173))) 0 (@Tropic.checked q6 q22 _ 1048012387 rfl rfl) q177
                                      have q350 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q349)
                                      have q352 := fun (q344 : ¬Tropic.Cmp q6 q56 (reso p) q12) => have q345 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 3)))
                                        (Tropic.Lin.ofSmall _ _ true _ true _ _ q44 q344) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 10))) (Tropic.Lin.ofGood _ _ _ (reso p) _ _ _ q172 q204) :);
                                        have q346 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q22 _ _ _ (@Tropic.Lin.radd q6 q22 _ _ q172 q12 _ q44 _ _ q24 (@Tropic.Op.subRow q6 _ q12))) _ q345 :);
                                        (Tropic.Lin.finish q6 q22 true (reso p) true (Tropic.Pack.spot (Nat.pow 1048012387 1)) q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1048012387 10))
                                           (Tropic.Pack.spot (Nat.pow 1048012387 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 3)))
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 10))))) q346 0 (@Tropic.checked q6 q22 _ 1048012387 rfl rfl) q350 :)
                                      have q355 := Tropic.checked q6 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1048012387 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 0)))) (Tropic.Pack.plus
                                        (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 0))) 3999) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1048012387 0)) (Tropic.Pack.swap
                                        (Tropic.Pack.spot (Nat.pow 1048012387 2)))) 4000)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1048012387 2)) 4000) (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 1048012387 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1048012387 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 1))))))) 1048012387 rfl rfl
                                      have q357 := fun (q1 : ¬q2 ≤ q3) => have q55 := (fun (q52 : Tropic.Good q6 false false q17) => have q54 := (@Iff.mpr (q53 ≤ q9) (Tropic.Good q6 true true q17) (Tropic.Op.leSub q6 q16 q9)
                                        (Tropic.Step.of_zero _ _ true q52) :); (q1 (Iff.mpr (@RTrop.le G q2 q3) q54) :) :); have q103 := (fun (q101 : ¬Tropic.Good q6 true false q17) => q1 (@Iff.mpr _ _ (@RTrop.le G q2 q3) (@Iff.mpr _ _
                                        (Tropic.Op.leSub q6 q16 q9) (@Tropic.Step.sign_cover q6 q17 q101))) :); have q104 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q30 (Classical.byContradiction q103) :); have q194 := (fun (q191 : q53 = q9) =>
                                        have q192 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q16 q9) q191) :); have q193 := (@Iff.mpr (q53 ≤ q9) (Tropic.Good q6 true true q17) (Tropic.Op.leSub q6 q16 q9) q192 :); (q1
                                        (Iff.mpr (@RTrop.le G q2 q3) q193) :) :); have q195 := (Tropic.Op.impApp _ _ (@Scale.R.gap G q2 q3) (Iff.mpr (@Iff.refl _) q194) :); have q197 := (fun (q190 : ¬Tropic.Cmp q6 (Scale.v G) q7 q17) =>
                                        @Iff.mp _ (¬¬Grow (Scale.v G) 1 (q53 - q9)) (@Iff.refl _) q195 (@Iff.mpr _ _ (@Iff.refl _) q190) :); have q198 := (Tropic.Mag.weak _ _ _ _ _ _
                                        (Tropic.spot_intro q6 q22 0 q7 1048012387 rfl rfl) _ _ q30 (Classical.byContradiction q197) q49 (Tropic.Mag.rootMark q6 (Scale.v G)) :); have q315 := (fun (q33 : Tropic.Promo q6 true q17 q16) =>
                                        have q57 := (Tropic.Step.cmp_link _ q56 _ _ (Tropic.Step.promo_cmp _ _ _ _ q33) q55 :); have q58 := (Tropic.Mag.weak _ _ _ _ _ _ q32 _ _ (Tropic.spot_intro q6 q22 0 q7 1048012387 rfl rfl)
                                        (@Scale.R.mod G (1 / Scale.res G (Abar p) ^ 62 :)) q57 (Tropic.Mag.rootMark q6 (Scale.v G)) :); have q128 := (fun (q122 : ¬Tropic.Cmp q6 q56 q16 q20) => have q126 := (Tropic.Lin.plus q6 q22 true q16
                                        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1048012387 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1048012387 14)) 1))))
                                        (Tropic.Lin.ofZero _ _ true q16 _ q125) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 14))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q123 q122) :); (Tropic.Lin.finish q6 q22 true q16 true
                                        (Tropic.Pack.spot (Nat.pow 1048012387 12)) q32 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1048012387 12)) 1) (Tropic.Pack.swap
                                        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1048012387 14)) 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 14)))) q126 0 (@Tropic.checked q6 q22 _ 1048012387 rfl rfl)
                                        (Tropic.Step.promo_sign _ _ _ _ q33) :) :); have q132 := (fun (q121 : Tropic.Good q6 false false q18) => have q129 := (@Iff.mpr (Tropic.Good q6 false false q19) (Tropic.Good q6 false false q18)
                                        (Tropic.Step.pow_zero_link q6 q18 q19 61 rfl) q121 :); have q130 := (Iff.mpr (Tropic.Step.inv_good q6 q19 q20 rfl false false) q129 :); (Tropic.Step.cmp_link _ _ _ _
                                        (Classical.byContradiction q128) q57 q130 :) :); have q133 := (Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofPow _ _ _ _ q39 _ _ q120 _ rfl q132) :); have q136 := (fun
                                        (q134 : Tropic.Good q6 false false q19) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q128) q57 (@Iff.mpr _ _ (Tropic.Step.inv_good q6 q19 q20 rfl false false) q134) :);
                                        have q137 := (Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofInv _ _ _ _ q120 _ _ q123 rfl q136) :); have q138 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q56 _ q133) _
                                        (Tropic.Mag.ofUnit _ _ q56 _ q137) :); have q143 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q119 _ q138) _ q142 :); have q144 := (Tropic.Mag.weak _ _ _ _ _ _ q32 _ _ q123
                                        (Classical.byContradiction q128) q57 (Tropic.Mag.rootMark q6 q56) :); have q145 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 q22 q56 _ (@Tropic.Mag.weak q6 q22 q56 q56 q14 _ q68 _ _ q70 q81 q84
                                        (@Tropic.Mag.rootMark q6 q56)) 2031000) _ q144 :); have q146 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q22 q56 _ (Tropic.Mag.negUnit _ _ _ q93)) _ q145 :); have q169 := (fun
                                        (q45 : Tropic.Promo q6 true q12 q9) => have q98 := (Tropic.Mag.weak _ _ _ q56 _ _ q44 _ _ (Tropic.spot_intro q6 q22 9 q9 1048012387 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q45) q97
                                        (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q107 := (fun (q99 : ¬Tropic.Cmp q6 q56 q9 q16) => have q105 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 12)))
                                        (Tropic.Lin.ofSmall _ _ true _ true _ _ q32 q99) (Tropic.Pack.spot (Nat.pow 1048012387 11)) q104 :); (Tropic.Lin.finish q6 q22 true q9 true (Tropic.Pack.spot (Nat.pow 1048012387 9))
                                        (Tropic.spot_intro q6 q22 9 q9 1048012387 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1048012387 11)) (Tropic.Pack.spot
                                        (Nat.pow 1048012387 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 12))) (Tropic.Pack.spot
                                        (Nat.pow 1048012387 11)))) (Tropic.Lin.plus _ _ _ _ _ q100 _ q105) 0 (@Tropic.checked q6 q22 _ 1048012387 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q45) :) :);
                                        have q108 := (Tropic.Step.cmp_link _ q56 _ _ (Tropic.Step.promo_cmp _ _ _ _ q45) q97 :); have q109 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q22 9 q9 1048012387 rfl rfl) _ _ q32
                                        (Classical.byContradiction q107) q108 (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q110 := (Tropic.Mag.plus _ _ _ _ q94 _ (Tropic.Mag.plus _ _ _ _ q98 _ q109) :); have q113 := (fun
                                        (q46 : ¬Tropic.Cmp q6 (Scale.v G) (Abar p) q7) => have q59 := (Tropic.Mag.plus _ _ _ _ q58 _ (@Tropic.Mag.times q6 q22 _ _ (@Tropic.Mag.strong q6 q22 _ _ q7 _
                                        (Tropic.spot_intro q6 q22 0 q7 1048012387 rfl rfl) _ _ q34 q46 q49) 3999) :); have q111 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q51 _ q59) _ q110 :);
                                        have q112 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q22 0 q7 1048012387 rfl rfl) _ _ q34 q46 q49 _ q111 (@Tropic.checked q6 q22 _ 1048012387 rfl rfl) :);
                                        (Tropic.Mag.finish _ _ q112 :) :); have q114 := (Tropic.Op.impApp _ _ (@Scale.res_approx G (Abar p)) (Classical.byContradiction q113) :); have q115 := (@Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q21)
                                        (@Iff.refl _) q114 :); have q147 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q22 9 q9 1048012387 rfl rfl) _ _ q32 (Classical.byContradiction q107) q108 (Tropic.Mag.rootMark q6 q56) :);
                                        have q153 := (fun (q117 : Tropic.Promo q6 true (Abar p) q18) => have q148 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 q22 q56 _ (@Tropic.Mag.weak q6 q22 q56 q56 _ _ q34 q18 _ q39
                                        (@Tropic.Step.promo_cmp q6 _ q18 _ q117) (Tropic.Step.cmp_link _ q56 _ _ q89 q92) (Tropic.Mag.rootMark q6 q56)) 62) _ q147 :); have q149 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q22 q56 _
                                        (@Tropic.Mag.times q6 q22 q56 _ (@Tropic.Mag.weak q6 q22 q56 q56 q15 _ q61 _ _ q34 q89 q92 (Tropic.Mag.rootMark q6 q56)) 4062) _ (@Tropic.Mag.weak q6 q22 q56 q56 q12 _ q44 q9 _
                                        (Tropic.spot_intro q6 q22 9 q9 1048012387 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q45) q97 (Tropic.Mag.rootMark q6 q56))) _ q148 :); have q150 := (Tropic.Mag.plus _ _ _ _ q143 _
                                        (Tropic.Mag.plus _ _ _ _ q146 _ q149) :); have q152 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q22 0 q7 1048012387 rfl rfl) _ _ q118 q75 q49 _ q150 q151 :);
                                        (Tropic.Mag.finish _ _ q152 :) :); have q158 := (fun (q116 : ¬Tropic.Promo q6 true (Abar p) q21) => have q154 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 16)))
                                        (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q39 q153) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 18))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q37 q116) :); have q155 := (Tropic.Lin.plus _ _ _ _ _
                                        (@Tropic.Lin.ofZero q6 q22 _ _ _ (@Tropic.Lin.radd q6 q22 q21 _ q37 q18 _ q39 _ _ q34 (@Tropic.Op.subRow q6 _ q18))) _ q154 :); (Tropic.Lin.finish q6 q22 true (Abar p) true (Tropic.Pack.spot
                                        (Nat.pow 1048012387 2)) q34 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1048012387 18)) (Tropic.Pack.spot (Nat.pow 1048012387 16))) (Tropic.Pack.swap
                                        (Tropic.Pack.spot (Nat.pow 1048012387 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 18))))) q155 0
                                        (@Tropic.checked q6 q22 _ 1048012387 rfl rfl) q156 :) :); have q159 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q158) :); have q160 := (Tropic.Step.cmp_link _ q56 _ _ q159
                                        (Tropic.Step.cmp_link _ q56 _ _ q89 q92) :); have q166 := (Tropic.Mag.plus _ _ _ _ q165 _ (@Tropic.Mag.plus q6 q22 _ _ (@Tropic.Mag.weak q6 q22 _ q56 q15 _ q61 _ _ q34 q89 q92 (Tropic.Mag.twoMark q6
                                        (Scale.v G))) _ (@Tropic.Mag.weak q6 q22 _ q56 _ _ q34 q21 _ q37 q159 (Tropic.Step.cmp_link _ q56 _ _ q89 q92) (Tropic.Mag.twoMark q6 (Scale.v G)))) :); have q167 := (Tropic.Mag.plus _ _ _ _
                                        (Tropic.Mag.plus _ _ _ _ q161 _ q163) _ q166 :); have q168 := (Tropic.Mag.forceOut _ _ _ _ _ _ q37 _ _ (Tropic.spot_intro q6 q22 0 q7 1048012387 rfl rfl) q115 q160 _ q167
                                        (@Tropic.checked q6 q22 _ 1048012387 rfl rfl) :); (Tropic.Mag.finish _ _ q168 :) :); have q170 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q22 9 q9 1048012387 rfl rfl) q169 :);
                                        have q171 := (Tropic.Lin.plus _ _ _ _ _ q27 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 9))) q170 :); have q179 := (fun (q43 : ¬Tropic.Promo q6 true q12 q10) =>
                                        have q174 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 4))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q23 q43) (Tropic.Pack.spot (Nat.pow 1048012387 10))
                                        (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q172 q173) :); (Tropic.Lin.finish q6 q22 true q12 true (Tropic.Pack.spot (Nat.pow 1048012387 3)) q44 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1048012387 4)) (Tropic.Pack.spot (Nat.pow 1048012387 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 1)))) (Tropic.Pack.swap
                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1048012387 10)) (Tropic.Pack.spot (Nat.pow 1048012387 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 1))))))
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 4))) (Tropic.Pack.spot (Nat.pow 1048012387 10))))
                                        (Tropic.Lin.plus _ _ _ _ _ q171 _ q174) 0 (@Tropic.checked q6 q22 _ 1048012387 rfl rfl) q177 :) :); have q180 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q179) :);
                                        have q184 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q22 _ _ q94 _ (@Tropic.Mag.times q6 q22 _ _ (@Tropic.Mag.weak q6 q22 _ q56 q14 _ q68 _ _ q70 q81 q84 (Tropic.Mag.twoMark q6
                                        (Scale.v G))) 2000000)) _ (@Tropic.Mag.plus q6 q22 _ _ (@Tropic.Mag.weak q6 q22 _ q56 q12 _ q44 q10 _ q23 q180 q97 (Tropic.Mag.twoMark q6 (Scale.v G))) _ (@Tropic.Mag.times q6 q22 _ _
                                        (@Tropic.Mag.weak q6 q22 _ q56 q15 _ q61 _ _ q34 q89 q92 (Tropic.Mag.twoMark q6 (Scale.v G))) 4000)) :); have q185 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q182 _ q183) _ q184 :);
                                        have q187 := (fun (q42 : ¬Tropic.Cmp q6 (Scale.v G) q7 q10) => have q186 := (Tropic.Mag.forceOut _ _ _ _ _ _ q23 _ _ (Tropic.spot_intro q6 q22 0 q7 1048012387 rfl rfl) q42
                                        (Tropic.Step.cmp_link _ q56 _ _ q180 q97) _ q185 (@Tropic.checked q6 q22 _ 1048012387 rfl rfl) :); (Tropic.Mag.finish _ _ q186 :) :); have q189 := (fun (q41 : Tropic.Cmp q6 (Scale.v G) (reso p) q7) =>
                                        @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q10) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) q41) (Classical.byContradiction q187) :); have q199 := (Tropic.Mag.plus _ _ _ _
                                        (Tropic.Mag.times _ _ _ _ q198 2000) _ (@Tropic.Mag.times q6 q22 _ _ (@Tropic.Mag.strong q6 q22 _ _ q7 _ (Tropic.spot_intro q6 q22 0 q7 1048012387 rfl rfl) _ _ q24 q189 q49) 30) :);
                                        have q200 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 q22 _ _ (@Tropic.Mag.ofUnit q6 q22 _ _ q137) 2000) _ q199 :); have q202 := (Tropic.Mag.plus _ _ _ _ q201 _ (@Tropic.Mag.times q6 q22 _ _
                                        (@Tropic.Mag.ofUnit q6 q22 _ _ q133) 2000) :); have q214 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q119 _ q138) _ q213 :); have q215 := (Tropic.Mag.plus _ _ _ _
                                        (@Tropic.Mag.plus q6 q22 q56 _ (@Tropic.Mag.weak q6 q22 q56 q56 q17 _ q30 q16 _ q32 (Tropic.Step.promo_cmp _ _ _ _ q33) q55 (Tropic.Mag.rootMark q6 q56)) _ (@Tropic.Mag.times q6 q22 q56 _
                                        (@Tropic.Mag.weak q6 q22 q56 q56 q14 _ q68 _ _ q70 q81 q84 (Tropic.Mag.rootMark q6 q56)) 2031000)) _ (@Tropic.Mag.plus q6 q22 q56 _ (@Tropic.Mag.weak q6 q22 q56 q56 q12 _ q44 q10 _ q23 q180 q97
                                        (Tropic.Mag.rootMark q6 q56)) _ q144) :); have q221 := (fun (q219 : ¬Tropic.Good q6 true false q16) => Tropic.Step.promo_sign _ _ _ _ q33 (Tropic.Step.sign_cover _ _ q219) :);
                                        have q222 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q32 (Classical.byContradiction q221) :); have q247 := (fun (q208 : Tropic.Promo q6 false q10 q9) => have q217 := (Tropic.Mag.weak _ _ _ q56 _ _ q23 _ _
                                        (Tropic.spot_intro q6 q22 9 q9 1048012387 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q208) (Tropic.Step.cmp_link _ q56 _ _ q180 q97) (Tropic.Mag.rootMark q6 q56) :); have q226 := (fun
                                        (q218 : ¬Tropic.Cmp q6 q56 q9 q17) => have q223 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 1048012387 12)) q222 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 11)))
                                        (Tropic.Lin.ofSmall _ _ true _ true _ _ q30 q218) :); have q224 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q22 _ q9 _ (@Tropic.Lin.radd q6 q22 q17 _ q30 q9 _
                                        (Tropic.spot_intro q6 q22 9 q9 1048012387 rfl rfl) q16 _ q32 (@Tropic.Op.subRow q6 q16 q9))) _ q223 :); (Tropic.Lin.finish q6 q22 true q9 false (Tropic.Pack.spot (Nat.pow 1048012387 9))
                                        (Tropic.spot_intro q6 q22 9 q9 1048012387 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1048012387 11)) (Tropic.Pack.spot (Nat.pow 1048012387 9)))
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 12)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1048012387 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 11))))) q224 0
                                        (@Tropic.checked q6 q22 _ 1048012387 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q208) :) :); have q227 := (Tropic.Step.cmp_link _ q56 _ _ (Tropic.Step.promo_cmp _ _ _ _ q208)
                                        (Tropic.Step.cmp_link _ q56 _ _ q180 q97) :); have q228 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q22 9 q9 1048012387 rfl rfl) _ _ q30 (Classical.byContradiction q226) q227
                                        (Tropic.Mag.rootMark q6 q56) :); have q232 := (fun (q212 : Tropic.Promo q6 true (Abar p) q18) => have q216 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 q22 q56 _
                                        (@Tropic.Mag.weak q6 q22 q56 q56 q15 _ q61 _ _ q34 q89 q92 (Tropic.Mag.rootMark q6 q56)) 4062) _ (@Tropic.Mag.times q6 q22 q56 _ (@Tropic.Mag.weak q6 q22 q56 q56 _ _ q34 q18 _ q39
                                        (@Tropic.Step.promo_cmp q6 _ q18 _ q212) (Tropic.Step.cmp_link _ q56 _ _ q89 q92) (Tropic.Mag.rootMark q6 q56)) 62) :); have q229 := (Tropic.Mag.plus _ _ _ _ q216 _
                                        (Tropic.Mag.plus _ _ _ _ q217 _ q228) :); have q230 := (Tropic.Mag.plus _ _ _ _ q214 _ (Tropic.Mag.plus _ _ _ _ q215 _ q229) :); have q231 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                        (Tropic.spot_intro q6 q22 0 q7 1048012387 rfl rfl) _ _ q118 q75 q49 _ q230 (@Tropic.checked q6 q22 _ 1048012387 rfl rfl) :); (Tropic.Mag.finish _ _ q231 :) :); have q236 := (fun
                                        (q211 : ¬Tropic.Promo q6 true (Abar p) q21) => have q233 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 16))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q39 q232)
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 18))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q37 q211) :); have q234 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q22 _ _ _
                                        (@Tropic.Lin.radd q6 q22 q21 _ q37 q18 _ q39 _ _ q34 (@Tropic.Op.subRow q6 _ q18))) _ q233 :); (Tropic.Lin.finish q6 q22 true (Abar p) true (Tropic.Pack.spot (Nat.pow 1048012387 2)) q34
                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1048012387 18)) (Tropic.Pack.spot (Nat.pow 1048012387 16))) (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 1048012387 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 18))))) q234 0
                                        (@Tropic.checked q6 q22 _ 1048012387 rfl rfl) q156 :) :); have q237 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q236) :); have q238 := (Tropic.Step.cmp_link _ q56 _ _ q237
                                        (Tropic.Step.cmp_link _ q56 _ _ q89 q92) :); have q239 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q161 _ q163) _ (@Tropic.Mag.plus q6 q22 _ _ q165 _ (@Tropic.Mag.plus q6 q22 _ _
                                        (@Tropic.Mag.weak q6 q22 _ q56 q15 _ q61 _ _ q34 q89 q92 (Tropic.Mag.twoMark q6 (Scale.v G))) _ (@Tropic.Mag.weak q6 q22 _ q56 _ _ q34 q21 _ q37 q237 (Tropic.Step.cmp_link _ q56 _ _ q89 q92)
                                        (Tropic.Mag.twoMark q6 (Scale.v G))))) :); have q241 := (fun (q210 : ¬Tropic.Cmp q6 (Scale.v G) q7 q21) => have q240 := (Tropic.Mag.forceOut _ _ _ _ _ _ q37 _ _
                                        (Tropic.spot_intro q6 q22 0 q7 1048012387 rfl rfl) q210 q238 _ q239 (@Tropic.checked q6 q22 _ 1048012387 rfl rfl) :); (Tropic.Mag.finish _ _ q240 :) :); have q243 := (fun (q209 : Tropic.Cmp q6
                                        (Scale.v G) (Abar p) q7) => @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q21) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G (Abar p)) q209) (Classical.byContradiction q241) :);
                                        have q244 := (Tropic.Mag.plus _ _ _ _ q51 _ (@Tropic.Mag.plus q6 q22 _ _ (@Tropic.Mag.times q6 q22 _ _ (@Tropic.Mag.strong q6 q22 _ _ q7 _
                                        (Tropic.spot_intro q6 q22 0 q7 1048012387 rfl rfl) _ _ q34 q243 q49) 3999) _ (@Tropic.Mag.weak q6 q22 _ _ q9 _ (Tropic.spot_intro q6 q22 9 q9 1048012387 rfl rfl) q7 _
                                        (Tropic.spot_intro q6 q22 0 q7 1048012387 rfl rfl) (@Scale.R.mod G q3) q227 (Tropic.Mag.rootMark q6 (Scale.v G)))) :); have q245 := (Tropic.Mag.plus _ _ _ _ q244 _ (@Tropic.Mag.plus q6 q22 _ _ q94 _
                                        (@Tropic.Mag.plus q6 q22 _ _ (@Tropic.Mag.weak q6 q22 _ q56 q12 _ q44 q10 _ q23 q180 q97 (Tropic.Mag.twoMark q6 (Scale.v G))) _ (@Tropic.Mag.weak q6 q22 _ q56 q10 _ q23 q9 _
                                        (Tropic.spot_intro q6 q22 9 q9 1048012387 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q208) (Tropic.Step.cmp_link _ q56 _ _ q180 q97) (Tropic.Mag.twoMark q6 (Scale.v G))))) :);
                                        have q246 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q22 0 q7 1048012387 rfl rfl) _ _ q34 q243 q49 _ q245 (@Tropic.checked q6 q22 _ 1048012387 rfl rfl) :);
                                        (Tropic.Mag.finish _ _ q246 :) :); have q248 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q22 9 q9 1048012387 rfl rfl) q247 :); have q251 := (Tropic.Step.promo_sign _ _ _ _
                                        (Classical.byContradiction q179) :); have q253 := (fun (q207 : ¬Tropic.Promo q6 true q10 (reso p)) => have q249 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 1048012387 9)) q248
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 1))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q24 q207) :); have q250 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q22 _ q10 _
                                        (@Tropic.Lin.rzNeg q6 q22 _ q25)) _ q249 :); (Tropic.Lin.finish q6 q22 true q10 true (Tropic.Pack.spot (Nat.pow 1048012387 4)) q23 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1048012387 4)) (Tropic.Pack.spot (Nat.pow 1048012387 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 1))))) (Tropic.Pack.plus
                                        (Tropic.Pack.spot (Nat.pow 1048012387 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 1))))) q250 0 (@Tropic.checked q6 q22 _ 1048012387 rfl rfl) q251 :) :);
                                        have q254 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q253) :); have q256 := (fun (q203 : ¬Tropic.Cmp q6 q56 (reso p) q12) => have q205 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                        (Tropic.Pack.spot (Nat.pow 1048012387 3))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q44 q203) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 10))) (Tropic.Lin.ofGood _ _ _
                                        (reso p) _ _ _ q172 q204) :); have q206 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q22 _ _ _ (@Tropic.Lin.radd q6 q22 _ _ q172 q12 _ q44 _ _ q24 (@Tropic.Op.subRow q6 _ q12))) _ q205 :);
                                        (Tropic.Lin.finish q6 q22 true (reso p) true (Tropic.Pack.spot (Nat.pow 1048012387 1)) q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1048012387 10))
                                        (Tropic.Pack.spot (Nat.pow 1048012387 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 3)))
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 10))))) q206 0 (@Tropic.checked q6 q22 _ 1048012387 rfl rfl) q254 :) :); have q257 := (Tropic.Step.promo_cmp _ _ _ _
                                        (Classical.byContradiction q253) :); have q258 := (Tropic.Step.cmp_link _ q56 _ _ q257 (Tropic.Step.cmp_link _ q56 _ _ q180 q97) :); have q259 := (Tropic.Mag.weak _ _ _ _ _ _ q24 _ _ q44
                                        (Classical.byContradiction q256) q258 (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q265 := (fun (q40 : Tropic.Promo q6 true (Abar p) q18) => have q260 := (Tropic.Mag.plus _ _ _ _
                                        (@Tropic.Mag.times q6 q22 _ _ (@Tropic.Mag.weak q6 q22 _ q56 _ _ q34 q18 _ q39 (@Tropic.Step.promo_cmp q6 _ q18 _ q40) (Tropic.Step.cmp_link _ q56 _ _ q89 q92) (Tropic.Mag.twoMark q6
                                        (Scale.v G))) 124000) _ (Tropic.Mag.times _ _ _ _ q259 31) :); have q261 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 q22 _ _ (@Tropic.Mag.weak q6 q22 _ q56 q16 _ q32 q20 _ q123
                                        (Classical.byContradiction q128) q57 (Tropic.Mag.twoMark q6 (Scale.v G))) 2000) _ q260 :); have q262 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q22 _ _ (@Tropic.Mag.times q6 q22 _ _
                                        (@Tropic.Mag.ofUnit q6 q22 _ _ q93) 31) _ (@Tropic.Mag.times q6 q22 _ _ (@Tropic.Mag.weak q6 q22 _ q56 q17 _ q30 q16 _ q32 (Tropic.Step.promo_cmp _ _ _ _ q33) q55 (Tropic.Mag.twoMark q6
                                        (Scale.v G))) 2000)) _ q261 :); have q263 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q202 _ q200) _ q262 :); have q264 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                        (Tropic.spot_intro q6 q22 0 q7 1048012387 rfl rfl) _ _ q24 q189 q49 _ q263 (@Tropic.checked q6 q22 _ 1048012387 rfl rfl) :); (Tropic.Mag.finish _ _ q264 :) :); have q269 := (fun
                                        (q38 : ¬Tropic.Promo q6 true (Abar p) q21) => have q266 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 16))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q39 q265)
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 18))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q37 q38) :); have q267 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q22 _ _ _
                                        (@Tropic.Lin.radd q6 q22 q21 _ q37 q18 _ (@Tropic.spot_intro q6 q22 16 q18 1048012387 rfl rfl) _ _ q34 (@Tropic.Op.subRow q6 _ q18))) _ q266 :); (Tropic.Lin.finish q6 q22 true (Abar p) true
                                        (Tropic.Pack.spot (Nat.pow 1048012387 2)) q34 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1048012387 18)) (Tropic.Pack.spot (Nat.pow 1048012387 16)))
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 16))) (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 1048012387 18))))) q267 0 (@Tropic.checked q6 q22 _ 1048012387 rfl rfl) q156 :) :); have q270 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q269) :);
                                        have q271 := (Tropic.Step.cmp_link _ q56 _ _ q270 (Tropic.Step.cmp_link _ q56 _ _ q89 q92) :); have q272 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q161 _ q163) _
                                        (@Tropic.Mag.plus q6 q22 _ _ q165 _ (@Tropic.Mag.plus q6 q22 _ _ (@Tropic.Mag.weak q6 q22 _ q56 q15 _ q61 _ _ q34 q89 q92 (Tropic.Mag.twoMark q6 (Scale.v G))) _
                                        (@Tropic.Mag.weak q6 q22 _ q56 _ _ q34 q21 _ q37 q270 (Tropic.Step.cmp_link _ q56 _ _ q89 q92) (Tropic.Mag.twoMark q6 (Scale.v G))))) :); have q274 := (fun (q36 : ¬Tropic.Cmp q6 (Scale.v G) q7 q21) =>
                                        have q273 := (Tropic.Mag.forceOut _ _ _ _ _ _ q37 _ _ (Tropic.spot_intro q6 q22 0 q7 1048012387 rfl rfl) q36 q271 _ q272 (@Tropic.checked q6 q22 _ 1048012387 rfl rfl) :);
                                        (Tropic.Mag.finish _ _ q273 :) :); have q276 := (fun (q35 : Tropic.Cmp q6 (Scale.v G) (Abar p) q7) => @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q21) (@Iff.refl _) (@Tropic.Op.impApp _ _
                                        (@Scale.res_approx G _) q35) (Classical.byContradiction q274) :); have q304 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q22 0 q7 1048012387 rfl rfl) _ _ q34 q276 q49 _ q303
                                        (@Tropic.checked q6 q22 _ 1048012387 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q304 q313) :) :); have q320 := (fun (q318 : Tropic.Good q6 true true q17) => q1 (@Iff.mpr _ _
                                        (@RTrop.le G q2 q3) (@Iff.mpr _ _ (Tropic.Op.leSub q6 q16 q9) q318)) :); have q322 := (fun (q29 : ¬Tropic.Promo q6 false q17 q9) => have q316 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                        (Tropic.spot_intro q6 q22 9 q9 1048012387 rfl rfl) q29 :); have q317 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 12)))
                                        (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q32 q315) (Tropic.Pack.spot (Nat.pow 1048012387 9)) q316 :); (Tropic.Lin.finish q6 q22 true q17 true (Tropic.Pack.spot (Nat.pow 1048012387 11)) q30 (Tropic.Pack.plus
                                        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1048012387 11)) (Tropic.Pack.spot (Nat.pow 1048012387 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 1048012387 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 12))) (Tropic.Pack.spot (Nat.pow 1048012387 9)))) (Tropic.Lin.plus _ _ _ _ _ q31 _ q317) 0
                                        (@Tropic.checked q6 q22 _ 1048012387 rfl rfl) q320 :) :); have q323 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q322) :); have q325 := (fun (q28 : Tropic.Promo q6 true q12 q9) =>
                                        Tropic.Step.promo_sign _ _ _ _ q28 (Tropic.Step.sign_cover _ _ q323) :); have q326 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q22 9 q9 1048012387 rfl rfl) q325 :);
                                        have q327 := (Tropic.Lin.plus _ _ _ _ _ q27 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 9))) q326 :); have q330 := (fun (q11 : ¬Tropic.Promo q6 true q12 q10) =>
                                        have q328 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 4))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q23 q11) (Tropic.Pack.spot (Nat.pow 1048012387 10))
                                        (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q172 q173) :); (Tropic.Lin.finish q6 q22 true q12 true (Tropic.Pack.spot (Nat.pow 1048012387 3)) (@Tropic.spot_intro q6 _ 3 q12 1048012387 rfl rfl) (Tropic.Pack.plus
                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1048012387 4)) (Tropic.Pack.spot (Nat.pow 1048012387 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 1048012387 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1048012387 10)) (Tropic.Pack.spot (Nat.pow 1048012387 3))) (Tropic.Pack.swap
                                        (Tropic.Pack.spot (Nat.pow 1048012387 1)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1048012387 4)))
                                        (Tropic.Pack.spot (Nat.pow 1048012387 10)))) (Tropic.Lin.plus _ _ _ _ _ q327 _ q328) 0 (@Tropic.checked q6 q22 _ 1048012387 rfl rfl) q177 :) :); have q331 := (Tropic.Step.promo_cmp _ _ _ _
                                        (Classical.byContradiction q330) :); have q332 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q22 _ _ q94 _ (@Tropic.Mag.times q6 q22 _ _ (@Tropic.Mag.weak q6 q22 _ q56 q14 _ q68 _ _ q70 q81 q84
                                        (Tropic.Mag.twoMark q6 (Scale.v G))) 2000000)) _ (@Tropic.Mag.plus q6 q22 _ _ (@Tropic.Mag.weak q6 q22 _ q56 q12 _ q44 q10 _ q23 q331 q97 (Tropic.Mag.twoMark q6 (Scale.v G))) _
                                        (@Tropic.Mag.times q6 q22 _ _ (@Tropic.Mag.weak q6 q22 _ q56 q15 _ q61 _ _ q34 q89 q92 (Tropic.Mag.twoMark q6 (Scale.v G))) 4000)) :); have q333 := (Tropic.Mag.plus _ _ _ _
                                        (Tropic.Mag.plus _ _ _ _ q182 _ q183) _ q332 :); have q335 := (fun (q8 : ¬Tropic.Cmp q6 (Scale.v G) q7 q10) => have q334 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                        (@Tropic.spot_intro q6 _ 4 q10 1048012387 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 0 q7 1048012387 rfl rfl) q8 (Tropic.Step.cmp_link _ q56 _ _ q331 q97) _ q333
                                        (@Tropic.checked q6 q22 _ 1048012387 rfl rfl) :); (Tropic.Mag.finish _ _ q334 :) :); have q337 := (fun (q4 : Tropic.Cmp q6 (Scale.v G) (reso p) q7) => @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q10)
                                        (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) q4) (Classical.byContradiction q335) :); have q353 := (Tropic.Mag.weak _ _ _ _ _ _ q24 _ _ q44 (Classical.byContradiction q352)
                                        (Tropic.Step.cmp_z _ _ _ _ q337) (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q354 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q22 _ _ q93) _ q353 :);
                                        have q356 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q22 0 q7 1048012387 rfl rfl) _ _ q24 q337 q49 _ (Tropic.Mag.plus _ _ _ _ q343 _ q354) q355 :); (Tropic.Mag.finish _ _ q356 :)
                                      exact Classical.byContradiction q357))
  nonneg := by (suffices q0 : ∀ {p : Stage} (f : Step p), 0 ≤ Rise.beta (Step.r f) from (by
                   set_option backward.isDefEq.respectTransparency false in
                   have q22 := fun (q8 : ShelfModel.Stage) => have q20 := (fun (q9 : ShelfModel.Sample → Stage) (q10 : Rep q8 p q9) => have q17 := (fun (q11 : Reidx q8) (q12 : (i : ShelfModel.Sample) → Step (q9 (q11.run i)))
                     (q13 : Rep q11.stage f q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q9 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q10 q11) :);
                     have q15 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ q12 q14 q13 :); have q16 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Rise.beta (Step.r ρ.2)) _ (fixed ℝ) _ q15
                     (@Transfer.tr_std q11.stage Type ℝ) :); (Transfer.doneBase q11.stage _ q16 :) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q9 (@Transfer.Prog.models_empty q8) q10 :);
                     have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q18 :); (Transfer.discharge _ _ _ _ _ q19 q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8 Type Stage) q20 :)
                   have q36 := fun (q1 : ShelfModel.Stage) => have q34 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q31 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Step (q2 (q4.run i)))
                     (q6 : Rep q4.stage f q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q4.stage) (@Transfer.tr_std q4.stage ℝ 0) :);
                     have q23 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q24 := (Transfer.Prog.models_push _ (fun ρ =>
                     Step ρ.2) (Steps p) _ f _ q5 q23 q6 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q22) _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (rate f) _ (fun i =>
                     Rise.beta (Step.r (q5 i))) q7 q25 :); have q27 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q26 :); have q29 := (fun (q28 : ShelfModel.Sample) => @q0 (q2 (q4.run q28)) (q5 q28) :);
                     (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q27 q29) :) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                     have q33 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q32 :); (Transfer.discharge _ _ _ _ _ q33 q31 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q34 :)
                   exact Transfer.doneClose _ _ q36); rename_i qc0; clear p a f qc0 laser; intro p f); linarith [f.r.beta_rule]
  le_one := by (suffices q0 : ∀ {p : Stage} (f : Step p), Rise.beta (Step.r f) ≤ 1 from (by
                   set_option backward.isDefEq.respectTransparency false in
                   have q21 := fun (q7 : ShelfModel.Stage) => have q19 := (fun (q8 : ShelfModel.Sample → Stage) (q9 : Rep q7 p q8) => have q16 := (fun (q10 : Reidx q7) (q11 : (i : ShelfModel.Sample) → Step (q8 (q10.run i)))
                     (q12 : Rep q10.stage f q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q8 (q10.run i)) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q9 q10) :);
                     have q14 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ q11 q13 q12 :); have q15 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Rise.beta (Step.r ρ.2)) _ (fixed ℝ) _ q14
                     (@Transfer.tr_std q10.stage Type ℝ) :); (Transfer.doneBase q10.stage _ q15 :) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q8 (@Transfer.Prog.models_empty q7) q9 :);
                     have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q17 :); (Transfer.discharge _ _ _ _ _ q18 q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 Type Stage) q19 :)
                   have q36 := fun (q1 : ShelfModel.Stage) => have q34 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q31 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Step (q2 (q4.run i)))
                     (q6 : Rep q4.stage f q5) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                     have q23 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ q5 q22 q6 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q21) _ q23 :); have q25 := (Transfer.Prog.models_push _
                     (fun ρ => ℝ) (fixed ℝ) _ (rate f) _ (fun i => Rise.beta (Step.r (q5 i))) (@Transfer.Prog.models_empty q4.stage) q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) q25
                     (@Transfer.tr_std q4.stage ℝ 1) :); have q27 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q26 :); have q29 := (fun (q28 : ShelfModel.Sample) => @q0 (q2 (q4.run q28)) (q5 q28) :);
                     (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q27 q29) :) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                     have q33 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q32 :); (Transfer.discharge _ _ _ _ _ q33 q31 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q34 :)
                   exact Transfer.doneClose _ _ q36); rename_i qc0; clear p a f qc0 laser; intro p f); exact f.r.beta_rule.2
  θ := keep f
  good := good f
  coverage := by
    change ∀ x, x ∈ good f → rate f ≤ SAM.Rig.freq (keep f) x
    (suffices q0 : ∀ {p : Stage} (f : Step p) (x : Node p), Step.ok f x → Rise.beta (Step.r f) ≤ Nat.cast (Nat.card { d // Step.theta f d x }) / Nat.cast (Nat.card (Fin (Stage.tests p))) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := fixed Stage
        let q9 := Points p
        let q15 := GermKit.U.standard Type
        let q29 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Step ρ.2) (Steps p) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) q4 Transfer.Prog.empty p) f
        have q36 := fun (q18 : ShelfModel.Stage) => have q34 := (fun (q19 : ShelfModel.Sample → Stage) (q20 : Rep q18 p q19) => have q31 := (fun (q21 : Reidx q18) (q22 : (i : ShelfModel.Sample) → Step (q19 (q21.run i)))
          (q23 : Rep q21.stage f q22) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q9 _ (fun i => Node (q19 (q21.run i))) (@Transfer.Prog.models_empty q21.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ p _ _ (@Transfer.Prog.models_empty q21.stage) (@Rep.reidx q18 q4 _ p q19 q20 q21))) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ (fixed Prop) _ (fun i =>
          Prop) q24 (@Transfer.tr_std q21.stage Type Prop) :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q19 (q21.run i))
          (@Transfer.Prog.models_empty q21.stage) (Rep.reidx q20 q21) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ q22 q27 q23 :); have q30 := (@Transfer.Prog.fits q21.stage
          ((ρ : (_ : PUnit.{1}) × Stage) × Step ρ.2) (fun ρ => Mask ρ.1.2) (fun ρ => Step.ok ρ.2) q29 (IPred q9) (fun i => ⟨⟨PUnit.unit, q19 (q21.run i)⟩, q22 i⟩) q28 q26 :); (Transfer.doneBase q21.stage _ q30 :) :);
          have q32 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q19 (@Transfer.Prog.models_empty q18) q20 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q32 :);
          (Transfer.discharge _ _ _ _ _ q33 q31 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 Type Stage) q34 :)
        have q57 := fun (q43 : ShelfModel.Stage) => have q55 := (fun (q44 : ShelfModel.Sample → Stage) (q45 : Rep q43 p q44) => have q52 := (fun (q46 : Reidx q43) (q47 : (i : ShelfModel.Sample) → Step (q44 (q46.run i)))
          (q48 : Rep q46.stage f q47) => have q49 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q44 (q46.run i)) (@Transfer.Prog.models_empty q46.stage) (Rep.reidx q45 q46) :); have q50 := (Transfer.Prog.models_push _
          (fun ρ => Step ρ.2) (Steps p) _ f _ q47 q49 q48 :); have q51 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Rise.beta (Step.r ρ.2)) _ (fixed ℝ) _ q50 (@Transfer.tr_std q46.stage Type ℝ) :);
          (Transfer.doneBase q46.stage _ q51 :) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q44 (@Transfer.Prog.models_empty q43) q45 :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q53 :);
          (Transfer.discharge _ _ _ _ _ q54 q52 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q43 Type Stage) q55 :)
        have q88 := fun (q65 : ShelfModel.Stage) => have q86 := (fun (q66 : ShelfModel.Sample → Stage) (q67 : Rep q65 p q66) => have q83 := (fun (q68 : Reidx q65) (q69 : (i : ShelfModel.Sample) → Step (q66 (q68.run i)))
          (q70 : Rep q68.stage f q69) => have q71 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q66 (q68.run i)) (@Transfer.Prog.models_empty q68.stage) (Rep.reidx q67 q68) :);
          have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (tests._proof_1 p) _ q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (tests p) _ (fun i => Stage.tests (q66 (q68.run i)))
          (@Transfer.Prog.models_empty q68.stage) q72 :); have q74 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ (Tests p) _ (fun i => Fin (Stage.tests (q66
          (q68.run i)))) (@Transfer.Prog.models_empty q68.stage) q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q9 _ (fun i => Node (q66 (q68.run i))) (@Transfer.Prog.models_empty q68.stage)
          (@Transfer.Prog.rep_readType _ _ _ _ _ q71) :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ (fixed Prop) _ (fun i => Prop) q76 (@Transfer.tr_std q68.stage Type Prop) :); have q78 := (Transfer.Prog.rep_readType _
          (fun ρ => ρ.1.2 → ρ.2) _ _ q77 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ (IPred q9) _ (fun i => Node (q66 (q68.run i)) → Prop) q75 q78 :); have q80 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q79 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.2) (Steps p) _ f _ q69 q71 q70 :); have q82 := (@Transfer.Prog.fits q68.stage ((ρ : (_ : PUnit.{1}) × Stage) × Step ρ.2) (fun ρ => Fin
          (Stage.tests ρ.1.2) → Mask ρ.1.2) (fun ρ => Step.theta ρ.2) q29 (Arr (Tests p) (IPred q9)) (fun i => ⟨⟨PUnit.unit, q66 (q68.run i)⟩, q69 i⟩) q81 q80 :); (Transfer.doneBase q68.stage _ q82 :) :);
          have q84 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q66 (@Transfer.Prog.models_empty q65) q67 :); have q85 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q84 :);
          (Transfer.discharge _ _ _ _ _ q85 q83 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q65 Type Stage) q86 :)
        have q105 := fun (q1 : ShelfModel.Stage) => have q103 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q100 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Step (q2 (q5.run i))) (q7 : Rep q5.stage f q6) =>
          have q95 := (fun (q8 : NSA.Obj.El q9) (q10 : Reidx q5.stage) (q11 : (i : ShelfModel.Sample) → Node (q2 (q5.run (q10.run i)))) (q12 : Rep q10.stage q8 q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _
          (fun i => q2 (q5.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q5) q10) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Node ρ.2) _ _ q13 :); have q16 := (Transfer.Prog.models_push _
          (fun ρ => Type) q15 _ q9 _ (fun i => Node (q2 (q5.run (q10.run i)))) (@Transfer.Prog.models_empty q10.stage) q14 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ (fixed Prop) _ (fun i => Prop) q16
          (@Transfer.tr_std q10.stage Type Prop) :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q36) _ (@Transfer.Prog.models_push _ _ _ _ _ f _ _ q13 (@Rep.reidx _ _ _ f q6 q7 q10)) :);
          have q38 := (@Transfer.Prog.models_push q10.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q9 (fixed Prop)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q15
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q15 Transfer.Prog.empty q9) (fixed Prop)) (good f) (fun i => ⟨⟨PUnit.unit, Node (q2 (q5.run (q10.run i)))⟩, Prop⟩) (fun i => Step.ok (q6 (q10.run i))) q17 q37 :);
          have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q9 _ q8 _ q11 q38 q12 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q9 (fixed Prop) (good f) q8) _ q39 :); have q41 := (Transfer.Prog.models_push _
          (fun ρ => Prop) (fixed Prop) _ (ieval (good f) q8) _ (fun i => Step.ok (q6 (q10.run i)) (q11 i)) (@Transfer.Prog.models_empty q10.stage) q40 :); have q42 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q41 :);
          have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q57) _ (@Transfer.Prog.models_push _ _ _ _ _ f _ _ q13 (@Rep.reidx _ _ _ f q6 q7 q10)) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
          (rate f) _ (fun i => Rise.beta (Step.r (q6 (q10.run i)))) (@Transfer.Prog.models_empty q10.stage) q58 :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (tests._proof_1 p) _ q13 :); have q61 := (Transfer.Prog.models_push _
          (fun ρ => ℕ) (fixed ℕ) _ (tests p) _ (fun i => Stage.tests (q2 (q5.run (q10.run i)))) (@Transfer.Prog.models_empty q10.stage) q60 :); have q62 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q61 :);
          have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ (Tests p) _ (fun i => Fin (Stage.tests (q2 (q5.run (q10.run i))))) (@Transfer.Prog.models_empty q10.stage) q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q15 _ q9 _ (fun i => Node (q2 (q5.run (q10.run i)))) q63 q14 :); have q89 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q88) _ (@Transfer.Prog.models_push _ _ _ _ _ f _ _ q13
          (@Rep.reidx _ _ _ f q6 q7 q10)) :); have q90 := (@Transfer.Prog.models_push q10.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2 → Prop) (Arr (Tests p) (IPred q9)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
          (fun ρ => Type) q15 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q15 Transfer.Prog.empty (Tests p)) q9) (keep f) (fun i => ⟨⟨PUnit.unit, Fin (Stage.tests (q2 (q5.run (q10.run i))))⟩, Node (q2 (q5.run (q10.run i)))⟩) (fun i =>
          Step.theta (q6 (q10.run i))) q64 q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q9 _ q8 _ q11 q90 q12 :); have q92 := (Transfer.Prog.rep_read _ _ _ _ _ (@SAM.Rig.freq._proof_1 (Tests p) q9 (keep f) q8) _ q91 :);
          have q93 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (SAM.Rig.freq (keep f) q8) _ (fun i => Nat.cast (Nat.card { d // Step.theta (q6 (q10.run i)) d (q11 i) }) / Nat.cast (Nat.card (Fin (Stage.tests (q2 (q5.run
          (q10.run i))))))) q59 q92 :); have q94 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q93 :); (Transfer.tr_arrow (q8 ∈ good f) _ _ _ q42 q94 :) :); have q96 := (Transfer.tr_all _ _ (fun x =>
          x ∈ good f → rate f ≤ SAM.Rig.freq (keep f) x) (fun i x => Step.ok (q6 i) x → Rise.beta (Step.r (q6 i)) ≤ Nat.cast (Nat.card { d // Step.theta (q6 i) d x }) / Nat.cast (Nat.card (Fin (Stage.tests (q2 (q5.run i))))))
          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ p q2 q3 q5))) q95 :); have q98 := (fun (q97 : ShelfModel.Sample) => @q0 (q2
          (q5.run q97)) (q6 q97) :); (Transfer.doneBase q5.stage _ (Transfer.finish _ _ q96 q98) :) :); have q101 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q102 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q101 :); (Transfer.discharge _ _ _ _ _ q102 q100 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q103 :)
        exact Transfer.doneClose _ _ q105); rename_i qc0; clear p a f qc0 laser; intro p f); exact f.coverage
  reads := reads f
  loss d := by
    change (_ - (a.zoom (mouth f) (good f)).dim) +
      (a.zoom (mouth f) (keep f d) ⊓ _).dim ≤ _
    rw [a.laser_ker,Sub.dim_bot,add_zero]
    exact a.loss_dim f

end Console
end OAI.NumberTheory.EllipticRank.Geo
