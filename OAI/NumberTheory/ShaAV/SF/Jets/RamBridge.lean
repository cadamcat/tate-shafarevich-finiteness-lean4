-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.SF.Jets.Walk
public import OAI.NumberTheory.ShaFiniteness.Jets.RowCert

/- Modified from ShaFiniteness.Jets.RamBridge; see also credits in ShaFiniteness. -/

/-!
# The ramified-place bridge

For each block choose paths with jet-record certificates (`Raw.Table.ram_path`).
Mount their row relations on the full spectator and use `Gauge.RowCert`
to compose through twists, wheel product and permutation. Assemble the
blocks to get GaugeBridgeV.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Jets.WorkshopV
open OAI.NumberTheory.RankCircuits NSA Pas Growth

set_option maxHeartbeats 4000000 in
private lemma mount_span {D : Script} {A : Obj.{0}} [HIdx A] {ι : Type} [Fintype ι]
    (p : HP D.S A)
    (C B : fixed ι ⟶ᵢ HMatrix A A D.K) (x y : HMatrix A A D.K)
    (h : (@Transfer.Prog.readProp ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype (delta% ρ.2)) × (ι → Matrix (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) D.K)) × (ι → Matrix (delta% (delta% (delta% ρ.1).1).2)
      (delta% (delta% (delta% ρ.1).1).2) D.K)) × Matrix (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2) D.K) × Matrix (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)
      (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) D.K) (fun (ρ : (ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype (delta% ρ.2)) × (ι → Matrix (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) D.K)) × (ι → Matrix
      (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) D.K)) × Matrix (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2) D.K) × Matrix
      (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) D.K) => @Eq (Matrix (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)
      (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) D.K) (@HMul.hMul (Matrix (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) D.K)
      (Matrix (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) D.K) (Matrix (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)
      (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) D.K) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)
      (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) D.K (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) _ _) (@Finset.sum ι (Matrix
      (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) D.K) _ Finset.univ (fun (i : ι) => @HMul.hMul (Matrix
      (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) D.K) (Matrix (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)
      (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) D.K) (Matrix (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) D.K)
      (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)
      (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) D.K (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) _ _) ((delta% (delta% (delta% (delta% ρ.1).1).1).2) i) ((delta% (delta% (delta% ρ.1).1).2) i)))
      (delta% (delta% ρ.1).2)) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype (delta% ρ.2)) × (ι → Matrix (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) D.K)) × (ι → Matrix
      (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) D.K)) × Matrix (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2) D.K) (fun ρ => Matrix
      (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) D.K) (HMatrix A A D.K) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype (delta% ρ.2)) × (ι → Matrix
      (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) D.K)) × (ι → Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) D.K)) (fun ρ => Matrix (delta% (delta% (delta% (delta% ρ.1).1).1).2)
      (delta% (delta% (delta% (delta% ρ.1).1).1).2) D.K) (HMatrix A A D.K) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype (delta% ρ.2)) × (ι → Matrix (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) D.K)) (fun ρ =>
      ι → Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) D.K) (Arr (fixed ι) (HMatrix A A D.K)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Fintype (delta% ρ.2)) (fun ρ => ι → Matrix
      (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) D.K) (Arr (fixed ι) (HMatrix A A D.K)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Fintype (delta% ρ.2)) (FintObj A) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
      (GermKit.U.standard Type) Transfer.Prog.empty A) idxFin) C) B) x) y))) :
    (∑ i : ι, mount D p (C (std i)) * mount D p (B (std i))) * mount D p x =
      mount D p y := by
  classical
  have sumeq (t : Finset ι) :
      (∑ i ∈ t, C (std i) * B (std i)) =
        ((@Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype (delta% ρ.2)) × (ι → Matrix (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) D.K)) × (ι → Matrix (delta% (delta% (delta% ρ.1).1).2)
          (delta% (delta% (delta% ρ.1).1).2) D.K)) (fun ρ => Matrix (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2) D.K) (fun (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype
          (delta% ρ.2)) × (ι → Matrix (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) D.K)) × (ι → Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) D.K)) => @Finset.sum ι (Matrix
          (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2) D.K) _ t (fun (i : ι) => @HMul.hMul (Matrix (delta% (delta% (delta% (delta% ρ.1).1).1).2)
          (delta% (delta% (delta% (delta% ρ.1).1).1).2) D.K) (Matrix (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2) D.K) (Matrix (delta% (delta% (delta% (delta% ρ.1).1).1).2)
          (delta% (delta% (delta% (delta% ρ.1).1).1).2) D.K) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2)
          (delta% (delta% (delta% (delta% ρ.1).1).1).2) D.K (delta% (delta% (delta% ρ.1).1).2) _ _) ((delta% (delta% ρ.1).2) i) ((delta% ρ.2) i))) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype (delta% ρ.2)) × (ι → Matrix
          (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) D.K)) (fun ρ => ι → Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) D.K) (Arr (fixed ι) (HMatrix A A D.K)) (Transfer.Prog.push
          ((ρ : (_ : PUnit.{1}) × Type) × Fintype (delta% ρ.2)) (fun ρ => ι → Matrix (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) D.K) (Arr (fixed ι) (HMatrix A A D.K)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Fintype
          (delta% ρ.2)) (FintObj A) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) idxFin) C) B) (HMatrix A A D.K) (by
             (set_option backward.isDefEq.respectTransparency false in
              rename_i qi1 _
              let q4 := GermKit.U.standard Type
              let q12 := HMatrix A A D.K
              let q18 := Arr (fixed ι) q12
              have q41 := fun (q1 : ShelfModel.Stage) => have q39 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q37 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Fintype (q2 (q5.run i))) (q7 : Rep q5.stage
                (I := FintObj A) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q5.run i))) idxFin q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ι) _ (fun i => ι) (@Transfer.Prog.models_empty q5.stage)
                (@Transfer.tr_std q5.stage Type ι) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :);
                have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q5.run i)) q9 (Rep.reidx q3 q5) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 D.K) _ _ q10 :);
                have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q12 _ (fun i => Matrix (q2 (q5.run i)) (q2 (q5.run i)) D.K) q8 q11 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :);
                have q36 := (fun (q15 : Reidx q5.stage) (q16 : (i : ShelfModel.Sample) → ι → Matrix (q2 (q5.run (q15.run i))) (q2 (q5.run (q15.run i))) D.K) (q17 : Rep q15.stage C q16) => have q19 := (Transfer.Prog.models_push _ (fun ρ =>
                Type) q4 _ (fixed ι) _ (fun i => ι) (@Transfer.Prog.models_empty q15.stage) (@Transfer.tr_std q15.stage Type ι) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q5.run (q15.run i)))
                (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q5) q15) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q5.run (q15.run i))) q20 (Rep.reidx (Rep.reidx q3 q5) q15) :);
                have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 D.K) _ _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q12 _ (fun i => Matrix (q2 (q5.run (q15.run i))) (q2 (q5.run
                (q15.run i))) D.K) q19 q22 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q23 :); have q35 := (fun (q25 : Reidx q15.stage) (q26 : (i : ShelfModel.Sample) → ι → Matrix (q2 (q5.run (q15.run
                (q25.run i)))) (q2 (q5.run (q15.run (q25.run i)))) D.K) (q27 : Rep q25.stage B q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q5.run (q15.run (q25.run i))))
                (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q15) q25) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2) (FintObj A) _ idxFin _ (fun i => q6 (q15.run (q25.run i))) q28
                (Rep.reidx (Rep.reidx q7 q15) q25) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ι → Matrix ρ.1.2 ρ.1.2 D.K) q18 _ C _ (fun i => q16 (q25.run i)) q29 (Rep.reidx q17 q25) :); have q31 := (Transfer.Prog.models_push _
                (fun ρ => ι → Matrix ρ.1.1.2 ρ.1.1.2 D.K) q18 _ B _ q26 q30 q27 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q5.run (q15.run (q25.run i)))) q28 (Rep.reidx (Rep.reidx
                (Rep.reidx q3 q5) q15) q25) :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 D.K) _ _ q32 :); have q34 := (@Transfer.Prog.fits q25.stage
                ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × (ι → Matrix ρ.1.2 ρ.1.2 D.K)) × (ι → Matrix ρ.1.1.2 ρ.1.1.2 D.K)) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.1.2 D.K) (fun
                (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × (ι → Matrix ρ.1.2 ρ.1.2 D.K)) × (ι → Matrix ρ.1.1.2 ρ.1.1.2 D.K)) => @Finset.sum ι (Matrix ρ.1.1.1.2 ρ.1.1.1.2 D.K) _ t (fun (i : ι) => @HMul.hMul
                (Matrix ρ.1.1.1.2 ρ.1.1.1.2 D.K) (Matrix ρ.1.1.1.2 ρ.1.1.1.2 D.K) (Matrix ρ.1.1.1.2 ρ.1.1.1.2 D.K) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.1.2 D.K ρ.1.1.2 _ _) (ρ.1.2 i) (ρ.2 i)))
                (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × (ι → Matrix ρ.1.2 ρ.1.2 D.K)) (fun ρ => ι → Matrix ρ.1.1.2 ρ.1.1.2 D.K) q18 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) (fun ρ =>
                ι → Matrix ρ.1.2 ρ.1.2 D.K) q18 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Fintype ρ.2) (FintObj A) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty A) idxFin) C) B) q12 (fun i =>
                ⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q15.run (q25.run i)))⟩, q6 (q15.run (q25.run i))⟩, q16 (q25.run i)⟩, q26 i⟩) q31 q33 :); (Transfer.doneBase q25.stage _ q34 :) :); (Transfer.discharge _ _ q18 _ _ q24 q35 :) :);
                (Transfer.discharge _ _ q18 _ _ q14 q36 :) :); (Transfer.discharge _ _ (FintObj A) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ A _ q2
                (@Transfer.Prog.models_empty q1) q3)) q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q39 :)
              exact Transfer.doneClose _ _ q41))) : HMatrix A A D.K) := by
    induction t using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; (suffices q0 : ∀ {A : Type} (capture : Fintype A) (C B : ι → Matrix A A D.K), 0 = ∑ i ∈ ∅, C i * B i from (by
                                          set_option backward.isDefEq.respectTransparency false in
                                          rename_i qi1 _
                                          let q4 := GermKit.U.standard Type
                                          let q12 := HMatrix A A D.K
                                          let q18 := Arr (fixed ι) q12
                                          have q28 := @HMatrix.instZeroEl._proof_1 A A D.K Field.toSemifield.toDivisionSemiring.toAddZeroClass.toZero
                                          have q68 := fun (q30 : ShelfModel.Stage) => have q66 := (fun (q31 : ShelfModel.Sample → Type) (q32 : Rep q30 A q31) => have q64 := (fun (q33 : Reidx q30) (q34 : (i : ShelfModel.Sample) → Fintype
                                            (q31 (q33.run i))) (q35 : Rep q33.stage (I := FintObj A) (α := fun (i : ShelfModel.Sample) => Fintype (q31 (q33.run i))) idxFin q34) => have q36 := (Transfer.Prog.models_push _ (fun ρ =>
                                            Type) q4 _ (fixed ι) _ (fun i => ι) (@Transfer.Prog.models_empty q33.stage) (@Transfer.tr_std q33.stage Type ι) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q31
                                            (q33.run i)) (@Transfer.Prog.models_empty q33.stage) (Rep.reidx q32 q33) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q31 (q33.run i)) q37
                                            (Rep.reidx q32 q33) :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 D.K) _ _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q12 _ (fun i => Matrix
                                            (q31 (q33.run i)) (q31 (q33.run i)) D.K) q36 q39 :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q40 :); have q63 := (fun (q42 : Reidx q33.stage)
                                            (q43 : (i : ShelfModel.Sample) → ι → Matrix (q31 (q33.run (q42.run i))) (q31 (q33.run (q42.run i))) D.K) (q44 : Rep q42.stage C q43) => have q45 := (Transfer.Prog.models_push _ (fun ρ =>
                                            Type) q4 _ (fixed ι) _ (fun i => ι) (@Transfer.Prog.models_empty q42.stage) (@Transfer.tr_std q42.stage Type ι) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q31
                                            (q33.run (q42.run i))) (@Transfer.Prog.models_empty q42.stage) (Rep.reidx (Rep.reidx q32 q33) q42) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q31 (q33.run
                                            (q42.run i))) q46 (Rep.reidx (Rep.reidx q32 q33) q42) :); have q48 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 D.K) _ _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ =>
                                            Type) q4 _ q12 _ (fun i => Matrix (q31 (q33.run (q42.run i))) (q31 (q33.run (q42.run i))) D.K) q45 q48 :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q49 :);
                                            have q62 := (fun (q51 : Reidx q42.stage) (q52 : (i : ShelfModel.Sample) → ι → Matrix (q31 (q33.run (q42.run (q51.run i)))) (q31 (q33.run (q42.run (q51.run i)))) D.K) (q53 : Rep q51.stage B q52) =>
                                            have q54 := (Rep.reidx (Rep.reidx (Rep.reidx q32 q33) q42) q51 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q31 (q33.run (q42.run (q51.run i))))
                                            (@Transfer.Prog.models_empty q51.stage) q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2) (FintObj A) _ idxFin _ (fun i => q34 (q42.run (q51.run i))) q55 (Rep.reidx
                                            (Rep.reidx q35 q42) q51) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ι → Matrix ρ.1.2 ρ.1.2 D.K) q18 _ C _ (fun i => q43 (q51.run i)) q56 (Rep.reidx q44 q51) :);
                                            have q58 := (Transfer.Prog.models_push _ (fun ρ => ι → Matrix ρ.1.1.2 ρ.1.1.2 D.K) q18 _ B _ q52 q57 q53 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q31
                                            (q33.run (q42.run (q51.run i)))) q55 q54 :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 D.K) _ _ q59 :); have q61 := (@Transfer.Prog.fits q51.stage
                                            ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × (ι → Matrix ρ.1.2 ρ.1.2 D.K)) × (ι → Matrix ρ.1.1.2 ρ.1.1.2 D.K)) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.1.2 D.K) (fun
                                            (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × (ι → Matrix ρ.1.2 ρ.1.2 D.K)) × (ι → Matrix ρ.1.1.2 ρ.1.1.2 D.K)) => @Finset.sum ι (Matrix ρ.1.1.1.2 ρ.1.1.1.2 D.K) _ ∅ (fun (i : ι) =>
                                            @HMul.hMul (Matrix ρ.1.1.1.2 ρ.1.1.1.2 D.K) (Matrix ρ.1.1.1.2 ρ.1.1.1.2 D.K) (Matrix ρ.1.1.1.2 ρ.1.1.1.2 D.K)
                                            (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.1.2 D.K ρ.1.1.2 _ _) (ρ.1.2 i) (ρ.2 i))) (Transfer.Prog.push
                                            ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × (ι → Matrix ρ.1.2 ρ.1.2 D.K)) (fun ρ => ι → Matrix ρ.1.1.2 ρ.1.1.2 D.K) q18 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2)
                                            (fun ρ => ι → Matrix ρ.1.2 ρ.1.2 D.K) q18 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Fintype ρ.2) (FintObj A) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                            Type) q4 Transfer.Prog.empty A) idxFin) C) B) q12 (fun i => ⟨⟨⟨⟨PUnit.unit, q31 (q33.run (q42.run (q51.run i)))⟩, q34 (q42.run (q51.run i))⟩, q43 (q51.run i)⟩, q52 i⟩) q58 q60 :);
                                            (Transfer.doneBase q51.stage _ q61 :) :); (Transfer.discharge _ _ q18 _ _ q50 q62 :) :); (Transfer.discharge _ _ q18 _ _ q41 q63 :) :); (Transfer.discharge _ _ (FintObj A) _ _
                                            (@Transfer.Prog.rep_readType q30 _ _ _ _ (@Transfer.Prog.models_push q30 (PUnit.{1}) _ q4 _ A _ q31 (@Transfer.Prog.models_empty q30) q32)) q64 :) :);
                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q30 (Type 1) Type) q66 :)
                                          have q84 := fun (q1 : ShelfModel.Stage) => have q82 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q80 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Fintype (q2
                                            (q5.run i))) (q7 : Rep q5.stage (I := FintObj A) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q5.run i))) idxFin q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
                                            (fixed ι) _ (fun i => ι) (@Transfer.Prog.models_empty q5.stage) (@Transfer.tr_std q5.stage Type ι) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q5.run i))
                                            (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q5.run i)) q9 (Rep.reidx q3 q5) :);
                                            have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 D.K) _ _ q10 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q12 _ (fun i => Matrix (q2 (q5.run i)) (q2
                                            (q5.run i)) D.K) q8 q11 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q79 := (fun (q15 : Reidx q5.stage) (q16 : (i : ShelfModel.Sample) → ι → Matrix (q2
                                            (q5.run (q15.run i))) (q2 (q5.run (q15.run i))) D.K) (q17 : Rep q15.stage C q16) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ι) _ (fun i => ι)
                                            (@Transfer.Prog.models_empty q15.stage) (@Transfer.tr_std q15.stage Type ι) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q5.run (q15.run i)))
                                            (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q5) q15) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q5.run (q15.run i))) q20 (Rep.reidx
                                            (Rep.reidx q3 q5) q15) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 D.K) _ _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q12 _ (fun i =>
                                            Matrix (q2 (q5.run (q15.run i))) (q2 (q5.run (q15.run i))) D.K) q19 q22 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q23 :); have q78 := (fun (q25 : Reidx q15.stage)
                                            (q26 : (i : ShelfModel.Sample) → ι → Matrix (q2 (q5.run (q15.run (q25.run i)))) (q2 (q5.run (q15.run (q25.run i)))) D.K) (q27 : Rep q25.stage B q26) =>
                                            have q29 := (Transfer.Prog.rep_read _ _ _ _ _ q28 _ (@Transfer.Prog.models_push _ _ _ q4 _ A _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ A _ _ (@Transfer.Prog.models_empty _)
                                            (@Rep.reidx _ q4 _ A _ (Rep.reidx (Rep.reidx q3 q5) q15) q25)) (@Rep.reidx _ q4 _ A _ (Rep.reidx (Rep.reidx q3 q5) q15) q25)) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _
                                            (fun i => q2 (q5.run (q15.run (q25.run i)))) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q15) q25) :); have q70 := (Transfer.Prog.models_push _ (fun ρ =>
                                            Fintype ρ.2) (FintObj A) _ idxFin _ (fun i => q6 (q15.run (q25.run i))) q69 (Rep.reidx (Rep.reidx q7 q15) q25) :); have q71 := (Transfer.Prog.models_push _ (fun ρ =>
                                            ι → Matrix ρ.1.2 ρ.1.2 D.K) q18 _ C _ (fun i => q16 (q25.run i)) q70 (Rep.reidx q17 q25) :); have q72 := (Transfer.Prog.models_push _ (fun ρ =>
                                            ι → Matrix ρ.1.1.2 ρ.1.1.2 D.K) q18 _ B _ q26 q71 q27 :); have q73 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q68) _ q72 :); have q76 := (fun (q74 : ShelfModel.Sample) => @q0 (q2
                                            (q5.run (q15.run (q25.run q74)))) (q6 (q15.run (q25.run q74))) (q16 (q25.run q74)) (q26 q74) :); have q77 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q29 q73) q76 :);
                                            (Transfer.doneBase q25.stage _ q77 :) :); (Transfer.discharge _ _ q18 _ _ q24 q78 :) :); (Transfer.discharge _ _ q18 _ _ q14 q79 :) :); (Transfer.discharge _ _ (FintObj A) _ _
                                            (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ A _ q2 (@Transfer.Prog.models_empty q1) q3)) q80 :) :);
                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q82 :)
                                          exact Transfer.doneClose _ _ q84); rename_i qc1 _; clear A qc1 p C B x y h; intro A capture C B); simp
    | @insert i t hi ih =>
      rw [Finset.sum_insert hi, ih]; (suffices q0 : ∀ {x17 : Type}, ∀ (capture : Fintype x17), ∀ (x19 : ι → Matrix x17 x17 D.K), ∀ (x20 : ι → Matrix x17 x17 D.K), @Eq (Matrix x17 x17 D.K) (@HAdd.hAdd (Matrix x17 x17 D.K)
                                        (Matrix x17 x17 D.K) (Matrix x17 x17 D.K) (@instHAdd (Matrix x17 x17 D.K) (@Matrix.add x17 x17 D.K Field.toSemifield.toDivisionSemiring.toAddCommSemigroup.toAddCommMagma.toAdd)) (x19 i * x20 i)
                                        (∑ i ∈ t, x19 i * x20 i)) (∑ i ∈ insert i t, x19 i * x20 i) from (by
                                         set_option backward.isDefEq.respectTransparency false in
                                         rename_i qi1 _
                                         let q4 := GermKit.U.standard Type
                                         let q12 := HMatrix A A D.K
                                         let q18 := Arr (fixed ι) q12
                                         let q28 := Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × (ι → Matrix ρ.1.2 ρ.1.2 D.K)) (fun ρ => ι → Matrix ρ.1.1.2 ρ.1.1.2 D.K) q18 (Transfer.Prog.push
                                           ((ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) (fun ρ => ι → Matrix ρ.1.2 ρ.1.2 D.K) q18 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Fintype ρ.2) (FintObj A)
                                           (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty A) idxFin) C) B
                                         have q67 := fun (q29 : ShelfModel.Stage) => have q65 := (fun (q30 : ShelfModel.Sample → Type) (q31 : Rep q29 A q30) => have q63 := (fun (q32 : Reidx q29) (q33 : (i : ShelfModel.Sample) → Fintype (q30
                                           (q32.run i))) (q34 : Rep q32.stage (I := FintObj A) (α := fun (i : ShelfModel.Sample) => Fintype (q30 (q32.run i))) idxFin q33) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
                                           (fixed ι) _ (fun i => ι) (@Transfer.Prog.models_empty q32.stage) (@Transfer.tr_std q32.stage Type ι) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q30 (q32.run i))
                                           (@Transfer.Prog.models_empty q32.stage) (Rep.reidx q31 q32) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q30 (q32.run i)) q36 (Rep.reidx q31 q32) :);
                                           have q38 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 D.K) _ _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q12 _ (fun i => Matrix (q30 (q32.run i)) (q30
                                           (q32.run i)) D.K) q35 q38 :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q39 :); have q62 := (fun (q41 : Reidx q32.stage) (q42 : (i : ShelfModel.Sample) → ι → Matrix (q30
                                           (q32.run (q41.run i))) (q30 (q32.run (q41.run i))) D.K) (q43 : Rep q41.stage C q42) => have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ι) _ (fun i => ι)
                                           (@Transfer.Prog.models_empty q41.stage) (@Transfer.tr_std q41.stage Type ι) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q30 (q32.run (q41.run i)))
                                           (@Transfer.Prog.models_empty q41.stage) (Rep.reidx (Rep.reidx q31 q32) q41) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q30 (q32.run (q41.run i))) q45 (Rep.reidx
                                           (Rep.reidx q31 q32) q41) :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 D.K) _ _ q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q12 _ (fun i =>
                                           Matrix (q30 (q32.run (q41.run i))) (q30 (q32.run (q41.run i))) D.K) q44 q47 :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q48 :); have q61 := (fun (q50 : Reidx q41.stage)
                                           (q51 : (i : ShelfModel.Sample) → ι → Matrix (q30 (q32.run (q41.run (q50.run i)))) (q30 (q32.run (q41.run (q50.run i)))) D.K) (q52 : Rep q50.stage B q51) => have q53 := (Rep.reidx (Rep.reidx
                                           (Rep.reidx q31 q32) q41) q50 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q30 (q32.run (q41.run (q50.run i)))) (@Transfer.Prog.models_empty q50.stage) q53 :);
                                           have q55 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2) (FintObj A) _ idxFin _ (fun i => q33 (q41.run (q50.run i))) q54 (Rep.reidx (Rep.reidx q34 q41) q50) :);
                                           have q56 := (Transfer.Prog.models_push _ (fun ρ => ι → Matrix ρ.1.2 ρ.1.2 D.K) q18 _ C _ (fun i => q42 (q50.run i)) q55 (Rep.reidx q43 q50) :); have q57 := (Transfer.Prog.models_push _ (fun ρ =>
                                           ι → Matrix ρ.1.1.2 ρ.1.1.2 D.K) q18 _ B _ q51 q56 q52 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q30 (q32.run (q41.run (q50.run i)))) q54 q53 :);
                                           have q59 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 D.K) _ _ q58 :); have q60 := (@Transfer.Prog.fits q50.stage
                                           ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × (ι → Matrix ρ.1.2 ρ.1.2 D.K)) × (ι → Matrix ρ.1.1.2 ρ.1.1.2 D.K)) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.1.2 D.K) (fun
                                           (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × (ι → Matrix ρ.1.2 ρ.1.2 D.K)) × (ι → Matrix ρ.1.1.2 ρ.1.1.2 D.K)) => @Finset.sum ι (Matrix ρ.1.1.1.2 ρ.1.1.1.2 D.K) _ t (fun
                                           (x23 : ι) => @HMul.hMul (Matrix ρ.1.1.1.2 ρ.1.1.1.2 D.K) (Matrix ρ.1.1.1.2 ρ.1.1.1.2 D.K) (Matrix ρ.1.1.1.2 ρ.1.1.1.2 D.K)
                                           (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.1.2 D.K ρ.1.1.2 _ _) (ρ.1.2 x23) (ρ.2 x23))) q28 q12 (fun i => ⟨⟨⟨⟨PUnit.unit, q30 (q32.run (q41.run (q50.run i)))⟩, q33
                                           (q41.run (q50.run i))⟩, q42 (q50.run i)⟩, q51 i⟩) q57 q59 :); (Transfer.doneBase q50.stage _ q60 :) :); (Transfer.discharge _ _ q18 _ _ q49 q61 :) :); (Transfer.discharge _ _ q18 _ _ q40 q62 :) :);
                                           (Transfer.discharge _ _ (FintObj A) _ _ (@Transfer.Prog.rep_readType q29 _ _ _ _ (@Transfer.Prog.models_push q29 (PUnit.{1}) _ q4 _ A _ q30 (@Transfer.Prog.models_empty q29) q31)) q63 :) :);
                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q29 (Type 1) Type) q65 :)
                                         have q68 := Transfer.doneClose _ _ q67
                                         let q69 := @Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × (ι → Matrix ρ.1.2 ρ.1.2 D.K)) × (ι → Matrix ρ.1.1.2 ρ.1.1.2 D.K)) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.1.2 D.K)
                                           (fun (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × (ι → Matrix ρ.1.2 ρ.1.2 D.K)) × (ι → Matrix ρ.1.1.2 ρ.1.1.2 D.K)) => @Finset.sum ι (Matrix ρ.1.1.1.2 ρ.1.1.1.2 D.K) _ t (fun
                                           (x25 : ι) => @HMul.hMul (Matrix ρ.1.1.1.2 ρ.1.1.1.2 D.K) (Matrix ρ.1.1.1.2 ρ.1.1.1.2 D.K) (Matrix ρ.1.1.1.2 ρ.1.1.1.2 D.K)
                                           (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.1.2 D.K ρ.1.1.2 _ _) (ρ.1.2 x25) (ρ.2 x25))) q28 q12 q68
                                         have q70 := @HMatrix.instAddEl._proof_1 A A D.K Field.toSemifield.toDivisionSemiring.toAddCommSemigroup.toAddCommMagma.toAdd (ieval C (std i) * ieval B (std i)) q69
                                         have q71 := @HMatrix.mul._proof_1 A A A D.K Field.toSemifield.toDivisionSemiring.toSemiring qi1 (ieval C (std i)) (ieval B (std i))
                                         have q125 := fun (q87 : ShelfModel.Stage) => have q123 := (fun (q88 : ShelfModel.Sample → Type) (q89 : Rep q87 A q88) => have q121 := (fun (q90 : Reidx q87) (q91 : (i : ShelfModel.Sample) → Fintype
                                           (q88 (q90.run i))) (q92 : Rep q90.stage (I := FintObj A) (α := fun (i : ShelfModel.Sample) => Fintype (q88 (q90.run i))) idxFin q91) => have q93 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
                                           (fixed ι) _ (fun i => ι) (@Transfer.Prog.models_empty q90.stage) (@Transfer.tr_std q90.stage Type ι) :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q88 (q90.run i))
                                           (@Transfer.Prog.models_empty q90.stage) (Rep.reidx q89 q90) :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q88 (q90.run i)) q94 (Rep.reidx q89 q90) :);
                                           have q96 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 D.K) _ _ q95 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q12 _ (fun i => Matrix (q88 (q90.run i)) (q88
                                           (q90.run i)) D.K) q93 q96 :); have q98 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q97 :); have q120 := (fun (q99 : Reidx q90.stage) (q100 : (i : ShelfModel.Sample) → ι → Matrix
                                           (q88 (q90.run (q99.run i))) (q88 (q90.run (q99.run i))) D.K) (q101 : Rep q99.stage C q100) => have q102 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ι) _ (fun i => ι)
                                           (@Transfer.Prog.models_empty q99.stage) (@Transfer.tr_std q99.stage Type ι) :); have q103 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q88 (q90.run (q99.run i)))
                                           (@Transfer.Prog.models_empty q99.stage) (Rep.reidx (Rep.reidx q89 q90) q99) :); have q104 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q88 (q90.run (q99.run i))) q103
                                           (Rep.reidx (Rep.reidx q89 q90) q99) :); have q105 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 D.K) _ _ q104 :); have q106 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q12 _
                                           (fun i => Matrix (q88 (q90.run (q99.run i))) (q88 (q90.run (q99.run i))) D.K) q102 q105 :); have q107 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q106 :); have q119 := (fun
                                           (q108 : Reidx q99.stage) (q109 : (i : ShelfModel.Sample) → ι → Matrix (q88 (q90.run (q99.run (q108.run i)))) (q88 (q90.run (q99.run (q108.run i)))) D.K) (q110 : Rep q108.stage B q109) =>
                                           have q111 := (Rep.reidx (Rep.reidx (Rep.reidx q89 q90) q99) q108 :); have q112 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q88 (q90.run (q99.run (q108.run i))))
                                           (@Transfer.Prog.models_empty q108.stage) q111 :); have q113 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2) (FintObj A) _ idxFin _ (fun i => q91 (q99.run (q108.run i))) q112 (Rep.reidx
                                           (Rep.reidx q92 q99) q108) :); have q114 := (Transfer.Prog.models_push _ (fun ρ => ι → Matrix ρ.1.2 ρ.1.2 D.K) q18 _ C _ (fun i => q100 (q108.run i)) q113 (Rep.reidx q101 q108) :);
                                           have q115 := (Transfer.Prog.models_push _ (fun ρ => ι → Matrix ρ.1.1.2 ρ.1.1.2 D.K) q18 _ B _ q109 q114 q110 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q88
                                           (q90.run (q99.run (q108.run i)))) q112 q111 :); have q117 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 D.K) _ _ q116 :); have q118 := (@Transfer.Prog.fits q108.stage
                                           ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × (ι → Matrix ρ.1.2 ρ.1.2 D.K)) × (ι → Matrix ρ.1.1.2 ρ.1.1.2 D.K)) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.1.2 D.K) (fun
                                           (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × (ι → Matrix ρ.1.2 ρ.1.2 D.K)) × (ι → Matrix ρ.1.1.2 ρ.1.1.2 D.K)) => @Finset.sum ι (Matrix ρ.1.1.1.2 ρ.1.1.1.2 D.K) _ (insert i t) (fun
                                           (x28 : ι) => @HMul.hMul (Matrix ρ.1.1.1.2 ρ.1.1.1.2 D.K) (Matrix ρ.1.1.1.2 ρ.1.1.1.2 D.K) (Matrix ρ.1.1.1.2 ρ.1.1.1.2 D.K)
                                           (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.1.2 D.K ρ.1.1.2 _ _) (ρ.1.2 x28) (ρ.2 x28))) q28 q12 (fun i => ⟨⟨⟨⟨PUnit.unit, q88 (q90.run (q99.run (q108.run i)))⟩, q91
                                           (q99.run (q108.run i))⟩, q100 (q108.run i)⟩, q109 i⟩) q115 q117 :); (Transfer.doneBase q108.stage _ q118 :) :); (Transfer.discharge _ _ q18 _ _ q107 q119 :) :);
                                           (Transfer.discharge _ _ q18 _ _ q98 q120 :) :); (Transfer.discharge _ _ (FintObj A) _ _ (@Transfer.Prog.rep_readType q87 _ _ _ _ (@Transfer.Prog.models_push q87 (PUnit.{1}) _ q4 _ A _ q88
                                           (@Transfer.Prog.models_empty q87) q89)) q121 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q87 (Type 1) Type) q123 :)
                                         have q138 := fun (q1 : ShelfModel.Stage) => have q136 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q134 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Fintype (q2
                                           (q5.run i))) (q7 : Rep q5.stage (I := FintObj A) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q5.run i))) idxFin q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ι) _
                                           (fun i => ι) (@Transfer.Prog.models_empty q5.stage) (@Transfer.tr_std q5.stage Type ι) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q5.run i))
                                           (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q5.run i)) q9 (Rep.reidx q3 q5) :);
                                           have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 D.K) _ _ q10 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q12 _ (fun i => Matrix (q2 (q5.run i)) (q2
                                           (q5.run i)) D.K) q8 q11 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q133 := (fun (q15 : Reidx q5.stage) (q16 : (i : ShelfModel.Sample) → ι → Matrix (q2
                                           (q5.run (q15.run i))) (q2 (q5.run (q15.run i))) D.K) (q17 : Rep q15.stage C q16) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ι) _ (fun i => ι)
                                           (@Transfer.Prog.models_empty q15.stage) (@Transfer.tr_std q15.stage Type ι) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q5.run (q15.run i)))
                                           (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q5) q15) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q5.run (q15.run i))) q20 (Rep.reidx
                                           (Rep.reidx q3 q5) q15) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 D.K) _ _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q12 _ (fun i => Matrix
                                           (q2 (q5.run (q15.run i))) (q2 (q5.run (q15.run i))) D.K) q19 q22 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q23 :); have q132 := (fun (q25 : Reidx q15.stage)
                                           (q26 : (i : ShelfModel.Sample) → ι → Matrix (q2 (q5.run (q15.run (q25.run i)))) (q2 (q5.run (q15.run (q25.run i)))) D.K) (q27 : Rep q25.stage B q26) => have q72 := (Transfer.Prog.models_push _
                                           (fun ρ => Type) q4 _ A _ (fun i => q2 (q5.run (q15.run (q25.run i)))) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q15) q25) :);
                                           have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q5.run (q15.run (q25.run i)))) q72 (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q15) q25) :);
                                           have q74 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q5.run (q15.run (q25.run i)))) q73 (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q15) q25) :);
                                           have q75 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj A) _ idxFin _ (fun i => q6 (q15.run (q25.run i))) q74 (Rep.reidx (Rep.reidx q7 q15) q25) :);
                                           have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ι) _ (fun i => ι) (@Transfer.Prog.models_empty q25.stage) (@Transfer.tr_std q25.stage Type ι) :);
                                           have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q12 _ (fun i => Matrix (q2 (q5.run (q15.run (q25.run i)))) (q2 (q5.run (q15.run (q25.run i)))) D.K) q76
                                           (@Transfer.Prog.rep_readType _ _ _ _ _ q73) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q18 _ C _ (fun i => q16 (q25.run i)) q77 (Rep.reidx q17 q25) :);
                                           have q79 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed ι) _ (std i) _ (fun i_1 => i) q78 (@Transfer.tr_std q25.stage ι i) :); have q80 := (Transfer.Prog.rep_read _ _ _ _ _
                                           (@ieval._proof_1 (fixed ι) q12 C (std i)) _ q79 :); have q81 := (@Transfer.Prog.models_push q25.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ =>
                                           Matrix ρ.1.1.1.2 ρ.1.1.2 D.K) q12 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj A) (Transfer.Prog.push
                                           ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                           Type) q4 Transfer.Prog.empty A) A) A) idxFin) (ieval C (std i)) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q15.run (q25.run i)))⟩, q2 (q5.run (q15.run (q25.run i)))⟩, q2 (q5.run (q15.run
                                           (q25.run i)))⟩, q6 (q15.run (q25.run i))⟩) (fun i_1 => q16 (q25.run i_1) i) q75 q80 :); have q82 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ι) q12 B (std i)) _
                                           (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q18 _ B _ q26 q77 q27) (@Transfer.tr_std q25.stage ι i)) :); have q83 := (@Transfer.Prog.models_push q25.stage
                                           ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) × Matrix ρ.1.1.1.2 ρ.1.1.2 D.K) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 D.K) q12 (Transfer.Prog.push
                                           ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 D.K) q12 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ =>
                                           Fintype ρ.1.2) (FintObj A) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
                                           (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty A) A) A) idxFin) (ieval C (std i))) (ieval B (std i)) (fun i_1 => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q15.run (q25.run i_1)))⟩, q2
                                           (q5.run (q15.run (q25.run i_1)))⟩, q2 (q5.run (q15.run (q25.run i_1)))⟩, q6 (q15.run (q25.run i_1))⟩, q16 (q25.run i_1) i⟩) (fun i_1 => q26 i_1 i) q81 q82 :);
                                           have q84 := (@Transfer.Prog.models_push q25.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 D.K) q12 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
                                           (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty A) A) (ieval C (std i) * ieval B (std i)) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q15.run (q25.run i)))⟩, q2 (q5.run (q15.run
                                           (q25.run i)))⟩) (fun i_1 => q16 (q25.run i_1) i * q26 i_1 i) q73 (Transfer.Prog.rep_read _ _ _ _ _ q71 _ q83) :); have q85 := (Transfer.Prog.rep_read _ _ _ _ _ q68 _
                                           (@Transfer.Prog.models_push _ _ _ q18 _ B _ q26 (@Transfer.Prog.models_push _ _ _ q18 _ C _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q72 (Rep.reidx (Rep.reidx q7 q15) q25))
                                           (Rep.reidx q17 q25)) q27) :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 D.K) q12 _ q69 _ (fun i => ∑ i_1 ∈ t, q16 (q25.run i) i_1 * q26 i i_1) q84 q85 :);
                                           have q126 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q125) _ (@Transfer.Prog.models_push _ _ _ q18 _ B _ q26 (@Transfer.Prog.models_push _ _ _ q18 _ C _ _
                                           (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q72 (Rep.reidx (Rep.reidx q7 q15) q25)) (Rep.reidx q17 q25)) q27) :); have q127 := (Transfer.tr_eq _ _ _ _ _ _
                                           (Transfer.Prog.rep_read _ _ _ _ _ q70 _ q86) q126 :); have q130 := (fun (q128 : ShelfModel.Sample) => @q0 (q2 (q5.run (q15.run (q25.run q128)))) (q6 (q15.run (q25.run q128))) (q16 (q25.run q128))
                                           (q26 q128) :); (Transfer.doneBase q25.stage _ (Transfer.finish _ _ q127 q130) :) :); (Transfer.discharge _ _ q18 _ _ q24 q132 :) :); (Transfer.discharge _ _ q18 _ _ q14 q133 :) :);
                                           (Transfer.discharge _ _ (FintObj A) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ A _ q2 (@Transfer.Prog.models_empty q1) q3)) q134 :) :);
                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q136 :)
                                         exact Transfer.doneClose _ _ q138); rename_i qc1 _; clear A qc1 p C B x y h ih; intro A capture C B); simp [hi]
  simp_rw [← map_mul, ← map_sum, ← map_mul]
  congr 1
  rw [sumeq]
  (suffices q0 : ∀ {A : Type} (capture : Fintype A) (C B : ι → Matrix A A D.K) (x y : Matrix A A D.K), (∑ i, C i * B i) * x = y → (∑ i, C i * B i) * x = y from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2
      let q4 := GermKit.U.standard Type
      let q12 := HMatrix A A D.K
      let q18 := Arr (fixed ι) q12
      let q51 := Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × (ι → Matrix ρ.1.2 ρ.1.2 D.K)) (fun ρ => ι → Matrix ρ.1.1.2 ρ.1.1.2 D.K) q18 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) (fun ρ =>
        ι → Matrix ρ.1.2 ρ.1.2 D.K) q18 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Fintype ρ.2) (FintObj A) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty A) idxFin) C) B
      have q90 := fun (q52 : ShelfModel.Stage) => have q88 := (fun (q53 : ShelfModel.Sample → Type) (q54 : Rep q52 A q53) => have q86 := (fun (q55 : Reidx q52) (q56 : (i : ShelfModel.Sample) → Fintype (q53 (q55.run i))) (q57 : Rep q55.stage
        (I := FintObj A) (α := fun (i : ShelfModel.Sample) => Fintype (q53 (q55.run i))) idxFin q56) => have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ι) _ (fun i => ι) (@Transfer.Prog.models_empty q55.stage)
        (@Transfer.tr_std q55.stage Type ι) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q53 (q55.run i)) (@Transfer.Prog.models_empty q55.stage) (Rep.reidx q54 q55) :);
        have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q53 (q55.run i)) q59 (Rep.reidx q54 q55) :); have q61 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 D.K) _ _ q60 :);
        have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q12 _ (fun i => Matrix (q53 (q55.run i)) (q53 (q55.run i)) D.K) q58 q61 :); have q63 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q62 :); have q85 := (fun
        (q64 : Reidx q55.stage) (q65 : (i : ShelfModel.Sample) → ι → Matrix (q53 (q55.run (q64.run i))) (q53 (q55.run (q64.run i))) D.K) (q66 : Rep q64.stage C q65) => have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
        (fixed ι) _ (fun i => ι) (@Transfer.Prog.models_empty q64.stage) (@Transfer.tr_std q64.stage Type ι) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q53 (q55.run (q64.run i)))
        (@Transfer.Prog.models_empty q64.stage) (Rep.reidx (Rep.reidx q54 q55) q64) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q53 (q55.run (q64.run i))) q68 (Rep.reidx (Rep.reidx q54 q55) q64) :);
        have q70 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 D.K) _ _ q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q12 _ (fun i => Matrix (q53 (q55.run (q64.run i))) (q53 (q55.run
        (q64.run i))) D.K) q67 q70 :); have q72 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q71 :); have q84 := (fun (q73 : Reidx q64.stage) (q74 : (i : ShelfModel.Sample) → ι → Matrix (q53 (q55.run (q64.run (q73.run i))))
        (q53 (q55.run (q64.run (q73.run i)))) D.K) (q75 : Rep q73.stage B q74) => have q76 := (Rep.reidx (Rep.reidx (Rep.reidx q54 q55) q64) q73 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q53 (q55.run
        (q64.run (q73.run i)))) (@Transfer.Prog.models_empty q73.stage) q76 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2) (FintObj A) _ idxFin _ (fun i => q56 (q64.run (q73.run i))) q77 (Rep.reidx
        (Rep.reidx q57 q64) q73) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => ι → Matrix ρ.1.2 ρ.1.2 D.K) q18 _ C _ (fun i => q65 (q73.run i)) q78 (Rep.reidx q66 q73) :); have q80 := (Transfer.Prog.models_push _ (fun ρ =>
        ι → Matrix ρ.1.1.2 ρ.1.1.2 D.K) q18 _ B _ q74 q79 q75 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q53 (q55.run (q64.run (q73.run i)))) q77 q76 :); have q82 := (Transfer.Prog.rep_readType _
        (fun ρ => Matrix ρ.1.2 ρ.2 D.K) _ _ q81 :); have q83 := (@Transfer.Prog.fits q73.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × (ι → Matrix ρ.1.2 ρ.1.2 D.K)) × (ι → Matrix ρ.1.1.2 ρ.1.1.2 D.K)) (fun ρ =>
        Matrix ρ.1.1.1.2 ρ.1.1.1.2 D.K) (fun (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × (ι → Matrix ρ.1.2 ρ.1.2 D.K)) × (ι → Matrix ρ.1.1.2 ρ.1.1.2 D.K)) => @Finset.sum ι (Matrix ρ.1.1.1.2 ρ.1.1.1.2 D.K) _ Finset.univ (fun
        (i : ι) => @HMul.hMul (Matrix ρ.1.1.1.2 ρ.1.1.1.2 D.K) (Matrix ρ.1.1.1.2 ρ.1.1.1.2 D.K) (Matrix ρ.1.1.1.2 ρ.1.1.1.2 D.K) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.1.2 D.K ρ.1.1.2 _ _) (ρ.1.2 i)
        (ρ.2 i))) q51 q12 (fun i => ⟨⟨⟨⟨PUnit.unit, q53 (q55.run (q64.run (q73.run i)))⟩, q56 (q64.run (q73.run i))⟩, q65 (q73.run i)⟩, q74 i⟩) q80 q82 :); (Transfer.doneBase q73.stage _ q83 :) :);
        (Transfer.discharge _ _ q18 _ _ q72 q84 :) :); (Transfer.discharge _ _ q18 _ _ q63 q85 :) :); (Transfer.discharge _ _ (FintObj A) _ _ (@Transfer.Prog.rep_readType q52 _ _ _ _ (@Transfer.Prog.models_push q52
        (PUnit.{1}) _ q4 _ A _ q53 (@Transfer.Prog.models_empty q52) q54)) q86 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q52 (Type 1) Type) q88 :)
      have q91 := Transfer.doneClose _ _ q90
      let q92 := @Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × (ι → Matrix ρ.1.2 ρ.1.2 D.K)) × (ι → Matrix ρ.1.1.2 ρ.1.1.2 D.K)) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.1.2 D.K) (fun
        (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × (ι → Matrix ρ.1.2 ρ.1.2 D.K)) × (ι → Matrix ρ.1.1.2 ρ.1.1.2 D.K)) => @Finset.sum ι (Matrix ρ.1.1.1.2 ρ.1.1.1.2 D.K) _ Finset.univ (fun (i : ι) => @HMul.hMul
        (Matrix ρ.1.1.1.2 ρ.1.1.1.2 D.K) (Matrix ρ.1.1.1.2 ρ.1.1.1.2 D.K) (Matrix ρ.1.1.1.2 ρ.1.1.1.2 D.K) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.1.2 D.K ρ.1.1.2 _ _) (ρ.1.2 i) (ρ.2 i))) q51 q12 q91
      have q93 := @HMatrix.mul._proof_1 A A A D.K Field.toSemifield.toDivisionSemiring.toSemiring qi1 q92 x
      have q117 := fun (q1 : ShelfModel.Stage) => have q115 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q113 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Fintype (q2 (q5.run i))) (q7 : Rep q5.stage
        (I := FintObj A) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q5.run i))) idxFin q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ι) _ (fun i => ι) (@Transfer.Prog.models_empty q5.stage)
        (@Transfer.tr_std q5.stage Type ι) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q10 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ A _ (fun i => q2 (q5.run i)) q9 (Rep.reidx q3 q5) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 D.K) _ _ q10 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q12 _
        (fun i => Matrix (q2 (q5.run i)) (q2 (q5.run i)) D.K) q8 q11 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q112 := (fun (q15 : Reidx q5.stage) (q16 : (i : ShelfModel.Sample) → ι → Matrix (q2
        (q5.run (q15.run i))) (q2 (q5.run (q15.run i))) D.K) (q17 : Rep q15.stage C q16) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ι) _ (fun i => ι) (@Transfer.Prog.models_empty q15.stage)
        (@Transfer.tr_std q15.stage Type ι) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q5.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q5) q15) :);
        have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q5.run (q15.run i))) q20 (Rep.reidx (Rep.reidx q3 q5) q15) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 D.K) _ _ q21 :);
        have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q12 _ (fun i => Matrix (q2 (q5.run (q15.run i))) (q2 (q5.run (q15.run i))) D.K) q19 q22 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q23 :);
        have q111 := (fun (q25 : Reidx q15.stage) (q26 : (i : ShelfModel.Sample) → ι → Matrix (q2 (q5.run (q15.run (q25.run i)))) (q2 (q5.run (q15.run (q25.run i)))) D.K) (q27 : Rep q25.stage B q26) =>
        have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q5.run (q15.run (q25.run i)))) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q15) q25) :);
        have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q5.run (q15.run (q25.run i)))) q28 (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q15) q25) :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Matrix ρ.1.2 ρ.2 D.K) _ _ q29 :); have q110 := (fun (q31 : Reidx q25.stage) (q32 : (i : ShelfModel.Sample) → Matrix (q2 (q5.run (q15.run (q25.run (q31.run i))))) (q2 (q5.run (q15.run (q25.run (q31.run i))))) D.K)
        (q33 : Rep q31.stage x q32) => have q34 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q15) q25) q31 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q5.run (q15.run (q25.run (q31.run i)))))
        (@Transfer.Prog.models_empty q31.stage) q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q5.run (q15.run (q25.run (q31.run i))))) q35 q34 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Matrix ρ.1.2 ρ.2 D.K) _ _ q36 :); have q109 := (fun (q38 : Reidx q31.stage) (q39 : (i : ShelfModel.Sample) → Matrix (q2 (q5.run (q15.run (q25.run (q31.run (q38.run i)))))) (q2 (q5.run (q15.run (q25.run (q31.run (q38.run i)))))) D.K)
        (q40 : Rep q38.stage y q39) => have q41 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q6 q7 q15) q25) q31) q38 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2
        (q5.run (q15.run (q25.run (q31.run (q38.run i)))))) (@Transfer.Prog.models_empty q38.stage) (@Rep.reidx _ q4 _ A _ q34 q38) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2) (FintObj A) _ idxFin _ (fun i => q6
        (q15.run (q25.run (q31.run (q38.run i))))) q42 q41 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ι → Matrix ρ.1.2 ρ.1.2 D.K) q18 _ C _ (fun i => q16 (q25.run (q31.run (q38.run i)))) q43 (@Rep.reidx _ q18 _ C _
        (@Rep.reidx _ q18 _ C _ (@Rep.reidx _ q18 _ C q16 q17 q25) q31) q38) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ι → Matrix ρ.1.1.2 ρ.1.1.2 D.K) q18 _ B _ (fun i => q26 (q31.run (q38.run i))) q44 (@Rep.reidx _ q18 _ B _
        (@Rep.reidx _ q18 _ B q26 q27 q31) q38) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.1.2 D.K) q12 _ x _ (fun i => q32 (q38.run i)) q45 (@Rep.reidx _ q12 _ x q32 q33 q38) :);
        have q47 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.1.2 ρ.1.1.1.1.2 D.K) q12 _ y _ q39 q46 q40 :); have q48 := (Transfer.Prog.tr_readProp _ (fun
        (ρ : (ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × (ι → Matrix ρ.1.2 ρ.1.2 D.K)) × (ι → Matrix ρ.1.1.2 ρ.1.1.2 D.K)) × Matrix ρ.1.1.1.2 ρ.1.1.1.2 D.K) × Matrix ρ.1.1.1.1.2 ρ.1.1.1.1.2 D.K) => @Eq
        (Matrix ρ.1.1.1.1.1.2 ρ.1.1.1.1.1.2 D.K) (@HMul.hMul (Matrix ρ.1.1.1.1.1.2 ρ.1.1.1.1.1.2 D.K) (Matrix ρ.1.1.1.1.1.2 ρ.1.1.1.1.1.2 D.K) (Matrix ρ.1.1.1.1.1.2 ρ.1.1.1.1.1.2 D.K)
        (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid ρ.1.1.1.1.1.2 ρ.1.1.1.1.1.2 ρ.1.1.1.1.1.2 D.K ρ.1.1.1.1.2 _ _) (@Finset.sum ι (Matrix ρ.1.1.1.1.1.2 ρ.1.1.1.1.1.2 D.K) _ Finset.univ (fun (i : ι) => @HMul.hMul
        (Matrix ρ.1.1.1.1.1.2 ρ.1.1.1.1.1.2 D.K) (Matrix ρ.1.1.1.1.1.2 ρ.1.1.1.1.1.2 D.K) (Matrix ρ.1.1.1.1.1.2 ρ.1.1.1.1.1.2 D.K) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid ρ.1.1.1.1.1.2 ρ.1.1.1.1.1.2 ρ.1.1.1.1.1.2 D.K ρ.1.1.1.1.2 _ _)
        (ρ.1.1.1.2 i) (ρ.1.1.2 i))) ρ.1.2) ρ.2) _ _ q47 :); have q108 := (fun (q49 : Reidx q38.stage) (q50 : ∀ (i : ShelfModel.Sample), (∑ i_1, q16 (q25.run (q31.run (q38.run (q49.run i)))) i_1 * q26 (q31.run (q38.run
        (q49.run i))) i_1) * q32 (q38.run (q49.run i)) = q39 (q49.run i)) => have q94 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q5.run (q15.run (q25.run (q31.run (q38.run (q49.run i)))))))
        (@Transfer.Prog.models_empty q49.stage) (@Rep.reidx _ q4 _ A _ (@Rep.reidx _ q4 _ A _ q34 q38) q49) :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q5.run (q15.run (q25.run (q31.run (q38.run
        (q49.run i))))))) q94 (Rep.reidx (@Rep.reidx _ q4 _ A _ q34 q38) q49) :); have q96 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q5.run (q15.run (q25.run (q31.run (q38.run (q49.run i))))))) q95 (Rep.reidx
        (@Rep.reidx _ q4 _ A _ q34 q38) q49) :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj A) _ idxFin _ (fun i => q6 (q15.run (q25.run (q31.run (q38.run (q49.run i)))))) q96
        (@Rep.reidx _ _ _ _ _ q41 q49) :); have q98 := (Rep.reidx (@Rep.reidx _ q18 _ C _ (@Rep.reidx _ q18 _ C _ (@Rep.reidx _ q18 _ C q16 q17 q25) q31) q38) q49 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2)
        (FintObj A) _ idxFin _ (fun i => q6 (q15.run (q25.run (q31.run (q38.run (q49.run i)))))) q94 (@Rep.reidx _ _ _ _ _ q41 q49) :); have q100 := (Transfer.Prog.models_push _ (fun ρ => ι → Matrix ρ.1.2 ρ.1.2 D.K) q18 _ C _ (fun i => q16
        (q25.run (q31.run (q38.run (q49.run i))))) q99 q98 :); have q101 := (Transfer.Prog.models_push _ (fun ρ => ι → Matrix ρ.1.1.2 ρ.1.1.2 D.K) q18 _ B _ (fun i => q26 (q31.run (q38.run (q49.run i)))) q100 (@Rep.reidx _ q18 _ B _
        (@Rep.reidx _ q18 _ B _ (@Rep.reidx _ q18 _ B q26 q27 q31) q38) q49) :); have q102 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 D.K) q12 _ q92 _ (fun i => ∑ i_1, q16 (q25.run (q31.run (q38.run
        (q49.run i)))) i_1 * q26 (q31.run (q38.run (q49.run i))) i_1) q97 (Transfer.Prog.rep_read _ _ _ _ _ q91 _ q101) :); have q103 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 D.K) q12 _ x _ (fun i => q32 (q38.run
        (q49.run i))) q102 (@Rep.reidx _ q12 _ x _ (@Rep.reidx _ q12 _ x q32 q33 q38) q49) :); have q104 := (Transfer.tr_eq _ _ (q92 * x) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q93 _ q103) (@Rep.reidx _ q12 _ y q39 q40 q49) :);
        have q106 := (fun (q105 : ShelfModel.Sample) => q0 _ _ _ _ _ (q50 q105) :); (Transfer.doneBase q49.stage _ (Transfer.finish _ _ q104 q106) :) :); (Transfer.dischargeProof _ _ _ h _ q48 q108 :) :);
        (Transfer.discharge _ _ q12 _ _ q37 q109 :) :); (Transfer.discharge _ _ q12 _ _ q30 q110 :) :); (Transfer.discharge _ _ q18 _ _ q24 q111 :) :); (Transfer.discharge _ _ q18 _ _ q14 q112 :) :); (Transfer.discharge _ _ (FintObj A) _ _
        (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ A _ q2 (@Transfer.Prog.models_empty q1) q3)) q113 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q115 :)
      exact Transfer.doneClose _ _ q117); rename_i qc1 _; clear A qc1 p C B x y h sumeq; intro A capture C B x y h); exact h

open EC

variable {u : ParamV} {M : Type} {D : ActDataV u} {s : ℝ}
    (W : WorkshopV D s) (F : Raw.Factory D.arena)
    (l : LayoutV u M) (S : SwitchV D.arena M) (i : u.Index)

private def gaugeMat (σ : D.script.Br) (r : ℕ) :
    HMatrix (ProbeV u D.n s) (ProbeV u D.n s) D.K :=
  Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => Matrix (Fin (upDy (Nat.cast (delta% ρ.2) * (s * ParamV.L u ^ 2)))) (Fin (upDy (Nat.cast (delta% ρ.2) * (s * ParamV.L u ^ 2)))) ↥D.K) (fun ρ => Gauge.rows (ArenaV.h D.arena σ) (upDy
    (Nat.cast (delta% ρ.2) * (s * ParamV.L u ^ 2))) r) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (delta% D.toSpectator.2)) (HMatrix (ProbeV u D.n s) (ProbeV u D.n s) ↥D.K) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q4 := D.n
       let q10 := ProbeV u q4 s
       have q14 := @ActDataV.nf u D
       have q15 := @ActDataV.gal u D
       have q19 := fun (q1 : ShelfModel.Stage) => have q17 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ q2 (@Transfer.Prog.models_empty q1) q3 :);
         have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (s * ParamV.L u ^ 2 :)) _ q6 :);
         have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ParamV.k u q4 s) _ (fun i => upDy (Nat.cast (q2 i) * (s * ParamV.L u ^ 2)) :) (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.rep_readType _
         (fun ρ => Fin ρ.2) _ _ q8 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q10 _ (fun i => Fin (upDy (Nat.cast (q2 i) * (s * ParamV.L u ^ 2))) :) (@Transfer.Prog.models_empty q1) q9 :);
         have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q10 _ (fun i => Fin (upDy (Nat.cast (q2 i) * (s * ParamV.L u ^ 2))) :) q11 q9 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ =>
         Matrix ρ.1.2 ρ.2 ↥D.K) _ _ q12 :); have q16 := (Transfer.Prog.fits _ ((fun ρ => Matrix (Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) (Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ↥D.K : ((_ : PUnit.{1}) × ℕ → Type)) :)
         ((fun ρ => Gauge.rows (ArenaV.h D.arena σ) (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2))) r : ((ρ : (_ : PUnit.{1}) × ℕ) → Matrix (Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) (Fin (upDy
         (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ↥D.K :)) :) _ (HMatrix q10 q10 ↥D.K) _ q5 q13 :); (Transfer.doneBase q1 _ q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q17 :)
       exact Transfer.doneClose _ _ q19))

private lemma gauge_mount (σ : D.script.Br) (r : ℕ) :
    W.gauge.G r σ = mount D.script W.probe (gaugeMat σ r) := by
  rw [mount_apply]
  change Op.inflate W.probe (Gauge.Gmat _ (std (D.arena.h σ)) (std r)) = _
  rw [Gauge.Gmat]
  congr 2
  (suffices q0 : ∀ (capture : ℕ), Gauge.rows (ArenaV.h D.arena σ) (upDy (Nat.cast capture * (s * ParamV.L u ^ 2))) r = Gauge.rows (ArenaV.h D.arena σ) (upDy (Nat.cast capture * (s * ParamV.L u ^ 2))) r from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := D.n
      have q5 := @ActDataV.nf u D
      have q6 := @ActDataV.gal u D
      have q7 := @Gauge.Gmat._proof_1 ↥D.K (IntermediateField.toField D.K) (ParamV.k u q4 s) (std (ArenaV.h D.arena σ)) (std r)
      let q21 := ProbeV u q4 s
      have q28 := fun (q13 : ShelfModel.Stage) => have q26 := (fun (q14 : ShelfModel.Sample → ℕ) (q15 : Rep q13 q4 q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ q14 (@Transfer.Prog.models_empty q13) q15 :);
        have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q14 (@Transfer.Prog.models_empty q13) q15 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (s * ParamV.L u ^ 2)) _ q17 :);
        have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ParamV.k u q4 s) _ (fun i => upDy (Nat.cast (q14 i) * (s * ParamV.L u ^ 2))) (@Transfer.Prog.models_empty q13) q18 :); have q20 := (Transfer.Prog.rep_readType _
        (fun ρ => Fin ρ.2) _ _ q19 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q21 _ (fun i => Fin (upDy (Nat.cast (q14 i) * (s * ParamV.L u ^ 2)))) (@Transfer.Prog.models_empty q13) q20 :);
        have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q21 _ (fun i => Fin (upDy (Nat.cast (q14 i) * (s * ParamV.L u ^ 2)))) q22 q20 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Matrix ρ.1.2 ρ.2 ↥D.K) _ _ q23 :); have q25 := (@Transfer.Prog.fits q13 ((_ : PUnit.{1}) × ℕ) (fun ρ => Matrix (Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) (Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ↥D.K) (fun ρ =>
        Gauge.rows (ArenaV.h D.arena σ) (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2))) r) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q4) (HMatrix q21 q21 ↥D.K) (fun i => ⟨PUnit.unit, q14 i⟩) q16 q24 :);
        (Transfer.doneBase q13 _ q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13 Type ℕ) q26 :)
      have q36 := fun (q1 : ShelfModel.Stage) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ↥D.K) (fixed ↥D.K) _ (std (ArenaV.h D.arena σ)) _ (fun i => ArenaV.h D.arena σ) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ↥D.K
        (ArenaV.h D.arena σ)) :); have q34 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (s * ParamV.L u ^ 2)) _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ParamV.k u q4 s) _ (fun i => upDy (Nat.cast
        (q2 i) * (s * ParamV.L u ^ 2))) q8 q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (std r) _ (fun i => r) q11 (@Transfer.tr_std q1 ℕ r) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ D.n _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q28) _ q29 :); have q31 := (Transfer.tr_eq _ _ _ (gaugeMat σ r) _ _
        (Transfer.Prog.rep_read _ _ _ _ _ q7 _ q12) q30 :); have q33 := (Transfer.finish _ _ q31 (fun (q32 : ShelfModel.Sample) => q0 (q2 q32)) :); (Transfer.doneBase q1 _ q33 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q34 :)
      exact Transfer.doneClose _ _ q36); intro capture); rfl

private def bands (σ : D.script.Br) :
    fixed (Gauge.Band D.script) ⟶ᵢ HMatrix (WheelIdx D s i) (WheelIdx D s i) D.K :=
  Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => Gauge.Band (ActDataV.script D) → Matrix ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (delta% ρ.2) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast
    (delta% ρ.2) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (delta% ρ.2) * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (delta% ρ.2) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast
    (delta% ρ.2) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (delta% ρ.2) * (s * ParamV.L u ^ 2)))) ↥D.K) (fun ρ r => DFunLike.coe separate fun x => Gauge.rows (ArenaV.h D.arena σ) (upDy (Nat.cast
    (delta% ρ.2) * (s * ParamV.L u ^ 2))) r.val) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (delta% D.toSpectator.2)) (Arr (fixed (Gauge.Band (ActDataV.script D))) (HMatrix (WheelIdx D s i)
    (WheelIdx D s i) ↥D.K)) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q4 := D.n
       let q7 := GermKit.U.standard Type
       let q11 := ParamV.j u q4 s i
       have q12 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow (u.dim + 1) q11
       let q16 := q11 ^ (u.dim + 1)
       let q30 := WheelIdx D s i
       let q34 := HMatrix q30 q30 ↥D.K
       have q37 := ParamV.instNeZeroNatLvl u i
       have q38 := @ActDataV.nf u D
       have q39 := @ActDataV.gal u D
       have q40 := Gauge.Band._proof_1 (ActDataV.script D)
       have q44 := fun (q1 : ShelfModel.Stage) => have q6 := (@Transfer.tr_std q1 Type (Gauge.Band (ActDataV.script D)) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (fixed (Gauge.Band (ActDataV.script D))) _ (fun i =>
         Gauge.Band (ActDataV.script D)) (@Transfer.Prog.models_empty q1) q6 :); have q9 := (@Transfer.tr_std q1 Type (ParamV.Grid u (ParamV.lvl u i)) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (fixed (ParamV.Grid u
         (ParamV.lvl u i))) _ (fun i_1 => ParamV.Grid u (ParamV.lvl u i)) (@Transfer.Prog.models_empty q1) q9 :); have q42 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
         (fixed ℕ) _ D.n _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _
         (dyLen._proof_1 q4 (ParamV.jScale u s i)) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q11 _ (fun i_1 => upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i)) (@Transfer.Prog.models_empty q1) q14 :);
         have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q16 _ (fun i_1 => upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q12 _ q15) :);
         have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (HFin q16) _ (fun i_1 => Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) :)
         (@Transfer.Prog.models_empty q1) q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (HFin q11) _ (fun i_1 => Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i))) q19
         (@Transfer.Prog.rep_readType q1 _ _ _ _ q15) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (HPadV u.dim q11) _ (fun i_1 => Fin (upDy
         (Nat.cast (q2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i)) :) q10 q21 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q22 :);
         have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (StationV u q4 s i) _ (fun i_1 => ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast
         (q2 i_1) * ParamV.jScale u s i)) :) (@Transfer.Prog.models_empty q1) q23 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (s * ParamV.L u ^ 2 :)) _ q13 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
         (fixed ℕ) _ (ParamV.k u q4 s) _ (fun i => upDy (Nat.cast (q2 i) * (s * ParamV.L u ^ 2)) :) (@Transfer.Prog.models_empty q1) q25 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q26 :);
         have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (ProbeV u q4 s) _ (fun i => Fin (upDy (Nat.cast (q2 i) * (s * ParamV.L u ^ 2))) :) q24 q27 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ =>
         ρ.1.2 × ρ.2) _ _ q28 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q30 _ (fun i_1 => (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast
         (q2 i_1) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 i_1) * (s * ParamV.L u ^ 2))) :) (@Transfer.Prog.models_empty q1) q29 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q30 _ (fun i_1 => (ParamV.Grid u
         (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 i_1) * (s * ParamV.L u ^ 2))) :) q31 q29 :);
         have q33 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ↥D.K) _ _ q32 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q34 _ (fun i_1 => Matrix ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast
         (q2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 i_1) * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast
         (q2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 i_1) * (s * ParamV.L u ^ 2)))) ↥D.K :) q8 q33 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ =>
         ρ.1.2 → ρ.2) _ _ q35 :); have q41 := (Transfer.Prog.fits _ ((fun ρ => Gauge.Band (ActDataV.script D) → Matrix ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy
         (Nat.cast ρ.2 * ParamV.jScale u s i))) × Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy
         (Nat.cast ρ.2 * ParamV.jScale u s i))) × Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ↥D.K : ((_ : PUnit.{1}) × ℕ → Type)) :) ((fun ρ r => DFunLike.coe separate fun x => Gauge.rows (ArenaV.h D.arena σ) (upDy
         (Nat.cast ρ.2 * (s * ParamV.L u ^ 2))) r.val : ((ρ : (_ : PUnit.{1}) × ℕ) → Gauge.Band (ActDataV.script D) → Matrix ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy
         (Nat.cast ρ.2 * ParamV.jScale u s i))) × Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy
         (Nat.cast ρ.2 * ParamV.jScale u s i))) × Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ↥D.K :)) :) _ (Arr (fixed (Gauge.Band (ActDataV.script D))) q34) _ q5 q36 :); (Transfer.doneBase q1 _ q41 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q42 :)
       exact Transfer.doneClose _ _ q44))

private lemma gauge_bands (σ : D.script.Br) (r : Gauge.Band D.script) :
    W.gauge.G r.val σ = mount D.script (W.both i) (bands i σ (std r)) := by
  rw [gauge_mount, W.probe_both i]
  congr 1
  (suffices q0 : ∀ (capture : ℕ), Port.infM Port.snd (Gauge.rows (ArenaV.h D.arena σ) (upDy (Nat.cast capture * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2)))) r.val) = (fun (r : Gauge.Band (ActDataV.script D)) => DFunLike.coe separate fun
     (x : CoordV u (ParamV.lvl u i) (upDy (Nat.cast capture * ParamV.jScale u s i))) => Gauge.rows (ArenaV.h D.arena σ) (upDy (Nat.cast capture * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2)))) r.val) r from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := D.n
      let q5 := StationV u q4 s i
      let q6 := ProbeV u q4 s
      let q7 := ProdObj q5 q6
      let q8 := ActDataV.script D
      have q9 := @IntermediateField.instSubfieldClass ℚ ℂ Rat.instField Complex.instField DivisionRing.toRatAlgebra
      have q10 := @SubringClass.toSubsemiringClass _ _ _ _ (@SubfieldClass.toSubringClass _ _ _ _ q9)
      have q11 := @SubsemiringClass.toAddSubmonoidClass _ _ _ _ q10
      have q12 := @AddSubmonoidClass.toZeroMemClass _ _ _ _ q11
      have q13 := Gauge.Band._proof_1 q8
      have q14 := @hpInflate._proof_1 q7 q6 q8.K (ZeroMemClass.zero D.K) hpSnd (gaugeMat σ r.val)
      let q16 := GermKit.U.standard Type
      let q18 := ParamV.j u q4 s i
      have q19 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow (u.dim + 1) q18
      let q23 := q18 ^ (u.dim + 1)
      let q26 := HFin q23
      let q30 := HPadV u.dim q18
      let q42 := HP q7 q6
      let q43 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q16 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q16 Transfer.Prog.empty q7) q6
      have q56 := @ActDataV.nf u D
      have q57 := @ActDataV.gal u D
      let q58 := Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q4
      have q62 := fun (q45 : ShelfModel.Stage) => have q60 := (fun (q46 : ShelfModel.Sample → ℕ) (q47 : Rep q45 q4 q46) => have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ q46 (@Transfer.Prog.models_empty q45) q47 :);
        have q49 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q46 (@Transfer.Prog.models_empty q45) q47 :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (s * ParamV.L u ^ 2)) _ q49 :);
        have q51 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ParamV.k u q4 s) _ (fun i => upDy (Nat.cast (q46 i) * (s * ParamV.L u ^ 2))) (@Transfer.Prog.models_empty q45) q50 :); have q52 := (Transfer.Prog.rep_readType _
        (fun ρ => Fin ρ.2) _ _ q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ q6 _ (fun i => Fin (upDy (Nat.cast (q46 i) * (s * ParamV.L u ^ 2)))) (@Transfer.Prog.models_empty q45) q52 :);
        have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ q6 _ (fun i => Fin (upDy (Nat.cast (q46 i) * (s * ParamV.L u ^ 2)))) q53 q52 :); have q55 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ↥D.K) _ _ q54 :);
        have q59 := (@Transfer.Prog.fits q45 ((_ : PUnit.{1}) × ℕ) (fun ρ => Matrix (Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) (Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ↥D.K) (fun ρ => Gauge.rows (ArenaV.h D.arena σ) (upDy
        (Nat.cast ρ.2 * (s * ParamV.L u ^ 2))) r.val) q58 (HMatrix q6 q6 ↥D.K) (fun i => ⟨PUnit.unit, q46 i⟩) q48 q55 :); (Transfer.doneBase q45 _ q59 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q45 Type ℕ) q60 :)
      let q66 := fixed (Gauge.Band q8)
      let q67 := WheelIdx D s i
      let q68 := HMatrix q67 q67 ↥D.K
      have q101 := ParamV.instNeZeroNatLvl u i
      let q102 := Arr q66 q68
      have q106 := fun (q74 : ShelfModel.Stage) => have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ q66 _ (fun i => Gauge.Band q8) (@Transfer.Prog.models_empty q74) (@Transfer.tr_std q74 Type (Gauge.Band q8)) :);
        have q79 := (@Transfer.tr_std q74 Type (ParamV.Grid u (ParamV.lvl u i)) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ (fixed (ParamV.Grid u (ParamV.lvl u i))) _ (fun i_1 => ParamV.Grid u (ParamV.lvl u i))
        (@Transfer.Prog.models_empty q74) q79 :); have q104 := (fun (q75 : ShelfModel.Sample → ℕ) (q76 : Rep q74 q4 q75) => have q77 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ q75
        (@Transfer.Prog.models_empty q74) q76 :); have q81 := (Transfer.Prog.rep_read _ _ _ _ _ q19 _ (@Transfer.Prog.models_push q74 (PUnit.{1}) _ _ _ q18 _ _ (@Transfer.Prog.models_empty q74) (@Transfer.Prog.rep_read q74 _ _ _ _ _
        (dyLen._proof_1 q4 (ParamV.jScale u s i)) _ (@Transfer.Prog.models_push q74 (PUnit.{1}) _ _ _ q4 _ q75 (@Transfer.Prog.models_empty q74) q76))) :); have q82 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q23 _ (fun i_1 =>
        upDy (Nat.cast (q75 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) (@Transfer.Prog.models_empty q74) q81 :); have q83 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q82 :); have q84 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q16 _ q26 _ (fun i_1 => Fin (upDy (Nat.cast (q75 i_1) * ParamV.jScale u s i) ^ (u.dim + 1))) (@Transfer.Prog.models_empty q74) q83 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q75
        (@Transfer.Prog.models_empty q74) q76 :); have q86 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (ParamV.jScale u s i)) _ q85 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q18 _ (fun i_1 => upDy
        (Nat.cast (q75 i_1) * ParamV.jScale u s i)) (@Transfer.Prog.models_empty q74) q86 :); have q88 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q87 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _
        (HFin q18) _ (fun i_1 => Fin (upDy (Nat.cast (q75 i_1) * ParamV.jScale u s i))) q84 q88 :); have q90 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q16 _ q30 _ (fun i_1 => Fin (upDy (Nat.cast (q75 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q75 i_1) * ParamV.jScale u s i))) q80 q90 :); have q92 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q91 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ q5 _ (fun i_1 => ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q75 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast
        (q75 i_1) * ParamV.jScale u s i))) (@Transfer.Prog.models_empty q74) q92 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ q6 _ (fun i => Fin (upDy (Nat.cast (q75 i) * (s * ParamV.L u ^ 2)))) q93
        (@Transfer.Prog.rep_readType q74 _ _ _ _ (@Transfer.Prog.models_push q74 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q74) (@Transfer.Prog.rep_read q74 _ _ _ _ _ (dyLen._proof_1 q4 (s * ParamV.L u ^ 2)) _ q85))) :);
        have q95 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q94 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ q67 _ (fun i_1 => (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast
        (q75 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q75 i_1) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q75 i_1) * (s * ParamV.L u ^ 2)))) (@Transfer.Prog.models_empty q74) q95 :);
        have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ q67 _ (fun i_1 => (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q75 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast
        (q75 i_1) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q75 i_1) * (s * ParamV.L u ^ 2)))) q96 q95 :); have q98 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ↥D.K) _ _ q97 :); have q99 := (Transfer.Prog.models_push _
        (fun ρ => Type) q16 _ q68 _ (fun i_1 => Matrix ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q75 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q75 i_1) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast
        (q75 i_1) * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q75 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q75 i_1) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast
        (q75 i_1) * (s * ParamV.L u ^ 2)))) ↥D.K) q78 q98 :); have q100 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q99 :); have q103 := (@Transfer.Prog.fits q74 ((_ : PUnit.{1}) × ℕ) (fun ρ => Gauge.Band q8 → Matrix
        ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s i))) × Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u
        (ParamV.lvl u i) × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s i))) × Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ↥D.K) (fun ρ r => DFunLike.coe separate fun x =>
        Gauge.rows (ArenaV.h D.arena σ) (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2))) r.val) q58 q102 (fun i => ⟨PUnit.unit, q75 i⟩) q77 q100 :); (Transfer.doneBase q74 _ q103 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q74 Type ℕ) q104 :)
      have q116 := fun (q1 : ShelfModel.Stage) => have q15 := (@Transfer.tr_std q1 Type (ParamV.Grid u (ParamV.lvl u i)) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ (fixed (ParamV.Grid u (ParamV.lvl u i))) _
        (fun i_1 => ParamV.Grid u (ParamV.lvl u i)) (@Transfer.Prog.models_empty q1) q15 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ q66 _ (fun i => Gauge.Band q8) (@Transfer.Prog.models_empty q1)
        (@Transfer.tr_std q1 Type (Gauge.Band q8)) :); have q114 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (ParamV.jScale u s i)) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q18 _ (fun i_1 => upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i))
        (@Transfer.Prog.models_empty q1) q21 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q23 _ (fun i_1 => upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) (@Transfer.Prog.models_empty q1)
        (Transfer.Prog.rep_read _ _ _ _ _ q19 _ q22) :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q24 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ q26 _ (fun i_1 => Fin (upDy (Nat.cast
        (q2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1))) (@Transfer.Prog.models_empty q1) q25 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ (HFin q18) _ (fun i_1 => Fin (upDy (Nat.cast
        (q2 i_1) * ParamV.jScale u s i))) q27 (@Transfer.Prog.rep_readType q1 _ _ _ _ q22) :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q28 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ q30 _
        (fun i_1 => Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i))) q17 q29 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q31 :);
        have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ q5 _ (fun i_1 => ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast
        (q2 i_1) * ParamV.jScale u s i))) (@Transfer.Prog.models_empty q1) q32 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (s * ParamV.L u ^ 2)) _ q20 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ (ParamV.k u q4 s) _ (fun i => upDy (Nat.cast (q2 i) * (s * ParamV.L u ^ 2))) (@Transfer.Prog.models_empty q1) q34 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q35 :);
        have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ q6 _ (fun i => Fin (upDy (Nat.cast (q2 i) * (s * ParamV.L u ^ 2)))) q33 q36 :); have q38 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q37 :);
        have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ q7 _ (fun i_1 => (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast
        (q2 i_1) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 i_1) * (s * ParamV.L u ^ 2)))) (@Transfer.Prog.models_empty q1) q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ q6 _ (fun i => Fin (upDy (Nat.cast
        (q2 i) * (s * ParamV.L u ^ 2)))) q39 q36 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpSnd._proof_1 q5 q6) _ q37 :); have q44 := (@Transfer.Prog.models_push q1 ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
        Port ρ.1.2 ρ.2) q42 q43 hpSnd (fun i_1 => ⟨⟨PUnit.unit, (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i))) × Fin (upDy
        (Nat.cast (q2 i_1) * (s * ParamV.L u ^ 2)))⟩, Fin (upDy (Nat.cast (q2 i_1) * (s * ParamV.L u ^ 2)))⟩) (fun i_1 => Port.snd) q40 q41 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q62) _ q63 :); have q65 := (@Transfer.Prog.models_push q1 ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2)
        (fun ρ => Matrix ρ.1.2 ρ.1.2 q8.K) (HMatrix q6 q6 q8.K) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Port ρ.1.2 ρ.2) q42 q43 hpSnd) (gaugeMat σ r.val) (fun i_1 => ⟨⟨⟨PUnit.unit, (ParamV.Grid u
        (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 i_1) * (s * ParamV.L u ^ 2)))⟩, Fin (upDy (Nat.cast
        (q2 i_1) * (s * ParamV.L u ^ 2)))⟩, Port.snd⟩) (fun i => Gauge.rows (ArenaV.h D.arena σ) (upDy (Nat.cast (q2 i) * (s * ParamV.L u ^ 2))) r.val) q44 q64 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ q67 _
        (fun i_1 => (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 i_1) * (s * ParamV.L u ^ 2))))
        (@Transfer.Prog.models_empty q1) q38 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ q67 _ (fun i_1 => (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin
        (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 i_1) * (s * ParamV.L u ^ 2)))) q70 q38 :); have q72 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ↥D.K) _ _ q71 :);
        have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ q68 _ (fun i_1 => Matrix ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast
        (q2 i_1) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 i_1) * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast
        (q2 i_1) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 i_1) * (s * ParamV.L u ^ 2)))) ↥D.K) q69 q72 :); have q107 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q106) _ q63 :);
        have q108 := (@Transfer.Prog.models_push q1 ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q102 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q16 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q16 Transfer.Prog.empty q66) q68) (bands i σ) (fun i_1 => ⟨⟨PUnit.unit, Gauge.Band q8⟩, Matrix ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast
        (q2 i_1) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 i_1) * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast
        (q2 i_1) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 i_1) * (s * ParamV.L u ^ 2)))) ↥D.K⟩) (fun i_1 r => DFunLike.coe separate fun x => Gauge.rows (ArenaV.h D.arena σ) (upDy (Nat.cast
        (q2 i_1) * (s * ParamV.L u ^ 2))) r.val) q73 q107 :); have q109 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q66 _ (std r) _ (fun i => r) q108 (@Transfer.tr_std q1 (Gauge.Band q8) r) :);
        have q110 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q66 q68 (bands i σ) (std r)) _ q109 :); have q111 := (Transfer.tr_eq _ _ (hpInflate hpSnd (gaugeMat σ r.val)) (ieval (bands i σ) (std r)) _ _
        (Transfer.Prog.rep_read _ _ _ _ _ q14 _ q65) q110 :); have q113 := (Transfer.finish _ _ q111 (fun (q112 : ShelfModel.Sample) => q0 (q2 q112)) :); (Transfer.doneBase q1 _ q113 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q114 :)
      exact Transfer.doneClose _ _ q116); intro capture)
  exact snd_separate _

variable {q : Nat.Primes} (w : FinEmb D.K q) (τ : D.script.Br)

set_option maxHeartbeats 4000000 in
lemma raw_rows (hot : D.arena.Hot q) :
    ∃ a : Circle w τ → F.Path i,
      (¬ S.Involved w → ∀ σ, a σ = F.quiet i) ∧
      (∀ σ, (F.table i).LocalPath (w.comp σ.val) (S.z i σ.val) (a σ)) ∧
      W.gauge.RowCert w τ (fun σ => W.raw F i (S.z i σ.val) (a σ)) := by
  obtain ⟨a,ha,hlocal,h⟩ := (F.table i).ram_path S i rfl hot w τ
  refine ⟨a, fun hn => ha (fun σ => ?_), hlocal, fun r => ?_⟩
  · by_contra hne; exact hn ⟨i,σ.val,τ,σ.property,hne⟩
  obtain ⟨C,hC⟩ : ∃ C : fixed (Gauge.Band D.script) ⟶ᵢ
      HMatrix (WheelIdx D s i) (WheelIdx D s i) D.K,
      (Transfer.Prog.readProp ((ρ : (_ : PUnit.{1}) × ℕ) × (Gauge.Band (ActDataV.script D) → Matrix ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (delta% ρ.2) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast
         (delta% ρ.2) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (delta% ρ.2) * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (delta% ρ.2) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast
         (delta% ρ.2) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (delta% ρ.2) * (s * ParamV.L u ^ 2)))) ↥D.K)) (fun ρ =>
         ∀ (σ : Circle w τ), let G := fun t => DFunLike.coe separate fun x => Gauge.rows (ArenaV.h D.arena σ.val) (upDy (Nat.cast (delta% (delta% ρ.1).2) * (s * ParamV.L u ^ 2))) t; (∀ (t : Gauge.Band (ActDataV.script D)), LocalMat
         (RingHom.comp w (RingHomClass.toRingHom σ.val)) ((delta% ρ.2) t)) ∧ (∑ t, (delta% ρ.2) t * G t.val) * Raw.Table.forward (F.table i) (S.z i σ.val) (a σ) (upDy (Nat.cast (delta% (delta% ρ.1).2) * ParamV.jScale u s i)) (upDy (Nat.cast
         (delta% (delta% ρ.1).2) * (s * ParamV.L u ^ 2))) = G r.val) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Gauge.Band (ActDataV.script D) → Matrix ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast
        (delta% ρ.2) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (delta% ρ.2) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (delta% ρ.2) * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast
        (delta% ρ.2) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (delta% ρ.2) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (delta% ρ.2) * (s * ParamV.L u ^ 2)))) ↥D.K) (Arr (fixed (Gauge.Band (ActDataV.script D))) (HMatrix
        (WheelIdx D s i) (WheelIdx D s i) ↥D.K)) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (delta% D.toSpectator.2)) C)) := by
    have hj := W.late i h
    (suffices qqq0 : ∀ (capture : ℕ), (∀ (k r : ℕ), ∃ (C : Fin (Module.finrank ℚ ↥D.K + OfNat.ofNat (nat_lit 1)) → Matrix (Raw.LeafV u (ParamV.lvl u i) (upDy (Nat.cast capture * ParamV.jScale u s i)) k) (Raw.LeafV u (ParamV.lvl u i) (upDy
       (Nat.cast capture * ParamV.jScale u s i)) k) ↥D.K), ∀ (σ : Circle w τ), have G : ℕ → Matrix (CoordV u (ParamV.lvl u i) (upDy (Nat.cast capture * ParamV.jScale u s i)) × Fin k) (CoordV u (ParamV.lvl u i) (upDy
                                                                                 (Nat.cast capture * ParamV.jScale u s i)) × Fin k) ↥D.K := fun (t : ℕ) => DFunLike.coe separate fun (x : CoordV u (ParamV.lvl u i) (upDy
                                                                                 (Nat.cast capture * ParamV.jScale u s i))) => Gauge.rows (ArenaV.h D.arena σ.val) k t; (∀ (t : Fin (Module.finrank ℚ ↥D.K + OfNat.ofNat (nat_lit 1))), LocalMat
       (RingHom.comp w (RingHomClass.toRingHom σ.val)) (C t)) ∧ (∑ t : Fin (Module.finrank ℚ ↥D.K + OfNat.ofNat (nat_lit 1)), C t * G t.val) * Raw.Table.forward (F.table i) (S.z i σ.val) (a σ) (upDy
       (Nat.cast capture * ParamV.jScale u s i)) k = G r) → ∃ (C : Gauge.Band (ActDataV.script D) → Matrix ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast capture * ParamV.jScale u s i) ^ (u.dim + OfNat.ofNat (nat_lit 1))) × Fin
       (upDy (Nat.cast capture * ParamV.jScale u s i))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy
       (Nat.cast capture * ParamV.jScale u s i) ^ (u.dim + OfNat.ofNat (nat_lit 1))) × Fin (upDy (Nat.cast capture * ParamV.jScale u s i))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ OfNat.ofNat
       (nat_lit 2))))) ↥D.K), ∀ (σ : Circle w τ), let G : ℕ → Matrix (CoordV u (ParamV.lvl u i) (upDy (Nat.cast capture * ParamV.jScale u s i)) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) (CoordV u
                                                    (ParamV.lvl u i) (upDy (Nat.cast capture * ParamV.jScale u s i)) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2))))) ↥D.K := fun (t : ℕ) => DFunLike.coe separate
                                                    fun (x : CoordV u (ParamV.lvl u i) (upDy (Nat.cast capture * ParamV.jScale u s i))) => Gauge.rows (ArenaV.h D.arena σ.val) (upDy (Nat.cast capture * (s * ParamV.L u ^ OfNat.ofNat
                                                    (nat_lit 2)))) t; (∀ (t : Gauge.Band (ActDataV.script D)), LocalMat (RingHom.comp w (RingHomClass.toRingHom σ.val)) (C t)) ∧ (∑ t : Gauge.Band
       (ActDataV.script D), C t * G t.val) * Raw.Table.forward (F.table i) (S.z i σ.val) (a σ) (upDy (Nat.cast capture * ParamV.jScale u s i)) (upDy (Nat.cast capture * (s * ParamV.L u ^ OfNat.ofNat (nat_lit 2)))) = G r.val from (by
        set_option backward.isDefEq.respectTransparency false in
        let qq4 := D.n
        have qq7 := @IsScalarTower.rat ℚ ℂ Rat.instDivisionRing.toRing Complex.addCommGroup ((NormedAlgebra.toNormedSpace ℂ).toModule) Semiring.toModule ((NormedAlgebra.toNormedSpace ℂ).toModule)
        have qq8 := @ActDataV.nf u D
        have qq9 := ParamV.instNeZeroNatLvl u i
        have qq10 := @ActDataV.gal u D
        have qq11 := @Circle._proof_1 D.K
        have qq12 := primeFact q
        have qq13 := FinEmb._proof_1 q
        have qq14 := FinEmb._proof_2 q
        have qq15 := FinEmb._proof_3 q
        have qq16 := @AlgEquiv.instAlgEquivClass ℚ ↥D.K ↥D.K Rat.commSemiring Field.toSemifield.toDivisionSemiring.toSemiring Field.toSemifield.toDivisionSemiring.toSemiring DivisionRing.toRatAlgebra DivisionRing.toRatAlgebra
        have qq17 := @AlgEquivClass.toAlgHomClass _ _ _ _ _ _ _ _ _ _ qq16
        have qq18 := @AlgHomClass.toRingHomClass _ _ _ _ _ _ _ _ _ _ qq17
        let qq20 := GermKit.U.standard Type
        let qq24 := ParamV.j u qq4 s i
        have qq25 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow (u.dim + 1) qq24
        let qq29 := qq24 ^ (u.dim + 1)
        let qq43 := WheelIdx D s i
        let qq47 := HMatrix qq43 qq43 ↥D.K
        let qq51 := Arr (fixed (Gauge.Band (ActDataV.script D))) qq47
        have qq55 := Gauge.Band._proof_1 (ActDataV.script D)
        have qq66 := fun (qq1 : ShelfModel.Stage) => have qq64 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : Rep qq1 qq4 qq2) => have qq62 := (fun (qq5 : Reidx qq1) (qq6 : ∀ (i_1 : ShelfModel.Sample) (k r : ℕ), ∃ (C : Fin
          (Module.finrank ℚ ↥D.K + OfNat.ofNat (nat_lit 1)) → Matrix (Raw.LeafV u (ParamV.lvl u i) (upDy (Nat.cast (qq2 (qq5.run i_1)) * ParamV.jScale u s i)) k) (Raw.LeafV u (ParamV.lvl u i) (upDy (Nat.cast (qq2
          (qq5.run i_1)) * ParamV.jScale u s i)) k) ↥D.K), ∀ (σ : Circle w τ), have G : ℕ → Matrix (CoordV u (ParamV.lvl u i) (upDy (Nat.cast (qq2 (qq5.run i_1)) * ParamV.jScale u s i)) × Fin k) (CoordV u (ParamV.lvl u i) (upDy (Nat.cast
                                                                                 (qq2 (qq5.run i_1)) * ParamV.jScale u s i)) × Fin k) ↥D.K := fun (t : ℕ) => DFunLike.coe separate fun (x : CoordV u (ParamV.lvl u i) (upDy (Nat.cast (qq2
                                                                                 (qq5.run i_1)) * ParamV.jScale u s i))) => Gauge.rows (ArenaV.h D.arena σ.val) k t; (∀ (t : Fin (Module.finrank ℚ ↥D.K + OfNat.ofNat (nat_lit 1))), LocalMat
          (RingHom.comp w (RingHomClass.toRingHom σ.val)) (C t)) ∧ (∑ t : Fin (Module.finrank ℚ ↥D.K + OfNat.ofNat (nat_lit 1)), C t * G t.val) * Raw.Table.forward (F.table i) (S.z i σ.val) (a σ) (upDy (Nat.cast (qq2
          (qq5.run i_1)) * ParamV.jScale u s i)) k = G r) => have qq19 := (@Transfer.tr_std qq5.stage Type (Gauge.Band (ActDataV.script D)) :); have qq21 := (Transfer.Prog.models_push _ (fun ρ => Type) qq20 _ (fixed (Gauge.Band
          (ActDataV.script D))) _ (fun i => Gauge.Band (ActDataV.script D)) (@Transfer.Prog.models_empty qq5.stage) qq19 :); have qq22 := (@Transfer.tr_std qq5.stage Type (ParamV.Grid u (ParamV.lvl u i)) :);
          have qq23 := (Transfer.Prog.models_push _ (fun ρ => Type) qq20 _ (fixed (ParamV.Grid u (ParamV.lvl u i))) _ (fun i_1 => ParamV.Grid u (ParamV.lvl u i)) (@Transfer.Prog.models_empty qq5.stage) qq22 :);
          have qq26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq4 _ (fun i => qq2 (qq5.run i)) (@Transfer.Prog.models_empty qq5.stage) (Rep.reidx qq3 qq5) :); have qq27 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 qq4
          (ParamV.jScale u s i)) _ qq26 :); have qq28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq24 _ (fun i_1 => upDy (Nat.cast (qq2 (qq5.run i_1)) * ParamV.jScale u s i)) (@Transfer.Prog.models_empty qq5.stage) qq27 :);
          have qq30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq29 _ (fun i_1 => upDy (Nat.cast (qq2 (qq5.run i_1)) * ParamV.jScale u s i) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty qq5.stage)
          (Transfer.Prog.rep_read _ _ _ _ _ qq25 _ qq28) :); have qq31 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq30 :); have qq32 := (Transfer.Prog.models_push _ (fun ρ => Type) qq20 _ (HFin qq29) _ (fun i_1 => Fin (upDy
          (Nat.cast (qq2 (qq5.run i_1)) * ParamV.jScale u s i) ^ (u.dim + 1)) :) (@Transfer.Prog.models_empty qq5.stage) qq31 :); have qq33 := (Transfer.Prog.models_push _ (fun ρ => Type) qq20 _ (HFin qq24) _ (fun i_1 => Fin (upDy (Nat.cast
          (qq2 (qq5.run i_1)) * ParamV.jScale u s i))) qq32 (@Transfer.Prog.rep_readType _ _ _ _ _ qq28) :); have qq34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq33 :); have qq35 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) qq20 _ (HPadV u.dim qq24) _ (fun i_1 => Fin (upDy (Nat.cast (qq2 (qq5.run i_1)) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (qq2 (qq5.run i_1)) * ParamV.jScale u s i)) :) qq23 qq34 :);
          have qq36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq35 :); have qq37 := (Transfer.Prog.models_push _ (fun ρ => Type) qq20 _ (StationV u qq4 s i) _ (fun i_1 => ParamV.Grid u (ParamV.lvl u i) × Fin (upDy
          (Nat.cast (qq2 (qq5.run i_1)) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (qq2 (qq5.run i_1)) * ParamV.jScale u s i)) :) (@Transfer.Prog.models_empty qq5.stage) qq36 :);
          have qq38 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 qq4 (s * ParamV.L u ^ 2 :)) _ qq26 :); have qq39 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ParamV.k u qq4 s) _ (fun i => upDy (Nat.cast (qq2
          (qq5.run i)) * (s * ParamV.L u ^ 2)) :) (@Transfer.Prog.models_empty qq5.stage) qq38 :); have qq40 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq39 :); have qq41 := (Transfer.Prog.models_push _ (fun ρ => Type) qq20 _
          (ProbeV u qq4 s) _ (fun i => Fin (upDy (Nat.cast (qq2 (qq5.run i)) * (s * ParamV.L u ^ 2))) :) qq37 qq40 :); have qq42 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq41 :); have qq44 := (Transfer.Prog.models_push _
          (fun ρ => Type) qq20 _ qq43 _ (fun i_1 => (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (qq2 (qq5.run i_1)) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (qq2 (qq5.run i_1)) * ParamV.jScale u s i))) × Fin
          (upDy (Nat.cast (qq2 (qq5.run i_1)) * (s * ParamV.L u ^ 2))) :) (@Transfer.Prog.models_empty qq5.stage) qq42 :); have qq45 := (Transfer.Prog.models_push _ (fun ρ => Type) qq20 _ qq43 _ (fun i_1 => (ParamV.Grid u
          (ParamV.lvl u i) × Fin (upDy (Nat.cast (qq2 (qq5.run i_1)) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (qq2 (qq5.run i_1)) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (qq2
          (qq5.run i_1)) * (s * ParamV.L u ^ 2))) :) qq44 qq42 :); have qq46 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ↥D.K) _ _ qq45 :); have qq48 := (Transfer.Prog.models_push _ (fun ρ => Type) qq20 _ qq47 _ (fun i_1 =>
          Matrix ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (qq2 (qq5.run i_1)) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (qq2 (qq5.run i_1)) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (qq2
          (qq5.run i_1)) * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (qq2 (qq5.run i_1)) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (qq2 (qq5.run i_1)) * ParamV.jScale u s i))) × Fin
          (upDy (Nat.cast (qq2 (qq5.run i_1)) * (s * ParamV.L u ^ 2)))) ↥D.K :) qq21 qq46 :); have qq49 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq48 :); have qq57 := (fun (qq50 : Obj.El qq51) (qq52 : Reidx qq5.stage)
          (qq53 : ((i_1 : ShelfModel.Sample) → Gauge.Band (ActDataV.script D) → Matrix ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (qq2 (qq5.run (qq52.run i_1))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (qq2
          (qq5.run (qq52.run i_1))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (qq2 (qq5.run (qq52.run i_1))) * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (qq2 (qq5.run
          (qq52.run i_1))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (qq2 (qq5.run (qq52.run i_1))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (qq2 (qq5.run (qq52.run i_1))) * (s * ParamV.L u ^ 2)))) ↥D.K :))
          (qq54 : Rep qq52.stage qq50 qq53) => Transfer.Prog.tr_readProp _ ((fun ρ => ∀ (σ : Circle w τ), let G := fun t => DFunLike.coe separate fun x => Gauge.rows (ArenaV.h D.arena σ.val) (upDy (Nat.cast ρ.1.2 * (s * ParamV.L u ^ 2))) t;
          (∀ (t : Gauge.Band (ActDataV.script D)), LocalMat (RingHom.comp w (RingHomClass.toRingHom σ.val)) (ρ.2 t)) ∧ (∑ t, ρ.2 t * G t.val) * Raw.Table.forward (F.table i) (S.z i σ.val) (a σ) (upDy (Nat.cast ρ.1.2 * ParamV.jScale u s i))
          (upDy (Nat.cast ρ.1.2 * (s * ParamV.L u ^ 2))) = G r.val : ((ρ : (_ : PUnit.{1}) × ℕ) × (Gauge.Band (ActDataV.script D) → Matrix ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy
          (Nat.cast ρ.2 * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s i))) × Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy
          (Nat.cast ρ.2 * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s i))) × Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ↥D.K) → Prop :)) :) _ _
          (@Transfer.Prog.models_push _ _ _ qq51 _ qq50 _ qq53 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ _ _ (Rep.reidx qq3 qq5) qq52)) qq54) :);
          have qq58 := (Transfer.tr_ex qq51 _ (fun C => Transfer.Prog.readProp ((ρ : (_ : PUnit.{1}) × ℕ) × (Gauge.Band (ActDataV.script D) → Matrix ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy
          (Nat.cast ρ.2 * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s i))) × Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy
          (Nat.cast ρ.2 * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s i))) × Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ↥D.K)) (fun ρ =>
          ∀ (σ : Circle w τ), let G := fun t => DFunLike.coe separate fun x => Gauge.rows (ArenaV.h D.arena σ.val) (upDy (Nat.cast ρ.1.2 * (s * ParamV.L u ^ 2))) t; (∀ (t : Gauge.Band (ActDataV.script D)), LocalMat (RingHom.comp w
          (RingHomClass.toRingHom σ.val)) (ρ.2 t)) ∧ (∑ t, ρ.2 t * G t.val) * Raw.Table.forward (F.table i) (S.z i σ.val) (a σ) (upDy (Nat.cast ρ.1.2 * ParamV.jScale u s i)) (upDy (Nat.cast ρ.1.2 * (s * ParamV.L u ^ 2))) = G r.val)
          (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Gauge.Band (ActDataV.script D) → Matrix ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy
          (Nat.cast ρ.2 * ParamV.jScale u s i))) × Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy
          (Nat.cast ρ.2 * ParamV.jScale u s i))) × Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ↥D.K) qq51 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty qq4) C) :) ((fun i_1 C =>
          ∀ (σ : Circle w τ), let G := fun t => DFunLike.coe separate fun x => Gauge.rows (ArenaV.h D.arena σ.val) (upDy (Nat.cast (qq2 (qq5.run i_1)) * (s * ParamV.L u ^ 2))) t; (∀ (t : Gauge.Band (ActDataV.script D)), LocalMat
          (RingHom.comp w (RingHomClass.toRingHom σ.val)) (C t)) ∧ (∑ t, C t * G t.val) * Raw.Table.forward (F.table i) (S.z i σ.val) (a σ) (upDy (Nat.cast (qq2 (qq5.run i_1)) * ParamV.jScale u s i)) (upDy (Nat.cast (qq2
          (qq5.run i_1)) * (s * ParamV.L u ^ 2))) = G r.val : ((i_1 : ShelfModel.Sample) → (Gauge.Band (ActDataV.script D) → Matrix ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (qq2
          (qq5.run i_1)) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (qq2 (qq5.run i_1)) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (qq2 (qq5.run i_1)) * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u i) × Fin
          (upDy (Nat.cast (qq2 (qq5.run i_1)) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (qq2 (qq5.run i_1)) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (qq2
          (qq5.run i_1)) * (s * ParamV.L u ^ 2)))) ↥D.K) → Prop :)) :) qq49 qq57 :); have qq60 := (fun (qq59 : ShelfModel.Sample) => qqq0 _ (qq6 qq59) :); (Transfer.doneBase qq5.stage _ (Transfer.finish _ _ qq58 qq60) :) :);
          (Transfer.dischargeProof _ _ _ hj _ (@Transfer.Prog.tr_readProp qq1 _ _ _ _ (@Transfer.Prog.models_push qq1 (PUnit.{1}) _ _ _ _ _ qq2 (@Transfer.Prog.models_empty qq1) qq3)) qq62 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq64 :)
        exact Transfer.doneClose _ _ qq66); clear hj; intro capture hj)
    exact hj _ r.val
  refine ⟨fun t => mount D.script (W.both i) (C (std t)), fun σ => ⟨fun t => ?_, ?_⟩⟩
  · apply mount_local
    (suffices qqq0 : ∀ (capture : ℕ) (C : Gauge.Band (ActDataV.script D) → Matrix ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast capture * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy
       (Nat.cast capture * ParamV.jScale u s i))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast capture * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy
       (Nat.cast capture * ParamV.jScale u s i))) × Fin (upDy
       (Nat.cast capture * (s * ParamV.L u ^ 2)))) ↥D.K), (∀ (σ : Circle w τ), let G := fun t => DFunLike.coe separate fun x => Gauge.rows (ArenaV.h D.arena σ.val) (upDy (Nat.cast capture * (s * ParamV.L u ^ 2))) t; (∀ (t : Gauge.Band
       (ActDataV.script D)), LocalMat (RingHom.comp w (RingHomClass.toRingHom σ.val)) (C t)) ∧ (∑ t, C t * G t.val) * Raw.Table.forward (F.table i) (S.z i σ.val) (a σ) (upDy (Nat.cast capture * ParamV.jScale u s i)) (upDy
       (Nat.cast capture * (s * ParamV.L u ^ 2))) = G r.val) → LocalMat (Script.emb (ActDataV.script D) w σ.val) (C t) from (by
        set_option backward.isDefEq.respectTransparency false in
        let qq4 := D.n
        let qq5 := ActDataV.script D
        let qq6 := GermKit.U.standard Type
        let qq7 := fixed (Gauge.Band qq5)
        let qq11 := ParamV.j u qq4 s i
        have qq12 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow (u.dim + 1) qq11
        let qq16 := qq11 ^ (u.dim + 1)
        let qq19 := HFin qq16
        let qq23 := HPadV u.dim qq11
        let qq26 := StationV u qq4 s i
        let qq31 := ProbeV u qq4 s
        let qq34 := WheelIdx D s i
        let qq38 := HMatrix qq34 qq34 ↥D.K
        let qq44 := Arr qq7 qq38
        let qq46 := Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty qq4
        have qq48 := @ActDataV.nf u D
        have qq49 := ParamV.instNeZeroNatLvl u i
        have qq50 := @ActDataV.gal u D
        have qq51 := @Circle._proof_1 D.K
        have qq52 := primeFact q
        have qq53 := FinEmb._proof_1 q
        have qq54 := FinEmb._proof_2 q
        have qq55 := FinEmb._proof_3 q
        have qq56 := @AlgEquiv.instAlgEquivClass ℚ ↥D.K ↥D.K Rat.commSemiring Field.toSemifield.toDivisionSemiring.toSemiring Field.toSemifield.toDivisionSemiring.toSemiring DivisionRing.toRatAlgebra DivisionRing.toRatAlgebra
        have qq57 := @AlgEquivClass.toAlgHomClass _ _ _ _ _ _ _ _ _ _ qq56
        have qq58 := @AlgHomClass.toRingHomClass _ _ _ _ _ _ _ _ _ _ qq57
        have qq59 := Gauge.Band._proof_1 qq5
        let qq78 := ProdObj qq26 qq31
        have qq98 := fun (qq1 : ShelfModel.Stage) => have qq8 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ qq7 _ (fun i => Gauge.Band qq5) (@Transfer.Prog.models_empty qq1) (@Transfer.tr_std qq1 Type (Gauge.Band qq5)) :);
          have qq9 := (@Transfer.tr_std qq1 Type (ParamV.Grid u (ParamV.lvl u i)) :); have qq10 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ (fixed (ParamV.Grid u (ParamV.lvl u i))) _ (fun i_1 => ParamV.Grid u (ParamV.lvl u i))
          (@Transfer.Prog.models_empty qq1) qq9 :); have qq96 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : Rep qq1 qq4 qq2) => have qq13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq4 _ qq2
          (@Transfer.Prog.models_empty qq1) qq3 :); have qq14 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 qq4 (ParamV.jScale u s i)) _ qq13 :); have qq15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq11 _ (fun i_1 =>
          upDy (Nat.cast (qq2 i_1) * ParamV.jScale u s i)) (@Transfer.Prog.models_empty qq1) qq14 :); have qq17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq16 _ (fun i_1 => upDy (Nat.cast
          (qq2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) (@Transfer.Prog.models_empty qq1) (Transfer.Prog.rep_read _ _ _ _ _ qq12 _ qq15) :); have qq18 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq17 :);
          have qq20 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ qq19 _ (fun i_1 => Fin (upDy (Nat.cast (qq2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1))) (@Transfer.Prog.models_empty qq1) qq18 :);
          have qq21 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ (HFin qq11) _ (fun i_1 => Fin (upDy (Nat.cast (qq2 i_1) * ParamV.jScale u s i))) qq20 (@Transfer.Prog.rep_readType qq1 _ _ _ _ qq15) :);
          have qq22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq21 :); have qq24 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ qq23 _ (fun i_1 => Fin (upDy (Nat.cast
          (qq2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (qq2 i_1) * ParamV.jScale u s i))) qq10 qq22 :); have qq25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq24 :);
          have qq27 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ qq26 _ (fun i_1 => ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (qq2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast
          (qq2 i_1) * ParamV.jScale u s i))) (@Transfer.Prog.models_empty qq1) qq25 :); have qq28 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 qq4 (s * ParamV.L u ^ 2)) _ qq13 :); have qq29 := (Transfer.Prog.models_push _ (fun ρ =>
          ℕ) (fixed ℕ) _ (ParamV.k u qq4 s) _ (fun i => upDy (Nat.cast (qq2 i) * (s * ParamV.L u ^ 2))) (@Transfer.Prog.models_empty qq1) qq28 :); have qq30 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq29 :);
          have qq32 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ qq31 _ (fun i => Fin (upDy (Nat.cast (qq2 i) * (s * ParamV.L u ^ 2)))) qq27 qq30 :); have qq33 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq32 :);
          have qq35 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ qq34 _ (fun i_1 => (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (qq2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast
          (qq2 i_1) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (qq2 i_1) * (s * ParamV.L u ^ 2)))) (@Transfer.Prog.models_empty qq1) qq33 :); have qq36 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ qq34 _ (fun i_1 =>
          (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (qq2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (qq2 i_1) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (qq2 i_1) * (s * ParamV.L u ^ 2)))) qq35 qq33 :);
          have qq37 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ↥D.K) _ _ qq36 :); have qq39 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ qq38 _ (fun i_1 => Matrix ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy
          (Nat.cast (qq2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (qq2 i_1) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (qq2 i_1) * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast
          (qq2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (qq2 i_1) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (qq2 i_1) * (s * ParamV.L u ^ 2)))) ↥D.K) qq8 qq37 :); have qq40 := (Transfer.Prog.rep_readType _
          (fun ρ => ρ.1.2 → ρ.2) _ _ qq39 :); have qq95 := (fun (qq41 : Reidx qq1) (qq42 : (i_1 : ShelfModel.Sample) → Gauge.Band qq5 → Matrix ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (qq2
          (qq41.run i_1)) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (qq2 (qq41.run i_1)) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (qq2 (qq41.run i_1)) * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u i) × Fin
          (upDy (Nat.cast (qq2 (qq41.run i_1)) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (qq2 (qq41.run i_1)) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (qq2 (qq41.run i_1)) * (s * ParamV.L u ^ 2)))) ↥D.K)
          (qq43 : Rep qq41.stage C qq42) => have qq45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ (fun i => qq2 (qq41.run i)) (@Transfer.Prog.models_empty qq41.stage) (Rep.reidx qq3 qq41) :);
          have qq47 := (@Transfer.Prog.models_push qq41.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Gauge.Band qq5 → Matrix ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy
          (Nat.cast ρ.2 * ParamV.jScale u s i))) × Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy
          (Nat.cast ρ.2 * ParamV.jScale u s i))) × Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ↥D.K) qq44 qq46 C (fun i => ⟨PUnit.unit, qq2 (qq41.run i)⟩) qq42 qq45 qq43 :); have qq60 := (@Transfer.Prog.tr_readProp qq41.stage
          ((ρ : (_ : PUnit.{1}) × ℕ) × (Gauge.Band qq5 → Matrix ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s i))) × Fin (upDy
          (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s i))) × Fin (upDy
          (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ↥D.K)) (fun ρ => ∀ (σ : Circle w τ), let G := fun t => DFunLike.coe separate fun x => Gauge.rows (ArenaV.h D.arena σ.val) (upDy (Nat.cast ρ.1.2 * (s * ParamV.L u ^ 2))) t;
          (∀ (t : Gauge.Band qq5), LocalMat (RingHom.comp w (RingHomClass.toRingHom σ.val)) (ρ.2 t)) ∧ (∑ t, ρ.2 t * G t.val) * Raw.Table.forward (F.table i) (S.z i σ.val) (a σ) (upDy (Nat.cast ρ.1.2 * ParamV.jScale u s i)) (upDy
          (Nat.cast ρ.1.2 * (s * ParamV.L u ^ 2))) = G r.val) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Gauge.Band qq5 → Matrix ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin
          (upDy (Nat.cast ρ.2 * ParamV.jScale u s i))) × Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy
          (Nat.cast ρ.2 * ParamV.jScale u s i))) × Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ↥D.K) qq44 qq46 C) (fun i_1 => ⟨⟨PUnit.unit, qq2 (qq41.run i_1)⟩, qq42 i_1⟩) qq47 :); have qq94 := (fun (qq61 : Reidx qq41.stage)
          (qq62 : ∀ (i_1 : ShelfModel.Sample) (σ : Circle w τ), let G := fun t => DFunLike.coe separate fun x => Gauge.rows (ArenaV.h D.arena σ.val) (upDy (Nat.cast (qq2 (qq41.run (qq61.run i_1))) * (s * ParamV.L u ^ 2))) t;
          (∀ (t : Gauge.Band qq5), LocalMat (RingHom.comp w (RingHomClass.toRingHom σ.val)) (qq42 (qq61.run i_1) t)) ∧ (∑ t, qq42 (qq61.run i_1) t * G t.val) * Raw.Table.forward (F.table i) (S.z i σ.val) (a σ) (upDy (Nat.cast (qq2 (qq41.run
          (qq61.run i_1))) * ParamV.jScale u s i)) (upDy (Nat.cast (qq2 (qq41.run (qq61.run i_1))) * (s * ParamV.L u ^ 2))) = G r.val) => have qq63 := (@Transfer.tr_std qq61.stage Type (ParamV.Grid u (ParamV.lvl u i)) :);
          have qq64 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ (fixed (ParamV.Grid u (ParamV.lvl u i))) _ (fun i_1 => ParamV.Grid u (ParamV.lvl u i)) (@Transfer.Prog.models_empty qq61.stage) qq63 :);
          have qq65 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq11 _ (fun i_1 => upDy (Nat.cast (qq2 (qq41.run (qq61.run i_1))) * ParamV.jScale u s i)) (@Transfer.Prog.models_empty qq61.stage)
          (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 qq4 (ParamV.jScale u s i)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ qq4 _ _ (@Transfer.Prog.models_empty qq61.stage) (@Rep.reidx _ _ _ _ _
          (Rep.reidx qq3 qq41) qq61))) :); have qq66 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq16 _ (fun i_1 => upDy (Nat.cast (qq2 (qq41.run (qq61.run i_1))) * ParamV.jScale u s i) ^ (u.dim + 1))
          (@Transfer.Prog.models_empty qq61.stage) (Transfer.Prog.rep_read _ _ _ _ _ qq12 _ qq65) :); have qq67 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq66 :); have qq68 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) qq6 _ qq19 _ (fun i_1 => Fin (upDy (Nat.cast (qq2 (qq41.run (qq61.run i_1))) * ParamV.jScale u s i) ^ (u.dim + 1))) (@Transfer.Prog.models_empty qq61.stage) qq67 :); have qq69 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) qq6 _ (HFin qq11) _ (fun i_1 => Fin (upDy (Nat.cast (qq2 (qq41.run (qq61.run i_1))) * ParamV.jScale u s i))) qq68 (@Transfer.Prog.rep_readType _ _ _ _ _ qq65) :); have qq70 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 × ρ.2) _ _ qq69 :); have qq71 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ qq23 _ (fun i_1 => Fin (upDy (Nat.cast (qq2 (qq41.run (qq61.run i_1))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (qq2
          (qq41.run (qq61.run i_1))) * ParamV.jScale u s i))) qq64 qq70 :); have qq72 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq71 :); have qq73 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ qq26 _ (fun i_1 =>
          ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (qq2 (qq41.run (qq61.run i_1))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (qq2 (qq41.run (qq61.run i_1))) * ParamV.jScale u s i)))
          (@Transfer.Prog.models_empty qq61.stage) qq72 :); have qq74 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ParamV.k u qq4 s) _ (fun i => upDy (Nat.cast (qq2 (qq41.run (qq61.run i))) * (s * ParamV.L u ^ 2)))
          (@Transfer.Prog.models_empty qq61.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 qq4 (s * ParamV.L u ^ 2)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ qq4 _ _ (@Transfer.Prog.models_empty qq61.stage)
          (@Rep.reidx _ _ _ _ _ (Rep.reidx qq3 qq41) qq61))) :); have qq75 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq74 :); have qq76 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ qq31 _ (fun i => Fin (upDy (Nat.cast
          (qq2 (qq41.run (qq61.run i))) * (s * ParamV.L u ^ 2)))) qq73 qq75 :); have qq77 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq76 :); have qq79 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ qq78 _
          (fun i_1 => (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (qq2 (qq41.run (qq61.run i_1))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (qq2 (qq41.run (qq61.run i_1))) * ParamV.jScale u s i))) × Fin (upDy
          (Nat.cast (qq2 (qq41.run (qq61.run i_1))) * (s * ParamV.L u ^ 2)))) (@Transfer.Prog.models_empty qq61.stage) qq77 :); have qq80 := (@Transfer.tr_std qq61.stage Type (Gauge.Band qq5) :); have qq81 := (Transfer.Prog.models_push _
          (fun ρ => Type) qq6 _ qq7 _ (fun i => Gauge.Band qq5) (@Transfer.Prog.models_empty qq61.stage) qq80 :); have qq82 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ qq34 _ (fun i_1 => (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy
          (Nat.cast (qq2 (qq41.run (qq61.run i_1))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (qq2 (qq41.run (qq61.run i_1))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (qq2 (qq41.run
          (qq61.run i_1))) * (s * ParamV.L u ^ 2)))) (@Transfer.Prog.models_empty qq61.stage) qq77 :); have qq83 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ qq34 _ (fun i_1 => (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast
          (qq2 (qq41.run (qq61.run i_1))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (qq2 (qq41.run (qq61.run i_1))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (qq2 (qq41.run
          (qq61.run i_1))) * (s * ParamV.L u ^ 2)))) qq82 qq77 :); have qq84 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ↥D.K) _ _ qq83 :); have qq85 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ qq38 _ (fun i_1 =>
          Matrix ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (qq2 (qq41.run (qq61.run i_1))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (qq2 (qq41.run (qq61.run i_1))) * ParamV.jScale u s i))) × Fin (upDy
          (Nat.cast (qq2 (qq41.run (qq61.run i_1))) * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (qq2 (qq41.run (qq61.run i_1))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (qq2 (qq41.run
          (qq61.run i_1))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (qq2 (qq41.run (qq61.run i_1))) * (s * ParamV.L u ^ 2)))) ↥D.K) qq81 qq84 :); have qq86 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) qq44 _ C _ (fun i =>
          qq42 (qq61.run i)) qq85 (@Rep.reidx _ qq44 _ C qq42 qq43 qq61) :); have qq87 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) qq7 _ (std t) _ (fun i => t) qq86 (@Transfer.tr_std qq61.stage (Gauge.Band qq5) t) :);
          have qq88 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 qq7 qq38 C (std t)) _ qq87 :); have qq89 := (@Transfer.Prog.models_push qq61.stage ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 qq5.K) (HMatrix qq78 qq78 qq5.K)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq6 Transfer.Prog.empty qq78) (ieval C (std t)) (fun i_1 => ⟨PUnit.unit, (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (qq2 (qq41.run
          (qq61.run i_1))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (qq2 (qq41.run (qq61.run i_1))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (qq2 (qq41.run (qq61.run i_1))) * (s * ParamV.L u ^ 2)))⟩) (fun i => qq42
          (qq61.run i) t) qq79 qq88 :); have qq90 := (Transfer.Prog.tr_readProp _ (fun ρ => LocalMat (Script.emb qq5 w σ.val) ρ.2) _ _ qq89 :); have qq92 := (fun (qq91 : ShelfModel.Sample) => qqq0 _ _ (qq62 qq91) :);
          (Transfer.doneBase qq61.stage _ (Transfer.finish _ _ qq90 qq92) :) :); (Transfer.dischargeProof _ _ _ hC _ qq60 qq94 :) :); (Transfer.discharge _ _ qq44 _ _ qq40 qq95 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq96 :)
        exact Transfer.doneClose _ _ qq98); clear C hC; intro capture C hC)
    exact (hC σ).1 t
  · dsimp only
    simp_rw [raw_mount, W.gauge_bands i]
    apply mount_span
    (suffices qqq0 : ∀ (capture : ℕ) (C : Gauge.Band (ActDataV.script D) → Matrix ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast capture * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy
       (Nat.cast capture * ParamV.jScale u s i))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast capture * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy
       (Nat.cast capture * ParamV.jScale u s i))) × Fin (upDy
       (Nat.cast capture * (s * ParamV.L u ^ 2)))) ↥D.K), (∀ (σ : Circle w τ), let G := fun t => DFunLike.coe separate fun x => Gauge.rows (ArenaV.h D.arena σ.val) (upDy (Nat.cast capture * (s * ParamV.L u ^ 2))) t; (∀ (t : Gauge.Band
       (ActDataV.script D)), LocalMat (RingHom.comp w (RingHomClass.toRingHom σ.val)) (C t)) ∧ (∑ t, C t * G t.val) * Raw.Table.forward (F.table i) (S.z i σ.val) (a σ) (upDy (Nat.cast capture * ParamV.jScale u s i)) (upDy
       (Nat.cast capture * (s * ParamV.L u ^ 2))) = G r.val) → (∑ i_1, C i_1 * (fun r => DFunLike.coe separate fun x => Gauge.rows (ArenaV.h D.arena σ.val) (upDy (Nat.cast capture * (s * ParamV.L u ^ 2))) r.val) i_1) * Raw.Table.forward
       (F.table i) (S.z i σ.val) (a σ) (upDy (Nat.cast capture * ParamV.jScale u s i)) (upDy (Nat.cast capture * (s * ParamV.L u ^ 2))) = (fun r => DFunLike.coe separate fun x => Gauge.rows (ArenaV.h D.arena σ.val) (upDy
       (Nat.cast capture * (s * ParamV.L u ^ 2))) r.val) r from (by
        set_option backward.isDefEq.respectTransparency false in
        let qq4 := D.n
        let qq5 := ActDataV.script D
        let qq6 := GermKit.U.standard Type
        let qq7 := fixed (Gauge.Band qq5)
        let qq9 := ParamV.lvl u i
        let qq10 := fixed (ParamV.Grid u qq9)
        let qq12 := ParamV.j u qq4 s i
        have qq13 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow (u.dim + 1) qq12
        let qq17 := qq12 ^ (u.dim + 1)
        let qq20 := HFin qq17
        let qq22 := HFin qq12
        let qq25 := HPadV u.dim qq12
        let qq28 := StationV u qq4 s i
        let qq31 := ParamV.k u qq4 s
        let qq34 := ProbeV u qq4 s
        let qq37 := WheelIdx D s i
        let qq41 := HMatrix qq37 qq37 ↥D.K
        let qq47 := Arr qq7 qq41
        let qq49 := Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty qq4
        have qq51 := @ActDataV.nf u D
        have qq52 := ParamV.instNeZeroNatLvl u i
        have qq53 := @ActDataV.gal u D
        have qq54 := @Circle._proof_1 D.K
        have qq55 := primeFact q
        have qq56 := FinEmb._proof_1 q
        have qq57 := FinEmb._proof_2 q
        have qq58 := FinEmb._proof_3 q
        have qq59 := @AlgEquiv.instAlgEquivClass ℚ ↥D.K ↥D.K Rat.commSemiring Field.toSemifield.toDivisionSemiring.toSemiring Field.toSemifield.toDivisionSemiring.toSemiring DivisionRing.toRatAlgebra DivisionRing.toRatAlgebra
        have qq60 := @AlgEquivClass.toAlgHomClass _ _ _ _ _ _ _ _ _ _ qq59
        have qq61 := @AlgHomClass.toRingHomClass _ _ _ _ _ _ _ _ _ _ qq60
        have qq62 := Gauge.Band._proof_1 qq5
        let qq81 := ProdObj qq28 qq34
        have qq83 := @instHIdxProdObj._proof_1 qq28 qq34 instHIdxProdObj (instHIdxHFin qq31)
        have qq84 := @instHIdxProdObj._proof_1 qq10 qq25 (instHIdxFixedOfFintypeOfDecidableEq (ParamV.Grid u qq9)) instHIdxProdObj
        have qq85 := @instHIdxFixedOfFintypeOfDecidableEq._proof_1 (ParamV.Grid u qq9) GridV.instFintype
        have qq88 := @instHIdxProdObj._proof_1 qq20 qq22 (instHIdxHFin qq17) (instHIdxHFin qq12)
        let qq97 := FintObj qq81
        let qq99 := HMatrix qq81 qq81 qq5.K
        let qq100 := Arr qq7 qq99
        have qq133 := fun (qq102 : ShelfModel.Stage) => have qq106 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ qq7 _ (fun i => Gauge.Band qq5) (@Transfer.Prog.models_empty qq102) (@Transfer.tr_std qq102 Type (Gauge.Band qq5)) :);
          have qq107 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ qq10 _ (fun i => ParamV.Grid u qq9) (@Transfer.Prog.models_empty qq102) (@Transfer.tr_std qq102 Type (ParamV.Grid u qq9)) :); have qq131 := (fun
          (qq103 : ShelfModel.Sample → ℕ) (qq104 : Rep qq102 qq4 qq103) => have qq105 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ qq103 (@Transfer.Prog.models_empty qq102) qq104 :);
          have qq108 := (Transfer.Prog.rep_read _ _ _ _ _ qq13 _ (@Transfer.Prog.models_push qq102 (PUnit.{1}) _ _ _ qq12 _ _ (@Transfer.Prog.models_empty qq102) (@Transfer.Prog.rep_read qq102 _ _ _ _ _ (dyLen._proof_1 qq4
          (ParamV.jScale u s i)) _ (@Transfer.Prog.models_push qq102 (PUnit.{1}) _ _ _ qq4 _ qq103 (@Transfer.Prog.models_empty qq102) qq104))) :); have qq109 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq17 _ (fun i_1 => upDy
          (Nat.cast (qq103 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) (@Transfer.Prog.models_empty qq102) qq108 :); have qq110 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq109 :); have qq111 := (Transfer.Prog.models_push _
          (fun ρ => Type) qq6 _ qq20 _ (fun i_1 => Fin (upDy (Nat.cast (qq103 i_1) * ParamV.jScale u s i) ^ (u.dim + 1))) (@Transfer.Prog.models_empty qq102) qq110 :); have qq112 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ qq4 _ qq103 (@Transfer.Prog.models_empty qq102) qq104 :); have qq113 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 qq4 (ParamV.jScale u s i)) _ qq112 :); have qq114 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ qq12 _ (fun i_1 => upDy (Nat.cast (qq103 i_1) * ParamV.jScale u s i)) (@Transfer.Prog.models_empty qq102) qq113 :); have qq115 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq114 :);
          have qq116 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ qq22 _ (fun i_1 => Fin (upDy (Nat.cast (qq103 i_1) * ParamV.jScale u s i))) qq111 qq115 :); have qq117 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 × ρ.2) _ _ qq116 :); have qq118 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ qq25 _ (fun i_1 => Fin (upDy (Nat.cast (qq103 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast
          (qq103 i_1) * ParamV.jScale u s i))) qq107 qq117 :); have qq119 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq118 :); have qq120 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ qq28 _ (fun i_1 =>
          ParamV.Grid u qq9 × Fin (upDy (Nat.cast (qq103 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (qq103 i_1) * ParamV.jScale u s i))) (@Transfer.Prog.models_empty qq102) qq119 :);
          have qq121 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq31 _ (fun i => upDy (Nat.cast (qq103 i) * (s * ParamV.L u ^ 2))) (@Transfer.Prog.models_empty qq102) (@Transfer.Prog.rep_read qq102 _ _ _ _ _
          (dyLen._proof_1 qq4 (s * ParamV.L u ^ 2)) _ qq112) :); have qq122 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq121 :); have qq123 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ qq34 _ (fun i => Fin (upDy
          (Nat.cast (qq103 i) * (s * ParamV.L u ^ 2)))) qq120 qq122 :); have qq124 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq123 :); have qq125 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ qq37 _ (fun i_1 =>
          (ParamV.Grid u qq9 × Fin (upDy (Nat.cast (qq103 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (qq103 i_1) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (qq103 i_1) * (s * ParamV.L u ^ 2))))
          (@Transfer.Prog.models_empty qq102) qq124 :); have qq126 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ qq37 _ (fun i_1 => (ParamV.Grid u qq9 × Fin (upDy (Nat.cast (qq103 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin
          (upDy (Nat.cast (qq103 i_1) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (qq103 i_1) * (s * ParamV.L u ^ 2)))) qq125 qq124 :); have qq127 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ↥D.K) _ _ qq126 :);
          have qq128 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ qq41 _ (fun i_1 => Matrix ((ParamV.Grid u qq9 × Fin (upDy (Nat.cast (qq103 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast
          (qq103 i_1) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (qq103 i_1) * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u qq9 × Fin (upDy (Nat.cast (qq103 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast
          (qq103 i_1) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (qq103 i_1) * (s * ParamV.L u ^ 2)))) ↥D.K) qq106 qq127 :); have qq129 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq128 :);
          have qq130 := (@Transfer.Prog.fits qq102 ((_ : PUnit.{1}) × ℕ) (fun ρ => Gauge.Band qq5 → Matrix ((ParamV.Grid u qq9 × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy
          (Nat.cast ρ.2 * ParamV.jScale u s i))) × Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u qq9 × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy
          (Nat.cast ρ.2 * ParamV.jScale u s i))) × Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ↥D.K) (fun ρ r => DFunLike.coe separate fun x => Gauge.rows (ArenaV.h D.arena σ.val) (upDy
          (Nat.cast ρ.2 * (s * ParamV.L u ^ 2))) r.val) qq49 qq47 (fun i => ⟨PUnit.unit, qq103 i⟩) qq105 qq129 :); (Transfer.doneBase qq102 _ qq130 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq102 Type ℕ) qq131 :)
        let qq136 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) (fun ρ => Gauge.Band qq5 → Matrix ρ.1.2 ρ.1.2 qq5.K) qq100 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Fintype ρ.2) qq97
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq6 Transfer.Prog.empty qq81) idxFin) C
        let qq137 : (Obj.El qq47) := bands i σ.val
        let qq140 := Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × (Gauge.Band qq5 → Matrix ρ.1.2 ρ.1.2 qq5.K)) (fun ρ => Gauge.Band qq5 → Matrix ρ.1.1.2 ρ.1.1.2 qq5.K) qq100 qq136 qq137
        let qq141 : (Obj.El qq41) := rawMat F i (S.z i σ.val) (a σ)
        have qq160 := fun (qq1 : ShelfModel.Stage) => have qq8 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ qq7 _ (fun i => Gauge.Band qq5) (@Transfer.Prog.models_empty qq1) (@Transfer.tr_std qq1 Type (Gauge.Band qq5)) :);
          have qq11 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ qq10 _ (fun i => ParamV.Grid u qq9) (@Transfer.Prog.models_empty qq1) (@Transfer.tr_std qq1 Type (ParamV.Grid u qq9)) :); have qq158 := (fun
          (qq2 : ShelfModel.Sample → ℕ) (qq3 : Rep qq1 qq4 qq2) => have qq14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq4 _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq15 := (Transfer.Prog.rep_read _ _ _ _ _
          (dyLen._proof_1 qq4 (ParamV.jScale u s i)) _ qq14 :); have qq16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq12 _ (fun i_1 => upDy (Nat.cast (qq2 i_1) * ParamV.jScale u s i))
          (@Transfer.Prog.models_empty qq1) qq15 :); have qq18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq17 _ (fun i_1 => upDy (Nat.cast (qq2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) (@Transfer.Prog.models_empty qq1)
          (Transfer.Prog.rep_read _ _ _ _ _ qq13 _ qq16) :); have qq19 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq18 :); have qq21 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ qq20 _ (fun i_1 => Fin (upDy (Nat.cast
          (qq2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1))) (@Transfer.Prog.models_empty qq1) qq19 :); have qq23 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ qq22 _ (fun i_1 => Fin (upDy (Nat.cast
          (qq2 i_1) * ParamV.jScale u s i))) qq21 (@Transfer.Prog.rep_readType qq1 _ _ _ _ qq16) :); have qq24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq23 :); have qq26 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) qq6 _ qq25 _ (fun i_1 => Fin (upDy (Nat.cast (qq2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (qq2 i_1) * ParamV.jScale u s i))) qq11 qq24 :); have qq27 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 × ρ.2) _ _ qq26 :); have qq29 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ qq28 _ (fun i_1 => ParamV.Grid u qq9 × Fin (upDy (Nat.cast (qq2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast
          (qq2 i_1) * ParamV.jScale u s i))) (@Transfer.Prog.models_empty qq1) qq27 :); have qq30 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 qq4 (s * ParamV.L u ^ 2)) _ qq14 :); have qq32 := (Transfer.Prog.models_push _ (fun ρ =>
          ℕ) (fixed ℕ) _ qq31 _ (fun i => upDy (Nat.cast (qq2 i) * (s * ParamV.L u ^ 2))) (@Transfer.Prog.models_empty qq1) qq30 :); have qq33 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq32 :);
          have qq35 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ qq34 _ (fun i => Fin (upDy (Nat.cast (qq2 i) * (s * ParamV.L u ^ 2)))) qq29 qq33 :); have qq36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq35 :);
          have qq38 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ qq37 _ (fun i_1 => (ParamV.Grid u qq9 × Fin (upDy (Nat.cast (qq2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast
          (qq2 i_1) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (qq2 i_1) * (s * ParamV.L u ^ 2)))) (@Transfer.Prog.models_empty qq1) qq36 :); have qq39 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ qq37 _ (fun i_1 =>
          (ParamV.Grid u qq9 × Fin (upDy (Nat.cast (qq2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (qq2 i_1) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (qq2 i_1) * (s * ParamV.L u ^ 2)))) qq38 qq36 :);
          have qq40 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ↥D.K) _ _ qq39 :); have qq42 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ qq41 _ (fun i_1 => Matrix ((ParamV.Grid u qq9 × Fin (upDy (Nat.cast
          (qq2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (qq2 i_1) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (qq2 i_1) * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u qq9 × Fin (upDy (Nat.cast
          (qq2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (qq2 i_1) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (qq2 i_1) * (s * ParamV.L u ^ 2)))) ↥D.K) qq8 qq40 :); have qq43 := (Transfer.Prog.rep_readType _
          (fun ρ => ρ.1.2 → ρ.2) _ _ qq42 :); have qq157 := (fun (qq44 : Reidx qq1) (qq45 : (i_1 : ShelfModel.Sample) → Gauge.Band qq5 → Matrix ((ParamV.Grid u qq9 × Fin (upDy (Nat.cast (qq2
          (qq44.run i_1)) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (qq2 (qq44.run i_1)) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (qq2 (qq44.run i_1)) * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u qq9 × Fin (upDy
          (Nat.cast (qq2 (qq44.run i_1)) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (qq2 (qq44.run i_1)) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (qq2 (qq44.run i_1)) * (s * ParamV.L u ^ 2)))) ↥D.K)
          (qq46 : Rep qq44.stage C qq45) => have qq48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ D.n _ (fun i => qq2 (qq44.run i)) (@Transfer.Prog.models_empty qq44.stage) (Rep.reidx qq3 qq44) :);
          have qq50 := (@Transfer.Prog.models_push qq44.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Gauge.Band qq5 → Matrix ((ParamV.Grid u qq9 × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy
          (Nat.cast ρ.2 * ParamV.jScale u s i))) × Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u qq9 × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy
          (Nat.cast ρ.2 * ParamV.jScale u s i))) × Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ↥D.K) qq47 qq49 C (fun i => ⟨PUnit.unit, qq2 (qq44.run i)⟩) qq45 qq48 qq46 :); have qq63 := (@Transfer.Prog.tr_readProp qq44.stage
          ((ρ : (_ : PUnit.{1}) × ℕ) × (Gauge.Band qq5 → Matrix ((ParamV.Grid u qq9 × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s i))) × Fin (upDy
          (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u qq9 × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s i))) × Fin (upDy
          (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ↥D.K)) (fun ρ => ∀ (σ : Circle w τ), let G := fun t => DFunLike.coe separate fun x => Gauge.rows (ArenaV.h D.arena σ.val) (upDy (Nat.cast ρ.1.2 * (s * ParamV.L u ^ 2))) t;
          (∀ (t : Gauge.Band qq5), LocalMat (RingHom.comp w (RingHomClass.toRingHom σ.val)) (ρ.2 t)) ∧ (∑ t, ρ.2 t * G t.val) * Raw.Table.forward (F.table i) (S.z i σ.val) (a σ) (upDy (Nat.cast ρ.1.2 * ParamV.jScale u s i)) (upDy
          (Nat.cast ρ.1.2 * (s * ParamV.L u ^ 2))) = G r.val) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Gauge.Band qq5 → Matrix ((ParamV.Grid u qq9 × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy
          (Nat.cast ρ.2 * ParamV.jScale u s i))) × Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u qq9 × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy
          (Nat.cast ρ.2 * ParamV.jScale u s i))) × Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ↥D.K) qq47 qq49 C) (fun i_1 => ⟨⟨PUnit.unit, qq2 (qq44.run i_1)⟩, qq45 i_1⟩) qq50 :); have qq156 := (fun (qq64 : Reidx qq44.stage)
          (qq65 : ∀ (i_1 : ShelfModel.Sample) (σ : Circle w τ), let G := fun t => DFunLike.coe separate fun x => Gauge.rows (ArenaV.h D.arena σ.val) (upDy (Nat.cast (qq2 (qq44.run (qq64.run i_1))) * (s * ParamV.L u ^ 2))) t;
          (∀ (t : Gauge.Band qq5), LocalMat (RingHom.comp w (RingHomClass.toRingHom σ.val)) (qq45 (qq64.run i_1) t)) ∧ (∑ t, qq45 (qq64.run i_1) t * G t.val) * Raw.Table.forward (F.table i) (S.z i σ.val) (a σ) (upDy (Nat.cast (qq2 (qq44.run
          (qq64.run i_1))) * ParamV.jScale u s i)) (upDy (Nat.cast (qq2 (qq44.run (qq64.run i_1))) * (s * ParamV.L u ^ 2))) = G r.val) => let qq66 := (qq64.stage :); have qq67 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ qq10 _
          (fun i => ParamV.Grid u qq9) (@Transfer.Prog.models_empty qq66) (@Transfer.tr_std qq66 Type (ParamV.Grid u qq9)) :); have qq68 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq12 _ (fun i_1 => upDy (Nat.cast (qq2
          (qq44.run (qq64.run i_1))) * ParamV.jScale u s i)) (@Transfer.Prog.models_empty qq66) (@Transfer.Prog.rep_read qq66 _ _ _ _ _ (dyLen._proof_1 qq4 (ParamV.jScale u s i)) _ (@Transfer.Prog.models_push qq66 (PUnit.{1}) _ _ _ qq4 _ _
          (@Transfer.Prog.models_empty qq66) (@Rep.reidx _ _ _ _ _ (Rep.reidx qq3 qq44) qq64))) :); have qq69 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq17 _ (fun i_1 => upDy (Nat.cast (qq2 (qq44.run
          (qq64.run i_1))) * ParamV.jScale u s i) ^ (u.dim + 1)) (@Transfer.Prog.models_empty qq66) (Transfer.Prog.rep_read _ _ _ _ _ qq13 _ qq68) :); have qq70 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq69 :);
          have qq71 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ qq20 _ (fun i_1 => Fin (upDy (Nat.cast (qq2 (qq44.run (qq64.run i_1))) * ParamV.jScale u s i) ^ (u.dim + 1))) (@Transfer.Prog.models_empty qq66) qq70 :);
          have qq72 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ qq22 _ (fun i_1 => Fin (upDy (Nat.cast (qq2 (qq44.run (qq64.run i_1))) * ParamV.jScale u s i))) qq71 (@Transfer.Prog.rep_readType qq66 _ _ _ _ qq68) :);
          have qq73 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq72 :); have qq74 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ qq25 _ (fun i_1 => Fin (upDy (Nat.cast (qq2 (qq44.run
          (qq64.run i_1))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (qq2 (qq44.run (qq64.run i_1))) * ParamV.jScale u s i))) qq67 qq73 :); have qq75 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq74 :);
          have qq76 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ qq28 _ (fun i_1 => ParamV.Grid u qq9 × Fin (upDy (Nat.cast (qq2 (qq44.run (qq64.run i_1))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (qq2 (qq44.run
          (qq64.run i_1))) * ParamV.jScale u s i))) (@Transfer.Prog.models_empty qq66) qq75 :); have qq77 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq31 _ (fun i => upDy (Nat.cast (qq2 (qq44.run
          (qq64.run i))) * (s * ParamV.L u ^ 2))) (@Transfer.Prog.models_empty qq66) (@Transfer.Prog.rep_read qq66 _ _ _ _ _ (dyLen._proof_1 qq4 (s * ParamV.L u ^ 2)) _ (@Transfer.Prog.models_push qq66 (PUnit.{1}) _ _ _ qq4 _ _
          (@Transfer.Prog.models_empty qq66) (@Rep.reidx _ _ _ _ _ (Rep.reidx qq3 qq44) qq64))) :); have qq78 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq77 :); have qq79 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) qq6 _ qq34 _ (fun i => Fin (upDy (Nat.cast (qq2 (qq44.run (qq64.run i))) * (s * ParamV.L u ^ 2)))) qq76 qq78 :); have qq80 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq79 :);
          have qq82 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ qq81 _ (fun i_1 => (ParamV.Grid u qq9 × Fin (upDy (Nat.cast (qq2 (qq44.run (qq64.run i_1))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (qq2 (qq44.run
          (qq64.run i_1))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (qq2 (qq44.run (qq64.run i_1))) * (s * ParamV.L u ^ 2)))) (@Transfer.Prog.models_empty qq66) qq80 :); have qq86 := (Transfer.Prog.rep_read _ _ _ _ _ qq85 _
          (@Transfer.Prog.models_empty qq66) :); have qq87 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj qq10) _ idxFin _ (fun i => inferInstance) qq74 qq86 :); have qq89 := (Transfer.Prog.rep_read _ _ _ _ _
          (instHIdxHFin._proof_1 qq17) _ qq69 :); have qq90 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj qq20) _ idxFin _ (fun i_1 => inferInstance) qq72 qq89 :); have qq91 := (Transfer.Prog.rep_read _ _ _ _ _
          (instHIdxHFin._proof_1 qq12) _ qq68 :); have qq92 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj qq22) _ idxFin _ (fun i_1 => inferInstance) qq90 qq91 :); have qq93 := (Transfer.Prog.models_push _ (fun ρ =>
          Fintype ρ.1.2) (FintObj qq25) _ idxFin _ (fun i_1 => inferInstance) qq87 (Transfer.Prog.rep_read _ _ _ _ _ qq88 _ qq92) :); have qq94 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj qq28) _ idxFin _ (fun i_1 =>
          inferInstance) qq79 (Transfer.Prog.rep_read _ _ _ _ _ qq84 _ qq93) :); have qq95 := (Transfer.Prog.rep_read _ _ _ _ _ (instHIdxHFin._proof_1 qq31) _ qq77 :); have qq96 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2)
          (FintObj qq34) _ idxFin _ (fun i => inferInstance) qq94 qq95 :); have qq98 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2) qq97 _ idxFin _ (fun i_1 => inferInstance) qq82 (Transfer.Prog.rep_read _ _ _ _ _ qq83 _ qq96) :);
          have qq101 := (Transfer.Prog.models_push _ (fun ρ => Gauge.Band qq5 → Matrix ρ.1.2 ρ.1.2 qq5.K) qq100 _ C _ (fun i => qq45 (qq64.run i)) qq98 (@Rep.reidx _ qq47 _ C qq45 qq46 qq64) :); have qq134 := (Transfer.Prog.models_push _
          (fun ρ => ℕ) (fixed ℕ) _ D.n _ (fun i => qq2 (qq44.run (qq64.run i))) (@Transfer.Prog.models_empty qq66) (Rep.reidx (Rep.reidx qq3 qq44) qq64) :); have qq135 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ qq133) _ qq134 :); have qq138 := (@Transfer.Prog.models_push qq66 ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × (Gauge.Band qq5 → Matrix ρ.1.2 ρ.1.2 qq5.K)) (fun ρ =>
          Gauge.Band qq5 → Matrix ρ.1.1.2 ρ.1.1.2 qq5.K) qq100 qq136 qq137 (fun i_1 => ⟨⟨⟨PUnit.unit, (ParamV.Grid u qq9 × Fin (upDy (Nat.cast (qq2 (qq44.run (qq64.run i_1))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (qq2
          (qq44.run (qq64.run i_1))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (qq2 (qq44.run (qq64.run i_1))) * (s * ParamV.L u ^ 2)))⟩, inferInstance⟩, qq45 (qq64.run i_1)⟩) (fun i_1 r => DFunLike.coe separate fun x => Gauge.rows
          (ArenaV.h D.arena σ.val) (upDy (Nat.cast (qq2 (qq44.run (qq64.run i_1))) * (s * ParamV.L u ^ 2))) r.val) qq101 qq135 :); have qq139 := (Transfer.Prog.rep_read _ _ _ _ _ (@rawMat._proof_1 u D s F i (S.z i σ.val) (a σ)) _ qq134 :);
          have qq142 := (@Transfer.Prog.models_push qq66 ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × (Gauge.Band qq5 → Matrix ρ.1.2 ρ.1.2 qq5.K)) × (Gauge.Band qq5 → Matrix ρ.1.1.2 ρ.1.1.2 qq5.K)) (fun ρ =>
          Matrix ρ.1.1.1.2 ρ.1.1.1.2 qq5.K) qq99 qq140 qq141 (fun i_1 => ⟨⟨⟨⟨PUnit.unit, (ParamV.Grid u qq9 × Fin (upDy (Nat.cast (qq2 (qq44.run (qq64.run i_1))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (qq2 (qq44.run
          (qq64.run i_1))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (qq2 (qq44.run (qq64.run i_1))) * (s * ParamV.L u ^ 2)))⟩, inferInstance⟩, qq45 (qq64.run i_1)⟩, fun r => DFunLike.coe separate fun x => Gauge.rows
          (ArenaV.h D.arena σ.val) (upDy (Nat.cast (qq2 (qq44.run (qq64.run i_1))) * (s * ParamV.L u ^ 2))) r.val⟩) (fun i_1 => Raw.Table.forward (F.table i) (S.z i σ.val) (a σ) (upDy (Nat.cast (qq2 (qq44.run
          (qq64.run i_1))) * ParamV.jScale u s i)) (upDy (Nat.cast (qq2 (qq44.run (qq64.run i_1))) * (s * ParamV.L u ^ 2)))) qq138 qq139 :); have qq143 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ qq7 _ (fun i => Gauge.Band qq5)
          (@Transfer.Prog.models_empty qq66) (@Transfer.tr_std qq66 Type (Gauge.Band qq5)) :); have qq144 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ qq37 _ (fun i_1 => (ParamV.Grid u qq9 × Fin (upDy (Nat.cast (qq2 (qq44.run
          (qq64.run i_1))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (qq2 (qq44.run (qq64.run i_1))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (qq2 (qq44.run (qq64.run i_1))) * (s * ParamV.L u ^ 2))))
          (@Transfer.Prog.models_empty qq66) qq80 :); have qq145 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ qq37 _ (fun i_1 => (ParamV.Grid u qq9 × Fin (upDy (Nat.cast (qq2 (qq44.run
          (qq64.run i_1))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (qq2 (qq44.run (qq64.run i_1))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (qq2 (qq44.run (qq64.run i_1))) * (s * ParamV.L u ^ 2)))) qq144 qq80 :);
          have qq146 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ↥D.K) _ _ qq145 :); have qq147 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ qq41 _ (fun i_1 => Matrix ((ParamV.Grid u qq9 × Fin (upDy (Nat.cast (qq2
          (qq44.run (qq64.run i_1))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (qq2 (qq44.run (qq64.run i_1))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (qq2 (qq44.run (qq64.run i_1))) * (s * ParamV.L u ^ 2))))
          ((ParamV.Grid u qq9 × Fin (upDy (Nat.cast (qq2 (qq44.run (qq64.run i_1))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (qq2 (qq44.run (qq64.run i_1))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (qq2 (qq44.run
          (qq64.run i_1))) * (s * ParamV.L u ^ 2)))) ↥D.K) qq143 qq146 :); have qq148 := (@Transfer.Prog.models_push qq66 ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) qq47 (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
          (fun ρ => Type) qq6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq6 Transfer.Prog.empty qq7) qq41) qq137 (fun i_1 => ⟨⟨PUnit.unit, Gauge.Band qq5⟩, Matrix ((ParamV.Grid u qq9 × Fin (upDy (Nat.cast (qq2 (qq44.run
          (qq64.run i_1))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (qq2 (qq44.run (qq64.run i_1))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (qq2 (qq44.run (qq64.run i_1))) * (s * ParamV.L u ^ 2))))
          ((ParamV.Grid u qq9 × Fin (upDy (Nat.cast (qq2 (qq44.run (qq64.run i_1))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (qq2 (qq44.run (qq64.run i_1))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (qq2 (qq44.run
          (qq64.run i_1))) * (s * ParamV.L u ^ 2)))) ↥D.K⟩) (fun i_1 r => DFunLike.coe separate fun x => Gauge.rows (ArenaV.h D.arena σ.val) (upDy (Nat.cast (qq2 (qq44.run (qq64.run i_1))) * (s * ParamV.L u ^ 2))) r.val) qq147 qq135 :);
          have qq149 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) qq7 _ (std r) _ (fun i => r) qq148 (@Transfer.tr_std qq66 (Gauge.Band qq5) r) :); have qq150 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 qq7 qq41 qq137
          (std r)) _ qq149 :); have qq151 := (@Transfer.Prog.models_push qq66
          ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × (Gauge.Band qq5 → Matrix ρ.1.2 ρ.1.2 qq5.K)) × (Gauge.Band qq5 → Matrix ρ.1.1.2 ρ.1.1.2 qq5.K)) × Matrix ρ.1.1.1.2 ρ.1.1.1.2 qq5.K) (fun ρ =>
          Matrix ρ.1.1.1.1.2 ρ.1.1.1.1.2 qq5.K) qq99 (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × (Gauge.Band qq5 → Matrix ρ.1.2 ρ.1.2 qq5.K)) × (Gauge.Band qq5 → Matrix ρ.1.1.2 ρ.1.1.2 qq5.K)) (fun ρ =>
          Matrix ρ.1.1.1.2 ρ.1.1.1.2 qq5.K) qq99 qq140 qq141) (ieval qq137 (std r)) (fun i_1 => ⟨⟨⟨⟨⟨PUnit.unit, (ParamV.Grid u qq9 × Fin (upDy (Nat.cast (qq2 (qq44.run (qq64.run i_1))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy
          (Nat.cast (qq2 (qq44.run (qq64.run i_1))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (qq2 (qq44.run (qq64.run i_1))) * (s * ParamV.L u ^ 2)))⟩, inferInstance⟩, qq45 (qq64.run i_1)⟩, fun r => DFunLike.coe separate fun x =>
          Gauge.rows (ArenaV.h D.arena σ.val) (upDy (Nat.cast (qq2 (qq44.run (qq64.run i_1))) * (s * ParamV.L u ^ 2))) r.val⟩, Raw.Table.forward (F.table i) (S.z i σ.val) (a σ) (upDy (Nat.cast (qq2 (qq44.run
          (qq64.run i_1))) * ParamV.jScale u s i)) (upDy (Nat.cast (qq2 (qq44.run (qq64.run i_1))) * (s * ParamV.L u ^ 2)))⟩) (fun i_1 => DFunLike.coe separate fun x => Gauge.rows (ArenaV.h D.arena σ.val) (upDy (Nat.cast (qq2 (qq44.run
          (qq64.run i_1))) * (s * ParamV.L u ^ 2))) r.val) qq142 qq150 :); have qq152 := (Transfer.Prog.tr_readProp _ (fun
          (ρ : (ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × (Gauge.Band qq5 → Matrix ρ.1.2 ρ.1.2 qq5.K)) × (Gauge.Band qq5 → Matrix ρ.1.1.2 ρ.1.1.2 qq5.K)) × Matrix ρ.1.1.1.2 ρ.1.1.1.2 qq5.K) × Matrix ρ.1.1.1.1.2 ρ.1.1.1.1.2 qq5.K) =>
          @Eq (Matrix ρ.1.1.1.1.1.2 ρ.1.1.1.1.1.2 qq5.K) (@HMul.hMul (Matrix ρ.1.1.1.1.1.2 ρ.1.1.1.1.1.2 qq5.K) (Matrix ρ.1.1.1.1.1.2 ρ.1.1.1.1.1.2 qq5.K) (Matrix ρ.1.1.1.1.1.2 ρ.1.1.1.1.1.2 qq5.K)
          (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid ρ.1.1.1.1.1.2 ρ.1.1.1.1.1.2 ρ.1.1.1.1.1.2 qq5.K ρ.1.1.1.1.2 _ _) (@Finset.sum (Gauge.Band qq5) (Matrix ρ.1.1.1.1.1.2 ρ.1.1.1.1.1.2 qq5.K) _ Finset.univ (fun (x67 : Gauge.Band qq5) =>
          @HMul.hMul (Matrix ρ.1.1.1.1.1.2 ρ.1.1.1.1.1.2 qq5.K) (Matrix ρ.1.1.1.1.1.2 ρ.1.1.1.1.1.2 qq5.K) (Matrix ρ.1.1.1.1.1.2 ρ.1.1.1.1.1.2 qq5.K)
          (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid ρ.1.1.1.1.1.2 ρ.1.1.1.1.1.2 ρ.1.1.1.1.1.2 qq5.K ρ.1.1.1.1.2 _ _) (ρ.1.1.1.2 x67) (ρ.1.1.2 x67))) ρ.1.2) ρ.2) _ _ qq151 :); have qq154 := (fun (qq153 : ShelfModel.Sample) => qqq0 _ _
          (qq65 qq153) :); (Transfer.doneBase qq66 _ (Transfer.finish _ _ qq152 qq154) :) :); (Transfer.dischargeProof _ _ _ hC _ qq63 qq156 :) :); (Transfer.discharge _ _ qq47 _ _ qq43 qq157 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq158 :)
        exact Transfer.doneClose _ _ qq160); clear C hC; intro capture C hC)
    exact (hC σ).2

private lemma rows_fixed (A : D.script.R)
    {X : Gauge.Cell D.script w τ → D.script.R} (e : ∀ σ, X σ = A)
    (h : ∀ v : FinEmb D.K q, Robust v A)
    (hc : ∀ B, Commute (mount D.script W.probe B) A) :
    W.gauge.RowCert w τ X :=
  Gauge.RowCert.fixed A e (h w).1 (fun _ => (h _).2.2) (by
    intro r σ; rw [gauge_mount]; exact hc _)

private lemma rows_ride (hot : D.arena.Hot q)
    {P : Gauge.Cell D.script w τ → u.Index → D.arena.Zone}
    {a : Gauge.Cell D.script w τ → F.Paths}
    (h : ∀ i, W.gauge.RowCert w τ (fun σ => W.raw F i (P σ i) (a σ i))) :
    W.gauge.RowCert w τ (fun σ => W.ride F l S σ.val (P σ) (a σ)) := by
  unfold ride
  induction wheelV u with
  | nil =>
    simp only [List.map_nil, List.prod_nil, one_mul]
    refine rows_fixed W w τ (Op.gate ((permV D l τ)⁻¹)) (fun σ => ?_)
      (fun v => robust_gate D.script v _) (fun _ => mount_comm_gate _)
    have e := D.arena.active_inertia _ hot.1 _ _ _ σ.property
    rw [permV,permV,D.arena.action_inertia _ hot.1 _ _ _ σ.property]
    split
    next hs => rw [if_pos (e.mp hs)]
    next hs => rw [if_neg (e.not.mp hs)]
  | cons i _ ih =>
    simp only [List.map_cons, List.prod_cons, mul_assoc]
    refine Gauge.RowCert.mul ?_ ih
    unfold term
    refine Gauge.RowCert.mul (Gauge.RowCert.mul ?_ (h i)) ?_
    · exact rows_fixed W w τ _ (fun _ => rfl) (fun _ => (W.bend_robust ..).inverse)
        (W.probe_bend_inv l S i)
    · exact rows_fixed W w τ _ (fun _ => rfl) (W.bend_robust l S i) (W.probe_bend l S i)

lemma ram (hot : D.arena.Hot q) :
    GaugeBridgeV W F.arch l S (W.hub F l S) w := by
  let P (σ : D.script.Br) (X : D.script.R) :=
    CloseV W F.arch l S (W.hub F l S σ) X ∧ At (D.script.emb w σ) X ∧
    (¬ S.Involved w → X = W.hub F l S σ)
  have key (τ : D.script.Br) :
      ∃ X, (∀ σ, P σ.val (X σ)) ∧ W.gauge.RowCert w τ X := by
    choose a ha hm hb using fun i => W.raw_rows F S i w τ hot
    refine ⟨fun σ => W.ride F l S σ.val (fun i => S.z i σ.val) (fun i => a i σ),
      fun σ => ?_, W.rows_ride F l S w τ hot hb⟩
    have site := fun i => F.site_z S i σ.val
    exact ⟨W.close F l S _ _ site _, W.ride_at F l S _ _ _ site (fun i => hm i σ), fun hn =>
      congrArg _ (funext fun i => ha i hn σ)⟩
  obtain ⟨X,hX,c⟩ := Gauge.of_cells key
  exact ⟨X, fun σ => (hX σ).1, fun σ => (hX σ).2.1,
    fun hn => funext fun σ => (hX σ).2.2 hn, c⟩

end OAI.NumberTheory.ShaFiniteness.Jets.WorkshopV
