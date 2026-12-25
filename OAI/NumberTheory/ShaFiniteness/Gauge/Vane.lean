-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.Gauge.Basic
public import OAI.NumberTheory.ShaFiniteness.FS.BAction
import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.Transport
import OAI.NumberTheory.ShaFiniteness.Op.PortCoeff

/-!
# Invertibility and triangularity of the gauge
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open Stage Obj OAI.NumberTheory.RankCircuits NSA Function

variable {D : Script}

lemma Gauge.OK.bijective {C : Stage} {V : C.Obj} (P : BAction D V)
    {g : Gauge D} (ok : g.OK) : Bijective (P.act (g.G 0)) := by
  apply Hom.bijective_of_comp (g := P.act g.B)
  · exact ((P.act_mul ok.Bgood.rat (ok.Ggood 0).rat).symm.trans
      (congrArg P.act ok.BG)).trans P.act_one
  · exact ((P.act_mul (ok.Ggood 0).rat ok.Bgood.rat).symm.trans
      (congrArg P.act ok.GB)).trans P.act_one

lemma Gauge.triangular (g : Gauge D) (σ : D.Br) {x y : D.S} {t}
    (h : (g.G 0 σ).coeff x y t ≠ 0) :
    hval (g.port y) ≤ hval (g.port x) := by
  unfold G at h
  have a := Op.coeff_ne_of_inflate h
  rw [Gmat, Op.coeff_ofMatrix] at a
  split at a
  · generalize g.port x = i at a ⊢
    generalize g.port y = j at a ⊢
    (suffices q0 : ∀ (capture : ℕ) (i j : Fin capture), ¬rows (Gauge.h g σ) capture 0 i j = 0 → j.val ≤ i.val from (by
        set_option backward.isDefEq.respectTransparency false in
        let q7 := HFin g.J
        have q11 := @Gmat._proof_1 D.K D.field g.J (std (Gauge.h g σ)) (std 0)
        let q12 := Transfer.Prog.read ((_ : (_ : (_ : PUnit.{1}) × D.K) × ℕ) × ℕ) (fun ρ => Matrix (Fin ρ.1.2) (Fin ρ.1.2) D.K) (fun ρ => rows ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × D.K) × ℕ) (fun ρ => ℕ) (fixed ℕ)
          (Transfer.Prog.push ((_ : PUnit.{1}) × D.K) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => D.K) (fixed D.K) Transfer.Prog.empty (std (Gauge.h g σ))) g.J) (std 0)) (HMatrix q7 q7 D.K) q11
        have q43 := fun (q1 : ShelfModel.Stage) => have q41 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 g.J q2) => have q39 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fin (q2 (q4.run i))) (q6 : Rep q4.stage i q5) =>
          have q37 := (fun (q8 : Reidx q4.stage) (q9 : (i : ShelfModel.Sample) → Fin (q2 (q4.run (q8.run i)))) (q10 : Rep q8.stage j q9) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ (fun i => q2 (q4.run
          (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q4) q8) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ q7 _ (fun i => Fin (q2 (q4.run (q8.run i)))) (@Transfer.Prog.models_empty q8.stage) q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q7 _ (fun i => Fin (q2
          (q4.run (q8.run i)))) q15 q14 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => D.K) (fixed D.K) _ (std (Gauge.h g σ)) _ (fun i => Gauge.h g σ) (@Transfer.Prog.models_empty q8.stage) (@Transfer.tr_std q8.stage D.K
          (Gauge.h g σ)) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ (fun i => q2 (q4.run (q8.run i))) q17 (Rep.reidx (Rep.reidx q3 q4) q8) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ (std 0) _ (fun i => 0) q18 (@Transfer.tr_std q8.stage ℕ 0) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 D.K) (HMatrix q7 q7 D.K) _ q12 _ (fun i => rows (Gauge.h g σ) (q2 (q4.run
          (q8.run i))) 0) q16 (Transfer.Prog.rep_read _ _ _ _ _ q11 _ q19) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q7 _ i _ (fun i => q5 (q8.run i)) q20 (Rep.reidx q6 q8) :); have q22 := (Transfer.Prog.models_push _
          (fun ρ => ρ.1.1.2) q7 _ j _ q9 q21 q10 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMatrix.entry._proof_1 q7 q7 D.K q12 i j) _ q22 :); have q24 := (Transfer.tr_eq _ _ (HMatrix.entry q12 i j) _ _ _ q23
          (@Transfer.tr_std q8.stage D.K 0) :); have q35 := (fun (q25 : Reidx q8.stage) (q26 : ∀ (i : ShelfModel.Sample), ¬rows (Gauge.h g σ) (q2 (q4.run (q8.run (q25.run i)))) 0 (q5 (q8.run (q25.run i))) (q9 (q25.run i)) = 0) =>
          have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 g.J j) _ (@Transfer.Prog.models_push _ _ _ q7 _ j _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q25.stage)
          (@Rep.reidx _ _ _ g.J _ (Rep.reidx (Rep.reidx q3 q4) q8) q25)) (@Rep.reidx _ q7 _ j q9 q10 q25)) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval j) _ (fun i => (q9 (q25.run i)).val)
          (@Transfer.Prog.models_empty q25.stage) q27 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 g.J i) _ (@Transfer.Prog.models_push _ _ _ q7 _ i _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
          (@Transfer.Prog.models_empty q25.stage) (@Rep.reidx _ _ _ g.J _ (Rep.reidx (Rep.reidx q3 q4) q8) q25)) (@Rep.reidx _ q7 _ i _ (Rep.reidx q6 q8) q25)) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _
          (fun i => (q5 (q8.run (q25.run i))).val) q28 q29 :); have q31 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q30 :); have q33 := (fun (q32 : ShelfModel.Sample) => q0 _ _ _ (q26 q32) :); (Transfer.doneBase q25.stage _
          (Transfer.finish _ _ q31 q33) :) :); (Transfer.dischargeProof _ _ _ a _ (Transfer.tr_not _ _ q24) q35 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ g.J q2 q3 q4))) q37 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2
          (@Transfer.Prog.models_empty q1) q3)) q39 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q41 :)
        exact Transfer.doneClose _ _ q43); clear i j a; intro capture i j a)
    by_contra! e
    simp [rows,Nat.choose_eq_zero_of_lt e] at a
  · contradiction

end OAI.NumberTheory.ShaFiniteness
