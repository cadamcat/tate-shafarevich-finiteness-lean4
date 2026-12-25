-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.Gauge.Tilt
public import OAI.NumberTheory.ShaFiniteness.Op.Block
public import OAI.NumberTheory.ShaFiniteness.Op.Perm

/-!
# Permuting equal-size buckets
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits NSA Pas

variable {S A : Obj.{0}} {k : ℕˢ} {N : ℕ} [NeZero N]

lemma bucket_perm (hk : std N ∣ k) (i j : Fin N) :
    ∃ σ : HPerm (HFin k), ∀ x, bucket N k x = std i ↔ bucket N k (σ x) = std j := by
  (suffices q0 : ∀ {x7 : ℕ}, (@Dvd.dvd ℕ (@semigroupDvd ℕ Nat.instMonoid.toSemigroup) N x7) → ∃ (σ : Fin x7 ≃ Fin x7), ∀ (x : Fin x7), bucketStd N x7 x = i ↔ bucketStd N x7 (DFunLike.coe σ x) = j from (by
      rename_i qi1
      set_option backward.isDefEq.respectTransparency false in
      let q23 := bucket N k
      have q49 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (std N) _ (fun i => N) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ N) :); have q47 := (fun
        (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 k q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ∣ ρ.2) _ _ q5 :);
        have q7 := (Transfer.tr_rewrite _ _ (@internal_dvd ℕ Nat.instMonoid (std N) k) _ q6 :); have q46 := (fun (q8 : Reidx q1) (q9 : ∀ (i : ShelfModel.Sample), N ∣ q2 (q8.run i)) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ k _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ (HFin k) _ (fun i => Fin (q2 (q8.run i))) (@Transfer.Prog.models_empty q8.stage) q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin k) _ (fun i => Fin (q2
        (q8.run i))) q12 q11 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q13 :); have q42 := (fun (q15 : Obj.El (HPerm (HFin k))) (q16 : Reidx q8.stage) (q17 : (i : ShelfModel.Sample) → Fin (q2 (q8.run
        (q16.run i))) ≃ Fin (q2 (q8.run (q16.run i)))) (q18 : Rep q16.stage q15 q17) => have q40 := (fun (q19 : Obj.El (HFin k)) (q20 : Reidx q16.stage) (q21 : (i : ShelfModel.Sample) → Fin (q2 (q8.run (q16.run (q20.run i)))))
        (q22 : Rep q20.stage q19 q21) => have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q2 (q8.run (q16.run (q20.run i)))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q8) q16) q20) :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin k) _ (fun i => Fin (q2 (q8.run
        (q16.run (q20.run i))))) (@Transfer.Prog.models_empty q20.stage) q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed (Fin N)) _ (fun i => Fin N) q26 (@Transfer.tr_std q20.stage Type
        (Fin N)) :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@bucket._proof_1 _ qi1 k) _ q24 :); have q29 := (@Transfer.Prog.models_push q20.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (HFin k) (fixed
        (Fin N))) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (HFin k)) (fixed (Fin N))) q23 (fun i =>
        ⟨⟨PUnit.unit, Fin (q2 (q8.run (q16.run (q20.run i))))⟩, Fin N⟩) (fun i => bucketStd N (q2 (q8.run (q16.run (q20.run i))))) q27 q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (HFin k) _ q19 _ q21 q29 q22 :);
        have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (HFin k) (fixed (Fin N)) q23 q19) _ q30 :); have q32 := (Transfer.tr_eq _ _ (ieval q23 q19) _ _ _ q31 (@Transfer.tr_std q20.stage (Fin N) i) :);
        have q33 := (@ieval._proof_1 (HFin k) (fixed (Fin N)) q23 (HEquiv.eval q15 q19) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin k) _ (fun i => Fin (q2 (q8.run (q16.run
        (q20.run i))))) q26 q25 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv (HFin k) (HFin k)) _ q15 _ (fun i => q17 (q20.run i)) q34 (Rep.reidx q18 q20) :); have q36 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) (HFin k) _ q19 _ q21 q35 q22 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 (HFin k) (HFin k) q15 q19) _ q36 :); have q38 := (@Transfer.Prog.models_push q20.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) (HFin k) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (HFin k) (fixed (Fin N))) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (HFin k)) (fixed (Fin N))) q23) (HEquiv.eval q15 q19) (fun i =>
        ⟨⟨⟨PUnit.unit, Fin (q2 (q8.run (q16.run (q20.run i))))⟩, Fin N⟩, bucketStd N (q2 (q8.run (q16.run (q20.run i))))⟩) (fun i => DFunLike.coe (q17 (q20.run i)) (q21 i)) q29 q37 :); have q39 := (Transfer.tr_eq _ _ (ieval q23
        (HEquiv.eval q15 q19)) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q33 _ q38) (@Transfer.tr_std q20.stage (Fin N) j) :); (Transfer.tr_iff _ _ _ _ q32 q39 :) :); (Transfer.tr_all (HFin k) _ (fun x => ieval q23 x = std i ↔ ieval q23
        (HEquiv.eval q15 x) = std j) (fun i_1 x => bucketStd N (q2 (q8.run (q16.run i_1))) x = i ↔ bucketStd N (q2 (q8.run (q16.run i_1))) (DFunLike.coe (q17 i_1) x) = j) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ k _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ k _ (Rep.reidx q3 q8) q16))) q40 :) :); have q43 := (@Transfer.tr_ex q8.stage (HPerm (HFin k)) (fun i => Fin (q2 (q8.run i)) ≃ Fin (q2 (q8.run i))) (fun σ =>
        ∀ (x : Obj.El (HFin k)), ieval q23 x = std i ↔ ieval q23 (HEquiv.eval σ x) = std j) (fun i_1 σ => ∀ (x : Fin (q2 (q8.run i_1))), bucketStd N (q2 (q8.run i_1)) x = i ↔ bucketStd N (q2 (q8.run i_1)) (DFunLike.coe σ x) = j) q14 q42 :);
        have q45 := (Transfer.finish _ _ q43 (fun (q44 : ShelfModel.Sample) => q0 (q9 q44)) :); (Transfer.doneBase q8.stage _ q45 :) :); (Transfer.dischargeProof _ _ _ hk _ q7 q46 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q47 :)
      exact Transfer.doneClose _ _ q49); clear k bucket_perm hk; intro k hk)
  obtain ⟨σ,hσ⟩ := bucketStd_perm hk (Equiv.swap i j)
  exact ⟨σ, fun _ => by simp [hσ, ← Equiv.eq_symm_apply]⟩

namespace Op

variable {K G : Type} [Field K] [Group G] [HIdx S]

lemma perm_on [HIdx A] (p : HP S A) (σ : HPerm A) :
    ∃ π : HPerm S, inflate p (perm σ) = (perm π : Op S K G) := by
  (suffices q0 : ∀ {x11 : Type}, ∀ {x12 : Type}, ∀ (x13 : Port x11 x12), ∀ (x14 : x12 ≃ x12), ∀ (capture : DecidableEq x12), ∀ (x16 : DecidableEq x11), @Exists (x11 ≃ x11) (fun (π : x11 ≃ x11) => @Eq (Matrix x11 x11 (MonoidAlgebra K G))
     (@Port.infM x11 x12 (MonoidAlgebra K G) x13 SubtractionMonoid.toSubNegZeroMonoid.toNegZeroClass.toZero (DFunLike.coe Matrix.of fun i j => if i = DFunLike.coe x14 j then 1 else 0)) (DFunLike.coe Matrix.of fun i j =>
     if i = DFunLike.coe π j then 1 else 0)) from (by
      rename_i qi1 qi2 qi3 qi4
      set_option backward.isDefEq.respectTransparency false in
      have q64 := fun (q1 : ShelfModel.Stage) => have q62 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q60 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 A q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ q4 q6 q5 :);
        have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q7 :); have q59 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → Port (q2 (q9.run i)) (q4 (q9.run i))) (q11 : Rep q9.stage p q10) =>
        have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q4 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q5 q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ A _ (fun i => q4 (q9.run i)) q12 (Rep.reidx q5 q9) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q13 :); have q58 := (fun (q15 : Reidx q9.stage)
        (q16 : (i : ShelfModel.Sample) → q4 (q9.run (q15.run i)) ≃ q4 (q9.run (q15.run i))) (q17 : Rep q15.stage σ q16) => have q56 := (fun (q18 : Reidx q15.stage) (q19 : (i : ShelfModel.Sample) → DecidableEq (q4 (q9.run (q15.run
        (q18.run i))))) (q20 : Rep q18.stage (I := DecEqObj A) (α := fun (i : ShelfModel.Sample) => DecidableEq (q4 (q9.run (q15.run (q18.run i))))) idxDec q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ S _ (fun i => q2 (q9.run (q15.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q15) q18) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ =>
        DecidableEq ρ.2) _ _ q21 :); have q55 := (fun (q23 : Reidx q18.stage) (q24 : (i : ShelfModel.Sample) → DecidableEq (q2 (q9.run (q15.run (q18.run (q23.run i)))))) (q25 : Rep q23.stage (I := DecEqObj S) (α := fun
        (i : ShelfModel.Sample) => DecidableEq (q2 (q9.run (q15.run (q18.run (q23.run i)))))) idxDec q24) => have q26 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q15) q18) q23 :); have q27 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q9.run (q15.run (q18.run (q23.run i))))) (@Transfer.Prog.models_empty q23.stage) q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _
        (fun i => q2 (q9.run (q15.run (q18.run (q23.run i))))) q27 q26 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q28 :); have q34 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q15) q18) q23 :);
        have q48 := (fun (q30 : Obj.El (HPerm S)) (q31 : Reidx q23.stage) (q32 : (i : ShelfModel.Sample) → q2 (q9.run (q15.run (q18.run (q23.run (q31.run i))))) ≃ q2 (q9.run (q15.run (q18.run (q23.run (q31.run i))))))
        (q33 : Rep q31.stage q30 q32) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q9.run (q15.run (q18.run (q23.run (q31.run i)))))) (@Transfer.Prog.models_empty q31.stage)
        (@Rep.reidx _ _ _ S _ q26 q31) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q4 (q9.run (q15.run (q18.run (q23.run (q31.run i)))))) q35 (Rep.reidx q34 q31) :);
        have q37 := (Rep.reidx (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p q10 q11 q15) q18) q23) q31 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) (HP S A) _ p _ (fun i => q10 (q15.run (q18.run
        (q23.run (q31.run i))))) q36 q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q4 (q9.run (q15.run (q18.run (q23.run (q31.run i)))))) (@Transfer.Prog.models_empty q31.stage)
        (Rep.reidx q34 q31) :); have q40 := (Rep.reidx (@Rep.reidx _ _ _ σ _ (@Rep.reidx _ _ _ σ q16 q17 q18) q23) q31 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 ≃ ρ.2) (HPerm A) _ σ _ (fun i => q16 (q18.run (q23.run
        (q31.run i)))) q39 q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.1.2) (DecEqObj A) _ idxDec _ (fun i => q19 (q23.run (q31.run i))) q41 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q19 q20 q23) q31) :);
        have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (@perm._proof_1 A K G qi1 qi2 qi4 σ) _ q42 :); have q44 := (@Transfer.Prog.models_push q31.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) (fun ρ => Matrix ρ.1.2 ρ.1.2
        (MonoidAlgebra K G)) (opObj A K G) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Port ρ.1.2 ρ.2) (HP S A) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) A) p) (perm σ) (fun i => ⟨⟨⟨PUnit.unit, q2 (q9.run (q15.run (q18.run (q23.run (q31.run i)))))⟩, q4 (q9.run (q15.run (q18.run (q23.run
        (q31.run i)))))⟩, q10 (q15.run (q18.run (q23.run (q31.run i))))⟩) (fun i => DFunLike.coe Matrix.of fun i_1 j => if i_1 = DFunLike.coe (q16 (q18.run (q23.run (q31.run i)))) j then 1 else 0) q38 q43 :);
        have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (@inflate._proof_1 S A K G qi1 p (perm σ)) _ q44 :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (@perm._proof_1 S K G qi1 qi2 qi3 q30) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _
        (@Transfer.Prog.models_push _ _ _ _ _ q30 _ q32 q35 q33) (@Rep.reidx _ _ _ _ q24 q25 q31)) :); (Transfer.tr_eq _ _ (inflate p (perm σ)) (perm q30) _ _ q45 q46 :) :); have q49 := (@Transfer.tr_ex q23.stage (HPerm S) (fun i => q2
        (q9.run (q15.run (q18.run (q23.run i)))) ≃ q2 (q9.run (q15.run (q18.run (q23.run i))))) (fun (π : Obj.El (HPerm S)) => Eq (α := Op S K G) (inflate p (perm σ)) (perm π)) (fun (i : ShelfModel.Sample) (π : q2 (q9.run (q15.run (q18.run
        (q23.run i)))) ≃ q2 (q9.run (q15.run (q18.run (q23.run i))))) => Eq (α := Matrix (q2 (q9.run (q15.run (q18.run (q23.run i))))) (q2 (q9.run (q15.run (q18.run (q23.run i))))) (MonoidAlgebra K G)) (Port.infM (q10 (q15.run (q18.run
        (q23.run i)))) (DFunLike.coe (F := (q4 (q9.run (q15.run (q18.run (q23.run i)))) → q4 (q9.run (q15.run (q18.run (q23.run i)))) → MonoidAlgebra K G) ≃ Matrix (q4 (q9.run (q15.run (q18.run (q23.run i))))) (q4 (q9.run (q15.run (q18.run
        (q23.run i))))) (MonoidAlgebra K G)) (β := fun (x : q4 (q9.run (q15.run (q18.run (q23.run i)))) → q4 (q9.run (q15.run (q18.run (q23.run i)))) → MonoidAlgebra K G) => Matrix (q4 (q9.run (q15.run (q18.run (q23.run i))))) (q4 (q9.run
        (q15.run (q18.run (q23.run i))))) (MonoidAlgebra K G)) Matrix.of fun (i_1 j : q4 (q9.run (q15.run (q18.run (q23.run i))))) => if i_1 = DFunLike.coe (F := q4 (q9.run (q15.run (q18.run (q23.run i)))) ≃ q4 (q9.run (q15.run (q18.run
        (q23.run i))))) (β := fun (x : q4 (q9.run (q15.run (q18.run (q23.run i))))) => q4 (q9.run (q15.run (q18.run (q23.run i))))) (q16 (q18.run (q23.run i))) j then OfNat.ofNat (nat_lit 1) else OfNat.ofNat (nat_lit 0))) (DFunLike.coe
        (F := (q2 (q9.run (q15.run (q18.run (q23.run i)))) → q2 (q9.run (q15.run (q18.run (q23.run i)))) → MonoidAlgebra K G) ≃ Matrix (q2 (q9.run (q15.run (q18.run (q23.run i))))) (q2 (q9.run (q15.run (q18.run (q23.run i)))))
        (MonoidAlgebra K G)) (β := fun (x : q2 (q9.run (q15.run (q18.run (q23.run i)))) → q2 (q9.run (q15.run (q18.run (q23.run i)))) → MonoidAlgebra K G) => Matrix (q2 (q9.run (q15.run (q18.run (q23.run i))))) (q2 (q9.run (q15.run (q18.run
        (q23.run i))))) (MonoidAlgebra K G)) Matrix.of fun (i_1 j : q2 (q9.run (q15.run (q18.run (q23.run i))))) => if i_1 = DFunLike.coe (β := fun (x : q2 (q9.run (q15.run (q18.run (q23.run i))))) => q2 (q9.run (q15.run (q18.run
        (q23.run i))))) π j then OfNat.ofNat (nat_lit 1) else OfNat.ofNat (nat_lit 0))) q29 q48 :);
        have q53 : (∀ (q50 : ShelfModel.Sample), ∃ (π : q2 (q9.run (q15.run (q18.run (q23.run q50)))) ≃ q2 (q9.run (q15.run (q18.run (q23.run q50))))), Eq (α := Matrix (q2 (q9.run (q15.run (q18.run (q23.run q50))))) (q2 (q9.run (q15.run
          (q18.run (q23.run q50))))) (MonoidAlgebra K G)) (Port.infM (q10 (q15.run (q18.run (q23.run q50)))) (DFunLike.coe (F := (q4 (q9.run (q15.run (q18.run (q23.run q50)))) → q4 (q9.run (q15.run (q18.run
          (q23.run q50)))) → MonoidAlgebra K G) ≃ Matrix (q4 (q9.run (q15.run (q18.run (q23.run q50))))) (q4 (q9.run (q15.run (q18.run (q23.run q50))))) (MonoidAlgebra K G)) (β := fun (x : q4 (q9.run (q15.run (q18.run (q23.run q50)))) → q4
          (q9.run (q15.run (q18.run (q23.run q50)))) → MonoidAlgebra K G) => Matrix (q4 (q9.run (q15.run (q18.run (q23.run q50))))) (q4 (q9.run (q15.run (q18.run (q23.run q50))))) (MonoidAlgebra K G)) Matrix.of fun (i j : q4 (q9.run
          (q15.run (q18.run (q23.run q50))))) => if i = DFunLike.coe (F := q4 (q9.run (q15.run (q18.run (q23.run q50)))) ≃ q4 (q9.run (q15.run (q18.run (q23.run q50))))) (β := fun (x : q4 (q9.run (q15.run (q18.run (q23.run q50))))) => q4
          (q9.run (q15.run (q18.run (q23.run q50))))) (q16 (q18.run (q23.run q50))) j then OfNat.ofNat (nat_lit 1) else OfNat.ofNat (nat_lit 0))) (DFunLike.coe (F := (q2 (q9.run (q15.run (q18.run (q23.run q50)))) → q2 (q9.run (q15.run
          (q18.run (q23.run q50)))) → MonoidAlgebra K G) ≃ Matrix (q2 (q9.run (q15.run (q18.run (q23.run q50))))) (q2 (q9.run (q15.run (q18.run (q23.run q50))))) (MonoidAlgebra K G)) (β := fun (x : q2 (q9.run (q15.run (q18.run
          (q23.run q50)))) → q2 (q9.run (q15.run (q18.run (q23.run q50)))) → MonoidAlgebra K G) => Matrix (q2 (q9.run (q15.run (q18.run (q23.run q50))))) (q2 (q9.run (q15.run (q18.run (q23.run q50))))) (MonoidAlgebra K G)) Matrix.of fun
          (i j : q2 (q9.run (q15.run (q18.run (q23.run q50))))) => if i = DFunLike.coe (β := fun (x : q2 (q9.run (q15.run (q18.run (q23.run q50))))) => q2 (q9.run (q15.run (q18.run (q23.run q50))))) π j then OfNat.ofNat
          (nat_lit 1) else OfNat.ofNat (nat_lit 0))) := (fun (q50 : ShelfModel.Sample) => let q51 := (q15.run (q18.run (q23.run q50)) :); (@q0 (q2 (q9.run q51)) (q4 (q9.run q51)) (q10 q51) (q16 (q18.run (q23.run q50))) (q19 (q23.run q50))
        (q24 q50) :) :); (Transfer.doneBase q23.stage _ (Transfer.finish _ _ q49 q53) :) :); (Transfer.discharge _ _ (DecEqObj S) _ _ q22 q55 :) :); (Transfer.discharge _ _ (DecEqObj A) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ A _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ A _ (Rep.reidx q5 q9) q15))) q56 :) :); (Transfer.discharge _ _ (HPerm A) _ _ q14 q58 :) :); (Transfer.discharge _ _
        (HP S A) _ _ q8 q59 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q60 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q62 :)
      exact Transfer.doneClose _ _ q64); rename_i qi3 qi4; clear S A qi3 perm_on qi4 p σ; intro S A p σ capture capture)
  refine ⟨⟨fun x => p.put x (σ (p.get x)), fun x => p.put x (σ.symm (p.get x)),
    by intro; simp, by intro; simp⟩, ?_⟩
  apply Matrix.ext
  intro x y
  have : p.Fiber x y ∧ p.get x = σ (p.get y) ↔ x = p.put y (σ (p.get y)) :=
    ⟨by rintro ⟨h,k⟩; rw [← k]; exact Eq.symm h.symm,
     by intro h; rw [h]; exact ⟨(p.fiber_put ..).symm, by simp⟩⟩
  simp [Port.infM, Port.vary, ← ite_and, this]

lemma perm_bucket (p : HP S (HFin k)) (hk : std N ∣ k) (i j : Fin N) :
    let b := icomp (bucket N k) (hpGet p)
    ∃ π : HPerm S, (perm π : Op S K G) * block b i = block b j * perm π ∧
      ∃ f, inflate p f = (perm π : Op S K G) := by
  obtain ⟨σ,h⟩ := bucket_perm hk i j
  have e : (perm σ : Op (HFin k) K G) * block (bucket N k) i =
      block (bucket N k) j * perm σ := by
    apply perm_mask
    (suffices q0 : ∀ {k : ℕ} (σ : Fin k ≃ Fin k), (∀ (x : Fin k), bucketStd N k x = i ↔ bucketStd N k (DFunLike.coe σ x) = j) → ∀ (i_1 : Fin k), (fun x => bucketStd N k x = i) i_1 ↔ (fun x => bucketStd N k x = j) (DFunLike.coe σ i_1) from
       (by
        rename_i qi1 _ _ _
        set_option backward.isDefEq.respectTransparency false in
        let q18 := bucket N k
        let q42 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Fin N) (Arr (HFin k) (fixed (Fin N))) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (HFin k)) q18
        have q43 := @block._proof_1 (HFin k) (Fin N) q18 i
        let q44 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Fin N)) (fun ρ => ρ.1.2 → Prop) (fun ρ x => ρ.2 x = i) q42 (IPred (HFin k)) q43
        have q54 := @block._proof_1 (HFin k) (Fin N) q18 j
        let q55 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Fin N)) (fun ρ => ρ.1.2 → Prop) (fun ρ x => ρ.2 x = j) q42 (IPred (HFin k)) q54
        have q75 := fun (q1 : ShelfModel.Stage) => have q73 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 k q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin k) _ (fun i => Fin (q2 i)) (@Transfer.Prog.models_empty q1) q5 :);
          have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin k) _ (fun i => Fin (q2 i)) q6 q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q7 :); have q71 := (fun
          (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → Fin (q2 (q9.run i)) ≃ Fin (q2 (q9.run i))) (q11 : Rep q9.stage σ q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q2 (q9.run i))
          (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q12 :); have q34 := (fun (q14 : Obj.El (HFin k)) (q15 : Reidx q9.stage)
          (q16 : (i : ShelfModel.Sample) → Fin (q2 (q9.run (q15.run i)))) (q17 : Rep q15.stage q14 q16) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin k) _ (fun i => Fin (q2 (q9.run
          (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ k _ _ (@Transfer.Prog.models_empty q15.stage) (@Rep.reidx _ _ _ k _
          (Rep.reidx q3 q9) q15))) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed (Fin N)) _ (fun i => Fin N) q19 (@Transfer.tr_std q15.stage Type (Fin N)) :);
          have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q2 (q9.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q9) q15) :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _
          (@bucket._proof_1 _ qi1 k) _ q21 :); have q23 := (@Transfer.Prog.models_push q15.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (HFin k) (fixed (Fin N))) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
          (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (HFin k)) (fixed (Fin N))) q18 (fun i => ⟨⟨PUnit.unit, Fin (q2 (q9.run (q15.run i)))⟩, Fin N⟩)
          (fun i => bucketStd N (q2 (q9.run (q15.run i)))) q20 q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (HFin k) _ q14 _ q16 q23 q17 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (HFin k)
          (fixed (Fin N)) q18 q14) _ q24 :); have q26 := (Transfer.tr_eq _ _ (ieval q18 q14) _ _ _ q25 (@Transfer.tr_std q15.stage (Fin N) i) :); have q27 := (@ieval._proof_1 (HFin k) (fixed (Fin N)) q18 (HEquiv.eval σ q14) :);
          have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin k) _ (fun i => Fin (q2 (q9.run (q15.run i)))) q19 (@Transfer.Prog.rep_readType _ _ _ _ _ q21) :); have q29 := (Transfer.Prog.models_push _
          (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv (HFin k) (HFin k)) _ σ _ (fun i => q10 (q15.run i)) q28 (Rep.reidx q11 q15) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (HFin k) _ q14 _ q16 q29 q17 :);
          have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 (HFin k) (HFin k) σ q14) _ q30 :); have q32 := (@Transfer.Prog.models_push q15.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ =>
          ρ.1.1.2) (HFin k) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (HFin k) (fixed (Fin N))) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (HFin k)) (fixed (Fin N))) q18) (HEquiv.eval σ q14) (fun i => ⟨⟨⟨PUnit.unit, Fin (q2 (q9.run (q15.run i)))⟩, Fin N⟩, bucketStd N (q2
          (q9.run (q15.run i)))⟩) (fun i => DFunLike.coe (q10 (q15.run i)) (q16 i)) q23 q31 :); have q33 := (Transfer.tr_eq _ _ (ieval q18 (HEquiv.eval σ q14)) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q27 _ q32) (@Transfer.tr_std q15.stage
          (Fin N) j) :); (Transfer.tr_iff _ _ _ _ q26 q33 :) :); have q35 := (Transfer.tr_all (HFin k) _ (fun x => ieval q18 x = std i ↔ ieval q18 (HEquiv.eval σ x) = std j) (fun i_1 x => bucketStd N (q2 (q9.run i_1)) x = i ↔ bucketStd N
          (q2 (q9.run i_1)) (DFunLike.coe (q10 i_1) x) = j) q13 q34 :); have q70 := (fun (q36 : Reidx q9.stage) (q37 : ∀ (i_1 : ShelfModel.Sample) (x : Fin (q2 (q9.run (q36.run i_1)))), bucketStd N (q2 (q9.run
          (q36.run i_1))) x = i ↔ bucketStd N (q2 (q9.run (q36.run i_1))) (DFunLike.coe (q10 (q36.run i_1)) x) = j) => have q66 := (fun (q38 : Obj.El (HFin k)) (q39 : Reidx q36.stage) (q40 : (i : ShelfModel.Sample) → Fin (q2 (q9.run
          (q36.run (q39.run i))))) (q41 : Rep q39.stage q38 q40) => have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q2 (q9.run (q36.run (q39.run i)))) (@Transfer.Prog.models_empty q39.stage) (Rep.reidx
          (Rep.reidx (Rep.reidx q3 q9) q36) q39) :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin k) _ (fun i => Fin (q2
          (q9.run (q36.run (q39.run i))))) (@Transfer.Prog.models_empty q39.stage) q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q47
          (@Transfer.tr_std q39.stage Type Prop) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr (HFin k) (fixed Prop)) _ q44 _ (fun i_1 x => bucketStd N (q2 (q9.run (q36.run (q39.run i_1)))) x = i) q48
          (@Transfer.Prog.rep_read _ _ _ _ q42 _ q43 _ (@Transfer.Prog.models_push _ _ _ _ _ q18 _ _ q47 (@Transfer.Prog.rep_read _ _ _ _ _ _ (@bucket._proof_1 _ qi1 k) _ q45))) :); have q50 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.1.2) (HFin k) _ q38 _ q40 q49 q41 :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (HFin k) (fixed Prop) q44 q38) _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _
          (ieval q44 q38) _ (fun i_1 => bucketStd N (q2 (q9.run (q36.run (q39.run i_1)))) (q40 i_1) = i) (@Transfer.Prog.models_empty q39.stage) q51 :); have q53 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q52 :);
          have q56 := (@ieval._proof_1 (HFin k) (fixed Prop) q55 (HEquiv.eval σ q38) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr (HFin k) (fixed Prop)) _ q55 _ (fun i x => bucketStd N (q2 (q9.run (q36.run
          (q39.run i)))) x = j) q48 (@Transfer.Prog.rep_read _ _ _ _ q42 _ q54 _ (@Transfer.Prog.models_push _ _ _ _ _ q18 _ _ q47 (@Transfer.Prog.rep_read _ _ _ _ _ _ (@bucket._proof_1 _ qi1 k) _ q45))) :);
          have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin k) _ (fun i => Fin (q2 (q9.run (q36.run (q39.run i))))) q47 q46 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv
          (HFin k) (HFin k)) _ σ _ (fun i => q10 (q36.run (q39.run i))) q58 (Rep.reidx (@Rep.reidx _ _ _ σ q10 q11 q36) q39) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (HFin k) _ q38 _ q40 q59 q41 :);
          have q61 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 (HFin k) (HFin k) σ q38) _ q60 :); have q62 := (@Transfer.Prog.models_push q39.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ =>
          ρ.1.1.2) (HFin k) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (HFin k) (fixed Prop)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (HFin k)) (fixed Prop)) q55) (HEquiv.eval σ q38) (fun i => ⟨⟨⟨PUnit.unit, Fin (q2 (q9.run (q36.run (q39.run i))))⟩, Prop⟩, fun x =>
          bucketStd N (q2 (q9.run (q36.run (q39.run i)))) x = j⟩) (fun i => DFunLike.coe (q10 (q36.run (q39.run i))) (q40 i)) q57 q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval q55
          (HEquiv.eval σ q38)) _ (fun i => bucketStd N (q2 (q9.run (q36.run (q39.run i)))) (DFunLike.coe (q10 (q36.run (q39.run i))) (q40 i)) = j) (@Transfer.Prog.models_empty q39.stage) (Transfer.Prog.rep_read _ _ _ _ _ q56 _ q62) :);
          have q64 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q63 :); (Transfer.tr_iff (q38 ∈ q44) (HEquiv.eval σ q38 ∈ q55) _ _ q53 q64 :) :); have q67 := (@Transfer.tr_all q36.stage (HFin k) (fun i => Fin (q2 (q9.run
          (q36.run i)))) (fun i => i ∈ q44 ↔ HEquiv.eval σ i ∈ q55) (fun i_1 i_2 => bucketStd N (q2 (q9.run (q36.run i_1))) i_2 = i ↔ bucketStd N (q2 (q9.run (q36.run i_1))) (DFunLike.coe (q10 (q36.run i_1)) i_2) = j)
          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ k _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ k _ (Rep.reidx q3 q9) q36))) q66 :); have q69 := (Transfer.finish _ _ q67 (fun
          (q68 : ShelfModel.Sample) => q0 _ (q37 q68)) :); (Transfer.doneBase q36.stage _ q69 :) :); (Transfer.dischargeProof _ _ _ h _ q35 q70 :) :); (Transfer.discharge _ _ (HPerm (HFin k)) _ _ q8 q71 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q73 :)
        exact Transfer.doneClose _ _ q75); clear k perm_bucket p hk σ h; intro k σ h)
    exact h
  obtain ⟨π,hπ⟩ := perm_on (K := K) (G := G) p σ
  refine ⟨π, ?_, perm σ, hπ⟩
  simpa only [inflate_mul, inflate_block, hπ] using congrArg (inflate p) e

end Op
end OAI.NumberTheory.ShaFiniteness
