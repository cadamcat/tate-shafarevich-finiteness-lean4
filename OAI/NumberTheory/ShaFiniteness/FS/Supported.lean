-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.FS.Spec

/-!
# Stability for operators with controlled support
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits NSA Stage Obj

variable {S : NSA.Obj.{0}} [HIdx S] {K G : Type} [Field K] [Group G]
  {n : ℕˢ} {f : Op S K G} {H H' : Set G}

namespace Op

omit [HIdx S] [Group G] in
lemma Supported.inter (h : f.Supported H) (h' : f.Supported H') : f.Supported (H ∩ H') := by
  (suffices q0 : ∀ {S : Type} {f : Matrix S S (MonoidAlgebra K G)}, (∀ (i j : S) (g : G), DFunLike.coe (f i j).coeff g ≠ 0 → g ∈ H) → (∀ (i j : S) (g : G), DFunLike.coe (f i j).coeff g ≠ 0 → g ∈ H') → ∀ (i j : S) (g : G), DFunLike.coe
     (f i j).coeff g ≠ 0 → g ∈ H ∩ H' from (by
      rename_i qi1
      set_option backward.isDefEq.respectTransparency false in
      have q31 := fun (q1 : ShelfModel.Stage) => have q29 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
        (MonoidAlgebra K G)) _ _ q5 :); have q28 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run i)) (q2 (q7.run i)) (MonoidAlgebra K G)) (q9 : Rep q7.stage f q8) => have q10 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G))
        (opObj S K G) _ f _ q8 q10 q9 :); have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i j : ρ.1.2) (g : G), DFunLike.coe (ρ.2 i j).coeff g ≠ 0 → g ∈ H) _ _ q11 :); have q27 := (fun (q13 : Reidx q7.stage)
        (q14 : ∀ (i : ShelfModel.Sample) (i_1 j : q2 (q7.run (q13.run i))) (g : G), DFunLike.coe (q8 (q13.run i) i_1 j).coeff g ≠ 0 → g ∈ H) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _
        (fun i => q2 (q7.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q7) q13) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) _ f _ (fun i => q8
        (q13.run i)) q15 (@Rep.reidx _ _ _ f q8 q9 q13) :); have q17 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i j : ρ.1.2) (g : G), DFunLike.coe (ρ.2 i j).coeff g ≠ 0 → g ∈ H') _ _ q16 :); have q26 := (fun (q18 : Reidx q13.stage)
        (q19 : ∀ (i : ShelfModel.Sample) (i_1 j : q2 (q7.run (q13.run (q18.run i)))) (g : G), DFunLike.coe (q8 (q13.run (q18.run i)) i_1 j).coeff g ≠ 0 → g ∈ H') => have q20 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ S _ (fun i => q2 (q7.run (q13.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q13) q18) :); have q21 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) _ f _ (fun i => q8 (q13.run (q18.run i))) q20 (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f q8 q9 q13) q18) :); have q22 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i j : ρ.1.2)
        (g : G), DFunLike.coe (ρ.2 i j).coeff g ≠ 0 → g ∈ H ∩ H') _ _ q21 :); have q24 := (fun (q23 : ShelfModel.Sample) => q0 (q14 (q18.run q23)) (q19 q23) :); (Transfer.doneBase q18.stage _ (Transfer.finish (Supported f
        (H ∩ H')) _ q22 q24) :) :); (Transfer.dischargeProof _ _ _ h' _ q17 q26 :) :); (Transfer.dischargeProof _ _ _ h _ q12 q27 :) :); (Transfer.discharge _ _ (opObj S K G) _ _ q6 q28 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q29 :)
      exact Transfer.doneClose _ _ q31); clear S f inter h h'; intro S f h h')
  exact fun _ _ _ hz => ⟨h _ _ _ hz, h' _ _ _ hz⟩

omit [HIdx S] [Group G] in
lemma Supported.finset (h : f.Supported H) (hf : f.FiniteSupport) :
    ∃ s : Finset G, ↑s ⊆ H ∧ f.Supported s := by
  obtain ⟨s,hs,h'⟩ := hf
  exact ⟨(hs.inter_of_right H).toFinset, by simp, by simpa using h.inter h'⟩

lemma Supported.commute_gate (h : f.Supported H) (hf : f.FiniteSupport)
    {g : G} (hg : ∀ g' ∈ H, Commute g' g) :
    Commute f (gate g) := by
  obtain ⟨s, hs, he⟩ := h.finset hf
  rw [he.expand]
  apply Commute.sum_left
  intro g' hg'
  apply ((pure_piece f g').commute g).mul_left
  rw [Commute, SemiconjBy, ← gate_mul, ← gate_mul, (hg g' (hs hg')).eq]

end Op

open Op
variable [NumberField K] [Fits S n] {C : Stage} {V : C.Obj}
  {act : Op S K G → (V ⟶ₒ V)}

lemma SpecAction.Stable.supported {U : V.Cut} (h : Stable n act U) (ha : SpecAction n act)
    (hf : f.Rat n) (hs : f.Supported H)
    (hg : ∀ g ∈ H, (act (gate g)).Stable U) :
    (act f).Stable U := by
  obtain ⟨s, hsub, he⟩ := hs.finset hf.supp
  rw [he.expand, ha.sum (fun _ _ => (hf.piece _).mul (rat_gate _))]
  apply Hom.Stable.sum
  intro g hgs
  rw [ha.mul (hf.piece g) (rat_gate _)]
  exact Hom.Stable.mul (h (hf.piece _) (pure_piece ..)) (hg g (hsub hgs))

end OAI.NumberTheory.ShaFiniteness
