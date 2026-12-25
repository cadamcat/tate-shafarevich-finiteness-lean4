-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Flux.Packing

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

open ScaleSeq
variable [Regime z] {m : Mill z}
namespace Job
variable {p : Job m} {I J : NSA.Obj.{0}} [z.G.Small I] [z.G.Small J]

variable {K : NSA.Obj.{0}} [z.G.Small K]
open Classical Scale

/-- Packing via integer matrices on disjoint coordinates. -/
theorem slots (p : Job m) (h : hcard I * hcard J ≤ hcard K) :
    ∃ f, Packing (fun _ : I => p.deck J) (p.deck K) f := by
  have hi := z.G.small_hFinite I
  have hj := z.G.small_hFinite J
  have hk := z.G.small_hFinite K
  obtain ⟨g,hg⟩ : ∃ g : I ⟶ᵢ J ⟶ᵢ K,
      ∀ i t i' t', g i t = g i' t' → i = i' ∧ t = t' := by
    (suffices q0 : ∀ {I : Type}, Finite I → ∀ {J : Type}, Finite J → ∀ {K : Type}, Finite K → Nat.card I * Nat.card J ≤ Nat.card K → ∃ (g : I → J → K), ∀ (i : I) (t : J) (i' : I) (t' : J), g i t = g i' t' → i = i' ∧ t = t' from (by
        set_option backward.isDefEq.respectTransparency false in
        have q17 := @instMulHy._proof_1 ℕ instMulNat (hcard I) (hcard J)
        let q34 := Arr J K
        have q104 := fun (q1 : ShelfModel.Stage) => have q102 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q4 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
          (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q101 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q99 := (fun (q7 : ShelfModel.Sample → Type)
          (q8 : Rep q5.stage J q7) => have q9 := (Transfer.tr_fact (IsHFinite J) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ q7 (@Transfer.Prog.models_empty _) q8)) :); have q98 := (fun
          (q10 : Reidx q5.stage) (q11 : ∀ (i : ShelfModel.Sample), Finite (q7 (q10.run i))) => have q96 := (fun (q12 : ShelfModel.Sample → Type) (q13 : Rep q10.stage K q12) => have q14 := (Transfer.tr_fact (IsHFinite K) _
          (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ K _ q12 (@Transfer.Prog.models_empty _) q13)) :); have q95 := (fun (q15 : Reidx q10.stage) (q16 : ∀ (i : ShelfModel.Sample), Finite (q12
          (q15.run i))) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run (q10.run (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q5) q10) q15) :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 I) _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard I) _ (fun i => Nat.card (q2 (q5.run (q10.run
          (q15.run i))))) (@Transfer.Prog.models_empty q15.stage) q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q7 (q10.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage)
          (Rep.reidx (Rep.reidx q8 q10) q15) :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 J) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard J) _ (fun i => Nat.card (q7 (q10.run
          (q15.run i)))) q20 q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard I * hcard J) _ (fun i => Nat.card (q2 (q5.run (q10.run (q15.run i)))) * Nat.card (q7 (q10.run (q15.run i))))
          (@Transfer.Prog.models_empty q15.stage) (Transfer.Prog.rep_read _ _ _ _ _ q17 _ q23) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ K _ (fun i => q12 (q15.run i))
          (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q13 q15) :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 K) _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard K) _ (fun i =>
          Nat.card (q12 (q15.run i))) q24 q26 :); have q28 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q27 :); have q94 := (fun (q29 : Reidx q15.stage) (q30 : ∀ (i : ShelfModel.Sample), Nat.card (q2 (q5.run (q10.run (q15.run
          (q29.run i))))) * Nat.card (q7 (q10.run (q15.run (q29.run i)))) ≤ Nat.card (q12 (q15.run (q29.run i)))) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q7 (q10.run (q15.run
          (q29.run i)))) (@Transfer.Prog.models_empty q29.stage) (Rep.reidx (Rep.reidx (Rep.reidx q8 q10) q15) q29) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ K _ (fun i => q12 (q15.run
          (q29.run i))) q31 (Rep.reidx (Rep.reidx q13 q15) q29) :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q32 :); have q35 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q10) q15) q29 :);
          have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run (q10.run (q15.run (q29.run i))))) (@Transfer.Prog.models_empty q29.stage) q35 :);
          have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q34 _ (fun i => q7 (q10.run (q15.run (q29.run i))) → q12 (q15.run (q29.run i))) q36 q33 :); have q38 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q37 :); have q88 := (fun (q39 : NSA.Obj.El (Arr I q34)) (q40 : Reidx q29.stage) (q41 : (i : ShelfModel.Sample) → q2 (q5.run (q10.run (q15.run (q29.run (q40.run i))))) → q7 (q10.run (q15.run (q29.run
          (q40.run i)))) → q12 (q15.run (q29.run (q40.run i)))) (q42 : Rep q40.stage q39 q41) => have q86 := (fun (q43 : NSA.Obj.El I) (q44 : Reidx q40.stage) (q45 : (i : ShelfModel.Sample) → q2 (q5.run (q10.run (q15.run (q29.run (q40.run
          (q44.run i))))))) (q46 : Rep q44.stage q43 q45) => have q84 := (fun (q47 : NSA.Obj.El J) (q48 : Reidx q44.stage) (q49 : (i : ShelfModel.Sample) → q7 (q10.run (q15.run (q29.run (q40.run (q44.run (q48.run i)))))))
          (q50 : Rep q48.stage q47 q49) => have q82 := (fun (q51 : NSA.Obj.El I) (q52 : Reidx q48.stage) (q53 : (i : ShelfModel.Sample) → q2 (q5.run (q10.run (q15.run (q29.run (q40.run (q44.run (q48.run (q52.run i)))))))))
          (q54 : Rep q52.stage q51 q53) => have q55 := (Rep.reidx (@Rep.reidx _ _ _ J _ (@Rep.reidx _ _ _ J _ (@Rep.reidx _ _ _ J _ (Rep.reidx (Rep.reidx (Rep.reidx q8 q10) q15) q29) q40) q44) q48) q52 :); have q60 := (Rep.reidx
          (@Rep.reidx _ _ _ K _ (@Rep.reidx _ _ _ K _ (@Rep.reidx _ _ _ K _ (Rep.reidx (Rep.reidx q13 q15) q29) q40) q44) q48) q52 :); have q63 := (Rep.reidx (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _
          (@Rep.reidx _ _ _ I _ q35 q40) q44) q48) q52 :); have q80 := (fun (q56 : NSA.Obj.El J) (q57 : Reidx q52.stage) (q58 : (i : ShelfModel.Sample) → q7 (q10.run (q15.run (q29.run (q40.run (q44.run (q48.run (q52.run (q57.run i)))))))))
          (q59 : Rep q57.stage q56 q58) => have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q7 (q10.run (q15.run (q29.run (q40.run (q44.run (q48.run (q52.run (q57.run i)))))))))
          (@Transfer.Prog.models_empty q57.stage) (@Rep.reidx _ _ _ J _ q55 q57) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ K _ (fun i => q12 (q15.run (q29.run (q40.run (q44.run (q48.run
          (q52.run (q57.run i)))))))) q61 (Rep.reidx q60 q57) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run (q10.run (q15.run (q29.run (q40.run (q44.run (q48.run (q52.run
          (q57.run i)))))))))) (@Transfer.Prog.models_empty q57.stage) (Rep.reidx q63 q57) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q34 _ (fun i => q7 (q10.run (q15.run (q29.run (q40.run
          (q44.run (q48.run (q52.run (q57.run i)))))))) → q12 (q15.run (q29.run (q40.run (q44.run (q48.run (q52.run (q57.run i)))))))) q64 (@Transfer.Prog.rep_readType _ _ _ _ _ q62) :); have q66 := (Rep.reidx (@Rep.reidx _ _ _ q39 _
          (@Rep.reidx _ _ _ q39 _ (@Rep.reidx _ _ _ q39 q41 q42 q44) q48) q52) q57 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I q34) _ q39 _ (fun i => q41 (q44.run (q48.run (q52.run (q57.run i))))) q65 q66 :);
          have q68 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q43 _ (fun i => q45 (q48.run (q52.run (q57.run i)))) q67 (@Rep.reidx _ I _ q43 _ (@Rep.reidx _ I _ q43 _ (@Rep.reidx _ I _ q43 q45 q46 q48) q52) q57) :);
          have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q34 q39 q43) _ q68 :); have q70 := (@Transfer.Prog.models_push q57.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q34 (Transfer.Prog.push
          ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty J) K) (ieval q39 q43) (fun i => ⟨⟨PUnit.unit, q7 (q10.run (q15.run
          (q29.run (q40.run (q44.run (q48.run (q52.run (q57.run i))))))))⟩, q12 (q15.run (q29.run (q40.run (q44.run (q48.run (q52.run (q57.run i)))))))⟩) (fun i => q41 (q44.run (q48.run (q52.run (q57.run i)))) (q45 (q48.run (q52.run
          (q57.run i))))) q62 q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ q47 _ (fun i => q49 (q52.run (q57.run i))) q70 (@Rep.reidx _ J _ q47 _ (@Rep.reidx _ J _ q47 q49 q50 q52) q57) :);
          have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J K (ieval q39 q43) q47) _ q71 :); have q73 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q34 q39 q51) _ (@Transfer.Prog.models_push _ _ _ I _ q51 _ _ q67
          (@Rep.reidx _ I _ q51 q53 q54 q57)) :); have q74 := (@Transfer.Prog.models_push q57.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q34 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
          (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty J) K) (ieval q39 q51) (fun i => ⟨⟨PUnit.unit, q7 (q10.run (q15.run (q29.run (q40.run (q44.run (q48.run (q52.run
          (q57.run i))))))))⟩, q12 (q15.run (q29.run (q40.run (q44.run (q48.run (q52.run (q57.run i)))))))⟩) (fun i => q41 (q44.run (q48.run (q52.run (q57.run i)))) (q53 (q57.run i))) q62 q73 :); have q75 := (Transfer.Prog.models_push _
          (fun ρ => ρ.1.1.2) J _ q56 _ q58 q74 q59 :); have q76 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J K (ieval q39 q51) q56) _ q75 :); have q77 := (Transfer.tr_eq _ _ (ieval (ieval q39 q43) q47) (ieval
          (ieval q39 q51) q56) _ _ q72 q76 :); have q78 := (Transfer.tr_eq _ _ _ _ _ _ (@Rep.reidx _ I _ q43 _ (@Rep.reidx _ I _ q43 _ (@Rep.reidx _ I _ q43 q45 q46 q48) q52) q57) (@Rep.reidx _ I _ q51 q53 q54 q57) :);
          have q79 := (Transfer.tr_and _ _ _ _ q78 (@Transfer.tr_eq _ J _ q47 q56 _ q58 (@Rep.reidx _ J _ q47 _ (@Rep.reidx _ J _ q47 q49 q50 q52) q57) q59) :); (Transfer.tr_arrow _ _ _ _ q77 q79 :) :); (Transfer.tr_all _ _ (fun t' => ieval
          (ieval q39 q43) q47 = ieval (ieval q39 q51) t' → q43 = q51 ∧ q47 = t') (fun i t' => q41 (q44.run (q48.run (q52.run i))) (q45 (q48.run (q52.run i))) (q49 (q52.run i)) = q41 (q44.run (q48.run (q52.run i))) (q53 i) t' → q45 (q48.run
          (q52.run i)) = q53 i ∧ q49 (q52.run i) = t') q55 q80 :) :); (Transfer.tr_all _ _ (fun i' => ∀ (t' : NSA.Obj.El J), ieval (ieval q39 q43) q47 = ieval (ieval q39 i') t' → q43 = i' ∧ q47 = t') (fun i i' => ∀ (t' : q7 (q10.run
          (q15.run (q29.run (q40.run (q44.run (q48.run i))))))), q41 (q44.run (q48.run i)) (q45 (q48.run i)) (q49 i) = q41 (q44.run (q48.run i)) i' t' → q45 (q48.run i) = i' ∧ q49 i = t') (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _
          (@Rep.reidx _ _ _ I _ q35 q40) q44) q48) q82 :) :); (Transfer.tr_all _ _ (fun t => ∀ (i' : NSA.Obj.El I) (t' : NSA.Obj.El J), ieval (ieval q39 q43) t = ieval (ieval q39 i') t' → q43 = i' ∧ t = t') (fun i t => ∀ (i' : q2 (q5.run
          (q10.run (q15.run (q29.run (q40.run (q44.run i))))))) (t' : q7 (q10.run (q15.run (q29.run (q40.run (q44.run i)))))), q41 (q44.run i) (q45 i) t = q41 (q44.run i) i' t' → q45 i = i' ∧ t = t') (@Rep.reidx _ _ _ J _
          (@Rep.reidx _ _ _ J _ (Rep.reidx (Rep.reidx (Rep.reidx q8 q10) q15) q29) q40) q44) q84 :) :); (Transfer.tr_all _ _ (fun i => ∀ (t : NSA.Obj.El J) (i' : NSA.Obj.El I) (t' : NSA.Obj.El J), ieval (ieval q39 i) t = ieval
          (ieval q39 i') t' → i = i' ∧ t = t') (fun i i_1 => ∀ (t : q7 (q10.run (q15.run (q29.run (q40.run i))))) (i' : q2 (q5.run (q10.run (q15.run (q29.run (q40.run i)))))) (t' : q7 (q10.run (q15.run (q29.run
          (q40.run i))))), q41 i i_1 t = q41 i i' t' → i_1 = i' ∧ t = t') (@Rep.reidx _ _ _ I _ q35 q40) q86 :) :); have q89 := (@Transfer.tr_ex q29.stage (Arr I q34) (fun i => q2 (q5.run (q10.run (q15.run (q29.run i)))) → q7 (q10.run
          (q15.run (q29.run i))) → q12 (q15.run (q29.run i))) (fun g => ∀ (i : NSA.Obj.El I) (t : NSA.Obj.El J) (i' : NSA.Obj.El I) (t' : NSA.Obj.El J), ieval (ieval g i) t = ieval (ieval g i') t' → i = i' ∧ t = t') (fun i g => ∀ (i_1 : q2
          (q5.run (q10.run (q15.run (q29.run i))))) (t : q7 (q10.run (q15.run (q29.run i)))) (i' : q2 (q5.run (q10.run (q15.run (q29.run i))))) (t' : q7 (q10.run (q15.run (q29.run i)))), g i_1 t = g i' t' → i_1 = i' ∧ t = t') q38 q88 :);
          have q92 := (fun (q90 : ShelfModel.Sample) => q0 (q6 (q10.run (q15.run (q29.run q90)))) (q11 (q15.run (q29.run q90))) (q16 (q29.run q90)) (q30 q90) :); (Transfer.doneBase q29.stage _ (Transfer.finish _ _ q89 q92) :) :);
          (Transfer.dischargeProof _ _ _ h _ q28 q94 :) :); (Transfer.dischargeProof _ _ _ hk _ q14 q95 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10.stage (Type 1) Type) q96 :) :);
          (Transfer.dischargeProof _ _ _ hj _ q9 q98 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5.stage (Type 1) Type) q99 :) :); (Transfer.dischargeProof _ _ _ hi _ q4 q101 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q102 :)
        exact Transfer.doneClose _ _ q104); rename_i qc2 qc1 qc0; clear I J qc2 qc1 K qc0 slots h hi hj hk; intro I hi J hj K hk h)
    rw [← Nat.card_prod] at h
    let e := (Finite.equivFin (I × J)).toEmbedding.trans
      ((Fin.castLEEmb h).trans (Finite.equivFin K).symm.toEmbedding)
    exact ⟨fun i t => e (i,t),fun _ _ _ _ u => Prod.mk.inj (e.injective u)⟩
  let pick (i : I) := MatZ.pick (hp := by exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (legal_ieval_const (ieval g i) J_1) a) z.G (fun t => g i t)
  let run (i) := Hom.actZ le_rfl p.V (pick i).transpose
  have : Legal run := by unfold run pick; (set_option backward.isDefEq.respectTransparency false in
                                           rename_i qi1 _ qi2 qi3
                                           let q6 := internalSpace Dyn
                                           have q7 := Input.instLightGMarks z
                                           let q8 := m.C
                                           have q12 := @le_rfl Scale instDistribLatticeOfLinearOrder.toSemilatticeInf.toPreorder z.G
                                           let q15 := p.V
                                           have q55 := @legal_ieval_const J K
                                           exact fun (q1 : Probe) => have q54 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El I) (q5 : Plot q4) => have q9 := (Plot.app (@Hom.legal_actZ z.G
                                             (Input.sig z) q8 z.G q2) (@legal_auto _ _ _ indexAllLegal K q2) :); have q10 := (Plot.app q9 (@legal_auto _ _ _ indexAllLegal J q2) :); have q13 := (plot_proof (fun (q11 : NSA.Obj.El q2.obj) =>
                                             q12) :); have q14 := (@Plot.app _ _ _ _ _ _ _ _ q10 (fun (q11 : NSA.Obj.El q2.obj) => q12) q13 :); have q16 := (@legal_auto _ _ _ (@Obj.instAllLegal z.G (Input.sig z) q8) q15 q2 :);
                                             have q18 := (plot_proof (fun (q17 : NSA.Obj.El q2.obj) => qi3) :); have q19 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q14 q16) (fun (q17 : NSA.Obj.El q2.obj) => qi3) q18 :); have q21 := (plot_proof
                                             (fun (q20 : NSA.Obj.El q2.obj) => qi2) :); have q22 := (@Plot.app _ _ _ _ _ _ _ _ q19 (fun (q20 : NSA.Obj.El q2.obj) => qi2) q21 :); have q23 := (@Plot.app _ _ _ _ _ _ _ _ q22 (fun
                                             (q17 : NSA.Obj.El q2.obj) => qi3) q18 :); have q24 := (@Plot.app _ _ _ _ _ _ _ _ q23 (fun (q20 : NSA.Obj.El q2.obj) => qi2) q21 :); have q25 := (Plot.app (@MatZ.legal_transpose z.G q2)
                                             (@legal_auto _ _ _ indexAllLegal J q2) :); have q26 := (Plot.app q25 (@legal_auto _ _ _ indexAllLegal K q2) :); have q27 := (@Plot.app _ _ _ _ _ _ _ _ q26 (fun (q20 : NSA.Obj.El q2.obj) =>
                                             qi2) q21 :); have q28 := (@Plot.app _ _ _ _ _ _ _ _ q27 (fun (q17 : NSA.Obj.El q2.obj) => qi3) q18 :); have q29 := (Plot.app (@MatZ.legal_pick z.G q2) (@legal_auto _ _ _ indexAllLegal J q2) :);
                                             have q30 := (Plot.app q29 (@legal_auto _ _ _ indexAllLegal K q2) :); have q31 := (@Plot.app _ _ _ _ _ _ _ _ q30 (fun (q20 : NSA.Obj.El q2.obj) => qi2) q21 :);
                                             have q32 := (@Plot.app _ _ _ _ _ _ _ _ q31 (fun (q17 : NSA.Obj.El q2.obj) => qi3) q18 :); have q41 := (fun (q33 : Probe) (q34 : NSA.Obj.El (Arr q33.obj q2.obj))
                                             (q35 : NSA.Obj.El q33.obj → NSA.Obj.El J) (q36 : Plot q35) => have q37 := (Plot.app (legal_ieval q33) (@legal_auto _ _ _ indexAllLegal J q33) :); have q38 := (Plot.app q37
                                             (@legal_auto _ _ _ indexAllLegal K q33) :); have q39 := (Plot.app (@legal_ieval_const q33.obj q2.obj q34 q33) (plot_id q33) :); have q40 := (Plot.app (@legal_ieval_const I (Arr J K) g q33)
                                             (Plot.app (Plot.asLegal q5 q33) q39) :); (Plot.app (Plot.app q38 q40) q36 :) :); have q42 := (@plot_fun q2 (fun i => NSA.Obj.El J) (fun i x => NSA.Obj.El K) q6 q6 (fun i =>
                                             instLawElInternalSpaceDyn J) (fun i x => instLawElInternalSpaceDyn K) (fun i t => ieval (ieval g (q4 i)) t) q41 :); have q52 := (fun (q43 : NSA.Obj.El q2.obj) (q44 : Probe) => have q50 := (fun
                                             (q45 : Probe) (q46 : NSA.Obj.El (Arr q45.obj q44.obj)) (q47 : NSA.Obj.El q45.obj → NSA.Obj.El J) (q48 : Plot q47) => Plot.app (@legal_ieval_const J K (ieval g (q4 q43)) q45) q48 :);
                                             (@plot_fun q44 (fun i => NSA.Obj.El J) (fun i x => NSA.Obj.El K) q6 q6 (fun i => instLawElInternalSpaceDyn J) (fun i x => instLawElInternalSpaceDyn K) (fun i t => ieval (ieval g
                                             (q4 q43)) t) q50 :) :); have q53 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q32 q42) q52 (@plot_proof q2 _ q52) :); (Plot.app q24 (Plot.app q28 q53) :) :);
                                             (@plot_fun q1 (fun i => NSA.Obj.El I) (fun i x => Hom (Obj.pow q15 J) (Obj.pow q15 K)) q6 q8.zoneSpace (fun i => instLawElInternalSpaceDyn I) (fun i x => Hom.instLawZoneSpace) (fun i i_1 =>
                                                Hom.actZ q12 q15 (MatZ.transpose (MatZ.pick z.G (fun t => ieval (ieval g i_1) t) fun I_1 => plot_fun fun J_1 r x a => Plot.app (q55 (ieval g i_1) J_1) a))) q54 :))
  refine ⟨Hom.copi run, by exact fun I_1 => plot_fun fun J_1 r x a => legal_auto (deck p J) J_1, fun i => ?_, fun i => ?_⟩
  · rw [Hom.copi_comp_single (hA := by exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (Seat.legal_X p J_1) (legal_auto (deck p J) J_1)) (hf := by exact fun I => this I)]; exact Moves.actZ ..
  refine ⟨_,Moves.actZ p.base le_rfl (pick i), ?_⟩
  refine Hom.pi_left_ext (hA := by exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (Seat.legal_X p J_1) (legal_auto (deck p J) J_1)) ?_
  intro i'
  rw [Hom.comp_assoc, Hom.copi_comp_single (hA := by exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (Seat.legal_X p J_1) (legal_auto (deck p J) J_1)) (hf := by exact fun I => this I)]
  unfold run
  rw [← Hom.actZ_comp]
  by_cases e : i = i'
  · subst i'
    have eq : (pick i).comp (pick i).transpose = MatZ.id z.G J := by
      apply MatZ.eq_of_entries; intro t u
      rw [MatZ.pick_comp_entry,MatZ.transpose_entry,MatZ.pick_entry,MatZ.id_entry]
      by_cases eq : t = u
      · subst u; rw [if_pos rfl,if_pos rfl]
      · rw [if_neg (fun h => eq (hg _ _ _ _ h).2.symm),if_neg eq]
    rw [eq, Hom.actZ_id]
    apply Hom.ext
    exact of_eq_true
            (Eq.trans
              (forall_congr fun x =>
                Eq.trans
                  (congr (congrArg Eq (Hom.id_apply x))
                    (Eq.trans
                      (Hom.comp_apply (Hom.eval (fun i => Obj.pow p.V J) i)
                        (Hom.single (fun i => Obj.pow p.V J) i) x)
                      (Hom.eval_single_self
                        (id fun I_1 => plot_fun fun J_1 r x a => legal_auto (Obj.pow p.V J) J_1))))
                  (eq_self x))
              (implies_true (HX.Obj.El (Obj.pow p.V J) ⊤)))
  · have eq : (pick i).comp (pick i').transpose = 0 := by
      apply MatZ.eq_of_entries; intro t u
      rw [MatZ.pick_comp_entry,MatZ.transpose_entry,MatZ.pick_entry,MatZ.zero_entry]
      exact if_neg (fun h => e (hg _ _ _ _ h).1.symm)
    rw [eq, Hom.actZ_zero]
    apply Hom.ext
    intro x; rw [Hom.zero_apply, Hom.comp_apply, Hom.eval_apply]
    symm
    exact Hom.eval_single_of_ne (hA := by exact fun I_1 => plot_fun fun J_1 r x a => legal_auto (deck p J).X J_1) e
