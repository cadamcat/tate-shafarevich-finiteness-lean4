-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Play.Predict

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C}
open Gain

def lineVar (r t : ℝˢ) (v : Weights) (j : ℕˢ) : ℝˢ :=
  Transfer.Prog.read ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℝ) × ℕ) × ℕ) × ℝ) × (Fin (delta% (delta% (delta% ρ.1).1).2) → ℤ)) (fun ρ => ℝ) (fun ρ => (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) * ∑ i, if
    (delta% (delta% (delta% ρ.1).1).2) ≤ i.val then ((delta% (delta% ρ.1).2) * Int.cast ((delta% ρ.2) i)) ^ 2 else 0) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × ℝ) × ℕ) × ℕ) × ℝ) (fun ρ => Fin
    (delta% (delta% (delta% ρ.1).1).2) → ℤ) Weights (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℝ) × ℕ) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℝ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
    ((_ : PUnit.{1}) × ℝ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty r) (QN 506000000)) j) t) v) (fixed ℝ) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q33 := fun (q1 : ShelfModel.Stage) => have q31 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 r q2) => have q29 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 j q4) => have q27 := (fun (q6 : ShelfModel.Sample → ℝ)
         (q7 : Rep q1 t q6) => have q25 := (fun (q8 : ShelfModel.Sample → ℕ) (q9 : Rep q1 (QN 506000000) q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q8 (@Transfer.Prog.models_empty q1) q9 :);
         have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bank _ (fun i => Fin (q8 i)) (@Transfer.Prog.models_empty q1) q11 :);
         have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i => ℤ) q12 (@Transfer.tr_std q1 Type ℤ) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :);
         have q24 := (fun (q15 : Reidx q1) (q16 : (i : ShelfModel.Sample) → Fin (q8 (q15.run i)) → ℤ) (q17 : Rep q15.stage v q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ r _ (fun i => q2 (q15.run i))
         (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q3 q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 506000000) _ (fun i => q8 (q15.run i)) q18 (Rep.reidx q9 q15) :);
         have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ (fun i => q4 (q15.run i)) q19 (Rep.reidx q5 q15) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ t _ (fun i => q6 (q15.run i)) q20
         (Rep.reidx q7 q15) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.2 → ℤ) Weights _ v _ q16 q21 q17 :); have q23 := (Transfer.Prog.fits _ (fun ρ => ℝ) ((fun ρ => ρ.1.1.1.1.2 * ∑ i, if ρ.1.1.2 ≤ i.val then
         (ρ.1.2 * Int.cast (ρ.2 i)) ^ 2 else 0 : ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℝ) × ℕ) × ℕ) × ℝ) × (Fin ρ.1.1.2 → ℤ) → ℝ)) :) _ (fixed ℝ) _ q22 (@Transfer.tr_std q15.stage Type ℝ) :); (Transfer.doneBase q15.stage _ q23 :) :);
         (Transfer.discharge _ _ Weights _ _ q14 q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q27 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q31 :)
       exact Transfer.doneClose _ _ q33))

/-- Short active linear program scaled by gain g, targeting sd.
Coefficients valid; O(J) steps with scaled coefficients O(1/sqrt J),
allowing accuracy-moderate factors. -/
structure Walk (f : Fuel) (g : Gain) (v : Weights) (n : ℕˢ) (sd : ℝˢ) : Prop where
  valid : Valid v
  le : n ≤ N
  size : (n : ℝˢ) ≼ₐ[accuracy.v] J
  short (i) : n ≤ hval i → v i = 0
  small (i) : accuracy.Mod (J * (stepGain g (v i)).val^2)
  total : lineVar f.val g.val v 0 = sd^2
  nn : 0 ≤ sd
  bound : accuracy.Mod sd

/-- Heat sd for prefix j: remaining steps plus floor noise. -/
def blur (f : Fuel) (g : Gain) (v : Weights) (j : ℕˢ) :=
  hsqrt (lineVar f.val g.val v j + (δ⁻¹)^2)

theorem legal_blur (f) : Legal (blur f) := by unfold blur; exact fun (I : Probe) => plot_fun fun (J : Probe) (r : NSA.Obj.El (↑J ⟶ᵢ ↑I)) (x : NSA.Obj.El ↑J → Gain) (a : Plot x) => plot_fun fun (J_1 : Probe) (r : NSA.Obj.El (↑J_1 ⟶ᵢ ↑J))
                                                (x_1 : NSA.Obj.El ↑J_1 → NSA.Obj.El Weights) (a : Plot x_1) => plot_fun fun (J_2 : Probe) (r_1 : NSA.Obj.El (↑J_2 ⟶ᵢ ↑J_1)) (x_2 : NSA.Obj.El ↑J_2 → NSA.Obj.El (fixed ℕ)) (a : Plot x_2) =>
                                                Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℝ) (fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (fun (ρ : (_ : PUnit.{1}) × ℝ) => √ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun (ρ : PUnit.{1}) => ℝ)
  (legal_auto Transfer.Prog.empty J_2) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ℝ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push
  ((_ : PUnit.{1}) × ℝ) (fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun (ρ : PUnit.{1}) => ℝ) (legal_auto Transfer.Prog.empty J_2) (Transfer.Prog.plot_read
  ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℝ) × ℕ) × ℕ) × ℝ) × (Fin ρ.1.1.2 → ℤ)) (fun (ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℝ) × ℕ) × ℕ) × ℝ) × (Fin ρ.1.1.2 → ℤ)) => ℝ) (fun
  (ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℝ) × ℕ) × ℕ) × ℝ) × (Fin ρ.1.1.2 → ℤ)) => ρ.1.1.1.1.2 * ∑ i : Fin ρ.1.1.1.2, if ρ.1.1.2 ≤ ↑i then (ρ.1.2 * ↑(ρ.2 i)) ^ 2 else 0) (Transfer.Prog.plot_push
  ((_ : (_ : (_ : (_ : PUnit.{1}) × ℝ) × ℕ) × ℕ) × ℝ) (fun (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℝ) × ℕ) × ℕ) × ℝ) => Fin ρ.1.1.2 → ℤ) (Transfer.Prog.plot_push ((_ : (_ : (_ : PUnit.{1}) × ℝ) × ℕ) × ℕ) (fun
  (ρ : (_ : (_ : (_ : PUnit.{1}) × ℝ) × ℕ) × ℕ) => ℝ) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × ℝ) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℕ) => ℕ) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun
  (ρ : (_ : PUnit.{1}) × ℝ) => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℝ) (fixed ℝ) Transfer.Prog.empty f.val) (QN 506000000)) J_2) ‹Plot x_2›) (Plot.app (legal_val J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2)
  (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))) (legal_auto (δ⁻¹ ^ 2) J_2))))

theorem blur_sq (f g v j) :
    δ⁻¹ ≤ blur f g v j ∧ blur f g v j ^2 =
      lineVar f.val g.val v j + (δ⁻¹)^2 := by
  have : 0 ≤ lineVar f.val g.val v j := by
    have hp := f.pos
    (suffices q0 : ∀ (capture : ℝ), 0 < capture → ∀ (capture_1 j : ℕ) (capture_2 : ℝ) (v : Fin capture_1 → ℤ), 0 ≤ capture * ∑ i, if j ≤ i.val then (capture_2 * Int.cast (v i)) ^ 2 else 0 from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := fixed ℝ
        let q13 := QN 506000000
        have q59 := fun (q27 : ShelfModel.Stage) => have q57 := (fun (q28 : ShelfModel.Sample → ℝ) (q29 : Rep q27 f.val q28) => have q55 := (fun (q30 : ShelfModel.Sample → ℕ) (q31 : Rep q27 j q30) => have q53 := (fun
          (q32 : ShelfModel.Sample → ℝ) (q33 : Rep q27 g.val q32) => have q51 := (fun (q34 : ShelfModel.Sample → ℕ) (q35 : Rep q27 q13 q34) => have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q34
          (@Transfer.Prog.models_empty q27) q35 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bank _ (fun i => Fin (q34 i))
          (@Transfer.Prog.models_empty q27) q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i => ℤ) q38 (@Transfer.tr_std q27 Type ℤ) :);
          have q40 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q39 :); have q50 := (fun (q41 : Reidx q27) (q42 : (i : ShelfModel.Sample) → Fin (q34 (q41.run i)) → ℤ) (q43 : Rep q41.stage v q42) =>
          have q44 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ f.val _ (fun i => q28 (q41.run i)) (@Transfer.Prog.models_empty q41.stage) (Rep.reidx q29 q41) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _
          (fun i => q34 (q41.run i)) q44 (Rep.reidx q35 q41) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ (fun i => q30 (q41.run i)) q45 (Rep.reidx q31 q41) :); have q47 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q4 _ g.val _ (fun i => q32 (q41.run i)) q46 (Rep.reidx q33 q41) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.2 → ℤ) Weights _ v _ q42 q47 q43 :); have q49 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ =>
          ρ.1.1.1.1.2 * ∑ i, if ρ.1.1.2 ≤ i.val then (ρ.1.2 * Int.cast (ρ.2 i)) ^ 2 else 0) _ q4 _ q48 (@Transfer.tr_std q41.stage Type ℝ) :); (Transfer.doneBase q41.stage _ q49 :) :); (Transfer.discharge _ _ Weights _ _ q40 q50 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q27 Type ℕ) q51 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q27 Type ℝ) q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q27 Type ℕ) q55 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q27 Type ℝ) q57 :)
        have q82 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q80 := (fun (q2 : ShelfModel.Sample → ℝ)
          (q3 : Rep q1 f.val q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ f.val _ q2 q5 q3 :); have q7 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q6 :);
          have q79 : (∀ (q8 : Reidx q1), (∀ (i : ShelfModel.Sample), 0 < q2 (q8.run i)) → Transfer.Need q8.stage (Transfer.charge (Transfer.charge (Transfer.charge ShelfModel.Stage.first (std ℝ) g.val) (std ℕ) j) (std ℕ) q13)
            (Transfer.Prog.readProp ((_ : (_ : Unit) × ℝ) × ℝ) (fun ρ => ρ.fst.snd ≤ ρ.snd) (Transfer.Prog.push ((_ : Unit) × ℝ) (fun ρ => ℝ) q4 (Transfer.Prog.push Unit (fun ρ => ℝ) q4 Transfer.Prog.empty 0)
            (lineVar f.val g.val v j)))) := (fun (q8 : Reidx q1) (q9 : ∀ (i : ShelfModel.Sample), 0 < q2 (q8.run i)) => let q10 := (q8.stage :); have q77 := (fun (q11 : ShelfModel.Sample → ℕ) (q12 : Rep q10 q13 q11) =>
          have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q11 (@Transfer.Prog.models_empty q10) q12 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q18 :); have q20 := (Transfer.Prog.models_push _
          (fun ρ => Type) (GermKit.U.standard Type) _ Bank _ (fun i => Fin (q11 i)) (@Transfer.Prog.models_empty q10) q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i => ℤ) q20
          (@Transfer.tr_std q10 Type ℤ) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q21 :); have q75 := (fun (q14 : ShelfModel.Sample → ℕ) (q15 : Rep q10 j q14) => have q73 := (fun (q16 : ShelfModel.Sample → ℝ)
          (q17 : Rep q10 g.val q16) => have q72 := (fun (q23 : Reidx q10) (q24 : (i : ShelfModel.Sample) → Fin (q11 (q23.run i)) → ℤ) (q25 : Rep q23.stage v q24) => have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0)
          (@Transfer.Prog.models_empty q23.stage) (@Transfer.tr_std q23.stage ℝ 0) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ f.val _ (fun i => q2 (q8.run (q23.run i))) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx
          (Rep.reidx q3 q8) q23) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ (fun i => q11 (q23.run i)) q60 (Rep.reidx q12 q23) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _
          (fun i => q14 (q23.run i)) q61 (Rep.reidx q15 q23) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ g.val _ (fun i => q16 (q23.run i)) q62 (Rep.reidx q17 q23) :); have q64 := (Transfer.Prog.models_push _ (fun ρ =>
          Fin ρ.1.1.2 → ℤ) Weights _ v _ q24 q63 q25 :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q59) _ q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (lineVar f.val g.val v j) _ (fun i =>
          q2 (q8.run (q23.run i)) * ∑ i_1, if q14 (q23.run i) ≤ i_1.val then (q16 (q23.run i) * Int.cast (q24 i i_1)) ^ 2 else 0) q26 q65 :); have q67 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q66 :); have q70 := (fun
          (q68 : ShelfModel.Sample) => q0 _ (q9 (q23.run q68)) (q11 (q23.run q68)) (q14 (q23.run q68)) (q16 (q23.run q68)) (q24 q68) :); (Transfer.doneBase q23.stage _ (Transfer.finish _ _ q67 q70) :) :);
          (Transfer.discharge _ _ Weights _ _ q22 q72 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 Type ℝ) q73 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 Type ℕ) q75 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 Type ℕ) q77 :) :); (Transfer.dischargeProof _ _ _ hp _ q7 q79 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q80 :)
        exact Transfer.doneClose _ _ q82); clear v j hp; intro capture hp capture j capture v)
    apply mul_nonneg hp.le; apply Finset.sum_nonneg; intros; split <;> positivity
  unfold blur; (set_option backward.isDefEq.respectTransparency false in
                let q2 := fixed ℝ
                let q3 := δ⁻¹
                let q4 := lineVar f.val g.val v j
                let q5 := q3 ^ 2
                let q6 := q4 + q5
                let q7 := hsqrt q6
                let q8 := q7 ^ 2
                have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                let q10 : Tropic.Kit := { K := NSA.Obj.El q2, field := instFieldHy, order := instLinearOrderHy, strict := q9 }
                let q12 := Tropic.Step.two q10
                let q13 := Tropic.Step.zero q10
                let q14 := Q 503500000
                let q16 := Tropic.Op.sub q10 q3 q7
                have q19 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q10))
                have q20 := @Cash.Proof.preB _ (Tropic.X.NF.setup q10) q3 _ _ _ 1 1 q19
                have q21 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q20 rfl
                have q22 := Tropic.X.NF.mul _ q3 q3 q5 _ _ _ (Tropic.Op.powTwo q10 q3) (Tropic.X.NF.atom q10 q3) (Tropic.X.NF.atom q10 q3) q21
                let q23 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q4 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q10))
                let q24 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q23
                let q25 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q3 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q10))
                let q26 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q25
                have q27 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q24 q26
                have q28 := Tropic.X.NF.add q10 q4 q5 q6 q24 q26 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q26 q24) (@Eq.refl (NSA.Obj.El q2) q6) (Tropic.X.NF.atom q10 q4) q22 q27
                let q29 := max q6 0
                have q30 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q25 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q31 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q23 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                let q32 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q29 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q10))
                let q33 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q32
                have q34 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q33
                have q35 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q31 q34
                have q36 := @Cash.Proof.both _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ _ q30 q35 q34
                have q37 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q10 q29 q6) (Tropic.X.NF.atom q10 q29) q28 q36
                let q38 := Tropic.Op.mul q10 q16 q16
                have q39 := Tropic.X.D.good _ true q38 false _ _ q37 (Tropic.Op.maxX q10 q6 q13)
                have q40 := Tropic.X.D.good q10 true q38 false q4 q24 (Tropic.X.NF.atom q10 q4) this
                let q41 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q25
                have q42 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q41 q33
                have q43 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                let q44 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q23
                have q45 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q44 q33 q24 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) q33 q43 q34
                have q46 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q45 q42
                have q47 := @Cash.Proof.preB _ (Tropic.X.NF.setup q10) q7 _ _ _ 1 1 q19
                have q48 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q47 rfl
                let q49 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q7 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q10))
                let q50 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q49
                let q51 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q7 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q10))
                let q52 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q51
                have q53 := Tropic.X.NF.mul q10 q7 q7 q8 q50 q50 q52 (Tropic.Op.powTwo q10 q7) (Tropic.X.NF.atom q10 q7) (Tropic.X.NF.atom q10 q7) q48
                have q54 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q32 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q55 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q52
                let q56 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q32
                have q57 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q52 q56 q33 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) q52 q54 q55
                have q58 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q10 q8 q29) q53 (Tropic.X.NF.atom q10 q29) q57
                have q59 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q10 q8 q29) (@And.right _ _ (@trop_hsqrt q6)))
                have q60 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q47 rfl
                have q61 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q49
                have q62 := @Cash.Proof.preR (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q3 q49 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) q49 1 q61
                have q63 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q62 (@Eq.refl Bool true)
                let q64 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q51
                let q65 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q3 (nat_lit 1) q49
                have q66 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q64 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q65)
                have q67 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ q60 q63 q66
                let q68 := Tropic.Op.mul q10 q7 q16
                have q69 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q49 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                let q70 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q3 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q10))
                let q71 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q70
                have q72 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q71
                let q73 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q49
                have q74 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q73 q71 q50 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) q71 q69 q72
                have q75 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q10 q3 q7) (Tropic.X.NF.atom q10 q3) (Tropic.X.NF.atom q10 q7) q74
                have q76 := Tropic.X.NF.mul _ q7 _ q68 _ _ _ (@Eq.refl (NSA.Obj.El q2) q68) (Tropic.X.NF.atom q10 q7) q75 q67
                have q80 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q51
                have q81 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) q80 (@Eq.refl Bool true)
                have q82 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q65
                have q83 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q82 (@Eq.refl Bool true)
                let q84 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨0, 2, 0⟩) q51
                let q85 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨2, 0, 0⟩) q65
                have q86 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q84 q85
                have q87 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ q81 q83 q86
                have q89 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q51 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                have q90 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q64 q85
                let q91 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q64 q85
                have q92 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q84 q85 q52 q64 q91 q89 q90
                have q93 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q91 q56
                have q94 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q92 q93
                have q96 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q32 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q97 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q41 q64
                let q98 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q64 q41
                have q99 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q98 q85
                have q100 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q97 q99
                have q101 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q98 q85)
                have q102 := @Cash.Proof.both _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ _ q100 q96 q101
                have q104 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q49
                have q105 := @Cash.Proof.preL (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q3 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) q49 q49 1 q104
                have q106 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q105 (@Eq.refl Bool true)
                let q107 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q65
                have q108 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q107 q26
                have q109 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ q106 q21 q108
                have q110 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q47 rfl
                have q111 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q62 rfl
                have q112 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q52 q107
                have q113 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q73 q71 q73 q52 q107 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q52 q107) q110 q111 q112
                have q114 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q52 q26
                have q115 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q65 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                let q116 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q52 q26
                let q117 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨0, 2, 0⟩) q65
                have q118 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q116 q117
                have q119 := @Cash.Proof.both _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ _ q114 q115 q118
                have q120 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ q113 q109 q119
                have q121 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q51 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q122 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q10))
                have q123 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q64 q41 q52 q26 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) (@Cash.Proof.z
                  (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) q121 q30 q122
                have q124 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q65 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                have q125 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q98 q85 q116 q117 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) (@Cash.Proof.z
                  (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) q123 q124 q122
                have q128 := fun (q15 : ¬Tropic.Good q10 true true q16) => have q18 := (fun (q17 : Tropic.Good q10 false false q16) => q15 (Tropic.Step.of_zero _ _ true q17) :); have q78 := (fun (q77 : ¬Tropic.Good q10 true false q16) =>
                  q15 (Tropic.Step.sign_cover _ _ q77) :); have q79 := (Tropic.Step.prod_sign q10 q7 q16 q68 (@Eq.refl (NSA.Obj.El q2) q68) false false (And.left (trop_hsqrt q6)) (Classical.byContradiction q78) :);
                  have q88 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q38 false _ _ q76 q79) q87 :); have q95 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.good _ _ q38 _ _ _ q58 q59) q88 q94 :);
                  have q103 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q40 q39 q46) q95 q102 :); have q126 := (Tropic.X.D.doneNeg q10 true q38 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q98 q85)
                  (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q116 q117) q103 (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q75 q75 q120) q125 :); have q127 := (Tropic.Step.sign_zero _ _ (@Tropic.Step.square q10 q16 _ rfl) q126 :);
                  (Tropic.Step.prod_nz _ _ _ _ rfl q18 q18 q127 :)
                have q129 := Tropic.X.D.good _ _ q3 _ _ _ q75 (Classical.byContradiction q128)
                have q130 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q70 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q131 := @Cash.Proof.both _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ _ q69 q130 q122
                have q132 := Tropic.X.D.negate q10 true q3 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q73 q71) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q50 (@Cash.Proof.leaf (NSA.Obj.El q2)
                  (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q70)) q129 q131
                have q133 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q70)
                have q134 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q69 q133
                have q136 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q49 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q138 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q70 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q142 := fun (q11 : ¬Tropic.Cmp q10 q12 q3 q7) => have q135 := (Tropic.X.D.small q10 true q3 true q7 q50 (Tropic.X.NF.atom q10 q7) q11 :); have q137 := (Tropic.X.D.plus _ _ _ _ _ _
                  (Tropic.X.D.negate q10 true q3 q50 q73 q135 q136) q132 q134 :); have q139 := (Tropic.X.D.doneNeg _ _ _ _ _ q137 (Tropic.X.NF.atom q10 q3) q138 :); have q140 := (Iff.mp
                  (Tropic.Step.inv_good q10 q14 q3 rfl true true) q139 :); (@Iff.mp (0 < q14) (¬Tropic.Good q10 true true q14) (Tropic.Op.ltNot q10 q13 q14) (@And.left _ _ (@Q_large _)) q140 :)
                have q145 := fun (q143 : Tropic.Good q10 false false q3) => @Iff.mp (0 < q14) (¬Tropic.Good q10 true true q14) (Tropic.Op.ltNot q10 q13 q14) (@And.left _ _ (@Q_large _)) (@Iff.mp _ _
                  (Tropic.Step.inv_good q10 q14 q3 rfl true true) (@Tropic.Step.of_zero q10 q3 _ q143))
                have q146 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q142) q145
                have q147 := Tropic.Step.prod_nz q10 q7 q7 q8 (Tropic.Op.powTwo q10 q7) q146 q146
                have q152 := fun (q148 : Tropic.Good q10 false false q14) => have q149 := (Iff.mpr (Tropic.Step.inv_good q10 q14 q3 rfl false false) q148 :); have q150 := (Iff.mp (Tropic.Step.inv_good q10 q14 q3 rfl true true)
                  (Tropic.Step.of_zero q10 q3 true q149) :); (@Iff.mp (0 < q14) (¬Tropic.Good q10 true true q14) (Tropic.Op.ltNot q10 q13 q14) (@And.left _ _ (@Q_large _)) q150 :)
                let q153 := Tropic.Op.mul q10 q14 q14
                have q154 := Tropic.Step.prod_nz q10 q14 q14 q153 rfl q152 q152
                have q157 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q33
                have q158 := Tropic.X.NF.sub _ _ _ _ _ (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) _ (Tropic.Op.subRow q10 q29 q13) (Tropic.X.NF.atom q10 q29) (@Eq.refl (NSA.Obj.El q2) q13) q157
                have q159 := Tropic.X.D.good _ true q29 false _ _ q158 (Tropic.Op.maxY q10 q6 q13)
                have q160 := Tropic.X.D.donePos _ _ _ _ q159 (Tropic.X.NF.atom q10 q29)
                let q161 := Tropic.Op.mul q10 q29 q153
                have q162 := Tropic.Step.prod_sign _ _ q153 q161 rfl _ false q160 (Tropic.Step.square q10 q14 q153 rfl)
                let q164 := Tropic.Op.sub q10 q8 q6
                have q165 := @Iff.mp _ (Tropic.Good q10 false false (Tropic.Op.sub q10 q8 q29)) (Tropic.Op.eqSub q10 q8 q29) (@And.right _ _ (trop_hsqrt q6))
                have q166 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q41 q52
                have q167 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q44
                have q168 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q44 q33 q56 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) q44 q96 q167
                let q169 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q52 q41
                have q170 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q169 q44
                have q171 := @Cash.Proof.both _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ _ q166 q168 q170
                have q173 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q30 q55
                have q174 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q169 q44 q26 q24 q52 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) q52 q173 q31 q55
                have q175 := Tropic.X.NF.sub q10 q8 q6 q164 q52 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q26 q24) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q169 q44) (Tropic.Op.subRow q10 q8 q6) q53 q28 q174
                have q188 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q64
                have q189 := @Cash.Proof.right1 (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q64 q33 q56 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) q64 q54 q188
                have q190 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q51 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q191 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q52 q56 q64 q33 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) (@Cash.Proof.z
                  (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) q190 q54 q122
                have q192 := Tropic.X.D.good _ _ q8 _ _ _ q58 (Tropic.Step.of_zero _ _ true q165)
                let q194 := Tropic.Op.mul q10 q8 q153
                have q196 := Tropic.Step.square q10 q7 q8 (Tropic.Op.powTwo q10 q7)
                have q197 := Tropic.Step.prod_sign q10 q8 q153 q194 rfl false false q196 (Tropic.Step.square q10 q14 q153 rfl)
                have q199 := fun (q1 : ¬(q3 ≤ q7 ∧ q8 = q6)) => have q178 := (fun (q163 : Tropic.Good q10 false false (Tropic.Op.sub q10 q29 q6)) => have q172 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.good _ _ q164 _ _ _ q37 q163)
                  (Tropic.X.D.good _ _ q164 _ _ _ q58 q165) q171 :); have q176 := (@Iff.mpr _ (Tropic.Good q10 false false q164) (Tropic.Op.eqSub q10 q8 q6) (Tropic.X.D.donePos _ _ _ _ q172 q175) :); have q177 := (And.intro (@Iff.mpr _ _
                  (@Tropic.Op.leSub q10 q3 q7) (Classical.byContradiction q128)) q176 :); (q1 q177 :) :); have q179 := (Tropic.Step.of_zero _ (Tropic.Op.sub q10 q29 q13) true (Tropic.Op.maxComp q10 q6 q13 q178) :);
                  have q180 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q29 _ _ _ q158 q179) q96 :); have q181 := (Tropic.X.D.doneNeg _ _ _ _ _ q180 (Tropic.X.NF.atom q10 q29) q54 :);
                  have q182 := (Tropic.Step.prod_sign _ _ q153 q161 rfl _ false q181 (Tropic.Step.square q10 q14 q153 rfl) :); have q184 := (fun (q156 : ¬Tropic.Good q10 false false q29) => Tropic.Step.prod_nz q10 q29 q153 q161 (@Eq.refl
                  (NSA.Obj.El q2) q161) q156 q154 (Tropic.Step.sign_zero _ _ q162 q182) :); have q186 := (fun (q155 : Tropic.Cmp q10 q12 q8 q29) => Tropic.Step.cmp_link _ _ _ _ q155 q147 (Classical.byContradiction q184) :);
                  have q187 := (Tropic.X.D.small q10 true q8 true q29 q33 (Tropic.X.NF.atom q10 q29) q186 :); have q193 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q187 q96) (Tropic.X.D.negate _ _ _ _ _ q192 q191) q189 :);
                  have q195 := (Tropic.Step.prod_sign _ _ q153 q194 rfl _ false (Tropic.X.D.doneNeg _ _ _ _ _ q193 q53 q121) (Tropic.Step.square q10 q14 q153 rfl) :);
                  (Tropic.Step.prod_nz _ q8 _ _ rfl q147 q154 (Tropic.Step.sign_zero _ _ q197 q195) :)
                exact Classical.byContradiction q199)

variable {f : Fuel} {g : Gain} {v : Weights} {n : ℕˢ} {sd : ℝˢ}

namespace Walk
variable (w : Walk f g v n sd)
include w

theorem soft (j) : accuracy.Mod (blur f g v j) := by
  have k : lineVar f.val g.val v j ≤ lineVar f.val g.val v 0 := by
    have hp := f.pos; (suffices q0 : ∀ (capture : ℝ), (0 < capture) → ∀ (x11 : ℕ), ∀ (x12 : ℕ), ∀ (x13 : ℝ), ∀ {x14 : Fin x11 → ℤ}, @LE.le ℝ _ (capture * ∑ i, if x12 ≤ i.val then (x13 * Int.cast (x14 i)) ^ 2 else 0)
                         (@HMul.hMul ℝ ℝ ℝ _ capture (@Finset.sum (Fin x11) ℝ _ Finset.univ (fun (i : Fin x11) => @ite ℝ (@LE.le ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) i.val) _ ((x13 * Int.cast (x14 i)) ^ 2) 0))) from (by
                          set_option backward.isDefEq.respectTransparency false in
                          let q4 := fixed ℝ
                          let q13 := QN 506000000
                          have q58 := fun (q26 : ShelfModel.Stage) => have q56 := (fun (q27 : ShelfModel.Sample → ℝ) (q28 : Rep q26 f.val q27) => have q54 := (fun (q29 : ShelfModel.Sample → ℕ) (q30 : Rep q26 j q29) => have q52 := (fun
                            (q31 : ShelfModel.Sample → ℝ) (q32 : Rep q26 g.val q31) => have q50 := (fun (q33 : ShelfModel.Sample → ℕ) (q34 : Rep q26 q13 q33) => have q35 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q33
                            (@Transfer.Prog.models_empty q26) q34 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bank _
                            (fun i => Fin (q33 i)) (@Transfer.Prog.models_empty q26) q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i => ℤ) q37 (@Transfer.tr_std q26 Type ℤ) :);
                            have q39 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q38 :); have q49 := (fun (q40 : Reidx q26) (q41 : (i : ShelfModel.Sample) → Fin (q33 (q40.run i)) → ℤ) (q42 : Rep q40.stage v q41) =>
                            have q43 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ f.val _ (fun i => q27 (q40.run i)) (@Transfer.Prog.models_empty q40.stage) (Rep.reidx q28 q40) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                            (fixed ℕ) _ q13 _ (fun i => q33 (q40.run i)) q43 (Rep.reidx q34 q40) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ (fun i => q29 (q40.run i)) q44 (Rep.reidx q30 q40) :);
                            have q46 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ g.val _ (fun i => q31 (q40.run i)) q45 (Rep.reidx q32 q40) :); have q47 := (Transfer.Prog.models_push _ (fun ρ =>
                            Fin ρ.1.1.2 → ℤ) Weights _ v _ q41 q46 q42 :); have q48 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.1.1.1.1.2 * ∑ i, if ρ.1.1.2 ≤ i.val then (ρ.1.2 * Int.cast (ρ.2 i)) ^ 2 else 0) _ q4 _ q47
                            (@Transfer.tr_std q40.stage Type ℝ) :); (Transfer.doneBase q40.stage _ q48 :) :); (Transfer.discharge _ _ Weights _ _ q39 q49 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 Type ℕ) q50 :) :);
                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 Type ℝ) q52 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 Type ℕ) q54 :) :);
                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 Type ℝ) q56 :)
                          have q98 := fun (q66 : ShelfModel.Stage) => have q96 := (fun (q67 : ShelfModel.Sample → ℝ) (q68 : Rep q66 f.val q67) => have q94 := (fun (q69 : ShelfModel.Sample → ℕ) (q70 : @Rep q66 (fixed ℕ) (fun i =>
                            ℕ) 0 q69) => have q92 := (fun (q71 : ShelfModel.Sample → ℝ) (q72 : Rep q66 g.val q71) => have q90 := (fun (q73 : ShelfModel.Sample → ℕ) (q74 : Rep q66 q13 q73) => have q75 := (Transfer.Prog.models_push _
                            (fun ρ => ℕ) (fixed ℕ) _ N _ q73 (@Transfer.Prog.models_empty q66) q74 :); have q76 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q75 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Type)
                            (GermKit.U.standard Type) _ Bank _ (fun i => Fin (q73 i)) (@Transfer.Prog.models_empty q66) q76 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i =>
                            ℤ) q77 (@Transfer.tr_std q66 Type ℤ) :); have q79 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q78 :); have q89 := (fun (q80 : Reidx q66) (q81 : (i : ShelfModel.Sample) → Fin (q73 (q80.run i)) → ℤ)
                            (q82 : Rep q80.stage v q81) => have q83 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ f.val _ (fun i => q67 (q80.run i)) (@Transfer.Prog.models_empty q80.stage) (Rep.reidx q68 q80) :);
                            have q84 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ (fun i => q73 (q80.run i)) q83 (Rep.reidx q74 q80) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => q69
                            (q80.run i)) q84 (Rep.reidx q70 q80) :); have q86 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ g.val _ (fun i => q71 (q80.run i)) q85 (Rep.reidx q72 q80) :); have q87 := (Transfer.Prog.models_push _
                            (fun ρ => Fin ρ.1.1.2 → ℤ) Weights _ v _ q81 q86 q82 :); have q88 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.1.1.1.1.2 * ∑ i, if ρ.1.1.2 ≤ i.val then (ρ.1.2 * Int.cast (ρ.2 i)) ^ 2 else 0) _ q4 _ q87
                            (@Transfer.tr_std q80.stage Type ℝ) :); (Transfer.doneBase q80.stage _ q88 :) :); (Transfer.discharge _ _ Weights _ _ q79 q89 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q66 Type ℕ) q90 :) :);
                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q66 Type ℝ) q92 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q66 Type ℕ) q94 :) :);
                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q66 Type ℝ) q96 :)
                          have q119 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q117 := (fun
                            (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 f.val q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ f.val _ q2 q5 q3 :); have q7 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q6 :);
                            have q116 : (∀ (q8 : Reidx q1), (∀ (i : ShelfModel.Sample), 0 < q2 (q8.run i)) → Transfer.Need q8.stage (Transfer.charge (Transfer.charge (Transfer.charge ShelfModel.Stage.first (std ℝ) g.val) (std ℕ) j)
                              (std ℕ) q13) (Transfer.Prog.readProp ((_ : (_ : Unit) × ℝ) × ℝ) (fun ρ => ρ.fst.snd ≤ ρ.snd) (Transfer.Prog.push ((_ : Unit) × ℝ) (fun ρ => ℝ) q4 (Transfer.Prog.push Unit (fun ρ => ℝ) q4 Transfer.Prog.empty
                              (lineVar f.val g.val v j)) (lineVar f.val g.val v 0)))) := (fun (q8 : Reidx q1) (q9 : ∀ (i : ShelfModel.Sample), 0 < q2 (q8.run i)) => let q10 := (q8.stage :); have q114 := (fun (q11 : ShelfModel.Sample → ℕ)
                            (q12 : Rep q10 q13 q11) => have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q11 (@Transfer.Prog.models_empty q10) q12 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ =>
                            Fin ρ.2) _ _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bank _ (fun i => Fin (q11 i)) (@Transfer.Prog.models_empty q10) q19 :);
                            have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i => ℤ) q20 (@Transfer.tr_std q10 Type ℤ) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ =>
                            ρ.1.2 → ρ.2) _ _ q21 :); have q112 := (fun (q14 : ShelfModel.Sample → ℕ) (q15 : Rep q10 j q14) => have q110 := (fun (q16 : ShelfModel.Sample → ℝ) (q17 : Rep q10 g.val q16) => have q109 := (fun (q23 : Reidx q10)
                            (q24 : (i : ShelfModel.Sample) → Fin (q11 (q23.run i)) → ℤ) (q25 : Rep q23.stage v q24) => have q59 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ f.val _ (fun i => q2 (q8.run (q23.run i)))
                            (@Transfer.Prog.models_empty q23.stage) (Rep.reidx (Rep.reidx q3 q8) q23) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ (fun i => q11 (q23.run i)) q59 (Rep.reidx q12 q23) :);
                            have q61 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ (fun i => q14 (q23.run i)) q60 (Rep.reidx q15 q23) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ g.val _ (fun i => q16
                            (q23.run i)) q61 (Rep.reidx q17 q23) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.2 → ℤ) Weights _ v _ q24 q62 q25 :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _
                            (Transfer.doneClose _ _ q58) _ q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (lineVar f.val g.val v j) _ (fun i => q2 (q8.run (q23.run i)) * ∑ i_1, if q14 (q23.run i) ≤ i_1.val then (q16
                            (q23.run i) * Int.cast (q24 i i_1)) ^ 2 else 0) (@Transfer.Prog.models_empty q23.stage) q64 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) q60
                            (@Transfer.tr_std q23.stage ℕ 0) :); have q100 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ g.val _ (fun i => q16 (q23.run i)) q99 (Rep.reidx q17 q23) :); have q101 := (Transfer.Prog.models_push _ (fun ρ =>
                            Fin ρ.1.1.2 → ℤ) Weights _ v _ q24 q100 q25 :); have q102 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q98) _ q101 :); have q103 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _
                            (lineVar f.val g.val v 0) _ (fun i => q2 (q8.run (q23.run i)) * ∑ i_1, if 0 ≤ i_1.val then (q16 (q23.run i) * Int.cast (q24 i i_1)) ^ 2 else 0) q65 q102 :); have q104 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                            ρ.1.2 ≤ ρ.2) _ _ q103 :); have q107 := (fun (q105 : ShelfModel.Sample) => @q0 _ (q9 (q23.run q105)) (q11 (q23.run q105)) (q14 (q23.run q105)) (q16 (q23.run q105)) (q24 q105) :); (Transfer.doneBase q23.stage _
                            (Transfer.finish _ _ q104 q107) :) :); (Transfer.discharge _ _ Weights _ _ q22 q109 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 Type ℝ) q110 :) :); (Transfer.dischargeFixed _ _ _ _ _
                            (@Transfer.tr_std q10 Type ℕ) q112 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 Type ℕ) q114 :) :); (Transfer.dischargeProof _ _ _ hp _ q7 q116 :) :);
                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q117 :)
                          exact Transfer.doneClose _ _ q119); clear v w soft j hp; intro capture hp capture j capture v)
    gcongr
    simp; split <;> first | exact le_rfl | positivity
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := blur f g v j
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Q 503000000
   have q8 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q6 true q3)
   let q9 := Scale.v accuracy
   let q10 := Tropic.Step.one q5
   have q11 := Tropic.Step.cmp_link q5 q9 q6 q10 (@And.right _ _ (@QS_cmp _)) q8
   let q12 := q2 ^ 2
   let q13 := δ⁻¹ ^ 2
   let q14 := lineVar f.val g.val v j
   let q15 := lineVar f.val g.val v 0
   let q16 := Tropic.Op.sub q5 q14 q15
   let q17 := sd ^ 2
   let q18 : (Tropic.Basis q5) := { base := 25, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q10) (Tropic.fork q5 1 (fun h => q2) fun h => Q 503500000)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => δ⁻¹) fun h =>
                                      q12) (Tropic.fork q5 5 (fun h => q13) fun h => q16))) (Tropic.fork q5 9 (Tropic.fork q5 7 (fun h => q15) (Tropic.fork q5 8 (fun h => q14) fun h => Tropic.Op.sub q5 q15 q17)) (Tropic.fork q5 11
     (Tropic.fork q5 10 (fun h => q17) fun h => q14 + q13) (Tropic.fork q5 12 (fun h => Tropic.Op.sub q5 q12 (q14 + q13)) fun h => sd))) }
   have q19 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q18 0 q10 25 rfl rfl)
   have q20 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q9 _ q19) 4
   have q22 := Tropic.spot_intro q5 q18 2 (Q 503500000) 25 rfl rfl
   have q23 := @Nat.le_of_ble_eq_true (Nat.succ 503000000) 503500000 rfl
   have q24 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (Q 503500000) q10) (@Iff.refl _) (Q_gap q23)
   have q25 := Tropic.Mag.ofInv _ _ _ _ q22 _ _ (Tropic.spot_intro q5 q18 3 (δ⁻¹) 25 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) (δ⁻¹)) (Tropic.Step.cmp_z _ _ _ _ q24)
   have q26 := Tropic.Mag.ofUnit _ _ q9 _ (Tropic.Mag.negUnit _ _ _ q25)
   have q32 := fun (q30 : Tropic.Good q5 false false δ⁻¹) => Tropic.Step.cmp_z _ _ _ _ q24 (@Iff.mp _ _ (@Tropic.Step.inv_good q5 _ _ (@Eq.refl (NSA.Obj.El (fixed ℝ)) (δ⁻¹)) _ _) q30)
   have q33 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q5 q18 3 (δ⁻¹) 25 rfl rfl) _ _ (Tropic.spot_intro q5 q18 5 q13 25 rfl rfl) _ rfl q32
   have q35 := Tropic.Mag.ofUnit _ _ q9 _ q33
   let q37 := Tropic.Step.two q5
   have q38 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q5 q18 _ (@Tropic.Lin.radd q5 q18 q16 _ (@Tropic.spot_intro q5 q18 6 q16 25 rfl rfl) q15 _ (@Tropic.spot_intro q5 q18 7 q15 25 rfl rfl) q14 _
     (@Tropic.spot_intro q5 q18 8 q14 25 rfl rfl) (@Tropic.Op.subRow q5 q14 q15)) _ (@Tropic.Lin.radd q5 q18 _ _ (@Tropic.spot_intro q5 q18 9 _ 25 rfl rfl) q17 _ (@Tropic.spot_intro q5 q18 10 q17 25 rfl rfl) q15 _
     (@Tropic.spot_intro q5 q18 7 q15 25 rfl rfl) (@Tropic.Op.subRow q5 q15 q17))) _ (@Tropic.Lin.rzPlus q5 q18 _ (@Tropic.Lin.radd q5 q18 q14 _ (@Tropic.spot_intro q5 q18 8 q14 25 rfl rfl) q13 _
     (Tropic.spot_intro q5 q18 5 q13 25 rfl rfl) _ _ (@Tropic.spot_intro q5 q18 11 _ 25 rfl rfl) rfl) _ (@Tropic.Lin.radd q5 q18 _ _ (@Tropic.spot_intro q5 q18 12 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q5 q18 11 _ 25 rfl rfl) q12 _
     (Tropic.spot_intro q5 q18 4 q12 25 rfl rfl) (@Tropic.Op.subRow q5 q12 _)))
   have q39 := @Iff.mp _ (Tropic.Good q5 true true q16) (Tropic.Op.leSub q5 q14 q15) k
   have q40 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q5 q18 6 q16 25 rfl rfl) q39
   have q57 := Tropic.spot_intro q5 q18 9 (Tropic.Op.sub q5 q15 q17) 25 rfl rfl
   have q58 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q15 q17) (@total f g v n sd w))
   have q60 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q12 _) (@And.right _ _ (@blur_sq f g v j)))
   have q61 := Tropic.spot_intro q5 q18 12 (Tropic.Op.sub q5 q12 (q14 + q13)) 25 rfl rfl
   have q73 := Tropic.checked q5 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 25 0)) 4) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2))
     (Tropic.Pack.spot (Nat.pow 25 3)))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 1)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))))
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 3)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 0)))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))))))) 25 rfl rfl
   have q75 := fun (q1 : ¬Scale.Mod accuracy q2) => have q21 := (Tropic.Mag.strong _ _ q9 _ _ _ (Tropic.spot_intro q5 q18 0 q10 25 rfl rfl) _ _ (Tropic.spot_intro q5 q18 1 q2 25 rfl rfl) q1 q11 :); have q27 := (Tropic.Mag.plus _ _ _ _ q21 _
     (Tropic.Mag.times _ _ _ _ q26 2) :); have q28 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q5 q18 1 q2 25 rfl rfl) _ _ (Tropic.spot_intro q5 q18 4 q12 25 rfl rfl) _ (@Eq.refl (NSA.Obj.El (fixed ℝ)) q12)
     (Tropic.Step.cmp_z q5 q9 q2 q10 q1) :); have q29 := (Tropic.Mag.negUnit q5 q18 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 1)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))) q28 :);
     have q34 := (Tropic.Mag.ofUnit q5 q18 q9 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 1)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))))) q29 :); have q45 := (fun
     (q43 : Tropic.Good q5 false false q12) => Tropic.Step.cmp_z q5 q9 q2 q10 q1 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q5 q2 q12 1 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q12)) q43) :); have q53 := (fun (q41 : Tropic.Cmp q5 q37 q12 q17) =>
     have q47 := (fun (q42 : Tropic.Good q5 false false sd) => Tropic.Step.cmp_link _ _ _ _ q41 q45 (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q5 sd q17 1 rfl) q42) :); have q48 := (Tropic.Mag.ofPow _ _ _ _
     (Tropic.spot_intro q5 q18 13 sd 25 rfl rfl) _ _ (Tropic.spot_intro q5 q18 10 q17 25 rfl rfl) _ (@Eq.refl (NSA.Obj.El (fixed ℝ)) q17) q47 :); have q49 := (Tropic.Mag.ofUnit _ _ q9 _ q48 :); have q50 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.times q5 q18 q9 _ (@Tropic.Mag.weak q5 q18 q9 q9 sd _ (Tropic.spot_intro q5 q18 13 sd 25 rfl rfl) q10 _ (Tropic.spot_intro q5 q18 0 q10 25 rfl rfl) (@bound f g v n sd w) q47 (@Tropic.Mag.rootMark q5 q9)) 2) _
     (@Tropic.Mag.plus q5 q18 q9 _ q34 _ (@Tropic.Mag.weak q5 q18 q9 q37 q12 _ (Tropic.spot_intro q5 q18 4 q12 25 rfl rfl) q17 _ (Tropic.spot_intro q5 q18 10 q17 25 rfl rfl) q41 q45 (@Tropic.Mag.twoMark q5 q9))) :);
     have q51 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q21 _ q49) _ q50 :); have q52 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 0 q10 25 rfl rfl) _ _ (Tropic.spot_intro q5 q18 1 q2 25 rfl rfl) q1 q11 _ q51
     (@Tropic.checked q5 q18 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q52 :) :); have q54 := (Tropic.Lin.ofSmall q5 q18 true q12 true q17 (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.spot_intro q5 q18 10 q17 25 rfl rfl) q53 :);
     have q55 := (@Tropic.Lin.plus.{0} q5 q18 true q12 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))) q40 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))) q54 :); have q56 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q12 _ q38) _ q55 :); have q66 := (fun (q64 : Tropic.Good q5 true true q12) => Tropic.Step.cmp_z q5 q9 q2 q10 q1 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q5 q2 q12 1 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q12))
     (@Tropic.Step.sign_zero q5 q12 (@Tropic.Step.pow_even q5 q2 q12 1 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q12)) q64)) :); have q68 := (fun (q36 : ¬Tropic.Cmp q5 q37 q12 q13) => have q59 := (Tropic.Lin.ofSmall q5 q18 true q12 true q13
     (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.spot_intro q5 q18 5 q13 25 rfl rfl) q36 :); have q62 := (Tropic.Lin.plus q5 q18 true q12 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))) q59 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 12))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q61 q60) :); have q63 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q57 q58) _ q62 :);
     (Tropic.Lin.finish q5 q18 true q12 true (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.spot_intro q5 q18 4 q12 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 10)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 12)) (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 12)))))) (Tropic.Lin.plus _ _ _ _ _ q56 _ q63) 0 (@Tropic.checked q5 q18 _ 25 rfl rfl) q66 :) :); have q69 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q18 4 q12 25 rfl rfl) _ _
     (Tropic.spot_intro q5 q18 5 q13 25 rfl rfl) (Classical.byContradiction q68) q45 (Tropic.Mag.twoMark q5 q9) :); have q70 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 q18 q9 _ (@Tropic.Mag.strong q5 q18 q9 q6 q10 _
     (Tropic.spot_intro q5 q18 0 q10 25 rfl rfl) _ _ q22 q24 q11) 2) _ q69 :); have q71 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q34 _ q35) _ q70 :); have q72 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q20 _ q27) _ q71 :); have q74 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 0 q10 25 rfl rfl) _ _ (Tropic.spot_intro q5 q18 1 q2 25 rfl rfl) q1 q11 _ q72 q73 :); (Tropic.Mag.finish _ _ q74 :)
   exact Classical.byContradiction q75)

theorem first : blur f g v 0 =ₐ[accuracy.v] sd := by
  have k := blur_sq f g v 0
  rw [w.total] at k
  have : sd ≤ blur f g v 0 ∧ blur f g v 0 ≤ sd + δ⁻¹ := by
    constructor
    · apply le_of_sq_le_sq _ (by (set_option backward.isDefEq.respectTransparency false in
                                  have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                  let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                  have q5 := Tropic.Op.ltNot q4 (Tropic.Step.zero q4) (Q 503500000)
                                  have q7 := fun (q2 : ¬Tropic.Good q4 true false δ⁻¹) => @Iff.mp (0 < Q 503500000) (¬Tropic.Good q4 true true (Q 503500000)) q5 (@And.left _ _ (@Q_large _)) (@Iff.mp _ _
                                    (@Tropic.Step.inv_good q4 _ _ rfl _ _) (@Tropic.Step.sign_cover q4 _ q2))
                                  have q8 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 δ⁻¹ (blur f g v 0)) (Tropic.fork q4 1 (fun h => blur f g v 0) fun h => δ⁻¹) }) 2 (δ⁻¹) 7 rfl rfl
                                  have q9 := Tropic.Lin.ofGood _ _ _ (blur f g v 0) _ _ _ q8 (Classical.byContradiction q7)
                                  have q10 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 δ⁻¹ (blur f g v 0)) (Tropic.fork q4 1 (fun h => blur f g v 0) fun h => δ⁻¹) }) 0 (Tropic.Op.sub q4 δ⁻¹
                                    (blur f g v 0)) 7 rfl rfl
                                  have q11 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 δ⁻¹ (blur f g v 0))) (Tropic.Op.leSub q4 (δ⁻¹) (blur f g v 0)) (@And.left _ _ k)
                                  have q12 := Tropic.Lin.ofGood _ _ _ (blur f g v 0) _ _ _ q10 q11
                                  have q13 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 2)) q9 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) q12
                                  have q14 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero _ _ _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) _ _
                                    (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) (@Tropic.Op.subRow _ _ _))) _ q13
                                  have q16 := fun (q1 : ¬0 ≤ blur f g v 0) => Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) _ q14 0 (@Tropic.checked q4 _ _ 7 rfl rfl) q1
                                  exact Classical.byContradiction q16)); (set_option backward.isDefEq.respectTransparency false in
                                                                          let q2 := blur f g v 0 ^ 2
                                                                          have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                          let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                          let q5 := Tropic.Op.sub q4 (sd ^ 2) q2
                                                                          let q6 := δ⁻¹ ^ 2
                                                                          let q7 := sd ^ 2 + q6
                                                                          let q8 : (Tropic.Basis q4) := { base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q2) fun h => sd ^ 2))
                                                                                                            (Tropic.fork q4 3 (fun h => q6) (Tropic.fork q4 4 (fun h => q7) fun h => Tropic.Op.sub q4 q2 q7)) }
                                                                          have q9 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q8 2 (sd ^ 2) 13 rfl rfl) _ _ (Tropic.spot_intro q4 q8 3 q6 13 rfl rfl) _ _
                                                                            (Tropic.spot_intro q4 q8 4 q7 13 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q7)
                                                                          have q10 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q4 q8 _ _ (@Tropic.spot_intro q4 q8 5 _ 13 rfl rfl) q7 _ (Tropic.spot_intro q4 q8 4 q7 13 rfl rfl) q2 _
                                                                            (@Tropic.spot_intro q4 q8 1 q2 13 rfl rfl) (@Tropic.Op.subRow q4 q2 q7))
                                                                          have q11 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q9) _ q10
                                                                          have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q8 0 q5 13 rfl rfl) _ _ (Tropic.spot_intro q4 q8 1 q2 13 rfl rfl) _ _ (Tropic.spot_intro q4 q8 2
                                                                            (sd ^ 2) 13 rfl rfl) (Tropic.Op.subRow q4 (sd ^ 2) q2)
                                                                          have q13 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q12) _ q11
                                                                          have q14 := Tropic.Lin.ofGood _ _ true q5 false _ _ (Tropic.spot_intro q4 q8 3 q6 13 rfl rfl) (Tropic.Step.pow_even q4 (δ⁻¹) q6 1 rfl)
                                                                          have q15 := Tropic.spot_intro q4 q8 5 (Tropic.Op.sub q4 q2 q7) 13 rfl rfl
                                                                          have q16 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q2 q7) (@And.right _ _ k))
                                                                          have q17 := Tropic.Lin.plus q4 q8 true q5 (Tropic.Pack.spot (Nat.pow 13 3)) q14 (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q15 q16)
                                                                          have q18 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q13) _ q17
                                                                          have q22 := fun (q1 : ¬sd ^ 2 ≤ q2) => have q20 := (fun (q19 : Tropic.Good q4 true true q5) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ q2) q19) :);
                                                                            (Tropic.Lin.finish q4 q8 true q5 true (Tropic.Pack.spot (Nat.pow 13 0)) (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                               (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                               (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3)))
                                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot
                                                                               (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot
                                                                               (Nat.pow 13 5)))) q18 0 (@Tropic.checked q4 q8 _ 13 rfl rfl) q20 :)
                                                                          exact Classical.byContradiction q22)
    · apply le_of_sq_le_sq _ (by (set_option backward.isDefEq.respectTransparency false in
                                  have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                  let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                  have q4 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => sd) (Tropic.fork q3 1 (fun h => δ⁻¹) fun h => sd + δ⁻¹) }) 0 sd 7 rfl rfl
                                  have q5 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => sd) (Tropic.fork q3 1 (fun h => δ⁻¹) fun h => sd + δ⁻¹) }) 1 (δ⁻¹) 7 rfl rfl
                                  have q6 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => sd) (Tropic.fork q3 1 (fun h => δ⁻¹) fun h => sd + δ⁻¹) }) 2 (sd + δ⁻¹) 7 rfl rfl
                                  have q7 := Tropic.Lin.radd _ _ _ _ q4 _ _ q5 _ _ q6 (@Eq.refl (NSA.Obj.El (fixed ℝ)) (sd + δ⁻¹))
                                  have q8 := Tropic.Lin.ofZero q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => sd) (Tropic.fork q3 1 (fun h => δ⁻¹) fun h => sd + δ⁻¹) }) true (δ⁻¹) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Lin.rzNeg _ _ _ q7)
                                  have q9 := Tropic.Lin.ofGood q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => sd) (Tropic.fork q3 1 (fun h => δ⁻¹) fun h => sd + δ⁻¹) }) true (δ⁻¹) false sd (Tropic.Pack.spot (Nat.pow 7 0)) q4 (nn w)
                                  have q13 := Tropic.Op.ltNot q3 (Tropic.Step.zero q3) (Q 503500000)
                                  have q15 := fun (q12 : Tropic.Good q3 true true δ⁻¹) => @Iff.mp (0 < Q 503500000) (¬Tropic.Good q3 true true (Q 503500000)) q13 (@And.left _ _ (@Q_large _)) (@Iff.mp _ _
                                    (@Tropic.Step.inv_good q3 _ _ rfl _ _) q12)
                                  have q17 := fun (q1 : ¬0 ≤ sd + δ⁻¹) => have q10 := (Tropic.Lin.ofGood q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => sd) (Tropic.fork q3 1 (fun h => δ⁻¹) fun h => sd + δ⁻¹) }) true (δ⁻¹) true
                                    (sd + δ⁻¹) (Tropic.Pack.spot (Nat.pow 7 2)) q6 (Tropic.Step.sign_cover q3 (sd + δ⁻¹) q1) :); have q11 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 0)) q9 (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 7 2))) q10 :); (Tropic.Lin.finish q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => sd) (Tropic.fork q3 1 (fun h => δ⁻¹) fun h => sd + δ⁻¹) }) true (δ⁻¹) true (Tropic.Pack.spot (Nat.pow 7 1))
                                                               (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1)))
                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))
                                                               (Tropic.Lin.plus _ _ _ _ _ q8 _ q11) 0 (@Tropic.checked q3 _ _ 7 rfl rfl) q15 :)
                                  exact Classical.byContradiction q17))
      nlinarith only [k,w.nn,mul_nonneg w.nn (show 0 ≤ δ⁻¹ by (set_option backward.isDefEq.respectTransparency false in
                                                               have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                               let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                               have q5 := Tropic.Op.ltNot q4 (Tropic.Step.zero q4) (Q 503500000)
                                                               have q7 := fun (q2 : ¬Tropic.Good q4 true false δ⁻¹) => @Iff.mp (0 < Q 503500000) (¬Tropic.Good q4 true true (Q 503500000)) q5 (@And.left _ _ (@Q_large _)) (@Iff.mp _ _
                                                                 (@Tropic.Step.inv_good q4 _ _ rfl _ _) (@Tropic.Step.sign_cover q4 _ q2))
                                                               have q8 := fun (q1 : ¬0 ≤ δ⁻¹) => q1 (Classical.byContradiction q7)
                                                               exact Classical.byContradiction q8))]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := blur f g v 0
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Tropic.Step.two q5
   let q7 := q2 - sd
   let q9 := Q 503000000
   have q11 := fun (q8 : Tropic.Good q5 false false q9) => @Iff.mp (0 < q9) (¬Tropic.Good q5 true true q9) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q9) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q9 true q8)
   let q12 := Tropic.Step.one q5
   have q13 := Tropic.Step.cmp_link q5 (Scale.v accuracy) q9 q12 (@And.right _ _ (@QS_cmp _)) q11
   let q14 := Tropic.Op.sub q5 q2 (sd + δ⁻¹)
   let q15 := Tropic.Step.cost q5 (Scale.v accuracy)
   have q16 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q17 : (Tropic.Basis q5) := { base := 13, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => δ⁻¹) (Tropic.fork q5 1 (fun h => q7) fun h => q14)) (Tropic.fork q5 3 (fun h => q15) (Tropic.fork q5 4 (fun h => q12)
                                      fun h => Q 503500000))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => Scale.v accuracy) (Tropic.fork q5 7 (fun h => 2) fun h => Tropic.Op.sub q5 2 (Scale.v accuracy))) (Tropic.fork q5 10
     (Tropic.fork q5 9 (fun h => sd) fun h => q2) (Tropic.fork q5 11 (fun h => sd + δ⁻¹) fun h => Tropic.Op.sub q5 sd q2))) }
   have q18 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q17 4 q12 13 rfl rfl)
   have q19 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q9 _ q18) 2
   have q22 := Tropic.Mag.ofUnit _ _ q9 _ (Tropic.Mag.negUnit _ _ _ q18)
   have q23 := Tropic.spot_intro q5 q17 6 (Scale.v accuracy) 13 rfl rfl
   have q25 := Tropic.spot_intro q5 q17 5 (Q 503500000) 13 rfl rfl
   have q26 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q6 _ q18) 2
   have q27 := Tropic.Mag.ofUnit _ _ q6 _ (Tropic.Mag.negUnit _ _ _ q18)
   have q30 := fun (q28 : Tropic.Good q5 false false q15) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q28)
   have q34 := @Nat.le_of_ble_eq_true (Nat.succ 503000000) 503500000 rfl
   have q35 := @Iff.mp _ (¬Tropic.Cmp q5 q9 (Q 503500000) q12) (@Iff.refl _) (Q_gap q34)
   have q36 := Tropic.Mag.ofInv _ _ _ _ q25 _ _ (Tropic.spot_intro q5 q17 0 (δ⁻¹) 13 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q35)
   have q37 := Tropic.Mag.ofUnit _ _ q6 _ (Tropic.Mag.negUnit _ _ _ q36)
   have q41 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (Q 503500000) q12) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q42 := Tropic.checked q5 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 13 4)) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot
     (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))))) 13 rfl rfl
   have q47 := Tropic.Lin.ofZero _ _ true q12 _ (@Tropic.Lin.rzPlus q5 q17 _ (@Tropic.Lin.rscale q5 q17 _ _ (@Tropic.spot_intro q5 q17 7 _ 13 rfl rfl) q12 _ (Tropic.spot_intro q5 q17 4 q12 13 rfl rfl) 1 2 (@Tropic.Op.castRow q5 2)) _
     (@Tropic.Lin.radd q5 q17 _ _ (@Tropic.spot_intro q5 q17 8 _ 13 rfl rfl) _ _ q23 _ _ (@Tropic.spot_intro q5 q17 7 _ 13 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
   have q48 := Tropic.spot_intro q5 q17 8 (Tropic.Op.sub q5 2 (Scale.v accuracy)) 13 rfl rfl
   have q49 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 2 (Scale.v accuracy))) (Tropic.Op.leSub q5 2 (Scale.v accuracy)) (Scale.two_le (QS 503000000))
   have q52 := fun (q46 : ¬Tropic.Promo q5 true q12 (Scale.v accuracy)) => have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q23 q46) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 13 8))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q48 q49) :); (Tropic.Lin.finish q5 q17 true q12 true (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.spot_intro q5 q17 4 q12 13 rfl rfl) (Tropic.Pack.plus
                                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                           (Nat.pow 13 4)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 8)) (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.swap
                                                                                           (Tropic.Pack.spot (Nat.pow 13 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                           (Nat.pow 13 8))))) (Tropic.Lin.plus _ _ _ _ _ q47 _ q50) 1 (@Tropic.checked q5 q17 _ 13 rfl rfl) (Tropic.Step.pos_one q5) :)
   have q53 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q52)
   have q54 := Tropic.Mag.weak _ _ _ _ _ _ q23 _ _ (Tropic.spot_intro q5 q17 4 q12 13 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q6 _ _ q53 q13) (Tropic.Mag.rootMark q5 q9)
   have q63 := fun (q61 : Tropic.Good q5 false false δ⁻¹) => Tropic.Step.cmp_z _ _ _ _ q35 (@Iff.mp _ _ (@Tropic.Step.inv_good q5 _ _ rfl _ _) q61)
   have q65 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q17 1 q7 13 rfl rfl) _ _ (Tropic.spot_intro q5 q17 9 sd 13 rfl rfl) _ _ (Tropic.spot_intro q5 q17 10 q2 13 rfl rfl) (Tropic.Op.subRow q5 q2 sd)
   have q66 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q17 _ (@Tropic.Lin.radd q5 q17 sd _ (Tropic.spot_intro q5 q17 9 sd 13 rfl rfl) _ _ (Tropic.spot_intro q5 q17 0 (δ⁻¹) 13 rfl rfl) _ _
     (@Tropic.spot_intro q5 q17 11 _ 13 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q5 q17 _ (@Tropic.Lin.radd q5 q17 q14 _ (Tropic.spot_intro q5 q17 2 q14 13 rfl rfl) _ _ (@Tropic.spot_intro q5 q17 11 _ 13 rfl rfl) q2 _
     (Tropic.spot_intro q5 q17 10 q2 13 rfl rfl) (@Tropic.Op.subRow q5 q2 _)))
   have q67 := Tropic.Lin.ofZero _ _ false q7 _ (Tropic.Lin.rzPlus _ _ _ q65 _ q66)
   have q75 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q17 _ q65) _ (@Tropic.Lin.rzPlus q5 q17 _ (@Tropic.Lin.radd q5 q17 sd _ (Tropic.spot_intro q5 q17 9 sd 13 rfl rfl) _ _ (Tropic.spot_intro q5 q17 0 (δ⁻¹) 13 rfl rfl) _ _
     (@Tropic.spot_intro q5 q17 11 _ 13 rfl rfl) rfl) _ (@Tropic.Lin.radd q5 q17 q14 _ (Tropic.spot_intro q5 q17 2 q14 13 rfl rfl) _ _ (@Tropic.spot_intro q5 q17 11 _ 13 rfl rfl) q2 _ (Tropic.spot_intro q5 q17 10 q2 13 rfl rfl)
     (@Tropic.Op.subRow q5 q2 _)))
   have q78 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzPlus q5 q17 _ q65 _ (@Tropic.Lin.radd q5 q17 _ _ (@Tropic.spot_intro q5 q17 12 _ 13 rfl rfl) q2 _ (Tropic.spot_intro q5 q17 10 q2 13 rfl rfl) sd _
     (Tropic.spot_intro q5 q17 9 sd 13 rfl rfl) (@Tropic.Op.subRow q5 sd q2)))
   have q79 := Tropic.spot_intro q5 q17 12 (Tropic.Op.sub q5 sd q2) 13 rfl rfl
   have q80 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 sd q2)) (Tropic.Op.leSub q5 sd q2) (@And.left _ _ this)
   have q81 := Tropic.Lin.plus _ _ _ _ _ q78 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 12))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q79 q80)
   have q83 := fun (q77 : ¬Tropic.Good q5 true false q7) => Tropic.Lin.finish q5 q17 true q7 false (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.spot_intro q5 q17 1 q7 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.spot (Nat.pow 13 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 12)) (Tropic.Pack.spot
     (Nat.pow 13 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 9))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 12)))) q81 0 (@Tropic.checked q5 q17 _ 13 rfl rfl) q77
   have q85 := fun (q76 : Tropic.Promo q5 false q14 q7) => Tropic.Step.promo_sign _ _ _ _ q76 (Classical.byContradiction q83)
   have q86 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q17 1 q7 13 rfl rfl) q85
   have q98 := Tropic.checked q5 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))) 13 rfl rfl
   have q100 := fun (q1 : ¬AlmostEq (Scale.v accuracy) q2 sd) => have q21 := (fun (q20 : ¬Tropic.Cmp q5 (Scale.v accuracy) q12 q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q20) :); have q38 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q21) q13 :); have q60 := (fun (q3 : Tropic.Cmp q5 q6 q7 δ⁻¹) => have q39 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q17 1 q7 13 rfl rfl) _ _ (Tropic.spot_intro q5 q17 0 (δ⁻¹) 13 rfl rfl) q3 q38
     (Tropic.Mag.rootMark q5 q6) :); have q44 := (fun (q24 : Tropic.Cmp q5 q6 q15 q12) => have q31 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q17 3 q15 13 rfl rfl) _ _ (Tropic.spot_intro q5 q17 4 q12 13 rfl rfl) q24 q30
     (Tropic.Mag.rootMark q5 q6) :); have q32 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q17 3 q15 13 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q27 _ q31) (@Tropic.checked q5 q17 _ 13 rfl rfl) :);
     have q33 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q17 4 q12 13 rfl rfl) _ _ (Tropic.spot_intro q5 q17 1 q7 13 rfl rfl) (Classical.byContradiction q21) q13 q32 :); have q40 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q26 _ q33) _ (Tropic.Mag.plus _ _ _ _ q37 _ q39) :); have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q17 4 q12 13 rfl rfl) _ _ q25 q41 q13 _ q40 q42 :); (Tropic.Mag.finish _ _ q43 :) :);
     have q45 := (Tropic.Mag.weak _ _ _ q6 _ _ (Tropic.spot_intro q5 q17 3 q15 13 rfl rfl) _ _ q23 (Tropic.Step.cost_ub _ _ q44) q30 (Tropic.Mag.twoMark q5 q9) :); have q55 := (Tropic.Mag.plus _ _ _ _ q22 _
     (Tropic.Mag.plus _ _ _ _ q45 _ q54) :); have q56 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q17 3 q15 13 rfl rfl) _ q55 (@Tropic.checked q5 q17 _ 13 rfl rfl) :); have q57 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q5 q17 4 q12 13 rfl rfl) _ _ (Tropic.spot_intro q5 q17 1 q7 13 rfl rfl) (Classical.byContradiction q21) q13 q56 :); have q58 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q19 _ q57) _
     (@Tropic.Mag.plus q5 q17 q9 _ (@Tropic.Mag.ofUnit q5 q17 q9 _ (Tropic.Mag.negUnit _ _ _ q36)) _ (@Tropic.Mag.weak q5 q17 q9 q6 q7 _ (Tropic.spot_intro q5 q17 1 q7 13 rfl rfl) _ _ (Tropic.spot_intro q5 q17 0 (δ⁻¹) 13 rfl rfl) q3 q38
     (Tropic.Mag.twoMark q5 q9))) :); have q59 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q17 4 q12 13 rfl rfl) _ _ q25 q35 q13 _ q58 q42 :); (Tropic.Mag.finish _ _ q59 :) :);
     have q68 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q17 0 (δ⁻¹) 13 rfl rfl) q60 :); have q72 := (fun (q64 : ¬Tropic.Cmp q5 q6 q7 q14) => have q69 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q5 q17 2 q14 13 rfl rfl) q64 :); have q70 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 0)) q68 (Tropic.Pack.spot (Nat.pow 13 2)) q69 :); (Tropic.Lin.finish q5 q17 false q7 false (Tropic.Pack.spot
     (Nat.pow 13 1)) (Tropic.spot_intro q5 q17 1 q7 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.spot (Nat.pow 13 9))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 9)) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 11))))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 10))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot
     (Nat.pow 13 2)))) (Tropic.Lin.plus _ _ _ _ _ q67 _ q70) 0 (@Tropic.checked q5 q17 _ 13 rfl rfl) q38 :) :); have q73 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q17 1 q7 13 rfl rfl) _ _
     (Tropic.spot_intro q5 q17 2 q14 13 rfl rfl) (Classical.byContradiction q72) q38 (Tropic.Mag.rootMark q5 q6) :); have q93 := (fun (q90 : Tropic.Good q5 true false q14) => have q91 := (Tropic.Step.sign_zero _ _ q90 (@Iff.mp _ _
     (@Tropic.Op.leSub q5 q2 _) (@And.right _ _ this)) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q72) q38 q91 :) :); have q95 := (fun (q74 : ¬Tropic.Cmp q5 q6 q14 δ⁻¹) =>
     have q87 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q17 0 (δ⁻¹) 13 rfl rfl) q74 :); have q88 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 1)) q86 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 0))) q87 :); have q89 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q75) _ q88 :); (Tropic.Lin.finish q5 q17 true q14 false (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q5 q17 2 q14 13 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.spot (Nat.pow 13 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 10))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 9)) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2))
     (Tropic.Pack.spot (Nat.pow 13 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 10)))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))) q89 0
     (@Tropic.checked q5 q17 _ 13 rfl rfl) q93 :) :); have q96 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q72) q38 :); have q97 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q17 2 q14 13 rfl rfl) _ _
     (Tropic.spot_intro q5 q17 0 (δ⁻¹) 13 rfl rfl) (Classical.byContradiction q95) q96 (Tropic.Mag.rootMark q5 q6) :); have q99 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q17 0 (δ⁻¹) 13 rfl rfl) _ _
     (Tropic.spot_intro q5 q17 1 q7 13 rfl rfl) q60 q63 _ (Tropic.Mag.plus _ _ _ _ q73 _ q97) q98 :); (Tropic.Mag.finish _ _ q99 :)
   exact Classical.byContradiction q100)

set_option maxHeartbeats 4000000 in
theorem last : blur f g v n = δ⁻¹ := by
  have : lineVar f.val g.val v n = 0 := by
    have z := w.short; (suffices q0 : ∀ (capture : ℕ), ∀ {x9 : ℕ}, ∀ {x10 : Fin capture → ℤ}, (∀ (i : Fin capture), (x9 ≤ i.val) → @Eq ℤ (x10 i) (@OfNat.ofNat ℤ
                          (nat_lit 0) Zero.toOfNat0)) → ∀ (capture_1 capture_2 : ℝ), (capture_1 * ∑ i, if x9 ≤ i.val then (capture_2 * Int.cast (x10 i)) ^ 2 else 0) = 0 from (by
                           set_option backward.isDefEq.respectTransparency false in
                           let q4 := QN 506000000
                           have q73 := fun (q41 : ShelfModel.Stage) => have q71 := (fun (q42 : ShelfModel.Sample → ℝ) (q43 : Rep q41 f.val q42) => have q69 := (fun (q44 : ShelfModel.Sample → ℕ) (q45 : Rep q41 n q44) => have q67 := (fun
                             (q46 : ShelfModel.Sample → ℝ) (q47 : Rep q41 g.val q46) => have q65 := (fun (q48 : ShelfModel.Sample → ℕ) (q49 : Rep q41 q4 q48) => have q50 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q48
                             (@Transfer.Prog.models_empty q41) q49 :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bank _
                             (fun i => Fin (q48 i)) (@Transfer.Prog.models_empty q41) q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i => ℤ) q52
                             (@Transfer.tr_std q41 Type ℤ) :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q53 :); have q64 := (fun (q55 : Reidx q41) (q56 : (i : ShelfModel.Sample) → Fin (q48 (q55.run i)) → ℤ)
                             (q57 : Rep q55.stage v q56) => have q58 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ f.val _ (fun i => q42 (q55.run i)) (@Transfer.Prog.models_empty q55.stage) (Rep.reidx q43 q55) :);
                             have q59 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q48 (q55.run i)) q58 (Rep.reidx q49 q55) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q44
                             (q55.run i)) q59 (Rep.reidx q45 q55) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ g.val _ (fun i => q46 (q55.run i)) q60 (Rep.reidx q47 q55) :); have q62 := (Transfer.Prog.models_push _
                             (fun ρ => Fin ρ.1.1.2 → ℤ) Weights _ v _ q56 q61 q57 :); have q63 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.1.1.1.1.2 * ∑ i, if ρ.1.1.2 ≤ i.val then (ρ.1.2 * Int.cast (ρ.2 i)) ^ 2 else 0) _
                             (fixed ℝ) _ q62 (@Transfer.tr_std q55.stage Type ℝ) :); (Transfer.doneBase q55.stage _ q63 :) :); (Transfer.discharge _ _ Weights _ _ q54 q64 :) :); (Transfer.dischargeFixed _ _ _ _ _
                             (@Transfer.tr_std q41 Type ℕ) q65 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q41 Type ℝ) q67 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q41 Type ℕ) q69 :) :);
                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q41 Type ℝ) q71 :)
                           have q94 := fun (q1 : ShelfModel.Stage) => have q92 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q2
                             (@Transfer.Prog.models_empty q1) q3 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bank _ (fun i =>
                             Fin (q2 i)) (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i => ℤ) q9 (@Transfer.tr_std q1 Type ℤ) :);
                             have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q10 :); have q90 := (fun (q5 : ShelfModel.Sample → ℕ) (q6 : Rep q1 n q5) => have q89 := (fun (q12 : Reidx q1)
                             (q13 : (i : ShelfModel.Sample) → Fin (q2 (q12.run i)) → ℤ) (q14 : Rep q12.stage v q13) => have q31 := (fun (q15 : NSA.Obj.El (HFin N)) (q16 : Reidx q12.stage) (q17 : (i : ShelfModel.Sample) → Fin (q2 (q12.run
                             (q16.run i)))) (q18 : Rep q16.stage q15 q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q5 (q12.run (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx
                             (Rep.reidx q6 q12) q16) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ (fun i => q2 (q12.run (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx
                             (Rep.reidx q3 q12) q16) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin N) _ q15 _ q17 q20 q18 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 N q15) _ q21 :);
                             have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval q15) _ (fun i => (q17 i).val) q19 q22 :); have q24 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q23 :);
                             have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bank _ (fun i => Fin (q2 (q12.run (q16.run i)))) (@Transfer.Prog.models_empty q16.stage)
                             (@Transfer.Prog.rep_readType _ _ _ _ _ q20) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i => ℤ) q25 (@Transfer.tr_std q16.stage Type ℤ) :);
                             have q27 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr Bank (fixed ℤ)) _ v _ (fun i => q13 (q16.run i)) q26 (Rep.reidx q14 q16) :); have q28 := (Transfer.Prog.models_push _ (fun ρ =>
                             ρ.1.1.2) Bank _ q15 _ q17 q27 q18 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Bank (fixed ℤ) v q15) _ q28 :); have q30 := (Transfer.tr_eq _ _ (ieval v q15) _ _ _ q29
                             (@Transfer.tr_std q16.stage ℤ 0) :); (Transfer.tr_arrow _ _ _ _ q24 q30 :) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ (fun i => q2 (q12.run i))
                             (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q3 q12) :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q32 :); have q34 := (@Transfer.tr_all q12.stage (HFin N) (fun i => Fin (q2
                             (q12.run i))) (fun i => n ≤ hval i → ieval v i = 0) (fun i i_1 => q5 (q12.run i) ≤ i_1.val → q13 i i_1 = 0) q33 q31 :); have q88 := (fun (q35 : Reidx q12.stage) (q36 : ∀ (i : ShelfModel.Sample) (i_1 : Fin (q2
                             (q12.run (q35.run i)))), q5 (q12.run (q35.run i)) ≤ i_1.val → q13 (q35.run i) i_1 = 0) => have q86 := (fun (q37 : ShelfModel.Sample → ℝ) (q38 : Rep q35.stage f.val q37) =>
                             have q74 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ f.val _ q37 (@Transfer.Prog.models_empty q35.stage) q38 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2
                             (q12.run (q35.run i))) q74 (Rep.reidx (Rep.reidx q3 q12) q35) :); have q76 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q5 (q12.run (q35.run i))) q75 (Rep.reidx
                             (Rep.reidx q6 q12) q35) :); have q84 := (fun (q39 : ShelfModel.Sample → ℝ) (q40 : Rep q35.stage g.val q39) => have q77 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ g.val _ q39 q76 q40 :);
                             have q78 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.2 → ℤ) Weights _ v _ (fun i => q13 (q35.run i)) q77 (Rep.reidx q14 q35) :); have q79 := (Transfer.Prog.rep_read _ _ _ _ _
                             (Transfer.doneClose _ _ q73) _ q78 :); have q80 := (Transfer.tr_eq _ _ (lineVar f.val g.val v n) _ _ _ q79 (@Transfer.tr_std q35.stage ℝ 0) :); have q82 := (fun (q81 : ShelfModel.Sample) => q0 _ (q36 q81)
                             (q37 q81) (q39 q81) :); (Transfer.doneBase q35.stage _ (Transfer.finish _ _ q80 q82) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q35.stage Type ℝ) q84 :) :); (Transfer.dischargeFixed _ _ _ _ _
                             (@Transfer.tr_std q35.stage Type ℝ) q86 :) :); (Transfer.dischargeProof _ _ _ z _ q34 q88 :) :); (Transfer.discharge _ _ Weights _ _ q11 q89 :) :); (Transfer.dischargeFixed _ _ _ _ _
                             (@Transfer.tr_std q1 Type ℕ) q90 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q92 :)
                           exact Transfer.doneClose _ _ q94); clear v n w last z; intro capture n v z capture capture)
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero; intro i _; split
    · rw [z i (by assumption)]; simp
    · rfl
  unfold blur; rw [this,zero_add]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := fixed ℝ
   let q3 := δ⁻¹
   let q4 := q3 ^ 2
   let q5 := hsqrt q4
   have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q8 : Tropic.Kit := { K := NSA.Obj.El q2, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
   let q10 := Tropic.Step.two q8
   let q11 := q5 ^ 2
   let q13 := Tropic.Step.zero q8
   let q14 := Q 503500000
   have q16 := fun (q12 : Tropic.Good q8 false false q3) => @Iff.mp (0 < q14) (¬Tropic.Good q8 true true q14) (Tropic.Op.ltNot q8 q13 q14) (@And.left _ _ (@Q_large _)) (@Iff.mp _ _ (@Tropic.Step.inv_good q8 q14 q3 rfl _ _)
     (@Tropic.Step.of_zero q8 q3 _ q12))
   have q17 := Tropic.Step.square q8 q3 q4 (Tropic.Op.powTwo q8 q3)
   have q18 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q8))
   have q19 := @Cash.Proof.preB _ (Tropic.X.NF.setup q8) q5 _ _ _ 1 1 q18
   have q20 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q19 rfl
   let q21 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q5 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q8)))
   let q22 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q5 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q8))
   let q23 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q22
   have q24 := Tropic.X.NF.mul q8 q5 q5 q11 q21 q21 q23 (Tropic.Op.powTwo q8 q5) (Tropic.X.NF.atom q8 q5) (Tropic.X.NF.atom q8 q5) q20
   have q25 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q26 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q22
   have q28 := @Cash.Proof.preB _ (Tropic.X.NF.setup q8) q3 _ _ _ 1 1 q18
   have q29 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q28 rfl
   have q30 := Tropic.X.NF.mul _ q3 q3 q4 _ _ _ (Tropic.Op.powTwo q8 q3) (Tropic.X.NF.atom q8 q3) (Tropic.X.NF.atom q8 q3) q29
   let q31 := max q4 0
   let q32 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q3 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q8))
   have q33 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q32 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q34 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q31 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q8))
   let q35 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q34
   have q36 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q35
   have q37 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q33 q36
   have q38 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q31 q4) (Tropic.X.NF.atom q8 q31) q30 q37
   have q39 := Tropic.X.D.good _ true q4 false _ _ q38 (Tropic.Op.maxX q8 q4 q13)
   have q40 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q11 q31) (@And.right _ _ (@trop_hsqrt q4)))
   have q41 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q34 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q42 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q23
   have q43 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q23 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q34) q35 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) q23 q41 q42
   have q44 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q11 q31) q24 (Tropic.X.NF.atom q8 q31) q43
   let q45 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q32
   have q46 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q45 q23
   have q47 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q48 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q45 q23)
   have q49 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q46 q47 q48
   have q50 := Tropic.X.D.plus _ _ _ _ _ _ q39 (Tropic.X.D.good _ _ q4 _ _ _ q44 q40) q49
   have q51 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q22 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q52 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q45
   have q53 := @Cash.Proof.right1 (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q45 q23 q26 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) q45 q51 q52
   have q57 := fun (q9 : ¬Tropic.Cmp q8 q10 q4 q11) => have q27 := (Tropic.X.D.negate q8 true q4 q23 q26 (Tropic.X.D.small q8 true q4 true q11 q23 q24 q9) q25 :); have q54 := (Tropic.X.D.plus q8 true q4 q26 (@Cash.Proof.node (NSA.Obj.El q2)
     (Tropic.X.NF.setup q8) q45 q23) q45 q27 q50 q53 :); have q55 := (Tropic.Step.sign_zero _ _ q17 (Tropic.X.D.doneNeg _ _ _ _ _ q54 q30 q33) :); (Tropic.Step.prod_nz q8 q3 q3 q4 (Tropic.Op.powTwo q8 q3) q16 q16 q55 :)
   have q58 := Tropic.Step.prod_nz q8 q3 q3 q4 (Tropic.Op.powTwo q8 q3) q16 q16
   have q61 := fun (q6 : Tropic.Good q8 false false q5) => have q59 := (Tropic.Step.prod_left q8 q5 q5 q11 (Tropic.Op.powTwo q8 q5) q6 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q57) q58 q59 :)
   let q63 := Tropic.Op.sub q8 q5 q3
   let q67 := Tropic.Op.mul q8 q5 q63
   have q68 := Tropic.X.D.good _ true q67 false _ _ q38 (Tropic.Op.maxX q8 q4 q13)
   have q69 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q32
   have q70 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) q69 rfl
   have q71 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q34
   have q72 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q71 (@Eq.refl Bool true)
   have q73 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨0, 1, 1⟩) q32) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨1, 0, 1⟩) q34)
   have q74 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q70 q72 q73
   have q75 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q22
   have q76 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q75 (@Eq.refl Bool true)
   have q77 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) q71 rfl
   let q78 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨1, 0, 1⟩) q22
   let q79 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨0, 1, 1⟩) q34
   have q80 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q78 q79
   have q81 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q76 q77 q80
   have q82 := Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q67 _ _ _ q44 q40) q81
   have q83 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q28 rfl
   let q84 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q3 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q8))
   have q85 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q84
   have q86 := @Cash.Proof.preR _ (Tropic.X.NF.setup q8) q5 _ _ _ 1 q85
   have q87 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q86 rfl
   let q88 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q32
   let q89 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q5 (nat_lit 1) q84
   let q90 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q89
   have q91 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q88 q90
   have q92 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q83 q87 q91
   have q93 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q90 q23
   have q94 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q84
   have q95 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) q5 _ _ _ 1 q94
   have q96 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q95 rfl
   have q97 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q96 q20 q93
   have q98 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q88 q23
   have q99 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q89 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   have q100 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q88 q23) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨0, 2, 0⟩) q89)
   have q101 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q98 q99 q100
   have q102 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q92 q97 q101
   let q103 := Tropic.Op.mul q8 q63 q63
   have q104 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q84 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q105 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q21
   have q106 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q104 q105
   have q107 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q5 q3) (Tropic.X.NF.atom q8 q5) (Tropic.X.NF.atom q8 q3) q106
   have q108 := Tropic.X.NF.mul _ _ _ _ _ _ _ (@Eq.refl (NSA.Obj.El q2) q103) q107 q107 q102
   have q109 := Tropic.Step.square _ _ _ (@Eq.refl (NSA.Obj.El q2) q103)
   have q110 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q89
   have q111 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 1⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) q110 (@Eq.refl Bool true)
   have q112 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q69 rfl
   let q113 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨1, 0, 1⟩) q32
   have q114 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q113 q78
   have q115 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q88 q23 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨1, 0, 1⟩) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q8))) q113 q78 (@Cash.Proof.node
     (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q113 q78) q112 q76 q114
   have q116 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q113 q78) q90
   have q117 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q115 q111 q116
   have q118 := Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ true q67 false _ _ q108 q109) q117
   have q119 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q79 q90
   have q120 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q22 (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
   have q121 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q113 q23
   have q122 := @Cash.Proof.right1 (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q113 q78 q78 q23 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q113 q23) q120 q121
   have q123 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q113 q23) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q90 q79)
   have q124 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q122 q119 q123
   have q125 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q32 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q126 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q23
   have q127 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q125 q126
   have q128 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q23 q90
   have q129 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q34 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q130 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q90
   have q131 := @Cash.Proof.right1 (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q90 q79 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨1, 0, 1⟩) q34) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) q90 q129 q130
   have q132 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q127 q131 q128
   have q133 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q68 q74) (Tropic.X.D.plus _ _ _ _ _ _ q82 q118 q124) q132
   have q134 := Tropic.X.D.donePos _ _ _ _ q133 (@Tropic.X.NF.mul q8 q5 q63 q67 q21 _ _ rfl (Tropic.X.NF.atom q8 q5) q107 q97)
   have q135 := fun (q66 : ¬Tropic.Good q8 true false q67) => q66 q134
   have q138 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q11 q31) (@And.right _ _ (@trop_hsqrt q4)))
   have q139 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8))
   have q140 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q25 q41 q139
   have q141 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q103 _ _ _ q44 q138) q140
   have q144 := fun (q142 : ¬Tropic.Good q8 true false q3) => @Iff.mp (0 < q14) (¬Tropic.Good q8 true true q14) (Tropic.Op.ltNot q8 q13 q14) (@And.left _ _ (@Q_large _)) (@Iff.mp _ _ (@Tropic.Step.inv_good q8 q14 q3 rfl _ _)
     (@Tropic.Step.sign_cover q8 q3 q142))
   let q145 := Tropic.Op.mul q8 q5 q3
   have q146 := Tropic.Step.prod_sign q8 q5 q3 q145 (@Eq.refl (NSA.Obj.El q2) q145) false false (And.left (trop_hsqrt q4)) (Classical.byContradiction q144)
   have q147 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q95 rfl
   let q148 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q84
   let q149 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q89
   have q150 := Tropic.X.NF.mul q8 q5 q3 q145 q21 q148 q149 (@Eq.refl (NSA.Obj.El q2) q145) (Tropic.X.NF.atom q8 q5) (Tropic.X.NF.atom q8 q3) q147
   have q151 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q110 rfl
   let q152 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨2, 0, 0⟩) q89
   have q153 := Tropic.X.D.scale q8 true q103 false 2 0 q149 q152 (Tropic.X.D.good _ _ q103 false _ _ q150 q146) q151
   have q154 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q35 q152
   have q155 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q26 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q152 q35)
   have q156 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q154 q155
   have q158 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q71 rfl
   have q160 := Tropic.X.D.good _ true q103 false _ _ q38 (Tropic.Op.maxX q8 q4 q13)
   have q161 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q34 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q162 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q45 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q34)
   have q163 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q161 q162
   have q164 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q45 q26
   have q165 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q152
   have q166 := @Cash.Proof.right1 (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q152 q35 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q34) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) q152 q41 q165
   let q167 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q45 q26
   have q168 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q167 q152
   have q169 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q164 q166 q168
   have q171 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q33 q51 q139
   have q172 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q89 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q173 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q167 q152 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q88 q23) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨0, 2, 0⟩) q89) (@Cash.Proof.z
     (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) q171 q172 q139
   have q181 := fun (q177 : Tropic.Good q8 false false q14) => have q178 := (Iff.mpr (Tropic.Step.inv_good q8 q14 q3 rfl false false) q177 :); have q179 := (Iff.mp (Tropic.Step.inv_good q8 q14 q3 rfl true true)
     (Tropic.Step.of_zero q8 q3 true q178) :); (@Iff.mp (0 < q14) (¬Tropic.Good q8 true true q14) (Tropic.Op.ltNot q8 q13 q14) (@And.left _ _ (@Q_large _)) q179 :)
   let q182 := Tropic.Op.mul q8 q14 q14
   have q183 := Tropic.Step.prod_nz q8 q14 q14 q182 rfl q181 q181
   have q184 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q35
   have q185 := Tropic.X.NF.sub _ _ _ _ _ (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) _ (Tropic.Op.subRow q8 q31 q13) (Tropic.X.NF.atom q8 q31) (@Eq.refl (NSA.Obj.El q2) q13) q184
   have q186 := Tropic.X.D.good _ true q31 false _ _ q185 (Tropic.Op.maxY q8 q4 q13)
   have q187 := Tropic.X.D.donePos _ _ _ _ q186 (Tropic.X.NF.atom q8 q31)
   let q188 := Tropic.Op.mul q8 q31 q182
   have q189 := Tropic.Step.prod_sign _ _ q182 q188 rfl _ false q187 (Tropic.Step.square q8 q14 q182 rfl)
   have q196 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q33 q47 q139
   let q203 := Tropic.Op.mul q8 q3 q63
   have q205 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q28 rfl
   have q206 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q45 q149
   have q207 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q86 rfl
   have q208 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q205 q207 q206
   have q209 := Tropic.X.NF.mul _ q3 _ q203 _ _ _ (@Eq.refl (NSA.Obj.El q2) q203) (Tropic.X.NF.atom q8 q3) q107 q208
   have q210 := Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.good q8 _ q67 _ _ _ q44 q138) q140
   have q211 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q26 q45
   have q212 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q35 q149
   have q213 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q167 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q149 q35)
   have q214 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q211 q212 q213
   have q216 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q32 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q217 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q26
   have q218 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q45 q26 q88 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) q26 q216 q217
   have q219 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q26 q149
   have q220 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q149
   have q221 := @Cash.Proof.right1 (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q149 q35 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q34) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) q149 q41 q220
   have q222 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q218 q221 q219
   have q223 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q89 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q224 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q26 q149 q23 q90 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) (@Cash.Proof.z (NSA.Obj.El q2)
     (Tropic.X.NF.setup q8)) q51 q223 q139
   have q225 := Tropic.X.NF.mul _ q5 _ q67 _ _ _ rfl (Tropic.X.NF.atom q8 q5) q107 q97
   have q229 := fun (q1 : ¬q5 = q3) => have q65 := (fun (q62 : Tropic.Good q8 false false q63) => q1 (@Iff.mpr _ _ (@Tropic.Op.eqSub q8 q5 q3) q62) :); have q175 := (fun (q137 : ¬Tropic.Cmp q8 q10 q103 q31) =>
     have q157 := (Tropic.X.D.small q8 true q103 true q31 q35 (Tropic.X.NF.atom q8 q31) q137 :); have q159 := (Tropic.X.D.scale q8 true q103 true 2 0 q35 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8)
     (⟨0, 2, 0⟩) q34) q157 q158 :); have q170 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q159 q160 q163) (Tropic.X.D.plus _ _ _ _ _ _ q141 q153 q156) q169 :); have q174 := (Tropic.Step.sign_zero _ _ q109
     (Tropic.X.D.doneNeg _ _ _ _ _ q170 q108 q173) :); (Tropic.Step.prod_nz _ _ _ _ rfl q65 q65 q174 :) :); have q176 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q175) (Tropic.Step.prod_nz _ _ _ _ rfl q65 q65) :);
     have q194 := (fun (q136 : ¬Tropic.Good q8 false false (Tropic.Op.sub q8 q31 q4)) => have q190 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.good q8 _ q31 _ _ q35 q185 (@Tropic.Step.of_zero q8 _ _
     (@Tropic.Op.maxComp q8 q4 q13 q136))) q47 :); have q191 := (Tropic.X.D.doneNeg _ _ _ _ _ q190 (Tropic.X.NF.atom q8 q31) q41 :); have q192 := (Tropic.Step.prod_sign _ _ q182 q188 rfl _ false q191 (Tropic.Step.square q8 q14 q182 rfl) :);
     (Tropic.Step.prod_nz _ q31 _ _ rfl q176 q183 (Tropic.Step.sign_zero _ _ q189 q192) :) :); have q195 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q194) :); have q197 := (Tropic.X.D.negate _ _ _ _ _
     (Tropic.X.D.good _ _ q67 _ _ _ q38 q195) q196 :); have q202 := (fun (q198 : ¬Tropic.Good q8 true false q63) => have q199 := (Tropic.Step.prod_sign q8 q5 q63 q67 rfl false true (And.left (trop_hsqrt q4))
     (Tropic.Step.sign_cover _ _ q198) :); have q200 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q135) q199 :); (Tropic.Step.prod_nz q8 q5 q63 q67 (@Eq.refl (NSA.Obj.El q2) q67) q61 q65 q200 :) :);
     have q204 := (Tropic.Step.prod_sign _ _ _ q203 rfl _ _ (Classical.byContradiction q144) (Classical.byContradiction q202) :); have q215 := (Tropic.X.D.plus _ _ _ _ _ _ q210 (Tropic.X.D.good _ _ q67 false _ _ q209 q204) q214 :);
     have q226 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q197 q215 q222) q225 q224 :); have q227 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q135) q226 :);
     (Tropic.Step.prod_nz q8 q5 q63 q67 (@Eq.refl (NSA.Obj.El q2) q67) q61 q65 q227 :)
   exact Classical.byContradiction q229)

theorem step (i) :
    blur f g v (hval i+1)^2 + f.val * (stepGain g (v i)).val^2 = blur f g v (hval i)^2 := by
  rw [(blur_sq ..).2,(blur_sq ..).2,stepGain_val _ (w.valid i)]
  rw [mul_pow,sq_abs,←mul_pow]
  have :
      lineVar f.val g.val v (hval i) - lineVar f.val g.val v (hval i+1)
        = f.val * (g.val * v i)^2 := by
    (suffices q0 : ∀ (capture : ℝ), ∀ (x9 : ℕ), ∀ (x10 : Fin x9), ∀ (x11 : ℝ), ∀ {x12 : Fin x9 → ℤ}, @Eq ℝ (@HSub.hSub ℝ ℝ ℝ _ (capture * ∑ i, if x10.val ≤ i.val then (x11 * Int.cast (x12 i)) ^ 2 else 0) (@HMul.hMul ℝ ℝ ℝ _ capture
       (@Finset.sum (Fin x9) ℝ _ Finset.univ (fun (x13 : Fin x9) => @ite ℝ (@LE.le ℕ _ (@HAdd.hAdd ℕ ℕ ℕ _ x10.val (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) x13.val) _ ((x11 * Int.cast (x12 x13)) ^ 2) 0)))) (capture * (x11 * Int.cast
       (x12 x10)) ^ 2) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := fixed ℝ
        let q7 := QN 506000000
        let q13 := GermKit.U.standard Type
        let q20 := hval i + 1
        let q21 := lineVar f.val g.val v q20
        have q22 := @instSubHy._proof_1 ℝ Real.instSub (lineVar f.val g.val v (hval i)) q21
        have q55 := fun (q23 : ShelfModel.Stage) => have q53 := (fun (q24 : ShelfModel.Sample → ℝ) (q25 : Rep q23 f.val q24) => have q51 := (fun (q26 : ShelfModel.Sample → ℕ) (q27 : Rep q23 (hval i) q26) => have q49 := (fun
          (q28 : ShelfModel.Sample → ℝ) (q29 : Rep q23 g.val q28) => have q47 := (fun (q30 : ShelfModel.Sample → ℕ) (q31 : Rep q23 q7 q30) => have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q30
          (@Transfer.Prog.models_empty q23) q31 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Bank _ (fun i => Fin (q30 i))
          (@Transfer.Prog.models_empty q23) q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (fixed ℤ) _ (fun i => ℤ) q34 (@Transfer.tr_std q23 Type ℤ) :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q35 :); have q46 := (fun (q37 : Reidx q23) (q38 : (i : ShelfModel.Sample) → Fin (q30 (q37.run i)) → ℤ) (q39 : Rep q37.stage v q38) => have q40 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ f.val _ (fun i =>
          q24 (q37.run i)) (@Transfer.Prog.models_empty q37.stage) (Rep.reidx q25 q37) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ (fun i => q30 (q37.run i)) q40 (Rep.reidx q31 q37) :);
          have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => q26 (q37.run i)) q41 (Rep.reidx q27 q37) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ g.val _ (fun i => q28 (q37.run i)) q42
          (Rep.reidx q29 q37) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.2 → ℤ) Weights _ v _ q38 q43 q39 :); have q45 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.1.1.1.1.2 * ∑ i, if ρ.1.1.2 ≤ i.val then
          (ρ.1.2 * Int.cast (ρ.2 i)) ^ 2 else 0) _ q4 _ q44 (@Transfer.tr_std q37.stage Type ℝ) :); (Transfer.doneBase q37.stage _ q45 :) :); (Transfer.discharge _ _ Weights _ _ q36 q46 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q23 Type ℕ) q47 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23 Type ℝ) q49 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23 Type ℕ) q51 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23 Type ℝ) q53 :)
        have q96 := fun (q64 : ShelfModel.Stage) => have q94 := (fun (q65 : ShelfModel.Sample → ℝ) (q66 : Rep q64 f.val q65) => have q92 := (fun (q67 : ShelfModel.Sample → ℕ) (q68 : Rep q64 q20 q67) => have q90 := (fun
          (q69 : ShelfModel.Sample → ℝ) (q70 : Rep q64 g.val q69) => have q88 := (fun (q71 : ShelfModel.Sample → ℕ) (q72 : Rep q64 q7 q71) => have q73 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q71
          (@Transfer.Prog.models_empty q64) q72 :); have q74 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Bank _ (fun i => Fin (q71 i))
          (@Transfer.Prog.models_empty q64) q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (fixed ℤ) _ (fun i => ℤ) q75 (@Transfer.tr_std q64 Type ℤ) :); have q77 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q76 :); have q87 := (fun (q78 : Reidx q64) (q79 : (i : ShelfModel.Sample) → Fin (q71 (q78.run i)) → ℤ) (q80 : Rep q78.stage v q79) => have q81 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ f.val _ (fun i =>
          q65 (q78.run i)) (@Transfer.Prog.models_empty q78.stage) (Rep.reidx q66 q78) :); have q82 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ (fun i => q71 (q78.run i)) q81 (Rep.reidx q72 q78) :);
          have q83 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q20 _ (fun i => q67 (q78.run i)) q82 (Rep.reidx q68 q78) :); have q84 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ g.val _ (fun i => q69 (q78.run i)) q83
          (Rep.reidx q70 q78) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.2 → ℤ) Weights _ v _ q79 q84 q80 :); have q86 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.1.1.1.1.2 * ∑ i, if ρ.1.1.2 ≤ i.val then
          (ρ.1.2 * Int.cast (ρ.2 i)) ^ 2 else 0) _ q4 _ q85 (@Transfer.tr_std q78.stage Type ℝ) :); (Transfer.doneBase q78.stage _ q86 :) :); (Transfer.discharge _ _ Weights _ _ q77 q87 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q64 Type ℕ) q88 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q64 Type ℝ) q90 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q64 Type ℕ) q92 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q64 Type ℝ) q94 :)
        let q103 := g.val * hintCast (ieval v i)
        let q104 := q103 ^ 2
        have q105 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 2 q103
        have q106 := @instMulHy._proof_1 ℝ Real.instMul g.val (hintCast (ieval v i))
        have q108 := @hintCast._proof_1 ℝ Real.instIntCast (ieval v i)
        have q133 := fun (q1 : ShelfModel.Stage) => have q131 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 f.val q2) => have q129 := (fun (q5 : ShelfModel.Sample → ℕ) (q6 : Rep q1 q7 q5) => have q127 := (fun (q8 : Reidx q1)
          (q9 : (i : ShelfModel.Sample) → Fin (q5 (q8.run i))) (q10 : Rep q8.stage i q9) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Bank _ (fun i => Fin (q5 (q8.run i))) (@Transfer.Prog.models_empty q8.stage)
          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q8.stage) (@Rep.reidx q1 _ _ q7 q5 q6 q8))) :); have q15 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q13 _ (fixed ℤ) _ (fun i => ℤ) q14 (@Transfer.tr_std q8.stage Type ℤ) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :); have q125 := (fun (q11 : ShelfModel.Sample → ℝ)
          (q12 : Rep q8.stage g.val q11) => have q124 := (fun (q17 : Reidx q8.stage) (q18 : (i : ShelfModel.Sample) → Fin (q5 (q8.run (q17.run i))) → ℤ) (q19 : Rep q17.stage v q18) => have q56 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q4 _ f.val _ (fun i => q2 (q8.run (q17.run i))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx q3 q8) q17) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ (fun i => q5 (q8.run
          (q17.run i))) q56 (Rep.reidx (Rep.reidx q6 q8) q17) :); have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 N i) _ (@Transfer.Prog.models_push _ _ _ _ _ i _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
          (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx q6 q8) q17)) (@Rep.reidx _ _ _ i q9 q10 q17)) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q9
          (q17.run i)).val) q57 q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ g.val _ (fun i => q11 (q17.run i)) q59 (Rep.reidx q12 q17) :); have q61 := (Transfer.Prog.models_push _ (fun ρ =>
          Fin ρ.1.1.2 → ℤ) Weights _ v _ q18 q60 q19 :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q55) _ q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (lineVar f.val g.val v (hval i)) _
          (fun i => q2 (q8.run (q17.run i)) * ∑ i_1, if (q9 (q17.run i)).val ≤ i_1.val then (q11 (q17.run i) * Int.cast (q18 i i_1)) ^ 2 else 0) (@Transfer.Prog.models_empty q17.stage) q62 :); have q97 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instAddHy._proof_1 ℕ instAddNat (hval i) 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q17.stage) q58) (@Transfer.tr_std _ ℕ _)) :);
          have q98 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q20 _ (fun i => (q9 (q17.run i)).val + 1) q57 q97 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ g.val _ (fun i => q11 (q17.run i)) q98
          (Rep.reidx q12 q17) :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.2 → ℤ) Weights _ v _ q18 q99 q19 :); have q101 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q96) _ q100 :);
          have q102 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q21 _ (fun i => q2 (q8.run (q17.run i)) * ∑ i_1, if (q9 (q17.run i)).val + 1 ≤ i_1.val then (q11 (q17.run i) * Int.cast (q18 i i_1)) ^ 2 else 0) q63 q101 :);
          have q107 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ g.val _ (fun i => q11 (q17.run i)) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q12 q17) :); have q109 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Bank _
          (fun i => Fin (q5 (q8.run (q17.run i)))) (@Transfer.Prog.models_empty q17.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q17.stage) (Rep.reidx
          (Rep.reidx q6 q8) q17))) :); have q110 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (fixed ℤ) _ (fun i => ℤ) q109 (@Transfer.tr_std q17.stage Type ℤ) :); have q111 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2)
          (Arr Bank (fixed ℤ)) _ v _ q18 q110 q19 :); have q112 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Bank _ i _ (fun i => q9 (q17.run i)) q111 (Rep.reidx q10 q17) :); have q113 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 Bank (fixed ℤ) v i) _ q112 :); have q114 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (ieval v i) _ (fun i => q18 i (q9 (q17.run i))) (@Transfer.Prog.models_empty q17.stage) q113 :);
          have q115 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hintCast (ieval v i)) _ (fun i => Int.cast (q18 i (q9 (q17.run i)))) q107 (Transfer.Prog.rep_read _ _ _ _ _ q108 _ q114) :); have q116 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) q4 _ q103 _ (fun i => q11 (q17.run i) * Int.cast (q18 i (q9 (q17.run i)))) (@Transfer.Prog.models_empty q17.stage) (Transfer.Prog.rep_read _ _ _ _ _ q106 _ q115) :); have q117 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q4 _ q104 _ (fun i => (q11 (q17.run i) * Int.cast (q18 i (q9 (q17.run i)))) ^ 2) q56 (Transfer.Prog.rep_read _ _ _ _ _ q105 _ q116) :); have q118 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instMulHy._proof_1 ℝ Real.instMul f.val q104) _ q117 :); have q119 := (Transfer.tr_eq _ _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q22 _ q102) q118 :); have q122 := (fun (q120 : ShelfModel.Sample) => @q0 (q2 (q8.run
          (q17.run q120))) (q5 (q8.run (q17.run q120))) (q9 (q17.run q120)) (q11 (q17.run q120)) (q18 q120) :); (Transfer.doneBase q17.stage _ (Transfer.finish _ _ q119 q122) :) :); (Transfer.discharge _ _ Weights _ _ q16 q124 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8.stage Type ℝ) q125 :) :); (Transfer.discharge _ _ (HFin N) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q5
          (@Transfer.Prog.models_empty q1) q6)) q127 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q129 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q131 :)
        exact Transfer.doneClose _ _ q133); clear v w step i; intro capture capture i capture v)
    rw [← mul_sub,← Finset.sum_sub_distrib,Finset.sum_eq_single i]
    · simp
    · intro j _ ne
      split_ifs <;> first | rw [sub_self] | omega
    · simp
  linarith

theorem index_mod (i) (lt : (hval i : ℕˢ) < n) :
    (hval (i : Bank) : ℝˢ) ≼ₐ[Q 505000000] 1 := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Q 505000000
   let q3 : (Hy ℝ) := hnatCast (hval i)
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 : (Hy ℝ) := hnatCast n
   let q8 := Tropic.Step.two q5
   let q10 := Q 503000000
   have q12 := fun (q9 : Tropic.Good q5 false false q10) => @Iff.mp (0 < q10) (¬Tropic.Good q5 true true q10) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q10) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q10 true q9)
   let q13 := Scale.v (QS 503000000)
   let q14 := Tropic.Step.one q5
   have q15 := Tropic.Step.cmp_link q5 q13 q10 q14 (@And.right _ _ (@QS_cmp _)) q12
   have q16 := @Nat.le_of_ble_eq_true (Nat.succ 503000000) 505000000 rfl
   have q17 := @Iff.mp _ (¬Tropic.Cmp q5 q10 q2 q14) (@Iff.refl _) (Q_gap q16)
   let q18 := Tropic.Step.cost q5 q13
   let q19 : (Hy ℝ) := hnatCast (QN 505000000)
   let q20 : (Tropic.Basis q5) := { base := 13, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q18) fun h => q14) (Tropic.fork q5 2 (fun h => q13) fun h => q2)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h =>
     Tropic.Step.cost q5 q2) fun h => q3) (Tropic.fork q5 6 (fun h => q6) (Tropic.fork q5 7 (fun h => q19) fun h => q10))) }
   have q21 := Tropic.spot_intro q5 q20 4 (Tropic.Step.cost q5 q2) 13 rfl rfl
   let q22 := Tropic.Mag.join q5 (Tropic.Mag.join q5 q8 q10) q2
   have q23 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q22)
   have q24 := Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q5 q20 3 q2 13 rfl rfl) _ _ q21 (Tropic.Step.cost_lb q5 q2) (Tropic.Step.cmp_z _ _ _ _ q17) (Tropic.Mag.leftMark _ _ _ _ q23)
   have q25 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ q2 _ (@Tropic.spot_intro q5 _ 4 _ 13 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ q2 (@Tropic.Mag.rootMark q5 _))) _ q24
   have q26 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 1 q14 13 rfl rfl))) _ q25
   have q27 := @Iff.mp _ (¬Tropic.Cmp q5 q8 q2 q14) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q28 := Tropic.checked q5 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))))) 13 rfl rfl
   have q29 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q20 1 q14 13 rfl rfl) _ _ (Tropic.spot_intro q5 q20 3 q2 13 rfl rfl) q27 q15 _ q26 q28
   have q30 := Tropic.Mag.joinOut _ _ _ _ q29 (@Tropic.Mag.forceOut q5 q20 q22 q10 q14 _ (Tropic.spot_intro q5 q20 1 q14 13 rfl rfl) q2 _ (Tropic.spot_intro q5 q20 3 q2 13 rfl rfl) q17 q15 _ q26 q28)
   have q32 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q20 1 q14 13 rfl rfl)
   have q33 := Tropic.Mag.ofUnit _ _ q22 _ (Tropic.Mag.negUnit _ _ _ q32)
   have q35 := Tropic.Mag.ofUnit _ _ q8 _ (Tropic.Mag.negUnit _ _ _ q32)
   have q38 := fun (q36 : Tropic.Good q5 false false q18) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q36)
   have q42 := @Iff.mp _ (¬Tropic.Cmp q5 q8 q10 q14) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q43 := Tropic.checked q5 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 13 8))))) 13 rfl rfl
   have q45 := fun (q34 : Tropic.Cmp q5 q8 q18 q14) => have q39 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q20 0 q18 13 rfl rfl) _ _ (Tropic.spot_intro q5 q20 1 q14 13 rfl rfl) q34 q38 (Tropic.Mag.rootMark q5 q8) :);
     have q40 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q20 0 q18 13 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q35 _ q39) (@Tropic.checked q5 q20 _ 13 rfl rfl) :); have q41 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q5 q20 8 q10 13 rfl rfl) _ _ (Tropic.spot_intro q5 q20 1 q14 13 rfl rfl) (@And.right _ _ (@QS_cmp _)) q12 q40 :); have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q20 1 q14 13 rfl rfl) _ _
     (Tropic.spot_intro q5 q20 8 q10 13 rfl rfl) q42 q15 _ q41 q43 :); (Tropic.Mag.finish _ _ q44 :)
   have q46 := Tropic.Mag.weak q5 q20 q22 q8 q18 (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.spot_intro q5 q20 0 q18 13 rfl rfl) q13 (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q5 q20 2 q13 13 rfl rfl)
     (Tropic.Step.cost_ub _ _ q45) q38 (Tropic.Mag.leftMark _ _ _ _ q23)
   have q47 := Tropic.Step.cmp_link _ q8 _ _ (Tropic.Step.cost_ub _ _ q45) q38
   have q48 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q20 2 q13 13 rfl rfl) _ _ (Tropic.spot_intro q5 q20 1 q14 13 rfl rfl) (@And.left _ _ (@QS_cmp _)) q47 (Tropic.Mag.rightMark _ _ _ _ q23)
   have q49 := Tropic.Mag.plus _ _ _ _ q33 _ (Tropic.Mag.plus _ _ _ _ q46 _ q48)
   have q50 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q20 0 q18 13 rfl rfl) _ q49 (@Tropic.checked q5 q20 _ 13 rfl rfl)
   let q54 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
   have q55 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q54 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q56 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
   let q57 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q56
   have q58 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) q57
   have q59 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q55 q58
   have q60 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q19 q2) (Tropic.X.NF.atom q5 q19) (Tropic.X.NF.atom q5 q2) q59
   have q61 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q19 q2) (@QN_cast _))
   have q62 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q56 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q63 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5))
   let q64 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q56
   let q65 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q54
   have q66 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q5) q57 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q54) q64 q65 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5))
     (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q62 q55 q63
   have q67 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q19 _ _ _ q60 q61) q66
   have q69 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q54 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q71 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) q64
   have q72 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q5) q64 q65 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q54) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q64 q55 q71
   have q73 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q56 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q83 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q6 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
   have q85 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q83 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q87 := Tropic.Op.sub q5 q6 q3
   have q88 := Tropic.X.Map.strict q5 (NSA.Obj.El (fixed ℕ)) Cash.NSARules.instEmbeddingElFixedNatReal n (hval i)
   have q90 := fun (q86 : ¬Tropic.Good q5 true false q87) => @Iff.mp _ (¬Tropic.Good q5 true true q87) q88 lt (Tropic.Step.sign_cover _ _ q86)
   have q91 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q92 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q83)
   have q93 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q91 q92
   have q94 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q6 q3) (Tropic.X.NF.atom q5 q6) (Tropic.X.NF.atom q5 q3) q93
   have q95 := Tropic.X.D.good _ _ q3 _ _ _ q94 (Classical.byContradiction q90)
   have q96 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q83 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q97 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q98 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q96 q97
   have q102 := fun (q1 : ¬Grow q2 q3 1) => have q82 := (fun (q7 : Tropic.Cmp q5 q8 q3 q6) => have q31 := (Tropic.Step.cmp_link _ _ _ _ q7 (Tropic.Step.cmp_z q5 q2 q3 q14 q1) :); have q51 := (Tropic.Mag.weak q5 q20 q22 q13 q6
     (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.spot_intro q5 q20 6 q6 13 rfl rfl) q19 (Tropic.Pack.spot (Nat.pow 13 7)) (Tropic.spot_intro q5 q20 7 q19 13 rfl rfl) (size w) q31 q50 :); have q52 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q5 q20 5 q3 13 rfl rfl) _ _ (Tropic.spot_intro q5 q20 6 q6 13 rfl rfl) q7 (Tropic.Step.cmp_z q5 q2 q3 q14 q1) (Tropic.Mag.leftMark _ _ _ _ q23) :); have q77 := (fun (q53 : ¬Tropic.Cmp q5 q8 q19 q2) =>
     have q68 := (Tropic.X.D.small q5 true q19 true q2 q65 (Tropic.X.NF.atom q5 q2) q53 :); have q70 := (Tropic.X.D.negate q5 true q19 q65 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q54) q68 q69 :);
     have q74 := (Tropic.X.D.doneNeg q5 true q19 q64 q57 (Tropic.X.D.plus _ _ _ _ _ _ q70 q67 q72) (Tropic.X.NF.atom q5 q19) q73 :); have q75 := (Tropic.Step.sign_zero q5 q19 (Cash.NSARules.nat_nonneg (QN 505000000)) q74 :);
     (Tropic.Step.cmp_link q5 q13 q6 q19 (size w) q31 q75 :) :); have q78 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q20 7 q19 13 rfl rfl) _ _ (Tropic.spot_intro q5 q20 3 q2 13 rfl rfl) (Classical.byContradiction q77)
     (Tropic.Step.cmp_link q5 q13 q6 q19 (size w) q31) (Tropic.Mag.leftMark _ _ _ _ q23) :); have q79 := (Tropic.Mag.plus _ _ _ _ q51 _ (Tropic.Mag.plus _ _ _ _ q52 _ q78) :); have q80 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q5 q20 1 q14 13 rfl rfl) _ _ (Tropic.spot_intro q5 q20 5 q3 13 rfl rfl) q1 q15 _ (Tropic.Mag.plus _ _ _ _ q26 _ q79) (@Tropic.checked q5 q20 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q30 q80) :) :); have q84 := (Tropic.X.D.small q5 true q3 true q6 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q83) (Tropic.X.NF.atom q5 q6) q82 :); have q99 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.negate _ _ _ _ _ q84 q85) q95 q98 :); have q100 := (Tropic.X.D.doneNeg _ _ _ _ _ q99 (Tropic.X.NF.atom q5 q3) q91 :); have q101 := (Tropic.Step.sign_zero q5 q3 (Cash.NSARules.nat_nonneg (hval i)) q100 :);
     (Tropic.Step.cmp_z q5 q2 q3 q14 q1 q101 :)
   exact Classical.byContradiction q102)

set_option maxHeartbeats 4000000 in
/-- Prefix energy moderate at J by step bounds and walking distance. -/
theorem mild {d : Deck E} (l : d.Late f) (s) {j} (le : j ≤ n) :
    (d.line g v s j).Mild (jGoal G) := by
  let P (k) := (d.line g v s k).chord 0
  have fold := l.plays.line g v s
  have z : P 0 ≺ₐ[peak G] 1 := by unfold P; (set_option backward.isDefEq.respectTransparency false in
                                             rename_i qi1
                                             let q2 := Ray.chord (Deck.line d g v s 0) 0
                                             have q4 := @Scale.instIsStrictOrderedRingR G
                                             let q5 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q4 }
                                             let q6 := q2 ^ 2
                                             let q7 := Ray.d2 (Deck.line d g v s 0) 0
                                             have q8 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q6 q7) (@And.right _ _ (@Ray.chord_spec G κ C E _ _)))
                                             let q9 := Tropic.Step.one q5
                                             let q10 := Tropic.Op.sub q5 q6 q7
                                             let q11 : (Tropic.Basis q5) := { base := 13, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => q9) (Tropic.fork q5 2 (fun h => q2) (Tropic.fork q5 3 (fun h => q6) fun h => q10)) }
                                             have q12 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro q5 q11 4 q10 13 rfl rfl) q8
                                             let q18 := Scale.res G (Scale.v polish)
                                             have q20 := @Iff.mp _ (¬Tropic.Cmp q5 q18 q9 q7) (@Iff.refl _) (Fold.zero fold)
                                             have q29 := Tropic.Mag.ofOne q5 q11 (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.spot_intro q5 q11 1 q9 13 rfl rfl)
                                             have q30 := Tropic.Mag.ofUnit q5 q11 q18 (Tropic.Pack.spot (Nat.pow 13 1)) q29
                                             have q39 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) 2)) (Tropic.Pack.plus
                                               (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 2)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                               (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))))) 13 rfl rfl
                                             have q41 := fun (q1 : ¬Much (peak G) q2 1) => have q19 := (fun (q17 : ¬Tropic.Cmp q5 q18 q9 q2) => q1 (@Iff.mpr _ _ (@Iff.refl _) q17) :); have q22 := (fun (q16 : Tropic.Good q5 true true q6) =>
                                               Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q19) (Tropic.Step.cmp_z _ _ _ _ q20) (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q5 q2 q6 1 rfl) (@Tropic.Step.sign_zero q5 q6
                                               (@Tropic.Step.pow_even q5 q2 q6 1 rfl) q16)) :); have q24 := (fun (q3 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q6 q7) => have q13 := (Tropic.Lin.ofSmall q5 q11 true q6 true q7 (Tropic.Pack.spot
                                               (Nat.pow 13 0)) (Tropic.spot_intro q5 q11 0 q7 13 rfl rfl) q3 :); have q14 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) q13 (Tropic.Pack.swap
                                               (Tropic.Pack.spot (Nat.pow 13 4))) q12 :); have q15 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q6 _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 4 _ 13 rfl rfl) q7 _
                                               (@Tropic.spot_intro q5 _ 0 q7 13 rfl rfl) q6 _ (@Tropic.spot_intro q5 _ 3 q6 13 rfl rfl) (@Tropic.Op.subRow q5 q6 q7))) _ q14 :); (Tropic.Lin.finish q5 q11 true q6 true (Tropic.Pack.spot
                                               (Nat.pow 13 3)) (@Tropic.spot_intro q5 _ 3 q6 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 0)))
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) q15 0
                                               (@Tropic.checked q5 q11 _ 13 rfl rfl) q22 :) :); have q27 := (fun (q25 : Tropic.Good q5 false false q6) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q19)
                                               (Tropic.Step.cmp_z _ _ _ _ q20) (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q5 q2 q6 1 rfl) q25) :); have q28 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q24) q27 :);
                                               have q31 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q11 1 q9 13 rfl rfl) _ _ (Tropic.spot_intro q5 q11 2 q2 13 rfl rfl) (Classical.byContradiction q19)
                                               (Tropic.Step.cmp_z _ _ _ _ q20) (Tropic.Mag.rootMark q5 q18) :); have q32 := (Tropic.Mag.plus _ _ _ _ q30 _ (Tropic.Mag.times _ _ _ _ q31 2) :); have q33 := (Tropic.Step.cmp_link _ _ _ _
                                               (Classical.byContradiction q19) (Tropic.Step.cmp_z _ _ _ _ q20) :); have q34 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q5 q11 2 q2 13 rfl rfl) _ _
                                               (Tropic.spot_intro q5 q11 3 q6 13 rfl rfl) _ (@Eq.refl (Scale.R G) q6) q33 :); have q35 := (Tropic.Mag.negUnit q5 q11 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 2)) 2)
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))) q34 :); have q36 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q11 3 q6 13 rfl rfl) _ _ (Tropic.spot_intro q5 q11 0 q7 13 rfl rfl)
                                               (Classical.byContradiction q24) q27 (Tropic.Mag.twoMark q5 q18) :); have q37 := (Tropic.Mag.ofUnit q5 q11 q18 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                               (Nat.pow 13 2)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))) q35 :); have q38 := (Tropic.Mag.plus _ _ _ _ q32 _ (Tropic.Mag.plus _ _ _ _ q37 _ q36) :);
                                               have q40 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q11 0 q7 13 rfl rfl) _ _ (Tropic.spot_intro q5 q11 1 q9 13 rfl rfl) q20 q28 _ q38 q39 :); (Tropic.Mag.finish _ _ q40 :)
                                             exact Classical.byContradiction q41)
  suffices P j ≼ₐ[jGoal G] 1 by
    unfold P at this; (set_option backward.isDefEq.respectTransparency false in
                       rename_i qi1
                       let q2 := Deck.line d g v s j
                       have q4 := @Scale.instIsStrictOrderedRingR G
                       let q5 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q4 }
                       let q6 := Tropic.Step.one q5
                       have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                       let q9 := Ray.energy q2
                       let q10 := Ray.chord q2 0 ^ 2
                       let q11 := Ray.d2 q2 0
                       let q12 := Tropic.Op.sub q5 q10 q11
                       let q13 : (Tropic.Basis q5) := { base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q9) fun h => Ray.chord q2 0)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q10)
                         fun h => Tropic.Op.sub q5 q11 q9) (Tropic.fork q5 5 (fun h => q11) fun h => q12)) }
                       have q14 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q13 0 q6 13 rfl rfl)
                       let q15 := Scale.res G (Q 505000000)
                       have q16 := Tropic.Mag.ofUnit _ _ q15 _ (Tropic.Mag.negUnit _ _ _ q14)
                       have q17 := Tropic.spot_intro q5 q13 2 (Ray.chord q2 0) 13 rfl rfl
                       have q20 := Tropic.spot_intro q5 q13 4 (Tropic.Op.sub q5 q11 q9) 13 rfl rfl
                       have q21 := Tropic.Lin.radd _ _ _ _ q20 _ _ (Tropic.spot_intro q5 q13 1 q9 13 rfl rfl) _ _ (Tropic.spot_intro q5 q13 5 q11 13 rfl rfl) (Tropic.Op.subRow q5 q11 q9)
                       have q22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q13 6 q12 13 rfl rfl) _ _ (Tropic.spot_intro q5 q13 5 q11 13 rfl rfl) _ _ (Tropic.spot_intro q5 q13 3 q10 13 rfl rfl) (Tropic.Op.subRow q5 q10 q11)
                       have q23 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q21) _ (Tropic.Lin.rzNeg _ _ _ q22)
                       have q24 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q11 q9) (@Ray.d2_zero G κ C E q2))
                       have q25 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q23) (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q20 q24)
                       have q27 := @Iff.mp _ (Tropic.Good q5 false false q12) (Tropic.Op.eqSub q5 q10 q11) (@And.right _ _ (@Ray.chord_spec G κ C E q2 _))
                       have q28 := Tropic.Lin.ofGood q5 q13 true q9 false q12 (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.spot_intro q5 q13 6 q12 13 rfl rfl) (Tropic.Step.of_zero _ _ false q27)
                       have q40 := Tropic.checked q5 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                         (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) 2)) (Tropic.Pack.plus (Tropic.Pack.plus
                         (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 2)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                         (Nat.pow 13 1))))))) 13 rfl rfl
                       have q42 := fun (q1 : ¬Ray.Mild (jGoal G) q2) => have q32 := (fun (q30 : Tropic.Good q5 true true q9) => have q31 := (Tropic.Step.sign_zero q5 q9 (@Ray.energy_nonneg G κ C E q2) q30 :);
                         (Tropic.Step.cmp_z q5 q15 q9 q6 q1 q31 :) :); have q34 := (fun (q19 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q9 q10) => have q26 := (Tropic.Lin.ofSmall q5 q13 true q9 true q10 (Tropic.Pack.spot (Nat.pow 13 3))
                         (Tropic.spot_intro q5 q13 3 q10 13 rfl rfl) q19 :); have q29 := (Tropic.Lin.plus q5 q13 true q9 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) q26 (Tropic.Pack.spot (Nat.pow 13 6)) q28 :);
                         (Tropic.Lin.finish q5 q13 true q9 true (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.spot_intro q5 q13 1 q9 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                         (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))))) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))
                         (Tropic.Pack.spot (Nat.pow 13 6)))) (Tropic.Lin.plus _ _ _ _ _ q25 _ q29) 0 (@Tropic.checked q5 q13 _ 13 rfl rfl) q32 :) :); have q36 := (fun (q18 : Tropic.Good q5 false false (Ray.chord q2 0)) =>
                         Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) (Tropic.Step.cmp_z q5 q15 q9 q6 q1) (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q5 _ q10 1 rfl) q18) :); have q37 := (Tropic.Mag.weak _ _ _ _ _ _ q17 _ _
                         (Tropic.spot_intro q5 q13 0 q6 13 rfl rfl) this q36 (Tropic.Mag.rootMark q5 q15) :); have q38 := (Tropic.Mag.plus _ _ _ _ q16 _ (Tropic.Mag.times _ _ _ _ q37 2) :); have q39 := (Tropic.Mag.plus _ _ _ _ q38 _
                         (@Tropic.Mag.plus q5 q13 q15 _ (@Tropic.Mag.ofUnit q5 q13 q15 _ (@Tropic.Mag.ofPow q5 q13 _ _ q17 q10 _ (Tropic.spot_intro q5 q13 3 q10 13 rfl rfl) 2 rfl q36)) _ (@Tropic.Mag.weak q5 q13 q15 _ q9 _
                         (Tropic.spot_intro q5 q13 1 q9 13 rfl rfl) q10 _ (Tropic.spot_intro q5 q13 3 q10 13 rfl rfl) (Classical.byContradiction q34) (Tropic.Step.cmp_z q5 q15 q9 q6 q1) (@Tropic.Mag.twoMark q5 q15))) :);
                         have q41 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q13 0 q6 13 rfl rfl) _ _ (Tropic.spot_intro q5 q13 1 q9 13 rfl rfl) q1 q8 _ q39 q40 :); (Tropic.Mag.finish _ _ q41 :)
                       exact Classical.byContradiction q42)
  rcases (show 0 ≤ j by (suffices q0 : ∀ {x20 : ℕ}, @LE.le ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) x20 from (by
                            set_option backward.isDefEq.respectTransparency false in
                            have q11 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :); have q9 := (fun
                              (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 j q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q5 :);
                              have q8 := (Transfer.finish _ _ q6 (fun (q7 : ShelfModel.Sample) => @q0 (q2 q7)) :); (Transfer.doneBase q1 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q9 :)
                            exact Transfer.doneClose _ _ q11); clear j le; intro j); omega).eq_or_lt with e|pos
  · rw [←e]; (set_option backward.isDefEq.respectTransparency false in
              have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
              let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
              let q5 := Tropic.Step.one q4
              have q7 := @Nat.le_of_ble_eq_true (Nat.succ 505000000) 509000000 rfl
              have q8 := @Iff.mp _ (¬Tropic.Cmp q4 (Q 505000000) (Q 509000000) q5) (@Iff.refl _) (Q_gap q7)
              have q9 := Tropic.Step.cmp_link q4 (Scale.v polish) (Q 509000000) q5 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8)
              have q12 := fun (q10 : Tropic.Cmp q4 (Scale.R.val (Scale.res G (Scale.v polish))) q5 (Scale.R.val (P 0))) => Iff.mp (@Iff.refl _) z (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q10)
              have q13 := Tropic.spot_intro q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => q5) fun h => Scale.R.val (P 0) }) 1 (Scale.R.val (P 0)) 5 rfl rfl
              have q14 := Tropic.spot_intro q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => q5) fun h => Scale.R.val (P 0) }) 0 q5 5 rfl rfl
              have q17 := fun (q1 : ¬Grow (jGoal G) (P 0) 1) => have q6 := (fun (q2 : Tropic.Cmp q4 (Scale.R.val (Scale.res G (Q 505000000))) (Scale.R.val (P 0)) q5) => q1 (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q2) :);
                have q15 := (Tropic.Mag.strong _ _ (Scale.R.val (Scale.res G (Q 505000000))) _ _ _ q13 _ _ q14 q12 (Tropic.Step.cmp_z _ _ _ _ q6) :); have q16 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 5 rfl rfl) _ _
                (@Tropic.spot_intro _ _ 1 _ 5 rfl rfl) q6 q9 _ q15 (@Tropic.checked q4 _ _ 5 rfl rfl) :); (Tropic.Mag.finish _ _ q16 :)
              exact Classical.byContradiction q17)
  obtain ⟨i,_,k⟩ := gain_step pos (le.trans w.le) P (by unfold P; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Ray.legal_chord J) (Plot.app (Plot.app (Plot.app (Plot.app (Deck.legal_line d J) (legal_auto g J))
                                                          (legal_auto v J)) (legal_auto s J)) ‹Plot x›)) (legal_auto 0 J))
  let A := d.line g v s (hval i)
  let U := d.cell g v s i
  let B := d.line g v s (hval i+1)
  have cell : U.Mild (jGoal G) := by
    unfold U Deck.cell Ray.Mild
    rw [Gain.energy]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _
     let q2 := stepGain g (ieval v i)
     let q3 := cash q2 G ^ 2
     let q4 := Ray.energy (Deck.X d (ipair live i) (turn s (ieval v i)))
     let q5 := q3 * q4
     have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
     let q9 := Q 505000000
     let q10 := Scale.R.val (Scale.res G q9)
     let q11 := Scale.R.val q4
     let q12 := Scale.R.val q3 * q11
     let q13 := Tropic.Step.one q8
     have q15 := @Nat.le_of_ble_eq_true (Nat.succ 505000000) 509000000 rfl
     let q16 := Q 509000000
     have q17 := @Iff.mp _ (¬Tropic.Cmp q8 q9 q16 q13) (@Iff.refl _) (Q_gap q15)
     have q18 := Tropic.Step.cmp_link q8 (Scale.v polish) q16 q13 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q17)
     let q19 := q2.val
     let q20 := Scale.R.val (Scale.res G q19)
     let q21 := q19 - q20
     let q22 := Scale.R.val (cash q2 G) ^ 2
     let q23 := Tropic.Step.cost q8 (Scale.v polish)
     let q24 := Tropic.Step.cost q8 (Scale.v accuracy)
     let q25 := Q 503000000
     let q26 := q19 ^ 2
     let q27 : (Hy ℝ) := hnatCast J
     let q28 := q27 * q26
     let q29 := q9 - q10
     let q30 : (Tropic.Basis q8) := { base := 25, env := Tropic.fork q8 11 (Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q13) (Tropic.fork q8 1 (fun h => q12) fun h => q21)) (Tropic.fork q8 3 (fun h => q20)
                                        (Tropic.fork q8 4 (fun h => q22) fun h => q11))) (Tropic.fork q8 8 (Tropic.fork q8 6 (fun h => q23) (Tropic.fork q8 7 (fun h => Scale.v polish) fun h => Q 510000000)) (Tropic.fork q8 9 (fun h => q19)
                                        (Tropic.fork q8 10 (fun h => q9) fun h => Tropic.Step.cost q8 q9)))) (Tropic.fork q8 17 (Tropic.fork q8 14 (Tropic.fork q8 12 (fun h => q16) (Tropic.fork q8 13 (fun h => q24) fun h =>
       Scale.v accuracy)) (Tropic.fork q8 15 (fun h => q25) (Tropic.fork q8 16 (fun h => Tropic.Step.cost q8 q25) fun h => Tropic.Step.cost q8 q10))) (Tropic.fork q8 20 (Tropic.fork q8 18 (fun h => q10) (Tropic.fork q8 19 (fun h => q26)
       fun h => q27)) (Tropic.fork q8 21 (fun h => q28) (Tropic.fork q8 22 (fun h => q29) fun h => Tropic.Step.cost q8 q16)))) }
     have q31 := Tropic.X.G.upper q8 (XRTrop.residue G) q12 (XRTrop.val G q5) (@Eq.refl Bool true)
     let q32 := Tropic.Mag.join q8 q10 (Scale.v G)
     have q33 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q8 q32)
     have q35 := Tropic.checked q8 q30 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 25 1))))) 25 rfl rfl
     let q38 := Tropic.Mag.join q8 (Tropic.Mag.join q8 q10 q16) (Scale.v G)
     have q39 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q8 q38)
     have q42 := Tropic.spot_intro q8 q30 8 (Q 510000000) 25 rfl rfl
     have q43 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
     have q44 := @Iff.mp _ (¬Tropic.Cmp q8 q16 (Q 510000000) q13) (@Iff.refl _) (Q_gap q43)
     have q45 := Tropic.Mag.weak _ _ _ _ _ _ q42 _ _ (Tropic.spot_intro q8 q30 0 q13 25 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q44) q39
     have q46 := Tropic.checked q8 q30 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 25 8))))) 25 rfl rfl
     have q47 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q30 0 q13 25 rfl rfl) _ _ q42 q44 q18 _ q45 q46
     have q48 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q30 0 q13 25 rfl rfl)
     have q49 := Tropic.Mag.ofUnit _ _ q38 _ (Tropic.Mag.negUnit _ _ _ q48)
     have q50 := Tropic.spot_intro q8 q30 7 (Scale.v polish) 25 rfl rfl
     let q52 := Tropic.Step.two q8
     have q53 := @Nat.le_of_ble_eq_true (Nat.succ 503000000) 505000000 rfl
     have q54 := @Iff.mp _ (¬Tropic.Cmp q8 q25 q9 q13) (@Iff.refl _) (Q_gap q53)
     have q55 := Tropic.spot_intro q8 q30 11 (Tropic.Step.cost q8 q9) 25 rfl rfl
     have q56 := Tropic.Mag.twoMark q8 (Tropic.Mag.join q8 q25 q9)
     have q57 := Tropic.Mag.weak _ _ _ q52 _ _ (Tropic.spot_intro q8 q30 10 q9 25 rfl rfl) _ _ q55 (Tropic.Step.cost_lb q8 q9) (Tropic.Step.cmp_z _ _ _ _ q54) q56
     have q58 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 q30 _ q9 _ (@Tropic.spot_intro q8 q30 11 _ 25 rfl rfl) (@Tropic.Mag.rightMark q8 _ q25 q9 (@Tropic.Mag.rootMark q8 _))) _ q57
     have q59 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q30 _ _ q48) _ q58
     have q60 := Tropic.checked q8 q30 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))))))) 25 rfl rfl
     have q61 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q30 0 q13 25 rfl rfl) _ _ (Tropic.spot_intro q8 q30 10 q9 25 rfl rfl) q54 q18 _ q59 q60
     have q64 := fun (q62 : Tropic.Good q8 false false q23) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q62)
     have q71 := fun (q51 : Tropic.Cmp q8 q52 q23 q13) => have q65 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q30 6 q23 25 rfl rfl) _ _ (Tropic.spot_intro q8 q30 0 q13 25 rfl rfl) q51 q64 q56 :);
       have q66 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q30 _ _ (Tropic.Mag.negUnit _ _ _ q48)) _ q65 :); have q67 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q30 6 q23 25 rfl rfl) _ q66
       (@Tropic.checked q8 q30 _ 25 rfl (@Eq.refl Bool true)) :); have q68 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q30 12 q16 25 rfl rfl) _ _ (Tropic.spot_intro q8 q30 0 q13 25 rfl rfl) (@And.right _ _ (@QS_cmp _))
       (Tropic.Step.cmp_z _ _ _ _ q17) q67 :); have q69 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q30 0 q13 25 rfl rfl) _ _ (Tropic.spot_intro q8 q30 12 q16 25 rfl rfl) q17 q18 _ q68 (@Tropic.checked q8 q30 _ 25 rfl
       (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q61 q69) :)
     have q72 := Tropic.Mag.weak q8 q30 q38 q52 q23 (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.spot_intro q8 q30 6 q23 25 rfl rfl) (Scale.v polish) (Tropic.Pack.spot (Nat.pow 25 7)) q50 (Tropic.Step.cost_ub _ _ q71) q64
       (Tropic.Mag.twoMark q8 q38)
     have q73 := Tropic.Step.cmp_link _ q52 _ _ (Tropic.Step.cost_ub _ _ q71) q64
     have q74 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q8 q38 _ _ (Tropic.Mag.rootMark q8 q38))
     have q75 := Tropic.Mag.weak _ _ _ _ _ _ q50 _ _ (Tropic.spot_intro q8 q30 0 q13 25 rfl rfl) (@And.left _ _ (@QS_cmp _)) q73 q74
     have q76 := Tropic.Mag.plus _ _ _ _ q49 _ (Tropic.Mag.plus _ _ _ _ q72 _ q75)
     have q77 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q30 6 q23 25 rfl rfl) _ q76 (@Tropic.checked q8 q30 _ 25 rfl (@Eq.refl Bool true))
     have q86 := Tropic.spot_intro q8 q30 16 (Tropic.Step.cost q8 q25) 25 rfl rfl
     let q87 := Tropic.Mag.join q8 (Tropic.Mag.join q8 q52 q25) q10
     have q88 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q8 q87)
     have q89 := Tropic.Mag.marked _ _ _ _ _ q86 (Tropic.Mag.rightMark _ _ _ _ q88)
     let q91 := Tropic.Step.zero q8
     have q93 := fun (q90 : Tropic.Good q8 false false q25) => @Iff.mp (0 < q25) (¬Tropic.Good q8 true true q25) (Tropic.Op.ltNot q8 q91 q25) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q8 q25 true q90)
     have q94 := Tropic.Mag.weak _ _ _ q52 _ _ (Tropic.spot_intro q8 q30 15 q25 25 rfl rfl) _ _ q86 (Tropic.Step.cost_lb q8 q25) q93 (Tropic.Mag.leftMark _ _ _ _ q88)
     have q95 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q30 _ _ q48) _ (Tropic.Mag.plus _ _ _ _ q89 _ q94)
     have q96 := @Iff.mp _ (¬Tropic.Cmp q8 q52 q25 q13) (@Iff.refl _) (@And.right _ _ (@Q_large _))
     have q97 := Tropic.checked q8 q30 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 16))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 15))))))) 25 rfl rfl
     have q98 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q30 0 q13 25 rfl rfl) _ _ (Tropic.spot_intro q8 q30 15 q25 25 rfl rfl) q96 q18 _ q95 q97
     have q99 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q30 17 _ 25 rfl rfl) (@Tropic.Mag.rightMark q8 q87 _ q10 (Tropic.Mag.rootMark q8 q87))
     have q100 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q87 _ q48) _ q99
     let q104 := Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 q10 q9) q16) (Scale.v G)
     have q105 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q8 q104)
     have q108 := Tropic.spot_intro q8 q30 23 (Tropic.Step.cost q8 q16) 25 rfl rfl
     have q109 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q8 q104 _ _ (Tropic.Mag.rootMark q8 q104))
     have q110 := Tropic.Mag.weak q8 q30 q104 q52 q16 (Tropic.Pack.spot (Nat.pow 25 12)) (Tropic.spot_intro q8 q30 12 q16 25 rfl rfl) (Tropic.Step.cost q8 q16) (Tropic.Pack.spot (Nat.pow 25 23)) q108 (Tropic.Step.cost_lb q8 q16)
       (Tropic.Step.cmp_z _ _ _ _ q17) (Tropic.Mag.twoMark q8 q104)
     have q111 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q108 q109) _ q110
     have q112 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q104 _ q48) _ q111
     have q113 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q30 0 q13 25 rfl rfl) _ _ (Tropic.spot_intro q8 q30 12 q16 25 rfl rfl) q17 q18 _ q112 (@Tropic.checked q8 q30 _ 25 rfl (@Eq.refl Bool true))
     have q115 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q8 q104 _ q16 (@Tropic.Mag.leftMark q8 q104 _ _ (Tropic.Mag.rootMark q8 q104)))
     have q116 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q55 q115) _ (@Tropic.Mag.weak q8 q30 q104 q52 q9 _ (Tropic.spot_intro q8 q30 10 q9 25 rfl rfl) _ _ q55 (Tropic.Step.cost_lb q8 q9) (Tropic.Step.cmp_z _ _ _ _ q54)
       (Tropic.Mag.twoMark q8 q104))
     have q117 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q104 _ q48) _ q116
     let q127 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
     have q128 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q127 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q129 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
     let q130 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q129
     have q131 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) q130
     have q132 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q128 q131
     have q133 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q9 q10) (Tropic.X.NF.atom q8 q9) (Tropic.X.NF.atom q8 q10) q132
     have q135 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q129 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q136 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8))
     have q137 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q135 q128 q136
     have q138 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q127 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q140 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q129)
     have q141 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q128 q140
     have q143 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q129 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q149 := Tropic.spot_intro q8 q30 17 (Tropic.Step.cost q8 q10) 25 rfl rfl
     let q167 := Tropic.Op.mul q8 q26 q9
     have q168 := Tropic.Step.square q8 q19 q26 (Tropic.Op.powTwo q8 q19)
     have q171 := fun (q169 : ¬Tropic.Good q8 true false q9) => @Iff.mp (0 < q9) (¬Tropic.Good q8 true true q9) (Tropic.Op.ltNot q8 q91 q9) (@And.left _ _ (@Q_large _)) (Tropic.Step.sign_cover _ _ q169)
     have q172 := Tropic.Step.prod_sign q8 q26 q9 q167 (@Eq.refl (Hy ℝ) q167) false false q168 (Classical.byContradiction q171)
     have q173 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
     have q174 := @Cash.Proof.preB _ (Tropic.X.NF.setup q8) q19 _ _ _ 1 1 q173
     have q175 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q174 rfl
     let q176 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
     let q177 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q176
     let q178 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q19 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
     let q179 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q178
     have q180 := Tropic.X.NF.mul q8 q19 q19 q26 q177 q177 q179 (Tropic.Op.powTwo q8 q19) (Tropic.X.NF.atom q8 q19) (Tropic.X.NF.atom q8 q19) q175
     have q181 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) q178
     have q182 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) q27 _ _ _ 1 q181
     have q183 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q182 rfl
     let q184 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q27 (nat_lit 1) q178
     let q185 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q184
     have q186 := Tropic.X.NF.mul q8 q27 q26 q28 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q27 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))) q179 q185
       (@Eq.refl (Hy ℝ) q28) (Tropic.X.NF.atom q8 q27) q180 q183
     have q188 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q184 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q190 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q8) q178
     have q191 := @Cash.Proof.preR _ (Tropic.X.NF.setup q8) q27 _ _ _ 1 q190
     have q192 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q191 rfl
     have q193 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) q129
     have q194 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) q19 _ _ _ 2 q193
     have q195 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q194 rfl
     let q196 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q19 (nat_lit 2) q129
     let q197 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q196
     have q198 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q197 q185
     have q199 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q195 q192 q198
     let q200 := Tropic.Op.mul q8 q26 (Tropic.Op.sub q8 q27 q9)
     have q201 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q27 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
     have q202 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q143 q201
     have q203 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q27 q9) (Tropic.X.NF.atom q8 q27) (Tropic.X.NF.atom q8 q9) q202
     have q204 := Tropic.X.NF.mul _ q26 _ q200 _ _ _ (@Eq.refl (Hy ℝ) q200) q180 q203 q199
     have q205 := Tropic.Step.of_zero _ _ false (@Tropic.Step.prod_right q8 q26 _ q200 (@Eq.refl (Hy ℝ) q200) (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q27 q9) (@QN_cast _)))
     have q206 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q184 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q207 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) q197
     have q208 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q8) q197 q185 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q184) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q197 q206 q207
     have q210 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q196 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q211 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q194 rfl
     have q212 := Tropic.X.NF.mul q8 q26 q9 q167 q179 q130 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q196) (@Eq.refl (Hy ℝ) q167) q180 (Tropic.X.NF.atom q8 q9) q211
     have q221 := Tropic.Mag.ofUnit _ _ q87 _ (Tropic.Mag.negUnit _ _ _ q48)
     have q222 := Tropic.spot_intro q8 q30 14 (Scale.v accuracy) 25 rfl rfl
     have q224 := Tropic.Mag.ofUnit _ _ q52 _ (Tropic.Mag.negUnit _ _ _ q48)
     have q227 := fun (q225 : Tropic.Good q8 false false q24) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q225)
     have q232 := fun (q223 : Tropic.Cmp q8 q52 q24 q13) => have q228 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q30 13 q24 25 rfl rfl) _ _ (Tropic.spot_intro q8 q30 0 q13 25 rfl rfl) q223 q227 (Tropic.Mag.rootMark q8 q52) :);
       have q229 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q30 13 q24 25 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q224 _ q228) (@Tropic.checked q8 q30 _ 25 rfl (@Eq.refl Bool true)) :); have q230 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q8 q30 15 q25 25 rfl rfl) _ _ (Tropic.spot_intro q8 q30 0 q13 25 rfl rfl) (@And.right _ _ (@QS_cmp _)) q93 q229 :); have q231 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q30 0 q13 25 rfl rfl) _ _
       (Tropic.spot_intro q8 q30 15 q25 25 rfl rfl) q96 q18 _ q230 (@Tropic.checked q8 q30 _ 25 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q231 :)
     have q233 := Tropic.Mag.weak q8 q30 q87 q52 q24 (Tropic.Pack.spot (Nat.pow 25 13)) (Tropic.spot_intro q8 q30 13 q24 25 rfl rfl) (Scale.v accuracy) (Tropic.Pack.spot (Nat.pow 25 14)) q222 (Tropic.Step.cost_ub _ _ q232) q227
       (Tropic.Mag.leftMark _ _ _ _ q88)
     have q234 := Tropic.Step.cmp_link _ q52 _ _ (Tropic.Step.cost_ub _ _ q232) q227
     have q235 := Tropic.Mag.weak _ _ _ _ _ _ q222 _ _ (Tropic.spot_intro q8 q30 0 q13 25 rfl rfl) (@And.left _ _ (@QS_cmp _)) q234 (Tropic.Mag.rightMark _ _ _ _ q88)
     have q236 := Tropic.Mag.plus _ _ _ _ q221 _ (Tropic.Mag.plus _ _ _ _ q233 _ q235)
     have q237 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q30 13 q24 25 rfl rfl) _ q236 (@Tropic.checked q8 q30 _ 25 rfl (@Eq.refl Bool true))
     have q242 := @Deck.Late.X_j _ qi1 _ _ _ _ _ l (ipair live i) (turn s (ieval v i))
     have q243 := @Iff.mp _ (Tropic.Cmp q8 q10 q11 q13) (@RTrop.grow G (jGoal G) q4 1) q242
     have q244 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q8 q87)
     have q257 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) q177
     let q258 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
     have q259 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q258 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q260 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q259 q257
     have q261 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q19 q20) (Tropic.X.NF.atom q8 q19) (Tropic.X.NF.atom q8 q20) q260
     have q263 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q176 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q264 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q8) q177 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q258) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q176) (@Cash.Proof.leaf (Hy ℝ)
       (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q258) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8)) q263 q259 q136
     have q265 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q258)
     have q266 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q263 q265
     have q273 := Tropic.Mag.ofUnit _ _ q32 _ (Tropic.Mag.negUnit _ _ _ q48)
     have q280 := fun (q1 : ¬Grow (jGoal G) q5 1) => have q14 := (fun (q6 : Tropic.Cmp q8 q10 q12 q13) => q1 (@Iff.mpr _ _ (@RTrop.grow G _ q5 _) q6) :); have q34 := (Tropic.Mag.weak q8 q30 q32 (Scale.v G) q12 (Tropic.Pack.spot
       (Nat.pow 25 1)) (Tropic.spot_intro q8 q30 1 q12 25 rfl rfl) q13 (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.spot_intro q8 q30 0 q13 25 rfl rfl) q31 (Tropic.Step.cmp_z _ _ _ _ q14) q33 :); have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q8 q30 0 q13 25 rfl rfl) _ _ (Tropic.spot_intro q8 q30 1 q12 25 rfl rfl) q14 q18 _ q34 q35 :); have q40 := (Tropic.Mag.weak q8 q30 q38 (Scale.v G) q12 (Tropic.Pack.spot (Nat.pow 25 1))
       (Tropic.spot_intro q8 q30 1 q12 25 rfl rfl) q13 (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.spot_intro q8 q30 0 q13 25 rfl rfl) q31 (Tropic.Step.cmp_z _ _ _ _ q14) q39 :); have q41 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q8 q30 0 q13 25 rfl rfl) _ _ (Tropic.spot_intro q8 q30 1 q12 25 rfl rfl) q14 q18 _ q40 q35 :); have q81 := (fun (q37 : ¬Tropic.Cmp q8 (Scale.v G) q19 q13) => have q78 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q8 q30 9 q19 25 rfl rfl) _ _ (Tropic.spot_intro q8 q30 0 q13 25 rfl rfl) (@And.right _ _ (@cost q2)) (Tropic.Step.cmp_z _ _ _ _ q37) q77 :); have q79 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q8 q30 0 q13 25 rfl rfl) _ _ (Tropic.spot_intro q8 q30 9 q19 25 rfl rfl) q37 q18 _ q78 (@Tropic.checked q8 q30 _ 25 rfl (@Eq.refl Bool true)) :); have q80 := (Tropic.Mag.joinOut _ _ _ _
       (Tropic.Mag.joinOut _ _ _ _ q41 q47) q79 :); (Tropic.Mag.finish _ _ q80 :) :); have q82 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q19) (Classical.byContradiction q81) :); have q83 := (@Iff.mp _ (¬Tropic.Cmp q8
       (Scale.v G) q13 q21) (@Iff.refl _) q82 :); have q106 := (Tropic.Mag.weak q8 q30 q104 (Scale.v G) q12 (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.spot_intro q8 q30 1 q12 25 rfl rfl) q13 (Tropic.Pack.spot (Nat.pow 25 0))
       (Tropic.spot_intro q8 q30 0 q13 25 rfl rfl) q31 (Tropic.Step.cmp_z _ _ _ _ q14) q105 :); have q107 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q30 0 q13 25 rfl rfl) _ _
       (Tropic.spot_intro q8 q30 1 q12 25 rfl rfl) q14 q18 _ q106 q35 :); have q114 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q107 q113) (@Tropic.Mag.forceOut q8 q30 q104 q16 q13 _
       (Tropic.spot_intro q8 q30 0 q13 25 rfl rfl) _ _ q42 q44 q18 _ (@Tropic.Mag.weak q8 q30 q104 _ _ _ q42 q13 _ (Tropic.spot_intro q8 q30 0 q13 25 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q44) q105) q46) :); have q120 := (fun
       (q103 : ¬Tropic.Cmp q8 (Scale.v G) q9 q13) => have q118 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q30 0 q13 25 rfl rfl) _ _ (Tropic.spot_intro q8 q30 10 q9 25 rfl rfl) q103 q18 _ q117 q60 :); (Tropic.Mag.finish _ _
       (Tropic.Mag.joinOut _ _ _ _ q114 q118) :) :); have q121 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q9) (Classical.byContradiction q120) :); have q122 := (@Iff.mp _ (¬Tropic.Cmp q8 (Scale.v G) q13 q29) (@Iff.refl _) q121 :);
       have q126 := (fun (q102 : Tropic.Promo q8 true q9 q29) => have q123 := (Tropic.Step.cmp_link _ q52 _ _ (Tropic.Step.promo_cmp _ _ _ _ q102) (Tropic.Step.cmp_z _ _ _ _ q54) :); have q124 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q8 q30 22 q29 25 rfl rfl) _ _ (Tropic.spot_intro q8 q30 0 q13 25 rfl rfl) q122 q123 _ (@Tropic.Mag.plus q8 q30 q32 _ (@Tropic.Mag.strong q8 q30 q32 q25 q13 _ (Tropic.spot_intro q8 q30 0 q13 25 rfl rfl) q9 _
       (Tropic.spot_intro q8 q30 10 q9 25 rfl rfl) q54 q18) _ (@Tropic.Mag.weak q8 q30 q32 q52 q9 _ (Tropic.spot_intro q8 q30 10 q9 25 rfl rfl) q29 _ (Tropic.spot_intro q8 q30 22 q29 25 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q102)
       (Tropic.Step.cmp_z _ _ _ _ q54) (@Tropic.Mag.twoMark q8 q32))) (@Tropic.checked q8 q30 _ 25 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q36 q124) :) :);
       have q134 := (Tropic.X.D.lack q8 q9 true q29 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q130 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q127)) q133 q126 :); have q146 := (fun
       (q101 : ¬Tropic.Promo q8 true q9 q10) => have q139 := (Tropic.X.D.lack q8 q9 true q10 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q127) (Tropic.X.NF.atom q8 q10) q101 :); have q142 := (Tropic.X.D.plus _ _ _ _ _ _
       (Tropic.X.D.negate _ _ _ _ _ q139 q138) (Tropic.X.D.negate _ _ _ _ _ q134 q137) q141 :); have q144 := (Tropic.X.D.doneNeg _ _ _ _ _ q142 (Tropic.X.NF.atom q8 q9) q143 :); (@Iff.mp (0 < q9) (¬Tropic.Good q8 true true q9)
       (Tropic.Op.ltNot q8 q91 q9) (@And.left _ _ (@Q_large _)) q144 :) :); have q147 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q146) :); have q148 := (Tropic.Step.cmp_link _ q52 _ _ q147
       (Tropic.Step.cmp_z _ _ _ _ q54) :); have q150 := (Tropic.Mag.weak _ _ _ q52 _ _ (Tropic.spot_intro q8 q30 18 q10 25 rfl rfl) _ _ q149 (Tropic.Step.cost_lb q8 q10) q148 (Tropic.Mag.leftMark _ _ _ _ q88) :);
       have q151 := (Tropic.Mag.weak _ _ _ q52 _ _ (Tropic.spot_intro q8 q30 10 q9 25 rfl rfl) _ _ (Tropic.spot_intro q8 q30 18 q10 25 rfl rfl) q147 (Tropic.Step.cmp_z _ _ _ _ q54) (Tropic.Mag.leftMark _ _ _ _ q88) :);
       have q152 := (Tropic.Mag.plus _ _ _ _ q100 _ (Tropic.Mag.plus _ _ _ _ q150 _ q151) :); have q153 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q30 0 q13 25 rfl rfl) _ _
       (Tropic.spot_intro q8 q30 10 q9 25 rfl rfl) q54 q18 _ q152 (@Tropic.checked q8 q30 _ 25 rfl (@Eq.refl Bool true)) :); have q156 := (fun (q154 : Tropic.Good q8 false false q22) => Tropic.Step.cmp_z _ _ _ _ q14
       (Tropic.Step.prod_left q8 q22 q11 q12 rfl q154) :); have q157 := (Tropic.Mag.ofMul q8 q30 q20 (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.spot_intro q8 q30 3 q20 25 rfl rfl) q20 (Tropic.Pack.spot (Nat.pow 25 3))
       (Tropic.spot_intro q8 q30 3 q20 25 rfl rfl) q22 (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.spot_intro q8 q30 4 q22 25 rfl rfl) (Tropic.Op.powTwo q8 q20) q156 :); have q158 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.ofUnit _ _ q87 _ q157) _ (@Tropic.Mag.ofUnit q8 q30 q87 _ (@Tropic.Mag.ofMul q8 q30 q22 _ (Tropic.spot_intro q8 q30 4 q22 25 rfl rfl) q11 _ (@Tropic.spot_intro q8 q30 5 q11 25 rfl rfl) q12 _
       (Tropic.spot_intro q8 q30 1 q12 25 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q14))) :); have q162 := (fun (q159 : Tropic.Good q8 false false q20) => have q160 := (Tropic.Step.prod_left q8 q20 q20 q22 (Tropic.Op.powTwo q8 q20) q159 :);
       (Tropic.Step.cmp_z _ _ _ _ q14 (Tropic.Step.prod_left q8 q22 q11 q12 rfl q160) :) :); have q241 := (fun (q239 : Tropic.Good q8 false false q11) => Tropic.Step.cmp_z _ _ _ _ q14 (Tropic.Step.prod_right q8 q22 q11 q12 rfl q239) :);
       have q245 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q30 5 q11 25 rfl rfl) _ _ (Tropic.spot_intro q8 q30 0 q13 25 rfl rfl) q243 q241 q244 :); have q255 := (fun (q85 : Tropic.Cmp q8 q52 q20 q19) =>
       have q163 := (Tropic.Step.prod_nz q8 q19 q19 q26 (Tropic.Op.powTwo q8 q19) (Tropic.Step.cmp_link _ _ _ _ q85 q162) (Tropic.Step.cmp_link _ _ _ _ q85 q162) :); have q164 := (Tropic.Mag.ofMul q8 q30 q19 (Tropic.Pack.spot
       (Nat.pow 25 9)) (Tropic.spot_intro q8 q30 9 q19 25 rfl rfl) q19 (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.spot_intro q8 q30 9 q19 25 rfl rfl) q26 (Tropic.Pack.spot (Nat.pow 25 19)) (Tropic.spot_intro q8 q30 19 q26 25 rfl rfl)
       (Tropic.Op.powTwo q8 q19) q163 :); have q165 := (Tropic.Mag.ofUnit _ _ q87 _ (Tropic.Mag.negUnit _ _ _ q164) :); have q215 := (fun (q166 : ¬Tropic.Cmp q8 q52 q167 q28) =>
       have q187 := (Tropic.X.D.small q8 true q167 true q28 q185 q186 q166 :); have q189 := (Tropic.X.D.negate q8 true q167 q185 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q184) q187 q188 :);
       have q209 := (Tropic.X.D.plus _ _ _ _ _ _ q189 (Tropic.X.D.good _ _ q167 _ _ _ q204 q205) q208 :); have q213 := (Tropic.Step.sign_zero _ _ q172 (Tropic.X.D.doneNeg _ _ _ _ _ q209 q212 q210) :); (Tropic.Step.prod_nz _ q26 q9 _
       (@Eq.refl (Hy ℝ) q167) q163 (Tropic.Step.cmp_z _ _ _ _ q54) q213 :) :); have q216 := (Tropic.Step.prod_nz q8 q26 q9 q167 rfl q163 (Tropic.Step.cmp_z _ _ _ _ q54) :); have q217 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q215) q216 :); have q218 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q30 20 q27 25 rfl rfl) _ _ (Tropic.spot_intro q8 q30 19 q26 25 rfl rfl) _ _
       (Tropic.spot_intro q8 q30 21 q28 25 rfl rfl) rfl q217 :); have q219 := (Tropic.Mag.ofUnit _ _ q87 _ (Tropic.Mag.negUnit _ _ _ q218) :); have q220 := (Tropic.Mag.plus _ _ _ _ q158 _ (Tropic.Mag.plus _ _ _ _ q165 _ q219) :);
       have q238 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q30 21 q28 25 rfl rfl) _ _ (Tropic.spot_intro q8 q30 0 q13 25 rfl rfl) (small w i) q217 q237 :); have q248 := (fun (q246 : Tropic.Good q8 false false q27) =>
       Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q215) q216 (Tropic.Step.prod_left q8 q27 q26 q28 rfl q246) :); have q249 := (Tropic.X.Gap.lower _ _ (Tropic.X.G.gap _ _ _ (XRTrop.hnat J) rfl) q248 :);
       have q250 := (Tropic.Mag.weak _ _ _ q52 _ _ (Tropic.spot_intro q8 q30 0 q13 25 rfl rfl) _ _ (Tropic.spot_intro q8 q30 20 q27 25 rfl rfl) q249 q18 (Tropic.Mag.leftMark _ _ _ _ q88) :); have q251 := (Tropic.Mag.plus _ _ _ _ q250 _
       (@Tropic.Mag.times q8 q30 q87 _ (@Tropic.Mag.weak q8 q30 q87 q52 q20 _ (Tropic.spot_intro q8 q30 3 q20 25 rfl rfl) q19 _ (Tropic.spot_intro q8 q30 9 q19 25 rfl rfl) q85 q162 (Tropic.Mag.leftMark _ _ _ _ q88)) 2) :);
       have q252 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q238 _ q245) _ q251 :); have q253 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q30 0 q13 25 rfl rfl) _ _
       (Tropic.spot_intro q8 q30 1 q12 25 rfl rfl) q14 q18 _ (Tropic.Mag.plus _ _ _ _ q220 _ q252) (@Tropic.checked q8 q30 _ 25 rfl (@Eq.refl Bool true)) :); have q254 := (Tropic.Mag.joinOut _ _ _ _
       (Tropic.Mag.joinOut _ _ _ _ q98 q153) q253 :); (Tropic.Mag.finish _ _ q254 :) :); have q256 := (Tropic.X.D.small q8 false q20 false q19 q177 (Tropic.X.NF.atom q8 q19) q255 :); have q271 := (fun (q84 : ¬Tropic.Cmp q8 q52 q20 q21) =>
       have q262 := (Tropic.X.D.small q8 false q20 true q21 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q177 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q258)) q261 q84 :); have q267 := (Tropic.X.D.plus _ _ _ _ _ _ q256
       (Tropic.X.D.negate _ _ _ _ _ q262 q264) q266 :); have q268 := (Tropic.X.D.donePos _ _ _ _ q267 (Tropic.X.NF.atom q8 q20) :); have q269 := (Tropic.Step.prod_left q8 q20 q20 q22 (Tropic.Op.powTwo q8 q20) q268 :);
       (Tropic.Step.cmp_z _ _ _ _ q14 (Tropic.Step.prod_left q8 q22 q11 q12 rfl q269) :) :); have q272 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q271) q162 :); have q274 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.times _ _ _ _ q273 2) _ (@Tropic.Mag.plus q8 q30 q32 _ (@Tropic.Mag.ofUnit q8 q30 q32 _ q157) _ (@Tropic.Mag.ofUnit q8 q30 q32 _ (@Tropic.Mag.ofMul q8 q30 q22 _ (Tropic.spot_intro q8 q30 4 q22 25 rfl rfl) q11 _
       (Tropic.spot_intro q8 q30 5 q11 25 rfl rfl) q12 _ (Tropic.spot_intro q8 q30 1 q12 25 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q14)))) :); have q275 := (Tropic.Mag.strong _ _ q32 _ _ _ (Tropic.spot_intro q8 q30 2 q21 25 rfl rfl) _ _
       (Tropic.spot_intro q8 q30 0 q13 25 rfl rfl) q83 q272 :); have q276 := (Tropic.Mag.plus _ _ _ _ q275 _ (@Tropic.Mag.times q8 q30 q32 _ (@Tropic.Mag.weak q8 q30 q32 q52 q20 _ (Tropic.spot_intro q8 q30 3 q20 25 rfl rfl) q21 _
       (Tropic.spot_intro q8 q30 2 q21 25 rfl rfl) (Classical.byContradiction q271) q162 (@Tropic.Mag.twoMark q8 q32)) 2) :); have q277 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q30 q32 _ (@Tropic.Mag.strong q8 q30 q32 q10 q13 _
       (Tropic.spot_intro q8 q30 0 q13 25 rfl rfl) q12 _ (Tropic.spot_intro q8 q30 1 q12 25 rfl rfl) q14 q18) _ (@Tropic.Mag.weak q8 q30 q32 q10 q11 _ (Tropic.spot_intro q8 q30 5 q11 25 rfl rfl) q13 _
       (Tropic.spot_intro q8 q30 0 q13 25 rfl rfl) q243 q241 (@Tropic.Mag.leftMark q8 q32 q10 _ (Tropic.Mag.rootMark q8 q32)))) _ q276 :); have q278 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q30 2 q21 25 rfl rfl) _ _
       (Tropic.spot_intro q8 q30 0 q13 25 rfl rfl) q83 q272 _ (Tropic.Mag.plus _ _ _ _ q274 _ q277) (@Tropic.checked q8 q30 _ 25 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q36 q278) :)
     exact Classical.byContradiction q280)
  have zip : (A + U).chord A ≼ₐ[jGoal G] 1 := by
    rw [Ray.plus_comm]
    have t := U.chord_zip 0 A
    rw [Ray.zero_plus] at t
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := Ray.chord (U + A) A
     have q4 := @Scale.instIsStrictOrderedRingR G
     let q5 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q4 }
     let q6 := Tropic.Step.one q5
     have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
     let q10 := Tropic.Step.two q5
     let q11 := Ray.chord U 0
     let q12 := q11 ^ 2
     let q13 := Tropic.Op.sub q5 (Ray.d2 U 0) (Ray.energy U)
     let q14 := Tropic.Op.sub q5 q2 q11
     let q15 : (Tropic.Basis q5) := { base := 17, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Ray.energy U) fun h => q11)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h =>
       q12) fun h => q13) (Tropic.fork q5 6 (fun h => Ray.d2 U 0) (Tropic.fork q5 7 (fun h => Tropic.Op.sub q5 q12 (Ray.d2 U 0)) fun h => q14))) }
     have q16 := Tropic.spot_intro q5 q15 2 (Ray.energy U) 17 rfl rfl
     have q17 := Tropic.spot_intro q5 q15 6 (Ray.d2 U 0) 17 rfl rfl
     have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q15 5 q13 17 rfl rfl) _ _ q16 _ _ q17 (Tropic.Op.subRow q5 (Ray.d2 U 0) (Ray.energy U))
     have q19 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q5 q15 7 _ 17 rfl rfl) _ _ q17 _ _ (Tropic.spot_intro q5 q15 4 q12 17 rfl rfl) (Tropic.Op.subRow q5 q12 (Ray.d2 U 0))
     have q20 := Tropic.Lin.ofZero _ _ true q12 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q19)
     have q22 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ _) (@Ray.d2_zero G κ C E U))
     have q23 := Tropic.Lin.ofGood q5 q15 true q12 true q13 (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.spot_intro q5 q15 5 q13 17 rfl rfl) q22
     have q24 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q12 _) (@And.right _ _ (@Ray.chord_spec G κ C E U _)))
     have q25 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (@Tropic.spot_intro q5 q15 7 _ 17 rfl rfl) q24
     have q26 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) q23 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))) q25
     have q30 := @Iff.mp _ (Tropic.Good q5 true true q14) (Tropic.Op.leSub q5 q2 q11) t
     have q31 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q5 q15 8 q14 17 rfl rfl) q30
     let q36 := Scale.res G (Q 505000000)
     have q55 := Tropic.checked q5 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 3)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))))))) 17 rfl rfl
     have q57 := fun (q1 : ¬Grow (jGoal G) q2 1) => have q37 := (fun (q34 : Tropic.Good q5 true true q2) => have q35 := (Tropic.Step.sign_zero q5 q2 (@And.left _ _ (@Ray.chord_spec G κ C E _ A)) q34 :);
       (Tropic.Step.cmp_z q5 q36 q2 q6 q1 q35 :) :); have q39 := (fun (q28 : ¬Tropic.Cmp q5 q10 q2 q11) => have q29 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q15 3 q11 17 rfl rfl) q28 :);
       have q32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))) q29 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))) q31 :); have q33 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q15 _ q2 _
       (@Tropic.Lin.radd q5 q15 q14 _ (@Tropic.spot_intro q5 q15 8 q14 17 rfl rfl) q11 _ (@Tropic.spot_intro q5 q15 3 q11 17 rfl rfl) q2 _ (Tropic.spot_intro q5 q15 1 q2 17 rfl rfl) (@Tropic.Op.subRow q5 q2 q11))) _ q32 :);
       (Tropic.Lin.finish q5 q15 true q2 true (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.spot_intro q5 q15 1 q2 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.spot
       (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))))) q33 0
       (@Tropic.checked q5 q15 _ 17 rfl rfl) q37 :) :); have q41 := (fun (q27 : Tropic.Good q5 true true q12) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q39) (Tropic.Step.cmp_z q5 q36 q2 q6 q1) (@Iff.mp _ _
       (@Tropic.Step.pow_zero_link q5 q11 q12 1 rfl) (@Tropic.Step.sign_zero q5 q12 (@Tropic.Step.pow_even q5 q11 q12 1 rfl) q27)) :); have q43 := (fun (q9 : ¬Tropic.Cmp q5 q10 q12 (Ray.energy U)) =>
       have q21 := (Tropic.Lin.plus _ _ _ _ _ q20 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q16 q9) :); (Tropic.Lin.finish q5 q15 true q12 true (Tropic.Pack.spot (Nat.pow 17 4))
       (@Tropic.spot_intro q5 _ 4 q12 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 17 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 17 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))))) (Tropic.Lin.plus _ _ _ _ _ q21 _ q26) 0 (@Tropic.checked q5 q15 _ 17 rfl rfl) q41 :) :);
       have q46 := (fun (q44 : Tropic.Good q5 false false q12) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q39) (Tropic.Step.cmp_z q5 q36 q2 q6 q1) (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q5 q11 q12 1 rfl) q44) :);
       have q47 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q43) q46 :); have q48 := (Tropic.Mag.weak _ _ _ _ _ _ q16 _ _ (Tropic.spot_intro q5 q15 0 q6 17 rfl rfl) cell q47 (Tropic.Mag.rootMark q5 q36) :);
       have q49 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.strong q5 _ _ _ q6 _ (@Tropic.spot_intro q5 _ 0 q6 17 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 1 q2 17 rfl rfl) q1 q8) _ q48 :); have q50 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q6 17 rfl rfl))) _ q49 :); have q51 := (Tropic.Mag.ofUnit _ _ q36 _ (@Tropic.Mag.negUnit q5 q15 _ (@Tropic.Mag.ofPow q5 q15 q11 _
       (Tropic.spot_intro q5 q15 3 q11 17 rfl rfl) q12 _ (Tropic.spot_intro q5 q15 4 q12 17 rfl rfl) 2 rfl (@Tropic.Step.cmp_link q5 q10 q2 q11 (Classical.byContradiction q39) (Tropic.Step.cmp_z q5 q36 q2 q6 q1)))) :);
       have q52 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 4 q12 17 rfl rfl) _ _ q16 (Classical.byContradiction q43) q46 (Tropic.Mag.twoMark q5 q36) :); have q53 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 q15 q36 _
       (@Tropic.Mag.weak q5 q15 q36 q10 q2 _ (Tropic.spot_intro q5 q15 1 q2 17 rfl rfl) q11 _ (Tropic.spot_intro q5 q15 3 q11 17 rfl rfl) (Classical.byContradiction q39) (Tropic.Step.cmp_z q5 q36 q2 q6 q1)
       (@Tropic.Mag.twoMark q5 q36)) 2) _ q52 :); have q54 := (Tropic.Mag.plus _ _ _ _ q50 _ (Tropic.Mag.plus _ _ _ _ q51 _ q53) :); have q56 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 0 q6 17 rfl rfl) _ _
       (Tropic.spot_intro q5 q15 1 q2 17 rfl rfl) q1 q8 _ q54 q55 :); (Tropic.Mag.finish _ _ q56 :)
     exact Classical.byContradiction q57)
  have e : B ≈ᵣ[peak G] A + U := fold.step i
  have m : P (hval i+1) - P (hval i) ≼ₐ[jGoal G] 1 := by
    have near := B.chord_triangle (A+U) A
    have ba : B.chord A = A.chord B := by unfold Ray.chord; rw [Ray.d2_comm]
    change B.chord 0 - A.chord 0 ≼ₐ[_] 1
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
     let q4 := Scale.R.val (Ray.chord B A)
     let q5 := Tropic.Op.sub q3 (Scale.R.val (Ray.chord A 0)) (Scale.R.val (Ray.chord A B) + Scale.R.val (Ray.chord B 0))
     let q6 := Scale.R.val (Ray.chord B 0) - Scale.R.val (Ray.chord A 0)
     let q7 := A + U
     let q8 := Scale.R.val (Ray.chord B q7) ^ 2
     let q9 := Scale.R.val (Ray.d2 B q7)
     let q10 := Tropic.Step.one q3
     let q11 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val (Ray.chord q7 A))
     let q12 : (Tropic.Basis q3) := { base := 21, env := Tropic.fork q3 9 (Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => Scale.R.val (Ray.chord A 0)) (Tropic.fork q3 2 (fun h => q4 + Scale.R.val
                                        (Ray.chord A 0)) (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (Scale.R.val (Ray.chord B 0)) (q4 + Scale.R.val (Ray.chord A 0))) fun h => Scale.R.val (Ray.chord B 0)))) (Tropic.fork q3 6
                                        (Tropic.fork q3 5 (fun h => Scale.R.val (Ray.chord A B)) fun h => Scale.R.val (Ray.chord A B) + Scale.R.val (Ray.chord B 0)) (Tropic.fork q3 7 (fun h => q5) (Tropic.fork q3 8 (fun h =>
                                        Tropic.Op.sub q3 q4 (Scale.R.val (Ray.chord A B))) fun h => q6)))) (Tropic.fork q3 14 (Tropic.fork q3 11 (Tropic.fork q3 10 (fun h => Tropic.Op.sub q3 q8 q9) fun h => q9) (Tropic.fork q3 12 (fun h =>
       q8) (Tropic.fork q3 13 (fun h => q10) fun h => Scale.R.val (Ray.chord B q7)))) (Tropic.fork q3 16 (Tropic.fork q3 15 (fun h => Scale.R.val (Ray.chord q7 A)) fun h => Scale.R.val (Ray.chord B q7) + Scale.R.val (Ray.chord q7 A))
       (Tropic.fork q3 17 (fun h => Tropic.Op.sub q3 q4 (Scale.R.val (Ray.chord B q7) + Scale.R.val (Ray.chord q7 A))) (Tropic.fork q3 18 (fun h => q11) fun h => Tropic.Step.zero q3)))) }
     have q13 := Tropic.spot_intro q3 q12 6 (Scale.R.val (Ray.chord A B) + Scale.R.val (Ray.chord B 0)) 21 rfl rfl
     have q14 := Tropic.spot_intro q3 q12 1 (Scale.R.val (Ray.chord A 0)) 21 rfl rfl
     have q15 := Tropic.Op.subRow q3 (Scale.R.val (Ray.chord A 0)) (Scale.R.val (Ray.chord A B) + Scale.R.val (Ray.chord B 0))
     have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q12 7 q5 21 rfl rfl) _ _ q13 _ _ q14 q15
     have q17 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q3 q12 _ _ (@Tropic.spot_intro q3 q12 8 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q3 q12 5 _ 21 rfl rfl) q4 _ (@Tropic.spot_intro q3 q12 0 q4 21 rfl rfl) (@Tropic.Op.subRow q3 q4 _))
     have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 5 _ 21 rfl rfl) _ _ (@Tropic.spot_intro _ _ 4 _ 21 rfl rfl) _ _ (@Tropic.spot_intro _ _ 6 _ 21 rfl rfl) rfl) _ (Tropic.Lin.rzPlus _ _ _ q16 _ q17)
     have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q3 q12 q4 _ (@Tropic.spot_intro q3 q12 0 q4 21 rfl rfl) _ _ q14 _ _ (@Tropic.spot_intro q3 q12 2 _ 21 rfl rfl) rfl) _ (@Tropic.Lin.radd q3 q12 _ _
       (@Tropic.spot_intro q3 q12 3 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q3 q12 2 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q3 q12 4 _ 21 rfl rfl) (@Tropic.Op.subRow q3 _ _))
     have q20 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzPlus _ _ _ q19 _ q18)
     let q22 := Tropic.Step.two q3
     let q25 := Scale.R.val (Scale.res G (Q 505000000))
     have q27 := @Nat.le_of_ble_eq_true (Nat.succ 505000000) 509000000 rfl
     have q28 := @Iff.mp _ (¬Tropic.Cmp q3 (Q 505000000) (Q 509000000) q10) (@Iff.refl _) (Q_gap q27)
     have q29 := Tropic.Step.cmp_link q3 (Scale.v polish) (Q 509000000) q10 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q28)
     have q30 := Tropic.spot_intro q3 q12 15 (Scale.R.val (Ray.chord q7 A)) 21 rfl rfl
     have q32 := Tropic.spot_intro q3 q12 19 (Tropic.Step.zero q3) 21 rfl rfl
     have q33 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q3))
     have q37 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q3 q12 _ _ (@Tropic.spot_intro q3 q12 17 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q3 q12 16 _ 21 rfl rfl) q4 _ (Tropic.spot_intro q3 q12 0 q4 21 rfl rfl) (@Tropic.Op.subRow q3 q4 _)) _
       (@Tropic.Lin.rzNeg q3 q12 _ (@Tropic.Lin.radd q3 q12 q11 _ (Tropic.spot_intro q3 q12 18 q11 21 rfl rfl) _ _ q30 _ _ q32 (@Tropic.Op.subRow q3 _ _)))
     have q38 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q3 q12 _ _ (@Tropic.spot_intro q3 q12 14 _ 21 rfl rfl) _ _ q30 _ _ (@Tropic.spot_intro q3 q12 16 _ 21 rfl rfl) rfl) _ q37
     have q39 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) (Tropic.Step.zero q3))
     have q40 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q38) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 19))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q32 q39)
     have q41 := Tropic.spot_intro q3 q12 14 (Scale.R.val (Ray.chord B q7)) 21 rfl rfl
     have q43 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q3 q12 13 q10 21 rfl rfl)
     have q47 := fun (q45 : Tropic.Cmp q3 (Scale.R.val (Scale.res G (Scale.v polish))) q10 q9) => Iff.mp (@Iff.refl _) e (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q45)
     have q50 := @Iff.mp (Scale.R.val (Ray.chord B q7 ^ 2) = q9 :) (Tropic.Good q3 false false (Tropic.Op.sub q3 q8 q9)) (Tropic.Op.eqSub q3 q8 q9) (@Iff.mp _ _ (@RTrop.eq G _ _) (@And.right _ _ (@Ray.chord_spec G κ C E B q7)))
     have q51 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (@Tropic.spot_intro q3 q12 10 _ 21 rfl rfl) (Tropic.Step.of_zero _ _ true q50)
     have q65 := Tropic.Mag.ofUnit _ _ q25 _ q43
     have q74 := Tropic.spot_intro q3 q12 17 (Tropic.Op.sub q3 q4 (Scale.R.val (Ray.chord B q7) + Scale.R.val (Ray.chord q7 A))) 21 rfl rfl
     have q75 := @Iff.mp (q4 ≤ Scale.R.val (Ray.chord B q7 + Ray.chord q7 A)) (Tropic.Good q3 true true (Tropic.Op.sub q3 q4 (Scale.R.val (Ray.chord B q7) + Scale.R.val (Ray.chord q7 A)))) (@Tropic.Op.leSub q3 q4 _) (@Iff.mp _ _
       (@RTrop.le G _ _) near)
     have q80 := @Iff.mp _ (Tropic.Good q3 true false q4) (@RTrop.le G 0 (Ray.chord B A)) (And.left (@Ray.chord_spec G κ C E B A))
     have q90 := @Iff.mp _ (Tropic.Cmp q3 q25 (Scale.R.val (Ray.chord q7 A)) q10) (@RTrop.grow G (jGoal G) (Ray.chord q7 A) 1) zip
     have q97 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q3 q12 _ (@Tropic.Lin.radd q3 q12 q6 _ (Tropic.spot_intro q3 q12 9 q6 21 rfl rfl) _ _ q14 _ _ (@Tropic.spot_intro q3 q12 4 _ 21 rfl rfl) (@Tropic.Op.subRow q3 _ _)) _
       (@Tropic.Lin.radd q3 q12 _ _ (@Tropic.spot_intro q3 q12 5 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q3 q12 4 _ 21 rfl rfl) _ _ q13 rfl)) _ (Tropic.Lin.rzPlus _ _ _ q16 _ q17)
     have q101 := Tropic.spot_intro q3 q12 8 (Tropic.Op.sub q3 q4 (Scale.R.val (Ray.chord A B))) 21 rfl rfl
     have q102 := Tropic.Op.eqSub q3 q4 (Scale.R.val (Ray.chord A B))
     have q103 := Iff.mp (@RTrop.eq G (Ray.chord B A) (Ray.chord A B)) ba
     have q104 := @Iff.mp _ (Tropic.Good q3 false false (Tropic.Op.sub q3 q4 (Scale.R.val (Ray.chord A B)))) q102 q103
     have q113 := Tropic.spot_intro q3 q12 3 (Tropic.Op.sub q3 (Scale.R.val (Ray.chord B 0)) (q4 + Scale.R.val (Ray.chord A 0))) 21 rfl rfl
     have q114 := @Iff.mp (Scale.R.val (Ray.chord B 0) ≤ Scale.R.val (Ray.chord B A + Ray.chord A 0)) (Tropic.Good q3 true true (Tropic.Op.sub q3 (Scale.R.val (Ray.chord B 0)) (q4 + Scale.R.val (Ray.chord A 0)))) (@Tropic.Op.leSub q3 _ _)
       (@Iff.mp _ _ (@RTrop.le G _ _) (@Ray.chord_triangle G κ C E B A _))
     have q115 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ q101 (Tropic.Step.of_zero _ _ false q104)
     have q116 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q113 q114) (Tropic.Pack.spot (Nat.pow 21 8)) q115
     have q123 := fun (q1 : ¬Grow (jGoal G) (Ray.chord B 0 - Ray.chord A 0) 1) => have q26 := (fun (q24 : Tropic.Cmp q3 q25 q6 q10) => q1 (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q24) :); have q44 := (Tropic.Mag.strong _ _ q25 _ _ _
       (Tropic.spot_intro q3 q12 13 q10 21 rfl rfl) _ _ (Tropic.spot_intro q3 q12 9 q6 21 rfl rfl) q26 q29 :); have q95 := (fun (q23 : Tropic.Cmp q3 q22 q6 q4) => have q55 := (Tropic.Step.cmp_link _ _ _ _ q23
       (Tropic.Step.cmp_z _ _ _ _ q26) :); have q73 := (fun (q42 : Tropic.Cmp q3 q22 q4 (Scale.R.val (Ray.chord B q7))) => have q57 := (fun (q54 : Tropic.Good q3 true true q8) => Tropic.Step.cmp_link _ _ _ _ q42 q55 (@Iff.mp _ _
       (@Tropic.Step.pow_zero_link q3 _ q8 1 rfl) (@Tropic.Step.sign_zero q3 q8 (@Tropic.Step.pow_even q3 _ q8 1 rfl) q54)) :); have q59 := (fun (q48 : ¬Tropic.Cmp q3 q22 q8 q9) => have q49 := (Tropic.Lin.ofSmall _ _ true _ true _ _
       (Tropic.spot_intro q3 q12 11 q9 21 rfl rfl) q48 :); have q52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 11))) q49 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))) q51 :);
       have q53 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q3 q12 _ q8 _ (@Tropic.Lin.radd q3 q12 _ _ (@Tropic.spot_intro q3 q12 10 _ 21 rfl rfl) q9 _ (Tropic.spot_intro q3 q12 11 q9 21 rfl rfl) q8 _
       (Tropic.spot_intro q3 q12 12 q8 21 rfl rfl) (@Tropic.Op.subRow q3 q8 q9))) _ q52 :); (Tropic.Lin.finish q3 q12 true q8 true (Tropic.Pack.spot (Nat.pow 21 12)) (Tropic.spot_intro q3 q12 12 q8 21 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.Pack.spot (Nat.pow 21 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 11)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))))) q53 0 (@Tropic.checked q3 q12 _ 21 rfl rfl) q57 :) :); have q62 := (fun (q60 : Tropic.Good q3 false false q8) => Tropic.Step.cmp_link _ _ _ _ q42 q55 (@Iff.mp _ _
       (@Tropic.Step.pow_zero_link q3 _ q8 1 rfl) q60) :); have q63 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q59) q62 :); have q64 := (Tropic.Mag.strong _ _ q25 _ _ _ (Tropic.spot_intro q3 q12 11 q9 21 rfl rfl) _ _
       (Tropic.spot_intro q3 q12 13 q10 21 rfl rfl) q47 q63 :); have q66 := (Tropic.Mag.plus _ _ _ _ q44 _ q64 :); have q67 := (Tropic.Mag.ofUnit _ _ q25 _ (@Tropic.Mag.negUnit q3 q12 _ (@Tropic.Mag.ofPow q3 q12 _ _ q41 q8 _
       (Tropic.spot_intro q3 q12 12 q8 21 rfl rfl) 2 rfl (@Tropic.Step.cmp_link q3 q22 q4 _ q42 q55))) :); have q68 := (Tropic.Mag.plus _ _ _ _ q67 _ (@Tropic.Mag.times q3 q12 q25 _ (@Tropic.Mag.weak q3 q12 q25 q22 q4 _
       (Tropic.spot_intro q3 q12 0 q4 21 rfl rfl) _ _ q41 q42 q55 (@Tropic.Mag.twoMark q3 q25)) 2) :); have q69 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q12 12 q8 21 rfl rfl) _ _ (Tropic.spot_intro q3 q12 11 q9 21 rfl rfl)
       (Classical.byContradiction q59) q62 (Tropic.Mag.twoMark q3 q25) :); have q70 := (Tropic.Mag.plus _ _ _ _ q69 _ (@Tropic.Mag.times q3 q12 q25 _ (@Tropic.Mag.weak q3 q12 q25 q22 q6 _ (Tropic.spot_intro q3 q12 9 q6 21 rfl rfl) q4 _
       (Tropic.spot_intro q3 q12 0 q4 21 rfl rfl) q23 (Tropic.Step.cmp_z _ _ _ _ q26) (Tropic.Mag.twoMark q3 q25)) 2) :); have q71 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q65 _ q66) _ (Tropic.Mag.plus _ _ _ _ q68 _ q70) :);
       have q72 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q12 13 q10 21 rfl rfl) _ _ (Tropic.spot_intro q3 q12 9 q6 21 rfl rfl) q26 q29 _ q71 (@Tropic.checked q3 q12 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q72 :) :);
       have q82 := (fun (q79 : Tropic.Good q3 true true q4) => Tropic.Step.cmp_link _ _ _ _ q23 (Tropic.Step.cmp_z _ _ _ _ q26) (Tropic.Step.sign_zero _ _ q80 q79) :); have q84 := (fun (q36 : ¬Tropic.Promo q3 false q4 q11) =>
       have q76 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q3 q12 18 q11 21 rfl rfl) q36 :); have q77 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 17))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q74 q75)
       (Tropic.Pack.spot (Nat.pow 21 18)) q76 :); have q78 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 14))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q41 q73) _ q77 :); (Tropic.Lin.finish q3 q12 true q4 true
       (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.spot_intro q3 q12 0 q4 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 14)) (Tropic.Pack.spot
       (Nat.pow 21 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 16)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 17)) (Tropic.Pack.spot (Nat.pow 21 16))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 21 0)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 18)) (Tropic.Pack.spot (Nat.pow 21 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 19))))))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 21 19)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 14))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 17))) (Tropic.Pack.spot (Nat.pow 21 18)))))
       (Tropic.Lin.plus _ _ _ _ _ q40 _ q78) 0 (@Tropic.checked q3 q12 _ 21 rfl rfl) q82 :) :); have q85 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q84) :); have q87 := (fun (q31 : ¬Tropic.Cmp q3 q22 q11 (Scale.R.val
       (Ray.chord q7 A))) => have q34 := (Tropic.Lin.plus q3 q12 true q11 (Tropic.Pack.spot (Nat.pow 21 19)) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q32 q33) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 15)))
       (Tropic.Lin.ofSmall _ _ true _ true _ _ q30 q31) :); have q35 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q3 q12 _ q11 _ (@Tropic.Lin.radd q3 q12 q11 _ (Tropic.spot_intro q3 q12 18 q11 21 rfl rfl) _ _ q30 _ _
       (@Tropic.spot_intro q3 q12 19 _ 21 rfl rfl) (@Tropic.Op.subRow q3 _ _))) _ q34 :); (Tropic.Lin.finish q3 q12 true q11 false (Tropic.Pack.spot (Nat.pow 21 18)) (Tropic.spot_intro q3 q12 18 q11 21 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 18)) (Tropic.Pack.spot (Nat.pow 21 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 19)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 19)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 21 15))))) q35 0 (@Tropic.checked q3 q12 _ 21 rfl rfl) q85 :) :); have q88 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q84) :); have q89 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q87) (Tropic.Step.cmp_link _ q22 _ _ q88 q55) :); have q91 := (Tropic.Mag.weak _ _ _ _ _ _ q30 _ _ (Tropic.spot_intro q3 q12 13 q10 21 rfl rfl) q90 q89 (Tropic.Mag.rootMark q3 q25) :);
       have q92 := (Tropic.Mag.weak _ _ _ q22 _ _ (Tropic.spot_intro q3 q12 0 q4 21 rfl rfl) _ _ (Tropic.spot_intro q3 q12 18 q11 21 rfl rfl) q88 q55 (Tropic.Mag.twoMark q3 q25) :); have q93 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.plus _ _ _ _ q91 _ q92) _ (@Tropic.Mag.plus q3 q12 q25 _ (@Tropic.Mag.weak q3 q12 q25 q22 q11 _ (Tropic.spot_intro q3 q12 18 q11 21 rfl rfl) _ _ q30 (Classical.byContradiction q87) (Tropic.Step.cmp_link _ q22 _ _ q88 q55)
       (Tropic.Mag.twoMark q3 q25)) _ (@Tropic.Mag.weak q3 q12 q25 q22 q6 _ (Tropic.spot_intro q3 q12 9 q6 21 rfl rfl) q4 _ (Tropic.spot_intro q3 q12 0 q4 21 rfl rfl) q23 (Tropic.Step.cmp_z _ _ _ _ q26) (Tropic.Mag.twoMark q3 q25))) :);
       have q94 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q12 13 q10 21 rfl rfl) _ _ (Tropic.spot_intro q3 q12 9 q6 21 rfl rfl) q26 q29 _ q93 (@Tropic.checked q3 q12 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q94 :) :);
       have q98 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q3 q12 0 q4 21 rfl rfl) q95 :); have q99 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q6 _ q97) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 21 0))) q98 :); have q107 := (fun (q96 : ¬Tropic.Cmp q3 q22 q6 q5) => have q100 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q3 q12 7 q5 21 rfl rfl) q96 :); have q105 := (Tropic.Lin.plus _ _ _ _
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))) q100 (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q101 q104) :); (Tropic.Lin.finish q3 q12 false q6 false (Tropic.Pack.spot (Nat.pow 21 9))
       (Tropic.spot_intro q3 q12 9 q6 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 1)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 21 8)) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7)))
       (Tropic.Pack.spot (Nat.pow 21 8)))) (Tropic.Lin.plus _ _ _ _ _ q99 _ q105) 0 (@Tropic.checked q3 q12 _ 21 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q26) :) :); have q108 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q107)
       (Tropic.Step.cmp_z _ _ _ _ q26) :); have q110 := (fun (q21 : Tropic.Cmp q3 q22 q5 q4) => have q109 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q12 0 q4 21 rfl rfl) _ _ (Tropic.spot_intro q3 q12 9 q6 21 rfl rfl) q95
       (Tropic.Step.cmp_link _ _ _ _ q21 q108) _ (@Tropic.Mag.plus q3 q12 q22 _ (@Tropic.Mag.weak q3 q12 q22 q22 q6 _ (Tropic.spot_intro q3 q12 9 q6 21 rfl rfl) q5 _ (Tropic.spot_intro q3 q12 7 q5 21 rfl rfl)
       (Classical.byContradiction q107) (Tropic.Step.cmp_z _ _ _ _ q26) (@Tropic.Mag.rootMark q3 q22)) _ (@Tropic.Mag.weak q3 q12 q22 q22 q5 _ (Tropic.spot_intro q3 q12 7 q5 21 rfl rfl) q4 _
       (Tropic.spot_intro q3 q12 0 q4 21 rfl rfl) q21 q108 (@Tropic.Mag.rootMark q3 q22))) (@Tropic.checked q3 q12 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q109 :) :); have q111 := (Tropic.Lin.ofSmall _ _ true _ true _ _
       (Tropic.spot_intro q3 q12 0 q4 21 rfl rfl) q110 :); have q112 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) q111 2 :); have q117 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.plus _ _ _ _ _ q20 _ q112) _ q116 :); have q121 := (fun (q118 : Tropic.Good q3 true false q5) => have q119 := (Tropic.Step.sign_zero _ _ q118 (@Iff.mp _ _ (@Tropic.Op.leSub q3 _ _) (@Iff.mp _ _ (@RTrop.le G _ _)
       (@Ray.chord_triangle G κ C E A B _))) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q107) (Tropic.Step.cmp_z _ _ _ _ q26) q119 :) :);
       (Tropic.Lin.finish q3 q12 true q5 false (Tropic.Pack.spot (Nat.pow 21 7)) (@Tropic.spot_intro _ _ 7 _ 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 2)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 21 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.swap (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) 2))
          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.spot (Nat.pow 21 8)))) q117 0 (@Tropic.checked q3 q12 _ 21 rfl rfl) q121 :)
     exact Classical.byContradiction q123)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 _
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Q 505000000
   let q6 := Scale.R.val (Scale.res G q5)
   let q7 := Scale.R.val (P j)
   let q8 := Tropic.Step.one q4
   have q10 := @Nat.le_of_ble_eq_true (Nat.succ 505000000) 509000000 rfl
   let q11 := Q 509000000
   have q12 := @Iff.mp _ (¬Tropic.Cmp q4 q5 q11 q8) (@Iff.refl _) (Q_gap q10)
   have q13 := Tropic.Step.cmp_link q4 (Scale.v (QS 509000000)) q11 q8 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q12)
   let q14 := Q 503000000
   let q15 := Scale.R.val (P 0)
   let q16 := q5 - q6
   let q17 := Scale.v (QS 503000000)
   let q18 := Tropic.Step.cost q4 q17
   let q19 := Scale.R.val (P (hval i + 1))
   let q20 := Scale.R.val (P (hval i))
   let q21 := q19 - q20
   let q22 : (Hy ℝ) := hnatCast j
   let q23 := Scale.R.val (Scale.res G q22)
   let q24 := P (hval i + 1) - P (hval i)
   let q25 := q23 * Scale.R.val q24
   let q26 : (Hy ℝ) := hnatCast n
   let q27 : (Hy ℝ) := hnatCast (QN 505000000)
   let q28 := q22 - q23
   let q29 : (Tropic.Basis q4) := { base := 21, env := Tropic.fork q4 10 (Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q8) fun h => q14) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q14) (Tropic.fork q4 3 (fun h => q5)
                                      fun h => Tropic.Step.cost q4 q6))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => q6) (Tropic.fork q4 6 (fun h => q7) fun h => q15)) (Tropic.fork q4 8 (fun h => q16) (Tropic.fork q4 9 (fun h => q11)
                                      fun h => Tropic.Step.cost q4 q11)))) (Tropic.fork q4 15 (Tropic.fork q4 12 (Tropic.fork q4 11 (fun h => Q 510000000) fun h => Tropic.Step.cost q4 q5) (Tropic.fork q4 13 (fun h => q18) (Tropic.fork q4 14
     (fun h => q17) fun h => q21))) (Tropic.fork q4 18 (Tropic.fork q4 16 (fun h => q23) (Tropic.fork q4 17 (fun h => q25) fun h => q26)) (Tropic.fork q4 19 (fun h => q27) (Tropic.fork q4 20 (fun h => q22) fun h => q28)))) }
   let q30 := Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 q6 q14) q5) q11) (Scale.v G)
   have q31 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q4 q30)
   have q33 := Tropic.checked q4 q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 21 6))))) 21 rfl rfl
   have q35 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q29 0 q8 21 rfl rfl)
   have q36 := Tropic.spot_intro q4 q29 12 (Tropic.Step.cost q4 q5) 21 rfl rfl
   have q37 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q4 q30 _ q11 (@Tropic.Mag.leftMark q4 q30 _ _ (Tropic.Mag.rootMark q4 q30)))
   have q38 := @Nat.le_of_ble_eq_true (Nat.succ 503000000) 505000000 rfl
   have q39 := @Iff.mp _ (¬Tropic.Cmp q4 q14 q5 q8) (@Iff.refl _) (Q_gap q38)
   let q40 := Tropic.Step.two q4
   have q41 := Tropic.Mag.weak q4 q29 q30 q40 q5 (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.spot_intro q4 q29 3 q5 21 rfl rfl) (Tropic.Step.cost q4 q5) (Tropic.Pack.spot (Nat.pow 21 12)) q36 (Tropic.Step.cost_lb q4 q5)
     (Tropic.Step.cmp_z _ _ _ _ q39) (Tropic.Mag.twoMark q4 q30)
   have q42 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q36 q37) _ q41
   have q43 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q30 _ q35) _ q42
   have q44 := Tropic.checked q4 q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 12))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))))))) 21 rfl rfl
   have q45 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q29 0 q8 21 rfl rfl) _ _ (Tropic.spot_intro q4 q29 3 q5 21 rfl rfl) q39 q13 _ q43 q44
   have q46 := Tropic.spot_intro q4 q29 10 (Tropic.Step.cost q4 q11) 21 rfl rfl
   have q47 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q4 q30 _ _ (Tropic.Mag.rootMark q4 q30))
   have q48 := Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q4 q29 9 q11 21 rfl rfl) _ _ q46 (Tropic.Step.cost_lb q4 q11) (Tropic.Step.cmp_z _ _ _ _ q12) (Tropic.Mag.twoMark q4 q30)
   have q49 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q46 q47) _ q48
   have q50 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q30 _ q35) _ q49
   have q51 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q29 0 q8 21 rfl rfl) _ _ (Tropic.spot_intro q4 q29 9 q11 21 rfl rfl) q12 q13 _ q50 (@Tropic.checked q4 q29 _ 21 rfl rfl)
   have q53 := Tropic.spot_intro q4 q29 11 (Q 510000000) 21 rfl rfl
   have q54 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
   have q55 := @Iff.mp _ (¬Tropic.Cmp q4 q11 (Q 510000000) q8) (@Iff.refl _) (Q_gap q54)
   have q56 := Tropic.Mag.weak _ _ _ _ _ _ q53 _ _ (Tropic.spot_intro q4 q29 0 q8 21 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q55) q31
   have q57 := Tropic.checked q4 q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 21 11))))) 21 rfl rfl
   have q58 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q29 0 q8 21 rfl rfl) _ _ q53 q55 q13 _ q56 q57
   let q60 := Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 q6 q5) q11) (Scale.v G)
   have q61 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q4 q60)
   have q64 := Tropic.Mag.marked _ _ _ _ _ q46 (@Tropic.Mag.rightMark q4 q60 _ q11 (@Tropic.Mag.leftMark q4 q60 _ _ (Tropic.Mag.rootMark q4 q60)))
   have q65 := Tropic.Mag.plus _ _ _ _ q64 _ (@Tropic.Mag.weak q4 q29 q60 q40 q11 _ (Tropic.spot_intro q4 q29 9 q11 21 rfl rfl) _ _ q46 (Tropic.Step.cost_lb q4 q11) (Tropic.Step.cmp_z _ _ _ _ q12) (@Tropic.Mag.twoMark q4 q60))
   have q66 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q60 _ q35) _ q65
   have q67 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q29 0 q8 21 rfl rfl) _ _ (Tropic.spot_intro q4 q29 9 q11 21 rfl rfl) q12 q13 _ q66 (@Tropic.checked q4 q29 _ 21 rfl rfl)
   have q69 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q4 q60 _ q11 (@Tropic.Mag.leftMark q4 q60 _ _ (Tropic.Mag.rootMark q4 q60)))
   have q70 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q36 q69) _ (@Tropic.Mag.weak q4 q29 q60 q40 q5 _ (Tropic.spot_intro q4 q29 3 q5 21 rfl rfl) _ _ q36 (Tropic.Step.cost_lb q4 q5) (Tropic.Step.cmp_z _ _ _ _ q39)
     (@Tropic.Mag.twoMark q4 q60))
   have q71 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q60 _ q35) _ q70
   let q82 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q7
   have q83 := Iff.refl (@Not (@Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val G 0) q7))
   have q91 := Tropic.spot_intro q4 q29 2 (Tropic.Step.cost q4 q14) 21 rfl rfl
   let q92 := Tropic.Mag.join q4 (Tropic.Mag.join q4 q40 q14) q6
   have q93 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q4 q92)
   have q94 := Tropic.Mag.marked _ _ _ _ _ q91 (Tropic.Mag.rightMark _ _ _ _ q93)
   let q96 := Tropic.Step.zero q4
   have q98 := fun (q95 : Tropic.Good q4 false false q14) => @Iff.mp (0 < q14) (¬Tropic.Good q4 true true q14) (Tropic.Op.ltNot q4 q96 q14) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q4 q14 true q95)
   have q99 := Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q4 q29 1 q14 21 rfl rfl) _ _ q91 (Tropic.Step.cost_lb q4 q14) q98 (Tropic.Mag.leftMark _ _ _ _ q93)
   have q100 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q29 _ _ q35) _ (Tropic.Mag.plus _ _ _ _ q94 _ q99)
   have q101 := @Iff.mp _ (¬Tropic.Cmp q4 q40 q14 q8) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q102 := Tropic.checked q4 q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1))))))) 21 rfl rfl
   have q103 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q29 0 q8 21 rfl rfl) _ _ (Tropic.spot_intro q4 q29 1 q14 21 rfl rfl) q101 q13 _ q100 q102
   have q104 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q4 q29 4 _ 21 rfl rfl) (@Tropic.Mag.rightMark q4 q92 _ q6 (Tropic.Mag.rootMark q4 q92))
   have q105 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q92 _ q35) _ q104
   let q108 := Tropic.Mag.join q4 q6 (Scale.v G)
   have q109 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q4 q108)
   let q116 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q6 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
   have q117 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q116 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q118 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
   let q119 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q118
   have q120 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) q119
   have q121 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q117 q120
   have q122 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q5 q6) (Tropic.X.NF.atom q4 q5) (Tropic.X.NF.atom q4 q6) q121
   let q123 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) q119 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q116)
   have q124 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q118 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q125 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4))
   have q126 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q124 q117 q125
   have q128 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q116 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q130 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q118)
   have q131 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q117 q130
   have q132 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q118 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q138 := Tropic.spot_intro q4 q29 4 (Tropic.Step.cost q4 q6) 21 rfl rfl
   have q145 := fun (q143 : Tropic.Cmp q4 (Scale.R.val (Scale.res G (Scale.v polish))) q8 q15) => Iff.mp (@Iff.refl _) z (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q143)
   let q152 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q15 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
   let q153 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q152
   have q155 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q152 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q156 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q23 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
   have q157 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q4) q156
   have q158 := @Cash.Proof.preR _ (Tropic.X.NF.setup q4) q20 _ _ _ 1 q157
   have q159 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q158 rfl
   have q160 := @Cash.Proof.preR _ (Tropic.X.NF.setup q4) q19 _ _ _ 1 q157
   have q161 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q160 rfl
   let q162 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q20 (nat_lit 1) q156
   let q163 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q162
   let q164 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q19 (nat_lit 1) q156
   let q165 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q164
   have q166 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q4) q163 q165
   have q167 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ q159 q161 q166
   have q168 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q169 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))
   have q170 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) q169
   have q171 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q168 q170
   have q172 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q19 q20) (Tropic.X.NF.atom q4 q19) (Tropic.X.NF.atom q4 q20) q171
   let q173 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q156
   let q174 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) q165 q163
   have q175 := Tropic.X.NF.mul q4 q23 q21 q25 q173 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q20 (nat_lit 1) (@Cash.Proof.eps
     (Hy ℝ) (Tropic.X.NF.setup q4)))) q169) q174 (@Eq.refl (Hy ℝ) q25) (Tropic.X.NF.atom q4 q23) q172 q167
   have q176 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q164 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q177 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q162 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q178 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q4) q165 q163 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q164) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q162) (@Cash.Proof.z (Hy ℝ)
     (Tropic.X.NF.setup q4)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4)) q176 q177 q125
   let q180 := q7 - q15
   have q181 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q164 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q182 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q162 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q183 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q7 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
   let q184 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q183
   have q185 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) q184
   have q186 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q4) q184 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q162) q163 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4)) q184 q182 q185
   have q187 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q152) q184
   have q188 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q186 q187
   have q189 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q152) q184)
   have q190 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q181 q188 q189
   have q191 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q152 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q192 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) q184
   have q193 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q191 q192
   have q194 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q7 q15) (Tropic.X.NF.atom q4 q7) (Tropic.X.NF.atom q4 q15) q193
   have q195 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q180 q25) q194 q175 q190
   have q196 := @Iff.mp (Scale.R.val (P j - P 0) ≤ Scale.R.val (Scale.res G q22 * q24)) (Tropic.Good q4 true true (Tropic.Op.sub q4 q180 q25)) (Tropic.Op.leSub q4 q180 q25) (@Iff.mp _ _ (@RTrop.le G _ _) k)
   have q197 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q183 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q198 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q197 q182 q125
   have q199 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q191 q198 q125
   have q200 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q181 q199 q125
   have q201 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q7 _ _ _ q195 q196) q200
   let q202 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q183
   have q203 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q4) q153 q202
   have q204 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) q202
   have q205 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q182 q204
   have q206 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q205 q203
   have q207 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) q153 q202)
   have q208 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q181 q206 q207
   have q209 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) q202
   have q210 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q191 q209
   have q212 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q183 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q215 := Tropic.X.NF.sub q4 q96 q7 q82 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4)) q184 q202 (Tropic.Op.subRow q4 q96 q7) rfl (Tropic.X.NF.atom q4 q7) q212
   have q219 := fun (q217 : ¬0 ≤ Ray.chord (Deck.line d g v s j) 0) => q217 (@And.left _ _ (@Ray.chord_spec G κ C E _ _))
   have q220 := @Iff.mp _ (Tropic.Good q4 true false q7) (@RTrop.le G 0 (P j)) (id (Classical.byContradiction q219))
   have q221 := Tropic.X.D.good q4 true q82 false q7 q184 (Tropic.X.NF.atom q4 q7) q220
   let q226 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
   let q227 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q226
   have q235 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q4 q30 _ q5 (@Tropic.Mag.leftMark q4 q30 _ q11 (@Tropic.Mag.leftMark q4 q30 _ _ (Tropic.Mag.rootMark q4 q30))))
   have q238 := Tropic.Mag.ofUnit _ _ q30 _ (Tropic.Mag.negUnit _ _ _ q35)
   have q240 := Tropic.Mag.ofUnit _ _ q40 _ (Tropic.Mag.negUnit _ _ _ q35)
   have q243 := fun (q241 : Tropic.Good q4 false false q18) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q241)
   have q248 := fun (q239 : Tropic.Cmp q4 q40 q18 q8) => have q244 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q29 13 q18 21 rfl rfl) _ _ (Tropic.spot_intro q4 q29 0 q8 21 rfl rfl) q239 q243 (Tropic.Mag.rootMark q4 q40) :);
     have q245 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q29 13 q18 21 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q240 _ q244) (@Tropic.checked q4 q29 _ 21 rfl rfl) :); have q246 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q29 1 q14 21 rfl rfl) _ _ (Tropic.spot_intro q4 q29 0 q8 21 rfl rfl) (@And.right _ _ (@QS_cmp _)) q98 q245 :); have q247 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q29 0 q8 21 rfl rfl) _ _
     (Tropic.spot_intro q4 q29 1 q14 21 rfl rfl) q101 q13 _ q246 (@Tropic.checked q4 q29 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q247 :)
   have q249 := Tropic.Mag.weak q4 q29 q30 q40 q18 (Tropic.Pack.spot (Nat.pow 21 13)) (Tropic.spot_intro q4 q29 13 q18 21 rfl rfl) q17 (Tropic.Pack.spot (Nat.pow 21 14)) (Tropic.spot_intro q4 q29 14 q17 21 rfl rfl)
     (Tropic.Step.cost_ub _ _ q248) q243 (Tropic.Mag.twoMark q4 q30)
   have q250 := Tropic.Step.cmp_link _ q40 _ _ (Tropic.Step.cost_ub _ _ q248) q243
   have q251 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q4 q30 _ q5 (@Tropic.Mag.leftMark q4 q30 _ q11 (@Tropic.Mag.leftMark q4 q30 _ _ (Tropic.Mag.rootMark q4 q30))))
   have q252 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q29 14 q17 21 rfl rfl) _ _ (Tropic.spot_intro q4 q29 0 q8 21 rfl rfl) (@And.left _ _ (@QS_cmp _)) q250 q251
   have q253 := Tropic.Mag.plus _ _ _ _ q238 _ (Tropic.Mag.plus _ _ _ _ q249 _ q252)
   have q254 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q29 13 q18 21 rfl rfl) _ q253 (@Tropic.checked q4 q29 _ 21 rfl rfl)
   let q260 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q116
   let q262 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q27 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
   have q263 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q262)
   have q264 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q132 q263
   have q265 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q27 q5) (Tropic.X.NF.atom q4 q27) (Tropic.X.NF.atom q4 q5) q264
   have q266 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q27 q5) (@QN_cast _))
   have q267 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q262 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q268 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q262
   have q269 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q262) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q118) q268 q119 (@Cash.Proof.z (Hy ℝ)
     (Tropic.X.NF.setup q4)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4)) q267 q132 q125
   have q270 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q27 _ _ _ q265 q266) q269
   have q272 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q4) q268 q260
   have q273 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) q260
   have q274 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q132 q273
   have q275 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q274 q272
   have q276 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) q268
   have q277 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q4) q268 q260 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q116) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4)) q268 q117 q276
   have q279 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q262 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q289 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q26 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
   have q291 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q289 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q292 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q289 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q293 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) q227
   have q294 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q292 q293
   have q295 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q22 q26) (Tropic.X.NF.atom q4 q22) (Tropic.X.NF.atom q4 q26) q294
   have q296 := Tropic.X.Map.weak q4 (NSA.Obj.El (fixed ℕ)) Cash.NSARules.instEmbeddingElFixedNatReal j n
   have q297 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 q22 q26)) q296 le
   have q298 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q226 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q299 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q298 q292 q125
   have q300 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q22 _ _ _ q295 q297) q299
   have q301 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q226)
   have q302 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q292 q301
   have q304 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q226 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q313 := Tropic.Mag.ofUnit _ _ q108 _ (Tropic.Mag.negUnit _ _ _ q35)
   have q318 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q4 q108)
   have q319 := @Iff.mp _ (Tropic.Cmp q4 q6 q21 q8) (@RTrop.grow G (jGoal G) q24 1) m
   have q326 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q156 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q327 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q326 q293
   have q328 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q22 q23) (Tropic.X.NF.atom q4 q22) (Tropic.X.NF.atom q4 q23) q327
   have q330 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q298 q326 q125
   have q331 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) q173
   have q332 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q226) q173 q227 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4)) q173 q298 q331
   have q347 := Tropic.Mag.ofUnit _ _ q92 _ (Tropic.Mag.negUnit _ _ _ q35)
   have q348 := Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q4 q29 13 q18 21 rfl rfl) _ _ (Tropic.spot_intro q4 q29 14 q17 21 rfl rfl) (Tropic.Step.cost_ub _ _ q248) q243 (Tropic.Mag.leftMark _ _ _ _ q93)
   have q349 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q29 14 q17 21 rfl rfl) _ _ (Tropic.spot_intro q4 q29 0 q8 21 rfl rfl) (@And.left _ _ (@QS_cmp _)) q250 (Tropic.Mag.rightMark _ _ _ _ q93)
   have q350 := Tropic.Mag.plus _ _ _ _ q347 _ (Tropic.Mag.plus _ _ _ _ q348 _ q349)
   have q351 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q29 13 q18 21 rfl rfl) _ q350 (@Tropic.checked q4 q29 _ 21 rfl rfl)
   have q376 := fun (q1 : ¬Grow (jGoal G) (P j) 1) => have q9 := (fun (q2 : Tropic.Cmp q4 q6 q7 q8) => q1 (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q2) :); have q32 := (Tropic.Mag.weak q4 q29 q30 (Scale.v G) q7 (Tropic.Pack.spot (Nat.pow 21 6))
     (Tropic.spot_intro q4 q29 6 q7 21 rfl rfl) q8 (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.spot_intro q4 q29 0 q8 21 rfl rfl) (Tropic.X.G.upper _ _ _ (XRTrop.val G (P j)) rfl) (Tropic.Step.cmp_z _ _ _ _ q9) q31 :);
     have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q29 0 q8 21 rfl rfl) _ _ (Tropic.spot_intro q4 q29 6 q7 21 rfl rfl) q9 q13 _ q32 q33 :); have q52 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q34 q45) q51 :); have q62 := (Tropic.Mag.weak q4 q29 q60 (Scale.v G) q7 (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.spot_intro q4 q29 6 q7 21 rfl rfl) q8 (Tropic.Pack.spot (Nat.pow 21 0))
     (Tropic.spot_intro q4 q29 0 q8 21 rfl rfl) (Tropic.X.G.upper _ _ _ (XRTrop.val G (P j)) rfl) (Tropic.Step.cmp_z _ _ _ _ q9) q61 :); have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q29 0 q8 21 rfl rfl) _ _
     (Tropic.spot_intro q4 q29 6 q7 21 rfl rfl) q9 q13 _ q62 q33 :); have q68 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q63 q67) (@Tropic.Mag.forceOut q4 q29 q60 q11 q8 _
     (Tropic.spot_intro q4 q29 0 q8 21 rfl rfl) _ _ q53 q55 q13 _ (@Tropic.Mag.weak q4 q29 q60 _ _ _ q53 q8 _ (Tropic.spot_intro q4 q29 0 q8 21 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q55) q61) q57) :); have q74 := (fun
     (q59 : ¬Tropic.Cmp q4 (Scale.v G) q5 q8) => have q72 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q29 0 q8 21 rfl rfl) _ _ (Tropic.spot_intro q4 q29 3 q5 21 rfl rfl) q59 q13 _ q71 q44 :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q68 q72) :) :); have q75 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q5) (Classical.byContradiction q74) :); have q76 := (@Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q8 q16) (@Iff.refl _) q75 :);
     have q86 := (fun (q84 : @Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val G 0) q7) => Tropic.Step.cmp_z _ _ _ _ q9 (@Iff.mp _ _ (@Tropic.Op.eqZero q4 q7) q84) :); have q87 := (Tropic.Op.impApp _ _ (@Scale.R.gap G 0 (P j)) (Iff.mpr q83 q86) :);
     have q89 := (fun (q81 : ¬Tropic.Cmp q4 (Scale.v G) q8 q82) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 q82) (@Iff.refl _) q87 (@Iff.mpr _ _ (@Iff.refl _) q81) :); have q110 := (Tropic.Mag.weak q4 q29 q108 (Scale.v G) q7 (Tropic.Pack.spot
     (Nat.pow 21 6)) (Tropic.spot_intro q4 q29 6 q7 21 rfl rfl) q8 (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.spot_intro q4 q29 0 q8 21 rfl rfl) (Tropic.X.G.upper _ _ _ (XRTrop.val G (P j)) rfl) (Tropic.Step.cmp_z _ _ _ _ q9) q109 :);
     have q111 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q29 0 q8 21 rfl rfl) _ _ (Tropic.spot_intro q4 q29 6 q7 21 rfl rfl) q9 q13 _ q110 q33 :); have q115 := (fun (q107 : Tropic.Promo q4 true q5 q16) =>
     have q112 := (Tropic.Step.cmp_link _ q40 _ _ (Tropic.Step.promo_cmp _ _ _ _ q107) (Tropic.Step.cmp_z _ _ _ _ q39) :); have q113 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q29 8 q16 21 rfl rfl) _ _
     (Tropic.spot_intro q4 q29 0 q8 21 rfl rfl) q76 q112 _ (@Tropic.Mag.plus q4 q29 q108 _ (@Tropic.Mag.strong q4 q29 q108 q14 q8 _ (Tropic.spot_intro q4 q29 0 q8 21 rfl rfl) q5 _ (Tropic.spot_intro q4 q29 3 q5 21 rfl rfl) q39 q13) _
     (@Tropic.Mag.weak q4 q29 q108 q40 q5 _ (Tropic.spot_intro q4 q29 3 q5 21 rfl rfl) q16 _ (Tropic.spot_intro q4 q29 8 q16 21 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q107) (Tropic.Step.cmp_z _ _ _ _ q39) (@Tropic.Mag.twoMark q4 q108)))
     (@Tropic.checked q4 q29 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q111 q113) :) :); have q127 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack q4 q5 true q16 q123 q122 q115) q126 :); have q135 := (fun
     (q106 : ¬Tropic.Promo q4 true q5 q6) => have q129 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.lack q4 q5 _ q6 _ (Tropic.X.NF.atom q4 q6) q106) q128 :); have q133 := (Tropic.X.D.doneNeg _ _ _ _ _
     (Tropic.X.D.plus _ _ _ _ _ _ q129 q127 q131) (Tropic.X.NF.atom q4 q5) q132 :); (@Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 q96 q5) (@And.left _ _ (@Q_large _)) q133 :) :);
     have q136 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q135) :); have q137 := (Tropic.Step.cmp_link _ q40 _ _ q136 (Tropic.Step.cmp_z _ _ _ _ q39) :); have q139 := (Tropic.Mag.weak _ _ _ q40 _ _
     (Tropic.spot_intro q4 q29 5 q6 21 rfl rfl) _ _ q138 (Tropic.Step.cost_lb q4 q6) q137 (Tropic.Mag.leftMark _ _ _ _ q93) :); have q140 := (Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q4 q29 3 q5 21 rfl rfl) _ _
     (Tropic.spot_intro q4 q29 5 q6 21 rfl rfl) q136 (Tropic.Step.cmp_z _ _ _ _ q39) (Tropic.Mag.leftMark _ _ _ _ q93) :); have q141 := (Tropic.Mag.plus _ _ _ _ q105 _ (Tropic.Mag.plus _ _ _ _ q139 _ q140) :);
     have q142 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q29 0 q8 21 rfl rfl) _ _ (Tropic.spot_intro q4 q29 3 q5 21 rfl rfl) q39 q13 _ q141 (@Tropic.checked q4 q29 _ 21 rfl rfl) :); have q151 := (fun
     (q90 : Tropic.Promo q4 true q7 q15) => have q146 := (Tropic.Step.cmp_link _ q40 _ _ (Tropic.Step.promo_cmp _ _ _ _ q90) (Tropic.Step.cmp_z _ _ _ _ q9) :); have q147 := (Tropic.Mag.strong _ _ q92 _ _ _
     (Tropic.spot_intro q4 q29 7 q15 21 rfl rfl) _ _ (Tropic.spot_intro q4 q29 0 q8 21 rfl rfl) q145 q146 :); have q148 := (Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q4 q29 6 q7 21 rfl rfl) _ _
     (Tropic.spot_intro q4 q29 7 q15 21 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q90) (Tropic.Step.cmp_z _ _ _ _ q9) (Tropic.Mag.leftMark _ _ _ _ q93) :); have q149 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q4 q29 0 q8 21 rfl rfl) _ _ (Tropic.spot_intro q4 q29 6 q7 21 rfl rfl) q9 q13 _ (Tropic.Mag.plus _ _ _ _ q147 _ q148) (@Tropic.checked q4 q29 _ 21 rfl rfl) :); have q150 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q103 q142) q149 :); (Tropic.Mag.finish _ _ q150 :) :); have q154 := (Tropic.X.D.lack q4 q7 true q15 q153 (Tropic.X.NF.atom q4 q15) q151 :); have q224 := (fun (q80 : ¬Tropic.Promo q4 true q7 q25) =>
     have q179 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack q4 q7 true q25 q174 q175 q80) q178 :); have q211 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q154 q155) (Tropic.X.D.plus _ _ _ _ _ _ q179 q201 q208) q210 :);
     have q213 := (Tropic.X.D.doneNeg _ _ _ _ _ q211 (Tropic.X.NF.atom q4 q7) q212 :); have q214 := (Tropic.X.D.good q4 true q82 true q7 q184 (Tropic.X.NF.atom q4 q7) q213 :); have q216 := (Tropic.X.D.donePos _ _ _ _
     (Tropic.X.D.negate _ _ _ _ _ q214 q197) q215 :); have q222 := (Tropic.Step.sign_zero _ _ q216 (Tropic.X.D.doneNeg _ _ _ _ _ q221 q215 q197) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q89) q13 q222 :) :);
     have q225 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q224) :); have q236 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q138 q235) _ (@Tropic.Mag.weak q4 q29 q30 q40 q6 _
     (Tropic.spot_intro q4 q29 5 q6 21 rfl rfl) _ _ q138 (Tropic.Step.cost_lb q4 q6) q137 (Tropic.Mag.twoMark q4 q30)) :); have q237 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q30 _ q35) _ q236 :); have q307 := (fun
     (q230 : ¬Tropic.Cmp q4 (Scale.v G) q22 q8) => have q288 := (fun (q231 : Tropic.Cmp q4 q40 q22 q26) => have q233 := (Tropic.Step.cmp_link _ _ _ _ q231 (Tropic.Step.cmp_z _ _ _ _ q230) :); have q255 := (Tropic.Mag.weak q4 q29 q30 q17 q26
     (Tropic.Pack.spot (Nat.pow 21 18)) (Tropic.spot_intro q4 q29 18 q26 21 rfl rfl) q27 (Tropic.Pack.spot (Nat.pow 21 19)) (Tropic.spot_intro q4 q29 19 q27 21 rfl rfl) (size w) q233 q254 :); have q259 := (fun
     (q234 : Tropic.Cmp q4 q40 q27 q6) => have q256 := (Tropic.Mag.plus _ _ _ _ q255 _ (@Tropic.Mag.plus q4 q29 q30 _ (@Tropic.Mag.weak q4 q29 q30 q40 q22 _ (Tropic.spot_intro q4 q29 20 q22 21 rfl rfl) q26 _
     (Tropic.spot_intro q4 q29 18 q26 21 rfl rfl) q231 (Tropic.Step.cmp_z _ _ _ _ q230) (Tropic.Mag.twoMark q4 q30)) _ (@Tropic.Mag.weak q4 q29 q30 q40 q27 _ (Tropic.spot_intro q4 q29 19 q27 21 rfl rfl) q6 _
     (Tropic.spot_intro q4 q29 5 q6 21 rfl rfl) q234 (@Tropic.Step.cmp_link q4 q17 q26 q27 (size w) q233) (Tropic.Mag.twoMark q4 q30))) :); have q257 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q29 0 q8 21 rfl rfl) _ _
     (Tropic.spot_intro q4 q29 20 q22 21 rfl rfl) q230 q13 _ (Tropic.Mag.plus _ _ _ _ q237 _ q256) (@Tropic.checked q4 q29 _ 21 rfl rfl) :); have q258 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q52 q58) q257 :);
     (Tropic.Mag.finish _ _ q258 :) :); have q261 := (Tropic.X.D.small q4 true q27 true q6 q260 (Tropic.X.NF.atom q4 q6) q259 :); have q283 := (fun (q232 : ¬Tropic.Promo q4 true q27 q16) => have q271 := (Tropic.X.D.negate _ _ _ _ _
     (Tropic.X.D.lack _ _ _ _ _ q122 q232) q126 :); have q278 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q261 q128) (Tropic.X.D.plus _ _ _ _ _ _ q271 q270 q275) q277 :); have q280 := (Tropic.X.D.doneNeg q4 true q27 q268
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q262) q278 (Tropic.X.NF.atom q4 q27) q279 :); have q281 := (Tropic.Step.sign_zero q4 q27 (Cash.NSARules.nat_nonneg (QN 505000000)) q280 :);
     (Tropic.Step.cmp_link q4 q17 q26 q27 (size w) q233 q281 :) :); have q284 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q283) :); have q285 := (Tropic.Step.cmp_link q4 q17 q26 q27 (size w) q233 :);
     have q286 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q29 8 q16 21 rfl rfl) _ _ (Tropic.spot_intro q4 q29 0 q8 21 rfl rfl) q76 (Tropic.Step.cmp_link _ q40 _ _ q284 q285) _ (@Tropic.Mag.plus q4 q29 q30 _
     (@Tropic.Mag.plus q4 q29 q30 _ q255 _ (@Tropic.Mag.strong q4 q29 q30 _ q8 _ (Tropic.spot_intro q4 q29 0 q8 21 rfl rfl) q22 _ (Tropic.spot_intro q4 q29 20 q22 21 rfl rfl) q230 q13)) _ (@Tropic.Mag.plus q4 q29 q30 _
     (@Tropic.Mag.weak q4 q29 q30 q40 q22 _ (Tropic.spot_intro q4 q29 20 q22 21 rfl rfl) q26 _ (Tropic.spot_intro q4 q29 18 q26 21 rfl rfl) q231 (Tropic.Step.cmp_z _ _ _ _ q230) (Tropic.Mag.twoMark q4 q30)) _
     (@Tropic.Mag.weak q4 q29 q30 q40 q27 _ (Tropic.spot_intro q4 q29 19 q27 21 rfl rfl) q16 _ (Tropic.spot_intro q4 q29 8 q16 21 rfl rfl) q284 q285 (Tropic.Mag.twoMark q4 q30)))) (@Tropic.checked q4 q29 _ 21 rfl rfl) :);
     have q287 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q52 q58) q286 :); (Tropic.Mag.finish _ _ q287 :) :); have q290 := (Tropic.X.D.small q4 true q22 true q26 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4)
     (⟨1, 0, 0⟩) q289) (Tropic.X.NF.atom q4 q26) q288 :); have q303 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q290 q291) q300 q302 :); have q305 := (Tropic.X.D.doneNeg _ _ _ _ _ q303 (Tropic.X.NF.atom q4 q22) q304 :);
     have q306 := (Tropic.Step.sign_zero q4 q22 (Cash.NSARules.nat_nonneg j) q305 :); (Tropic.Step.cmp_z _ _ _ _ q230 q306 :) :); have q308 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q22) (Classical.byContradiction q307) :);
     have q309 := (@Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q8 q28) (@Iff.refl _) q308 :); have q312 := (fun (q310 : Tropic.Good q4 false false q23) => Tropic.Step.cmp_link _ q40 _ _ q225 (Tropic.Step.cmp_z _ _ _ _ q9)
     (Tropic.Step.prod_left q4 q23 q21 q25 rfl q310) :); have q314 := (Tropic.Mag.strong _ _ q108 _ _ _ (Tropic.spot_intro q4 q29 0 q8 21 rfl rfl) _ _ (Tropic.spot_intro q4 q29 6 q7 21 rfl rfl) q9 q13 :); have q317 := (fun
     (q315 : Tropic.Good q4 false false q21) => Tropic.Step.cmp_link _ q40 _ _ q225 (Tropic.Step.cmp_z _ _ _ _ q9) (Tropic.Step.prod_right q4 q23 q21 q25 rfl q315) :); have q320 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q29 15 q21 21 rfl rfl) _ _ (Tropic.spot_intro q4 q29 0 q8 21 rfl rfl) q319 q317 q318 :); have q321 := (Tropic.Mag.plus _ _ _ _ q313 _ (Tropic.Mag.plus _ _ _ _ q314 _ q320) :); have q325 := (fun
     (q229 : Tropic.Cmp q4 q40 q23 q28) => have q322 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q29 q108 _ (@Tropic.Mag.ofMul q4 q29 q23 _ (@Tropic.spot_intro q4 q29 16 q23 21 rfl rfl) q21 _
     (Tropic.spot_intro q4 q29 15 q21 21 rfl rfl) q25 _ (@Tropic.spot_intro q4 q29 17 q25 21 (@Eq.refl (Hy ℝ) q25) rfl) (@Eq.refl (Hy ℝ) q25) (@Tropic.Step.cmp_link q4 q40 q7 q25 q225 (Tropic.Step.cmp_z _ _ _ _ q9)))) _
     (@Tropic.Mag.plus q4 q29 q108 _ (@Tropic.Mag.weak q4 q29 q108 q40 q7 _ (Tropic.spot_intro q4 q29 6 q7 21 rfl rfl) q25 _ (@Tropic.spot_intro q4 q29 17 q25 21 (@Eq.refl (Hy ℝ) q25) rfl) q225 (Tropic.Step.cmp_z _ _ _ _ q9)
     (@Tropic.Mag.twoMark q4 q108)) _ (@Tropic.Mag.weak q4 q29 q108 q40 q23 _ (@Tropic.spot_intro q4 q29 16 q23 21 rfl rfl) q28 _ (Tropic.spot_intro q4 q29 21 q28 21 rfl rfl) q229 q312 (@Tropic.Mag.twoMark q4 q108))) :);
     have q323 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q29 21 q28 21 rfl rfl) _ _ (Tropic.spot_intro q4 q29 0 q8 21 rfl rfl) q309 (Tropic.Step.cmp_link _ _ _ _ q229 q312) _ (Tropic.Mag.plus _ _ _ _ q321 _ q322)
     (@Tropic.checked q4 q29 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q111 q323) :) :); have q329 := (Tropic.X.D.small q4 false q23 true q28 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) q227 (@Cash.Proof.leaf
     (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q156)) q328 q325 :); have q336 := (fun (q79 : ¬Tropic.Cmp q4 q40 q23 q22) => have q228 := (Tropic.X.D.small q4 false q23 false q22 q227 (Tropic.X.NF.atom q4 q22) q79 :);
     have q333 := (Tropic.X.D.plus q4 false q23 q227 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q226) q173) q173 q228 (Tropic.X.D.negate _ _ _ _ _ q329 q330) q332 :);
     have q334 := (Tropic.X.D.donePos _ _ _ _ q333 (Tropic.X.NF.atom q4 q23) :); (Tropic.Step.cmp_link _ q40 _ _ q225 (Tropic.Step.cmp_z _ _ _ _ q9) (Tropic.Step.prod_left q4 q23 q21 q25 rfl q334) :) :); have q340 := (fun
     (q78 : ¬Tropic.Cmp q4 q40 q22 q26) => have q337 := (Tropic.X.D.doneNeg _ _ _ _ _ (@Tropic.X.D.plus q4 _ q22 _ _ _ (@Tropic.X.D.negate q4 _ q22 _ _ (@Tropic.X.D.small q4 _ q22 _ q26 _ (Tropic.X.NF.atom q4 q26) q78) q291) q300 q302)
     (Tropic.X.NF.atom q4 q22) q304 :); have q338 := (Tropic.Step.sign_zero q4 q22 (Cash.NSARules.nat_nonneg j) q337 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q336) q312 q338 :) :);
     have q341 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q336) q312 :); have q342 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q340) q341 :); have q344 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q29 15 q21 21 rfl rfl) _ _ (Tropic.spot_intro q4 q29 0 q8 21 rfl rfl) q319 q317 (@Tropic.Mag.rightMark q4 q92 _ q6 (Tropic.Mag.rootMark q4 q92)) :); have q345 := (Tropic.Mag.plus _ _ _ _ q344 _
     (@Tropic.Mag.ofUnit q4 q29 q92 _ (@Tropic.Mag.ofMul q4 q29 q23 _ (@Tropic.spot_intro q4 q29 16 q23 21 rfl rfl) q21 _ (Tropic.spot_intro q4 q29 15 q21 21 rfl rfl) q25 _ (@Tropic.spot_intro q4 q29 17 q25 21 (@Eq.refl (Hy ℝ) q25) rfl)
     (@Eq.refl (Hy ℝ) q25) (@Tropic.Step.cmp_link q4 q40 q7 q25 q225 (Tropic.Step.cmp_z _ _ _ _ q9)))) :); have q346 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q4 q29 q92 _ q104 _ q139) _ q345 :);
     have q352 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q29 18 q26 21 rfl rfl) _ _ (Tropic.spot_intro q4 q29 19 q27 21 rfl rfl) (size w) q342 q351 :); have q353 := (Tropic.Mag.weak _ _ _ q40 _ _
     (Tropic.spot_intro q4 q29 6 q7 21 rfl rfl) _ _ (Tropic.spot_intro q4 q29 17 q25 21 rfl rfl) q225 (Tropic.Step.cmp_z _ _ _ _ q9) (Tropic.Mag.leftMark _ _ _ _ q93) :); have q354 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q29 20 q22 21 rfl rfl) _ _ (Tropic.spot_intro q4 q29 18 q26 21 rfl rfl) (Classical.byContradiction q340) q341 (Tropic.Mag.leftMark _ _ _ _ q93) :); have q359 := (fun (q343 : Tropic.Cmp q4 q40 q27 q6) =>
     have q355 := (Tropic.Mag.plus _ _ _ _ q354 _ (@Tropic.Mag.plus q4 q29 q92 _ (@Tropic.Mag.weak q4 q29 q92 q40 q27 _ (Tropic.spot_intro q4 q29 19 q27 21 rfl rfl) q6 _ (Tropic.spot_intro q4 q29 5 q6 21 rfl rfl) q343
     (@Tropic.Step.cmp_link q4 q17 q26 q27 (size w) q342) (Tropic.Mag.leftMark _ _ _ _ q93)) _ (@Tropic.Mag.weak q4 q29 q92 q40 q23 _ (@Tropic.spot_intro q4 q29 16 q23 21 rfl rfl) q22 _ (Tropic.spot_intro q4 q29 20 q22 21 rfl rfl)
     (Classical.byContradiction q336) q312 (Tropic.Mag.leftMark _ _ _ _ q93))) :); have q356 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q352 _ q353) _ q355 :); have q357 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q4 q29 0 q8 21 rfl rfl) _ _ (Tropic.spot_intro q4 q29 6 q7 21 rfl rfl) q9 q13 _ (Tropic.Mag.plus _ _ _ _ q346 _ q356) (@Tropic.checked q4 q29 _ 21 rfl rfl) :); have q358 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q103 q142) q357 :); (Tropic.Mag.finish _ _ q358 :) :); have q360 := (Tropic.X.D.small q4 true q27 true q6 q260 (Tropic.X.NF.atom q4 q6) q359 :); have q365 := (fun (q77 : ¬Tropic.Promo q4 true q27 q16) =>
     have q361 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q360 q128) (@Tropic.X.D.plus q4 _ q27 _ _ _ (@Tropic.X.D.negate q4 _ q27 q123 _ (@Tropic.X.D.lack q4 q27 _ q16 q123 q122 q77) q126) q270 q275) q277 :);
     have q362 := (Tropic.X.D.doneNeg _ _ _ _ _ q361 (Tropic.X.NF.atom q4 q27) q279 :); have q363 := (Tropic.Step.sign_zero q4 q27 (Cash.NSARules.nat_nonneg (QN 505000000)) q362 :); (Tropic.Step.cmp_link q4 q17 q26 q27
     (size w) q342 q363 :) :); have q366 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q365) :); have q367 := (Tropic.Step.cmp_link q4 q17 q26 q27 (size w) q342 :); have q368 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q29 15 q21 21 rfl rfl) _ _ (Tropic.spot_intro q4 q29 0 q8 21 rfl rfl) q319 q317 q235 :); have q369 := (Tropic.Mag.plus _ _ _ _ q368 _ (@Tropic.Mag.ofUnit q4 q29 q30 _ (@Tropic.Mag.ofMul q4 q29 q23 _
     (@Tropic.spot_intro q4 q29 16 q23 21 rfl rfl) q21 _ (Tropic.spot_intro q4 q29 15 q21 21 rfl rfl) q25 _ (Tropic.spot_intro q4 q29 17 q25 21 rfl rfl) (@Eq.refl (Hy ℝ) q25) (@Tropic.Step.cmp_link q4 q40 q7 q25 q225
     (Tropic.Step.cmp_z _ _ _ _ q9)))) :); have q370 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q4 q29 q30 _ q238 _ (@Tropic.Mag.strong q4 q29 q30 q6 q8 _ (Tropic.spot_intro q4 q29 0 q8 21 rfl rfl) q7 _
     (Tropic.spot_intro q4 q29 6 q7 21 rfl rfl) q9 q13)) _ q369 :); have q371 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q29 20 q22 21 rfl rfl) _ _ (Tropic.spot_intro q4 q29 18 q26 21 rfl rfl)
     (Classical.byContradiction q340) q341 (Tropic.Mag.twoMark q4 q30) :); have q372 := (Tropic.Mag.plus _ _ _ _ q371 _ (@Tropic.Mag.plus q4 q29 q30 _ (@Tropic.Mag.weak q4 q29 q30 q40 q27 _ (Tropic.spot_intro q4 q29 19 q27 21 rfl rfl) q16 _
     (Tropic.spot_intro q4 q29 8 q16 21 rfl rfl) q366 q367 (Tropic.Mag.twoMark q4 q30)) _ (@Tropic.Mag.weak q4 q29 q30 q40 q23 _ (@Tropic.spot_intro q4 q29 16 q23 21 rfl rfl) q22 _ (Tropic.spot_intro q4 q29 20 q22 21 rfl rfl)
     (Classical.byContradiction q336) q312 (Tropic.Mag.twoMark q4 q30))) :); have q373 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q4 q29 q30 _ (@Tropic.Mag.weak q4 q29 q30 q17 q26 _ (Tropic.spot_intro q4 q29 18 q26 21 rfl rfl) q27 _
     (Tropic.spot_intro q4 q29 19 q27 21 rfl rfl) (size w) q342 q254) _ (@Tropic.Mag.weak q4 q29 q30 q40 q7 _ (Tropic.spot_intro q4 q29 6 q7 21 rfl rfl) q25 _ (Tropic.spot_intro q4 q29 17 q25 21 rfl rfl) q225 (Tropic.Step.cmp_z _ _ _ _ q9)
     (Tropic.Mag.twoMark q4 q30))) _ q372 :); have q374 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q29 8 q16 21 rfl rfl) _ _ (Tropic.spot_intro q4 q29 0 q8 21 rfl rfl) q76 (Tropic.Step.cmp_link _ q40 _ _ q366 q367) _
     (Tropic.Mag.plus _ _ _ _ q370 _ q373) (@Tropic.checked q4 q29 _ 21 rfl rfl) :); have q375 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q52 q58) q374 :); (Tropic.Mag.finish _ _ q375 :)
   exact Classical.byContradiction q376)

end Walk
end OAI.NumberTheory.RankCircuits.XTR.Player
