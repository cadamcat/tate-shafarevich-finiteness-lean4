-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: station refactoring. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Scalar
public import OAI.NumberTheory.RankCircuits.Rectangle.ColdPage

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open HX
set_option synthInstance.maxSize 4096

namespace Plates
open Params
variable {plain : Bool} (z : Plates plain)

variable [ColdPage z]

theorem br_zero {s} (hs : z.Live s) : z.br s 0 = 0 := by
  have h₀ : z.CheapB 0 := by (set_option backward.isDefEq.respectTransparency false in
                              let q2 := z.toParams
                              have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                              let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                              have q6 := fun (q3 : ¬Tropic.Cmp q5 (Scale.v (d q2)) (priceB q2 0) (Tropic.Step.one q5)) => Tropic.Step.cmp_z _ _ _ _ q3 (priceB_zero q2)
                              have q7 := fun (q1 : ¬CheapB q2 0) => q1 (Classical.byContradiction q6)
                              exact Classical.byContradiction q7)
  have h := z.br_add hs h₀ h₀
  rw [show (0:z.branch)+0 = 0 by (suffices q0 : ∀ (capture : StationField), ∀ (x9 : Type), @Eq ((@AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩))
                                    (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture⟩))) → Matrix x9 x9 capture.K) (0 + 0) 0 from (by
                                     set_option backward.isDefEq.respectTransparency false in
                                     let q4 := z.k
                                     let q7 := z.L
                                     let q8 := NF.Gal q4
                                     let q15 := Arr q8 (NF.mat q4 q7 q7)
                                     have q26 := fun (q1 : ShelfModel.Stage) => have q24 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q4 q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                                       (fixed StationField) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ =>
                                       Type) (GermKit.U.standard Type) _ q8 _ (fun i => Gal((q2 i).K/ℚ)) (@Transfer.Prog.models_empty q1) q10 :); have q22 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 q7 q5) =>
                                       have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q7 _ q5 q11 q6 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                                       (fixed StationField) _ q4 _ q2 q12 q3 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instZeroElArrMat._proof_1 q4 q8 q7) _ q13 :); have q16 := (@Transfer.Prog.models_push q1
                                       ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.2.K) q15 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => StationField)
                                       (fixed StationField) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                       (GermKit.U.standard Type) Transfer.Prog.empty q8) q7) q4) 0 (fun i => ⟨⟨⟨PUnit.unit, Gal((q2 i).K/ℚ)⟩, q5 i⟩, q2 i⟩) (fun i => 0) q13 q14 :); have q17 := (@Transfer.Prog.models_push q1
                                       ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) × (ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.2.K)) (fun ρ => ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) q15 (Transfer.Prog.push
                                       ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.2.K) q15 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => StationField)
                                       (fixed StationField) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                       (GermKit.U.standard Type) Transfer.Prog.empty q8) q7) q4) 0) 0 (fun i => ⟨⟨⟨⟨PUnit.unit, Gal((q2 i).K/ℚ)⟩, q5 i⟩, q2 i⟩, 0⟩) (fun i => 0) q16 q14 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _
                                       (NF.instAddElArrMat._proof_1 q4 q8 q7 0 0) _ q17 :); have q20 := (fun (q19 : ShelfModel.Sample) => q0 (q2 q19) (q5 q19) :); have q21 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q18 q14) q20 :);
                                       (Transfer.doneBase q1 _ q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q22 :) :);
                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q24 :)
                                     exact Transfer.doneClose _ _ q26); intro capture capture); simp] at h
  exact add_left_cancel ((h.symm).trans (add_zero _).symm)

theorem br_neg {s A} (hs : z.Live s) (hA : z.CheapB A) :
    z.br s (-A) = -(z.br s A) := by
  rw [eq_neg_iff_add_eq_zero, ← z.br_add hs hA.neg hA,
    show -A+A = 0 by (suffices q0 : ∀ (capture : StationField) (capture_1 : Type) {A : Gal(capture.K/ℚ) → Matrix capture_1 capture_1 capture.K}, -A + A = 0 from (by
                         set_option backward.isDefEq.respectTransparency false in
                         let q4 := z.toParams
                         let q5 := q4.k
                         let q8 := q4.L
                         let q9 := NF.Gal q5
                         let q26 := Arr q9 (NF.mat q5 q8 q8)
                         have q40 := fun (q1 : ShelfModel.Stage) => have q38 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q5 q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                           (fixed StationField) _ q5 _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type)
                           (GermKit.U.standard Type) _ q9 _ (fun i => Gal((q2 i).K/ℚ)) (@Transfer.Prog.models_empty q1) q11 :); have q36 := (fun (q6 : ShelfModel.Sample → Type) (q7 : Rep q1 q8 q6) => have q13 := (Transfer.Prog.models_push _
                           (fun ρ => Type) (GermKit.U.standard Type) _ q8 _ q6 (@Transfer.Prog.models_empty q1) q7 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q8 _ q6 q13 q7 :);
                           have q15 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q5 _ q2 q14 q3 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q15 :);
                           have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (mat q4) _ (fun i => Matrix (q6 i) (q6 i) (q2 i).K) q12 q16 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ =>
                           ρ.1.2 → ρ.2) _ _ q17 :); have q35 := (fun (q19 : Reidx q1) (q20 : (i : ShelfModel.Sample) → Gal((q2 (q19.run i)).K/ℚ) → Matrix (q6 (q19.run i)) (q6 (q19.run i)) (q2 (q19.run i)).K) (q21 : Rep q19.stage A q20) =>
                           have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q9 _ (fun i => Gal((q2 (q19.run i)).K/ℚ)) (@Transfer.Prog.models_empty q19.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
                           (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q5 _ _ (@Transfer.Prog.models_empty q19.stage) (@Rep.reidx q1 _ _ _ q2 q3 q19))) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type)
                           (GermKit.U.standard Type) _ q8 _ (fun i => q6 (q19.run i)) q22 (@Rep.reidx q1 _ _ _ q6 q7 q19) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q5 _ (fun i => q2
                           (q19.run i)) q23 (@Rep.reidx q1 _ _ _ q2 q3 q19) :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instNegElArrMat._proof_1 q5 q9 q8 A) _ (@Transfer.Prog.models_push _ _ _ _ _ A _ q20 q24 q21) :);
                           have q27 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → Matrix ρ.1.2 ρ.1.2 ρ.2.K) q26 _ (-A) _ (fun i => -q20 i) q24 q25 :); have q28 := (Transfer.Prog.models_push _ (fun ρ =>
                           ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) q26 _ A _ q20 q27 q21 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instAddElArrMat._proof_1 q5 q9 q8 (-A) A) _ q28 :);
                           have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instZeroElArrMat._proof_1 q5 q9 q8) _ q24 :); have q33 := (fun (q31 : ShelfModel.Sample) => @q0 (q2 (q19.run q31)) (q6 (q19.run q31)) (q20 q31) :);
                           have q34 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q29 q30) q33 :); (Transfer.doneBase q19.stage _ q34 :) :); (Transfer.discharge _ _ (branch q4) _ _ q18 q35 :) :); (Transfer.dischargeFixed _ _ _ _ _
                           (@Transfer.tr_std q1 (Type 1) Type) q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q38 :)
                         exact Transfer.doneClose _ _ q40); clear A hA; intro capture capture A); simp, z.br_zero hs]

theorem ver_zero {s} (hs : z.Live s) : z.ver s 0 = 0 := by
  rw [ver, vert_zero, z.br_zero hs]

theorem ver_one {s} (hs : z.Live s) : z.ver s 1 = Hom.id _ := by
  rw [ver, vert_one, z.br_one hs]

theorem ver_mul {s A B} (hs : z.Live s) (hA : z.Cheap A) (hB : z.Cheap B) :
    z.ver s (A*B) = (z.ver s A).comp (z.ver s B) := by
  rw [ver, vert_mul]; exact z.br_mul hs (by simpa) (by simpa)

theorem ver_add {s A B} (hs : z.Live s) (hA : z.Cheap A) (hB : z.Cheap B) :
    z.ver s (A+B) = z.ver s A + z.ver s B := by
  rw [ver, vert_add]; exact z.br_add hs (by simpa) (by simpa)

theorem ver_neg {s A} (hs : z.Live s) (hA : z.Cheap A) :
    z.ver s (-A) = -(z.ver s A) := by
  rw [ver, vert_neg]; exact z.br_neg hs (by simpa)

theorem ver_full {s A} (hs : z.Live s) (hA : z.Cheap A) (hf : z.Full A) :
    (z.ver s A).Bijective :=
  z.br_full hs (by simpa) (fun σ => by simpa)

theorem rad_ver {s A} (hs : z.Live s) (hA : z.Cheap A) (a) :
    (z.rad s a).comp (z.ver s A) = (z.ver s A).comp (z.rad s a) :=
  z.rad_br hs (by simpa) _

theorem res_ver {s t A} (hs : z.Live s) (ht : t ≤ s) (hA : z.Cheap A) :
    (z.res s t).comp (z.ver s A) = (z.ver t A).comp (z.res s t) :=
  z.res_br hs ht (by simpa)

theorem br_smul {s b A} (hs : z.Live s)
    (hb : z.Cheap (z.scalar b)) (hA : z.CheapB A) :
    z.br s (b • A) = (z.ver s (z.scalar b)).comp (z.br s A) := by
  rw [← vert_scalar_mul]
  exact z.br_mul hs (by simpa) hA

theorem ver_smul {s b A} (hs : z.Live s)
    (hb : z.Cheap (z.scalar b)) (hA : z.Cheap A) :
    z.ver s (b • A) = (z.ver s (z.scalar b)).comp (z.ver s A) := by
  rw [← scalar_mul_matrix]
  exact z.ver_mul hs hb hA

theorem br_scalar_comm {s b A} (hs : z.Live s)
    (hb : z.Cheap (z.scalar b)) (hA : z.CheapB A) :
    (z.br s A).comp (z.ver s (z.scalar b)) = (z.ver s (z.scalar b)).comp (z.br s A) := by
  have h : z.CheapB (z.vert (z.scalar b)) := by simpa
  rw [ver, ← z.br_mul hs hA h, ← z.br_mul hs h hA, scalar_commB]

theorem ver_scalar_comm {s b A} (hs : z.Live s)
    (hb : z.Cheap (z.scalar b)) (hA : z.Cheap A) :
    (z.ver s A).comp (z.ver s (z.scalar b)) = (z.ver s (z.scalar b)).comp (z.ver s A) :=
  z.br_scalar_comm hs hb (by simpa)

theorem ver_scalar_bijective {s b} (hs : z.Live s)
    (hb : z.Cheap (z.scalar b)) (h : b ≠ 0) : (z.ver s (z.scalar b)).Bijective :=
  z.ver_full hs hb (z.full_scalar h)

end Plates
end OAI.NumberTheory.RankCircuits.Square
