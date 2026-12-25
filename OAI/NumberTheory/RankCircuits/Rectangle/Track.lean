-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: station refactoring. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Lanes
public import OAI.NumberTheory.RankCircuits.Rectangle.Tariff

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open HX NumberField Classical

namespace Chassis
variable (z : Chassis)

theorem track_zero : z.track 0 = 0 := by
  have t := z.track_add z.ok_zero z.ok_zero
  rw [show (0:z.mat)+0=0 by (suffices q0 : ∀ (capture : Type), ∀ (x4 : StationField), @Eq (Matrix capture capture x4.K) (0 + 0) 0 from (by
                                set_option backward.isDefEq.respectTransparency false in
                                let q4 := z.L
                                let q7 := z.k
                                let q12 := NF.mat q7 q4 q4
                                have q23 := fun (q1 : ShelfModel.Stage) => have q21 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q4 q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ q2
                                  (@Transfer.Prog.models_empty q1) q3 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ q2 q8 q3 :); have q19 := (fun (q5 : ShelfModel.Sample → StationField)
                                  (q6 : Rep q1 q7 q5) => have q10 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q7 _ q5 q9 q6 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _
                                  (NF.instZeroElMat._proof_1 q7 q4 q4) _ q10 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) q12 _ 0 _ (fun i => 0) q10 q11 :); have q14 := (Transfer.Prog.models_push _
                                  (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ρ.1.2.K) q12 _ 0 _ (fun i => 0) q13 q11 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instAddElMat._proof_1 q7 q4 q4 0 0) _ q14 :); have q17 := (fun
                                  (q16 : ShelfModel.Sample) => q0 (q2 q16) (q5 q16) :); have q18 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q15 q11) q17 :); (Transfer.doneBase q1 _ q18 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                  (@Transfer.tr_std q1 (Type 1) StationField) q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q21 :)
                                exact Transfer.doneClose _ _ q23); intro capture capture); simp] at t
  exact add_left_cancel (t.symm.trans (add_zero _).symm)

theorem track_neg {A} (h : z.OK A) : z.track (-A) = -z.track A := by
  rw [eq_neg_iff_add_eq_zero, ← z.track_add h.neg h,
    show -A+A=0 by (suffices q0 : ∀ (capture : Type) (capture_1 : StationField) {A : Matrix capture capture capture_1.K}, -A + A = 0 from (by
                       set_option backward.isDefEq.respectTransparency false in
                       let q4 := z.L
                       let q7 := z.k
                       let q19 := NF.mat q7 q4 q4
                       have q34 := fun (q1 : ShelfModel.Stage) => have q32 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q4 q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ q2
                         (@Transfer.Prog.models_empty q1) q3 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ q2 q8 q3 :); have q30 := (fun (q5 : ShelfModel.Sample → StationField)
                         (q6 : Rep q1 q7 q5) => have q10 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q7 _ q5 q9 q6 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ =>
                         Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q10 :); have q28 := (fun (q12 : Reidx q1) (q13 : (i : ShelfModel.Sample) → Matrix (q2 (q12.run i)) (q2 (q12.run i)) (q5 (q12.run i)).K) (q14 : Rep q12.stage A q13) =>
                         have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q3 q12) :);
                         have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q12.run i)) q15 (Rep.reidx q3 q12) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                         (fixed StationField) _ q7 _ (fun i => q5 (q12.run i)) q16 (Rep.reidx q6 q12) :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instNegElMat._proof_1 q7 q4 q4 A) _
                         (@Transfer.Prog.models_push _ _ _ _ _ A _ q13 q17 q14) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) q19 _ (-A) _ (fun i => -q13 i) q17 q18 :);
                         have q21 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ρ.1.2.K) q19 _ A _ q13 q20 q14 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instAddElMat._proof_1 q7 q4 q4 (-A) A) _ q21 :);
                         have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instZeroElMat._proof_1 q7 q4 q4) _ q17 :); have q26 := (fun (q24 : ShelfModel.Sample) => @q0 (q2 (q12.run q24)) (q5 (q12.run q24)) (q13 q24) :);
                         have q27 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q22 q23) q26 :); (Transfer.doneBase q12.stage _ q27 :) :); (Transfer.discharge _ _ (Params.mat z.toParams) _ _ q11 q28 :) :);
                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q32 :)
                       exact Transfer.doneClose _ _ q34); clear A h; intro capture capture A); simp, track_zero]

end Chassis
end OAI.NumberTheory.RankCircuits.Square
