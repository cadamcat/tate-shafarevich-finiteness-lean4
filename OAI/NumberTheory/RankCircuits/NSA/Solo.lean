-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.Horizon

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA

def Solo : Obj.{0} := fixed Unit
def solo : Solo := std ()

instance : Testable Solo := by
  unfold Solo
  exact ⟨by (suffices q0 : Finite Unit from (by
                set_option backward.isDefEq.respectTransparency false in
                have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                have q2 := @Transfer.tr_std ShelfModel.Stage.first Type Unit
                have q3 := Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Unit) _ (fun i => Unit) q1 q2
                have q4 := Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q3
                exact Transfer.finish _ _ (Transfer.tr_fact (IsHFinite (fixed Unit)) _ q4) (fun (q5 : ShelfModel.Sample) => q0))); infer_instance, 0, by 
                                               (suffices q0 : ∀ (capture : ℕ), Nat.card Unit ≤ capture ^ 0 from (by
                                                   set_option backward.isDefEq.respectTransparency false in
                                                   have q13 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Unit) _ (fun i => Unit)
                                                     (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Unit) :); have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (fixed Unit)) _ q4 :);
                                                     have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard (fixed Unit)) _ (fun i => Nat.card Unit) (@Transfer.Prog.models_empty q1) q5 :); have q11 := (fun
                                                     (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 horizonN q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ horizonN _ q2 q6 q3 :); have q8 := (Transfer.Prog.tr_readProp _
                                                     ((fun ρ => ρ.1.2 ≤ ρ.2 ^ 0 : ((_ : (_ : PUnit.{1}) × ℕ) × ℕ → Prop)) :) _ _ q7 :); have q10 := (Transfer.finish (underN horizonN (hcard (fixed Unit)) 0) _ q8 (fun
                                                     (q9 : ShelfModel.Sample) => q0 (q2 q9)) :); (Transfer.doneBase q1 _ q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q11 :)
                                                   exact Transfer.doneClose _ _ q13); intro capture); simp⟩

abbrev Probe.solo : Probe :=
  ⟨fixed PUnit, ⟨by (suffices q0 : Finite PUnit.{4} from (by
                        set_option backward.isDefEq.respectTransparency false in
                        have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                        have q2 := @Transfer.tr_std ShelfModel.Stage.first (Type 3) (PUnit.{4})
                        have q3 := Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ (fixed PUnit.{4}) _ (fun i => PUnit.{4}) q1 q2
                        have q4 := Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q3
                        have q5 := Transfer.tr_fact (IsHFinite (fixed PUnit.{4})) _ q4
                        exact Transfer.finish _ _ q5 (fun (q6 : ShelfModel.Sample) => q0))); infer_instance, 0, by (suffices q0 : ∀ (capture : ℕ), Nat.card PUnit.{4} ≤ capture ^ 0 from (by
                                                                                                                       set_option backward.isDefEq.respectTransparency false in
                                                                                                                       have q13 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                                                                                                                         (Type 3)) _ (fixed PUnit.{4}) _ (fun i => PUnit.{4}) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 (Type 3)
                                                                                                                         (PUnit.{4})) :); have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (fixed PUnit.{4})) _ q4 :);
                                                                                                                         have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard (fixed PUnit.{4})) _ (fun i =>
                                                                                                                         Nat.card PUnit.{4}) (@Transfer.Prog.models_empty q1) q5 :); have q11 := (fun (q2 : ShelfModel.Sample → ℕ)
                                                                                                                         (q3 : Rep q1 horizonN q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ horizonN _ q2 q6 q3 :);
                                                                                                                         have q8 := (Transfer.Prog.tr_readProp _ ((fun ρ =>
                                                                                                                         ρ.1.2 ≤ ρ.2 ^ 0 : ((_ : (_ : PUnit.{1}) × ℕ) × ℕ → Prop)) :) _ _ q7 :); have q10 := (Transfer.finish (underN horizonN
                                                                                                                         (hcard (fixed PUnit.{4})) 0) _ q8 (fun (q9 : ShelfModel.Sample) => q0 (q2 q9)) :); (Transfer.doneBase q1 _ q10 :) :);
                                                                                                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q11 :)
                                                                                                                       exact Transfer.doneClose _ _ q13); intro capture); simp⟩⟩

end OAI.NumberTheory.RankCircuits.NSA
