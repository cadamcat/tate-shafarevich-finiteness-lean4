-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.Igneous.Rack
public import OAI.NumberTheory.RankCircuits.Grid.Index

/-! Canonical index data for Activation columns. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous

open NSA

instance : HIdx Col := ⟨(Transfer.Prog.read ((_ : PUnit.{1}) × Rack) (fun ρ => Fintype (Rack.Col (delta% ρ.2))) (fun ρ => inferInstance) (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty rack) (FintObj Col) (by
                            (set_option backward.isDefEq.respectTransparency false in
                             have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q2
                               (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => Fintype (Rack.Col ρ.2)) (fun ρ => inferInstance) _ (FintObj Col) _ q4 (@Transfer.Prog.rep_readType q1 _ _ _ _
                               (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_readType q1 _ _ _ _ q4))) :); (Transfer.doneBase q1 _ q5 :) :);
                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q6 :)
                             exact Transfer.doneClose _ _ q8))), (Transfer.Prog.read ((_ : PUnit.{1}) × Rack) (fun ρ => DecidableEq (Rack.Col (delta% ρ.2))) (fun ρ => inferInstance) (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty rack) (DecEqObj Col) (by
                                                                     (set_option backward.isDefEq.respectTransparency false in
                                                                      have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Rack)
                                                                        (fixed Rack) _ rack _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => DecidableEq (Rack.Col ρ.2)) (fun ρ => inferInstance) _
                                                                        (DecEqObj Col) _ q4 (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1)
                                                                        (@Transfer.Prog.rep_readType q1 _ _ _ _ q4))) :); (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q6 :)
                                                                      exact Transfer.doneClose _ _ q8)))⟩

end OAI.NumberTheory.RankCircuits.Igneous
