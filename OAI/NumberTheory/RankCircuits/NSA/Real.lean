-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.NSA.Cast
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Filter

scoped notation "ℝˢ" => fixed Real

/-! Basic real functions; see also Analytic.lean -/

def hsqrt (x : ℝˢ) : ℝˢ := Transfer.Prog.read ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (fun ρ => √(delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty x) (fixed ℝ) (by
                               (set_option backward.isDefEq.respectTransparency false in
                                have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q2
                                  (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => √ρ.2) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :);
                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q6 :)
                                exact Transfer.doneClose _ _ q8))

def hfloor (x : ℝˢ) : ℤˢ := Transfer.Prog.read ((_ : PUnit.{1}) × ℝ) (fun ρ => ℤ) (fun ρ => ⌊(delta% ρ.2)⌋) (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty x) (fixed ℤ) (by
                                (set_option backward.isDefEq.respectTransparency false in
                                 have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q2
                                   (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℤ) (fun ρ => ⌊ρ.2⌋) _ (fixed ℤ) _ q4 (@Transfer.tr_std q1 Type ℤ) :); (Transfer.doneBase q1 _ q5 :) :);
                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q6 :)
                                 exact Transfer.doneClose _ _ q8))
def hceil (x : ℝˢ) : ℤˢ := Transfer.Prog.read ((_ : PUnit.{1}) × ℝ) (fun ρ => ℤ) (fun ρ => ⌈(delta% ρ.2)⌉) (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty x) (fixed ℤ) (by
                               (set_option backward.isDefEq.respectTransparency false in
                                have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q2
                                  (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℤ) (fun ρ => ⌈ρ.2⌉) _ (fixed ℤ) _ q4 (@Transfer.tr_std q1 Type ℤ) :); (Transfer.doneBase q1 _ q5 :) :);
                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q6 :)
                                exact Transfer.doneClose _ _ q8))
def hnfloor (x : ℝˢ) : ℕˢ := Transfer.Prog.read ((_ : PUnit.{1}) × ℝ) (fun ρ => ℕ) (fun ρ => ⌊(delta% ρ.2)⌋₊) (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty x) (fixed ℕ) (by
                                 (set_option backward.isDefEq.respectTransparency false in
                                  have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q2
                                    (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ⌊ρ.2⌋₊) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q5 :) :);
                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q6 :)
                                  exact Transfer.doneClose _ _ q8))
def hnceil (x : ℝˢ) : ℕˢ := Transfer.Prog.read ((_ : PUnit.{1}) × ℝ) (fun ρ => ℕ) (fun ρ => ⌈(delta% ρ.2)⌉₊) (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty x) (fixed ℕ) (by
                                (set_option backward.isDefEq.respectTransparency false in
                                 have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q2
                                   (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ⌈ρ.2⌉₊) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q5 :) :);
                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q6 :)
                                 exact Transfer.doneClose _ _ q8))

end OAI.NumberTheory.RankCircuits.NSA
