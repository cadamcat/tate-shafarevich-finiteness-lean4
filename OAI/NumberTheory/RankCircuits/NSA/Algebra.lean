-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.RankCircuits.NSA.Legal
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Order.Field.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Filter


/-!
# Hyper arithmetic
-/

scoped notation "ℚˢ" => fixed Rat

variable {α : Type u}

instance [Zero α] : Zero (Hy α) := ⟨std 0⟩
instance [One α] : One (Hy α) := ⟨std 1⟩
instance [Add α] : Add (Hy α) := ⟨fun x y => Transfer.Prog.read ((_ : (_ : PUnit.{1}) × α) × α) (fun ρ => α) (fun ρ => (delta% (delta% ρ.1).2) + (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × α) (fun ρ => α) (fixed α)
  (Transfer.Prog.push PUnit.{1} (fun ρ => α) (fixed α) Transfer.Prog.empty x) y) (fixed α) (by
                                                 (set_option backward.isDefEq.respectTransparency false in
                                                  rename_i qi1
                                                  have q13 := fun (q1 : ShelfModel.Stage) => have q11 := (fun (q2 : ShelfModel.Sample → α) (q3 : Rep q1 x q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ x _ q2
                                                    (@Transfer.Prog.models_empty q1) q3 :); have q9 := (fun (q4 : ShelfModel.Sample → α) (q5 : Rep q1 y q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ y _ q4 q6 q5 :);
                                                    have q8 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 + ρ.2) _ (fixed α) _ q7 (@Transfer.tr_std q1 (Type u) α) :); (Transfer.doneBase q1 _ q8 :) :);
                                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type u) α) q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type u) α) q11 :)
                                                  exact Transfer.doneClose _ _ q13))⟩
instance [Sub α] : Sub (Hy α) := ⟨fun x y => Transfer.Prog.read ((_ : (_ : PUnit.{1}) × α) × α) (fun ρ => α) (fun ρ => (delta% (delta% ρ.1).2) - (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × α) (fun ρ => α) (fixed α)
  (Transfer.Prog.push PUnit.{1} (fun ρ => α) (fixed α) Transfer.Prog.empty x) y) (fixed α) (by
                                                 (set_option backward.isDefEq.respectTransparency false in
                                                  rename_i qi1
                                                  have q13 := fun (q1 : ShelfModel.Stage) => have q11 := (fun (q2 : ShelfModel.Sample → α) (q3 : Rep q1 x q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ x _ q2
                                                    (@Transfer.Prog.models_empty q1) q3 :); have q9 := (fun (q4 : ShelfModel.Sample → α) (q5 : Rep q1 y q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ y _ q4 q6 q5 :);
                                                    have q8 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 - ρ.2) _ (fixed α) _ q7 (@Transfer.tr_std q1 (Type u) α) :); (Transfer.doneBase q1 _ q8 :) :);
                                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type u) α) q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type u) α) q11 :)
                                                  exact Transfer.doneClose _ _ q13))⟩
instance [Mul α] : Mul (Hy α) := ⟨fun x y => Transfer.Prog.read ((_ : (_ : PUnit.{1}) × α) × α) (fun ρ => α) (fun ρ => (delta% (delta% ρ.1).2) * (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × α) (fun ρ => α) (fixed α)
  (Transfer.Prog.push PUnit.{1} (fun ρ => α) (fixed α) Transfer.Prog.empty x) y) (fixed α) (by
                                                 (set_option backward.isDefEq.respectTransparency false in
                                                  rename_i qi1
                                                  have q13 := fun (q1 : ShelfModel.Stage) => have q11 := (fun (q2 : ShelfModel.Sample → α) (q3 : Rep q1 x q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ x _ q2
                                                    (@Transfer.Prog.models_empty q1) q3 :); have q9 := (fun (q4 : ShelfModel.Sample → α) (q5 : Rep q1 y q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ y _ q4 q6 q5 :);
                                                    have q8 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 * ρ.2) _ (fixed α) _ q7 (@Transfer.tr_std q1 (Type u) α) :); (Transfer.doneBase q1 _ q8 :) :);
                                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type u) α) q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type u) α) q11 :)
                                                  exact Transfer.doneClose _ _ q13))⟩
instance [Div α] : Div (Hy α) := ⟨fun x y => Transfer.Prog.read ((_ : (_ : PUnit.{1}) × α) × α) (fun ρ => α) (fun ρ => (delta% (delta% ρ.1).2) / (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × α) (fun ρ => α) (fixed α)
  (Transfer.Prog.push PUnit.{1} (fun ρ => α) (fixed α) Transfer.Prog.empty x) y) (fixed α) (by
                                                 (set_option backward.isDefEq.respectTransparency false in
                                                  rename_i qi1
                                                  have q13 := fun (q1 : ShelfModel.Stage) => have q11 := (fun (q2 : ShelfModel.Sample → α) (q3 : Rep q1 x q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ x _ q2
                                                    (@Transfer.Prog.models_empty q1) q3 :); have q9 := (fun (q4 : ShelfModel.Sample → α) (q5 : Rep q1 y q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ y _ q4 q6 q5 :);
                                                    have q8 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 / ρ.2) _ (fixed α) _ q7 (@Transfer.tr_std q1 (Type u) α) :); (Transfer.doneBase q1 _ q8 :) :);
                                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type u) α) q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type u) α) q11 :)
                                                  exact Transfer.doneClose _ _ q13))⟩
instance [Mod α] : Mod (Hy α) := ⟨fun x y => Transfer.Prog.read ((_ : (_ : PUnit.{1}) × α) × α) (fun ρ => α) (fun ρ => (delta% (delta% ρ.1).2) % (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × α) (fun ρ => α) (fixed α)
  (Transfer.Prog.push PUnit.{1} (fun ρ => α) (fixed α) Transfer.Prog.empty x) y) (fixed α) (by
                                                 (set_option backward.isDefEq.respectTransparency false in
                                                  rename_i qi1
                                                  have q13 := fun (q1 : ShelfModel.Stage) => have q11 := (fun (q2 : ShelfModel.Sample → α) (q3 : Rep q1 x q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ x _ q2
                                                    (@Transfer.Prog.models_empty q1) q3 :); have q9 := (fun (q4 : ShelfModel.Sample → α) (q5 : Rep q1 y q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ y _ q4 q6 q5 :);
                                                    have q8 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 % ρ.2) _ (fixed α) _ q7 (@Transfer.tr_std q1 (Type u) α) :); (Transfer.doneBase q1 _ q8 :) :);
                                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type u) α) q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type u) α) q11 :)
                                                  exact Transfer.doneClose _ _ q13))⟩
instance [Neg α] : Neg (Hy α) := ⟨fun x => Transfer.Prog.read ((_ : PUnit.{1}) × α) (fun ρ => α) (fun ρ => -(delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => α) (fixed α) Transfer.Prog.empty x) (fixed α) (by
                                               (set_option backward.isDefEq.respectTransparency false in
                                                rename_i qi1
                                                have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → α) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ x _ q2
                                                  (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => -ρ.2) _ (fixed α) _ q4 (@Transfer.tr_std q1 (Type u) α) :); (Transfer.doneBase q1 _ q5 :) :);
                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type u) α) q6 :)
                                                exact Transfer.doneClose _ _ q8))⟩
instance [Inv α] : Inv (Hy α) := ⟨fun x => Transfer.Prog.read ((_ : PUnit.{1}) × α) (fun ρ => α) (fun ρ => (delta% ρ.2)⁻¹) (Transfer.Prog.push PUnit.{1} (fun ρ => α) (fixed α) Transfer.Prog.empty x) (fixed α) (by
                                               (set_option backward.isDefEq.respectTransparency false in
                                                rename_i qi1
                                                have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → α) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ x _ q2
                                                  (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.2⁻¹) _ (fixed α) _ q4 (@Transfer.tr_std q1 (Type u) α) :); (Transfer.doneBase q1 _ q5 :) :);
                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type u) α) q6 :)
                                                exact Transfer.doneClose _ _ q8))⟩
instance [LE α] : LE (Hy α) := ⟨fun x y => Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × α) × α) (fun ρ => (delta% (delta% ρ.1).2) ≤ (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × α) (fun ρ => α) (fixed α)
  (Transfer.Prog.push PUnit.{1} (fun ρ => α) (fixed α) Transfer.Prog.empty x) y)⟩
instance [LT α] : LT (Hy α) := ⟨fun x y => Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × α) × α) (fun ρ => (delta% (delta% ρ.1).2) < (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × α) (fun ρ => α) (fixed α)
  (Transfer.Prog.push PUnit.{1} (fun ρ => α) (fixed α) Transfer.Prog.empty x) y)⟩
instance [Min α] : Min (Hy α) := ⟨fun x y => Transfer.Prog.read ((_ : (_ : PUnit.{1}) × α) × α) (fun ρ => α) (fun ρ => (delta% (delta% ρ.1).2) ⊓ (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × α) (fun ρ => α) (fixed α)
  (Transfer.Prog.push PUnit.{1} (fun ρ => α) (fixed α) Transfer.Prog.empty x) y) (fixed α) (by
                                                 (set_option backward.isDefEq.respectTransparency false in
                                                  rename_i qi1
                                                  have q13 := fun (q1 : ShelfModel.Stage) => have q11 := (fun (q2 : ShelfModel.Sample → α) (q3 : Rep q1 x q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ x _ q2
                                                    (@Transfer.Prog.models_empty q1) q3 :); have q9 := (fun (q4 : ShelfModel.Sample → α) (q5 : Rep q1 y q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ y _ q4 q6 q5 :);
                                                    have q8 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 ⊓ ρ.2) _ (fixed α) _ q7 (@Transfer.tr_std q1 (Type u) α) :); (Transfer.doneBase q1 _ q8 :) :);
                                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type u) α) q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type u) α) q11 :)
                                                  exact Transfer.doneClose _ _ q13))⟩
instance [Max α] : Max (Hy α) := ⟨fun x y => Transfer.Prog.read ((_ : (_ : PUnit.{1}) × α) × α) (fun ρ => α) (fun ρ => (delta% (delta% ρ.1).2) ⊔ (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × α) (fun ρ => α) (fixed α)
  (Transfer.Prog.push PUnit.{1} (fun ρ => α) (fixed α) Transfer.Prog.empty x) y) (fixed α) (by
                                                 (set_option backward.isDefEq.respectTransparency false in
                                                  rename_i qi1
                                                  have q13 := fun (q1 : ShelfModel.Stage) => have q11 := (fun (q2 : ShelfModel.Sample → α) (q3 : Rep q1 x q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ x _ q2
                                                    (@Transfer.Prog.models_empty q1) q3 :); have q9 := (fun (q4 : ShelfModel.Sample → α) (q5 : Rep q1 y q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ y _ q4 q6 q5 :);
                                                    have q8 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 ⊔ ρ.2) _ (fixed α) _ q7 (@Transfer.tr_std q1 (Type u) α) :); (Transfer.doneBase q1 _ q8 :) :);
                                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type u) α) q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type u) α) q11 :)
                                                  exact Transfer.doneClose _ _ q13))⟩

instance [NatCast α] : NatCast (Hy α) := ⟨fun n => std (n : α)⟩
instance [IntCast α] : IntCast (Hy α) := ⟨fun n => std (n : α)⟩
instance [RatCast α] : RatCast (Hy α) := ⟨fun n => std (n : α)⟩
instance [NNRatCast α] : NNRatCast (Hy α) := ⟨fun n => std (n : α)⟩

instance [NSMul α] : NSMul (Hy α) := ⟨fun n x => Transfer.Prog.read ((_ : PUnit.{1}) × α) (fun ρ => α) (fun ρ => n • (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => α) (fixed α) Transfer.Prog.empty x) (fixed α) (by
                                                     (set_option backward.isDefEq.respectTransparency false in
                                                      rename_i qi1
                                                      have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → α) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ x _ q2
                                                        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => n • ρ.2) _ (fixed α) _ q4 (@Transfer.tr_std q1 (Type u) α) :);
                                                        (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type u) α) q6 :)
                                                      exact Transfer.doneClose _ _ q8))⟩
instance [ZSMul α] : ZSMul (Hy α) := ⟨fun n x => Transfer.Prog.read ((_ : PUnit.{1}) × α) (fun ρ => α) (fun ρ => n • (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => α) (fixed α) Transfer.Prog.empty x) (fixed α) (by
                                                     (set_option backward.isDefEq.respectTransparency false in
                                                      rename_i qi1
                                                      have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → α) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ x _ q2
                                                        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => n • ρ.2) _ (fixed α) _ q4 (@Transfer.tr_std q1 (Type u) α) :);
                                                        (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type u) α) q6 :)
                                                      exact Transfer.doneClose _ _ q8))⟩
instance [NPow α] : NPow (Hy α) := ⟨fun n x => Transfer.Prog.read ((_ : PUnit.{1}) × α) (fun ρ => α) (fun ρ => (delta% ρ.2) ^ n) (Transfer.Prog.push PUnit.{1} (fun ρ => α) (fixed α) Transfer.Prog.empty x) (fixed α) (by
                                                   (set_option backward.isDefEq.respectTransparency false in
                                                    rename_i qi1
                                                    have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → α) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ x _ q2
                                                      (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => α) ((fun ρ => ρ.2 ^ n : ((_ : PUnit.{1}) × α → α)) :) _ (fixed α) _ q4 (@Transfer.tr_std q1
                                                      (Type u) α) :); (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type u) α) q6 :)
                                                    exact Transfer.doneClose _ _ q8))⟩
instance [ZPow α] : ZPow (Hy α) := ⟨fun n x => Transfer.Prog.read ((_ : PUnit.{1}) × α) (fun ρ => α) (fun ρ => (delta% ρ.2) ^ n) (Transfer.Prog.push PUnit.{1} (fun ρ => α) (fixed α) Transfer.Prog.empty x) (fixed α) (by
                                                   (set_option backward.isDefEq.respectTransparency false in
                                                    rename_i qi1
                                                    have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → α) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ x _ q2
                                                      (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => α) ((fun ρ => ρ.2 ^ n : ((_ : PUnit.{1}) × α → α)) :) _ (fixed α) _ q4 (@Transfer.tr_std q1
                                                      (Type u) α) :); (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type u) α) q6 :)
                                                    exact Transfer.doneClose _ _ q8))⟩

instance [AddMonoid α] : AddMonoid (Hy α) where
  add_assoc := by (suffices q0 : ∀ (a b c : α), a + b + c = a + (b + c) from (by
                      set_option backward.isDefEq.respectTransparency false in
                      rename_i qi1
                      have q1 := @Transfer.tr_std ShelfModel.Stage.first (Type u) α
                      have q81 := fun (q2 : Hy α) (q3 : Reidx ShelfModel.Stage.first) (q4 : ShelfModel.Sample → α) (q5 : Rep q3.stage q2 q4) => have q79 := (fun (q6 : Hy α) (q7 : Reidx q3.stage) (q8 : ShelfModel.Sample → α)
                        (q9 : Rep q7.stage q6 q8) => have q39 := (fun (q27 : ShelfModel.Stage) => have q37 := (fun (q28 : ShelfModel.Sample → α) (q29 : Rep q27 q2 q28) => have q32 := (Transfer.Prog.models_push _ (fun ρ => α)
                        (fixed α) _ q2 _ q28 (@Transfer.Prog.models_empty q27) q29 :); have q35 := (fun (q30 : ShelfModel.Sample → α) (q31 : Rep q27 q6 q30) => have q33 := (Transfer.Prog.models_push _ (fun ρ => α)
                        (fixed α) _ q6 _ q30 q32 q31 :); have q34 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 + ρ.2) _ (fixed α) _ q33 (@Transfer.tr_std q27 (Type u) α) :); (Transfer.doneBase q27 _ q34 :) :);
                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q27 (Type u) α) q35 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q27 (Type u) α) q37 :) :); have q77 := (fun (q10 : Hy α) (q11 : Reidx q7.stage)
                        (q12 : ShelfModel.Sample → α) (q13 : Rep q11.stage q10 q12) => have q26 := (fun (q14 : ShelfModel.Stage) => have q24 := (fun (q15 : ShelfModel.Sample → α) (q16 : Rep q14 (q2 + q6) q15) =>
                        have q19 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (q2 + q6) _ q15 (@Transfer.Prog.models_empty q14) q16 :); have q22 := (fun (q17 : ShelfModel.Sample → α) (q18 : Rep q14 q10 q17) =>
                        have q20 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q10 _ q17 q19 q18 :); have q21 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 + ρ.2) _ (fixed α) _ q20 (@Transfer.tr_std q14 (Type u) α) :);
                        (Transfer.doneBase q14 _ q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 (Type u) α) q22 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 (Type u) α) q24 :) :);
                        have q40 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ (fun i => q4 (q7.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q5 q7) q11) :);
                        have q41 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q6 _ (fun i => q8 (q11.run i)) q40 (Rep.reidx q9 q11) :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q39) _ q41 :);
                        have q43 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (q2 + q6) _ (fun i => q4 (q7.run (q11.run i)) + q8 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) q42 :);
                        have q44 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q10 _ q12 q43 q13 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q26) _ q44 :); have q58 := (fun
                        (q46 : ShelfModel.Stage) => have q56 := (fun (q47 : ShelfModel.Sample → α) (q48 : Rep q46 q2 q47) => have q51 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q47
                        (@Transfer.Prog.models_empty q46) q48 :); have q54 := (fun (q49 : ShelfModel.Sample → α) (q50 : Rep q46 (q6 + q10) q49) => have q52 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _
                        (q6 + q10) _ q49 q51 q50 :); have q53 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 + ρ.2) _ (fixed α) _ q52 (@Transfer.tr_std q46 (Type u) α) :); (Transfer.doneBase q46 _ q53 :) :);
                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q46 (Type u) α) q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q46 (Type u) α) q56 :) :); have q71 := (fun (q59 : ShelfModel.Stage) =>
                        have q69 := (fun (q60 : ShelfModel.Sample → α) (q61 : Rep q59 q6 q60) => have q64 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q6 _ q60 (@Transfer.Prog.models_empty q59) q61 :); have q67 := (fun
                        (q62 : ShelfModel.Sample → α) (q63 : Rep q59 q10 q62) => have q65 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q10 _ q62 q64 q63 :); have q66 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 + ρ.2) _
                        (fixed α) _ q65 (@Transfer.tr_std q59 (Type u) α) :); (Transfer.doneBase q59 _ q66 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q59 (Type u) α) q67 :) :); (Transfer.dischargeFixed _ _ _ _ _
                        (@Transfer.tr_std q59 (Type u) α) q69 :) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q6 _ (fun i => q8 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q9 q11) :);
                        have q73 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q10 _ q12 q72 q13 :); have q74 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q71) _ q73 :); have q75 := (Transfer.Prog.models_push _
                        (fun ρ => α) (fixed α) _ (q6 + q10) _ (fun i => q8 (q11.run i) + q12 i) q40 q74 :); have q76 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q58) _ q75 :); (Transfer.tr_eq _ _ _ _ _ _ q45 q76 :) :);
                        (@Transfer.tr_all q7.stage (fixed α) (fun i => α) (fun c => q2 + q6 + c = q2 + (q6 + c)) (fun i c => q4 (q7.run i) + q8 i + c = q4 (q7.run i) + (q8 i + c)) (@Transfer.tr_std q7.stage (Type u) α) q77 :) :);
                        (Transfer.tr_all _ _ (fun b => ∀ (c : Hy α), q2 + b + c = q2 + (b + c)) (fun i b => ∀ (c : α), q4 i + b + c = q4 i + (b + c)) (@Transfer.tr_std q3.stage (Type u) α) q79 :)
                      have q82 := Transfer.tr_all _ _ (fun a => ∀ (b c : Hy α), a + b + c = a + (b + c)) (fun i a => ∀ (b c : α), a + b + c = a + (b + c)) q1 q81
                      exact Transfer.finish _ _ q82 (fun (q83 : ShelfModel.Sample) => q0))); exact add_assoc
  zero_add := by (suffices q0 : ∀ (a : α), 0 + a = a from (by
                     set_option backward.isDefEq.respectTransparency false in
                     rename_i qi1
                     have q1 := @Transfer.tr_std ShelfModel.Stage.first (Type u) α
                     have q20 := fun (q2 : Hy α) (q3 : Reidx ShelfModel.Stage.first) (q4 : ShelfModel.Sample → α) (q5 : Rep q3.stage q2 q4) => have q18 := (fun (q6 : ShelfModel.Stage) => have q16 := (fun (q7 : ShelfModel.Sample → α)
                       (q8 : @Rep q6 (fixed α) (fun i => α) 0 q7) => have q11 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ 0 _ q7 (@Transfer.Prog.models_empty q6) q8 :); have q14 := (fun (q9 : ShelfModel.Sample → α)
                       (q10 : Rep q6 q2 q9) => have q12 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q9 q11 q10 :); have q13 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 + ρ.2) _ (fixed α) _ q12
                       (@Transfer.tr_std q6 (Type u) α) :); (Transfer.doneBase q6 _ q13 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 (Type u) α) q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6
                       (Type u) α) q16 :) :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q18) _ (@Transfer.Prog.models_push _ _ _ _ _ q2 _ q4 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                       (@Transfer.Prog.models_empty _) (@Transfer.tr_std _ α _)) q5) :); (Transfer.tr_eq _ _ _ _ _ _ q19 q5 :)
                     have q21 := @Transfer.tr_all ShelfModel.Stage.first (fixed α) (fun i => α) (fun a => 0 + a = a) (fun i a => 0 + a = a) q1 q20
                     exact Transfer.finish _ _ q21 (fun (q22 : ShelfModel.Sample) => q0))); exact zero_add
  add_zero := by (suffices q0 : ∀ (a : α), a + 0 = a from (by
                     set_option backward.isDefEq.respectTransparency false in
                     rename_i qi1
                     have q1 := @Transfer.tr_std ShelfModel.Stage.first (Type u) α
                     have q22 := fun (q2 : Hy α) (q3 : Reidx ShelfModel.Stage.first) (q4 : ShelfModel.Sample → α) (q5 : Rep q3.stage q2 q4) => have q18 := (fun (q6 : ShelfModel.Stage) => have q16 := (fun (q7 : ShelfModel.Sample → α)
                       (q8 : Rep q6 q2 q7) => have q11 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q7 (@Transfer.Prog.models_empty q6) q8 :); have q14 := (fun (q9 : ShelfModel.Sample → α) (q10 : @Rep q6 (fixed α) (fun i =>
                       α) 0 q9) => have q12 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ 0 _ q9 q11 q10 :); have q13 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 + ρ.2) _ (fixed α) _ q12 (@Transfer.tr_std q6
                       (Type u) α) :); (Transfer.doneBase q6 _ q13 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 (Type u) α) q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 (Type u) α) q16 :) :);
                       have q19 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q4 (@Transfer.Prog.models_empty q3.stage) q5 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ 0 _ (fun i => 0) q19
                       (@Transfer.tr_std q3.stage α 0) :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q18) _ q20 :); (Transfer.tr_eq _ _ _ _ _ _ q21 q5 :)
                     have q23 := @Transfer.tr_all ShelfModel.Stage.first (fixed α) (fun i => α) (fun a => a + 0 = a) (fun i a => a + 0 = a) q1 q22
                     exact Transfer.finish _ _ q23 (fun (q24 : ShelfModel.Sample) => q0))); exact add_zero
  nsmul := NSMul.nsmul
  nsmul_zero := by (suffices q0 : ∀ (x : α), 0 • x = 0 from (by
                       set_option backward.isDefEq.respectTransparency false in
                       rename_i qi1
                       have q1 := @Transfer.tr_std ShelfModel.Stage.first (Type u) α
                       have q17 := fun (q2 : Hy α) (q3 : Reidx ShelfModel.Stage.first) (q4 : ShelfModel.Sample → α) (q5 : Rep q3.stage q2 q4) => have q13 := (fun (q6 : ShelfModel.Stage) => have q11 := (fun (q7 : ShelfModel.Sample → α)
                         (q8 : Rep q6 q2 q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q7 (@Transfer.Prog.models_empty q6) q8 :); have q10 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => 0 • ρ.2) _
                         (fixed α) _ q9 (@Transfer.tr_std q6 (Type u) α) :); (Transfer.doneBase q6 _ q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 (Type u) α) q11 :) :); have q14 := (Transfer.Prog.models_push _
                         (fun ρ => α) (fixed α) _ q2 _ q4 (@Transfer.Prog.models_empty q3.stage) q5 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q13) _ q14 :);
                         (Transfer.tr_eq _ _ _ _ _ _ q15 (@Transfer.tr_std q3.stage α 0) :)
                       have q18 := @Transfer.tr_all ShelfModel.Stage.first (fixed α) (fun i => α) (fun x => 0 • x = 0) (fun i x => 0 • x = 0) q1 q17
                       exact Transfer.finish _ _ q18 (fun (q19 : ShelfModel.Sample) => q0))); exact AddMonoid.nsmul_zero
  nsmul_succ := by intro n; (suffices q0 : ∀ (x : α), (n + 1) • x = n • x + x from (by
                                set_option backward.isDefEq.respectTransparency false in
                                rename_i qi1
                                have q1 := @Transfer.tr_std ShelfModel.Stage.first (Type u) α
                                have q41 := fun (q2 : Hy α) (q3 : Reidx ShelfModel.Stage.first) (q4 : ShelfModel.Sample → α) (q5 : Rep q3.stage q2 q4) => have q13 := (fun (q6 : ShelfModel.Stage) => have q11 := (fun
                                  (q7 : ShelfModel.Sample → α) (q8 : Rep q6 q2 q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q7 (@Transfer.Prog.models_empty q6) q8 :); have q10 := (Transfer.Prog.fits _
                                  (fun ρ => α) (fun ρ => (n + 1) • ρ.2) _ (fixed α) _ q9 (@Transfer.tr_std q6 (Type u) α) :); (Transfer.doneBase q6 _ q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 (Type u) α) q11 :) :);
                                  have q14 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q4 (@Transfer.Prog.models_empty q3.stage) q5 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q13) _ q14 :);
                                  have q28 := (fun (q16 : ShelfModel.Stage) => have q26 := (fun (q17 : ShelfModel.Sample → α) (q18 : Rep q16 (n • q2) q17) => have q21 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (n • q2) _ q17
                                  (@Transfer.Prog.models_empty q16) q18 :); have q24 := (fun (q19 : ShelfModel.Sample → α) (q20 : Rep q16 q2 q19) => have q22 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q19 q21 q20 :);
                                  have q23 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 + ρ.2) _ (fixed α) _ q22 (@Transfer.tr_std q16 (Type u) α) :); (Transfer.doneBase q16 _ q23 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                  (@Transfer.tr_std q16 (Type u) α) q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 (Type u) α) q26 :) :); have q36 := (fun (q29 : ShelfModel.Stage) => have q34 := (fun
                                  (q30 : ShelfModel.Sample → α) (q31 : Rep q29 q2 q30) => have q32 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q30 (@Transfer.Prog.models_empty q29) q31 :); have q33 := (Transfer.Prog.fits _
                                  (fun ρ => α) (fun ρ => n • ρ.2) _ (fixed α) _ q32 (@Transfer.tr_std q29 (Type u) α) :); (Transfer.doneBase q29 _ q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q29 (Type u) α) q34 :) :);
                                  have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q36) _ q14 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (n • q2) _ (fun i => n • q4 i)
                                  (@Transfer.Prog.models_empty q3.stage) q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q4 q38 q5 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _
                                  (Transfer.doneClose _ _ q28) _ q39 :); (Transfer.tr_eq _ _ _ _ _ _ q15 q40 :)
                                have q42 := @Transfer.tr_all ShelfModel.Stage.first (fixed α) (fun i => α) (fun x => (n + 1) • x = n • x + x) (fun i x => (n + 1) • x = n • x + x) q1 q41
                                exact Transfer.finish _ _ q42 (fun (q43 : ShelfModel.Sample) => q0))); exact AddMonoid.nsmul_succ n

instance [AddCommMonoid α] : AddCommMonoid (Hy α) where
  add_comm := by (suffices q0 : ∀ (a : α), ∀ (b : α), @Eq α (@HAdd.hAdd α α α (@instHAdd α (@AddSemigroup.toAdd α _)) a b) (@HAdd.hAdd α α α (@instHAdd α (@AddSemigroup.toAdd α _)) b a) from (by
                     set_option backward.isDefEq.respectTransparency false in
                     rename_i qi1
                     have q1 := @Transfer.tr_std ShelfModel.Stage.first (Type u) α
                     have q44 := fun (q2 : Hy α) (q3 : Reidx ShelfModel.Stage.first) (q4 : ShelfModel.Sample → α) (q5 : Rep q3.stage q2 q4) => have q42 := (fun (q6 : Hy α) (q7 : Reidx q3.stage) (q8 : ShelfModel.Sample → α)
                       (q9 : Rep q7.stage q6 q8) => have q22 := (fun (q10 : ShelfModel.Stage) => have q20 := (fun (q11 : ShelfModel.Sample → α) (q12 : Rep q10 q2 q11) => have q15 := (Transfer.Prog.models_push _ (fun ρ => α)
                       (fixed α) _ q2 _ q11 (@Transfer.Prog.models_empty q10) q12 :); have q18 := (fun (q13 : ShelfModel.Sample → α) (q14 : Rep q10 q6 q13) => have q16 := (Transfer.Prog.models_push _ (fun ρ => α)
                       (fixed α) _ q6 _ q13 q15 q14 :); have q17 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 + ρ.2) _ (fixed α) _ q16 (@Transfer.tr_std q10 (Type u) α) :); (Transfer.doneBase q10 _ q17 :) :);
                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 (Type u) α) q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 (Type u) α) q20 :) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => α)
                       (fixed α) _ q2 _ (fun i => q4 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q5 q7) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q6 _ q8 q23 q9 :);
                       have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q22) _ q24 :); have q38 := (fun (q26 : ShelfModel.Stage) => have q36 := (fun (q27 : ShelfModel.Sample → α) (q28 : Rep q26 q6 q27) =>
                       have q31 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q6 _ q27 (@Transfer.Prog.models_empty q26) q28 :); have q34 := (fun (q29 : ShelfModel.Sample → α) (q30 : Rep q26 q2 q29) =>
                       have q32 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q29 q31 q30 :); have q33 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 + ρ.2) _ (fixed α) _ q32 (@Transfer.tr_std q26 (Type u) α) :);
                       (Transfer.doneBase q26 _ q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 (Type u) α) q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 (Type u) α) q36 :) :);
                       have q39 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q6 _ q8 (@Transfer.Prog.models_empty q7.stage) q9 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ (fun i => q4
                       (q7.run i)) q39 (Rep.reidx q5 q7) :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q38) _ q40 :); (Transfer.tr_eq _ _ _ _ _ _ q25 q41 :) :);
                       (@Transfer.tr_all q3.stage (fixed α) (fun i => α) (fun b => q2 + b = b + q2) (fun i b => q4 i + b = b + q4 i) (@Transfer.tr_std q3.stage (Type u) α) q42 :)
                     have q45 := Transfer.tr_all _ _ (fun a => ∀ (b : Hy α), a + b = b + a) (fun i a => ∀ (b : α), a + b = b + a) q1 q44
                     exact Transfer.finish _ _ q45 (fun (q46 : ShelfModel.Sample) => q0))); exact add_comm

instance [AddGroup α] : AddGroup (Hy α) where
  sub := (· - ·)
  zsmul := ZSMul.zsmul
  sub_eq_add_neg := by (suffices q0 : ∀ (a b : α), a - b = a + -b from (by
                           set_option backward.isDefEq.respectTransparency false in
                           rename_i qi1
                           have q1 := @Transfer.tr_std ShelfModel.Stage.first (Type u) α
                           have q53 := fun (q2 : Hy α) (q3 : Reidx ShelfModel.Stage.first) (q4 : ShelfModel.Sample → α) (q5 : Rep q3.stage q2 q4) => have q51 := (fun (q6 : Hy α) (q7 : Reidx q3.stage) (q8 : ShelfModel.Sample → α)
                             (q9 : Rep q7.stage q6 q8) => have q22 := (fun (q10 : ShelfModel.Stage) => have q20 := (fun (q11 : ShelfModel.Sample → α) (q12 : Rep q10 q2 q11) => have q15 := (Transfer.Prog.models_push _ (fun ρ => α)
                             (fixed α) _ q2 _ q11 (@Transfer.Prog.models_empty q10) q12 :); have q18 := (fun (q13 : ShelfModel.Sample → α) (q14 : Rep q10 q6 q13) => have q16 := (Transfer.Prog.models_push _ (fun ρ => α)
                             (fixed α) _ q6 _ q13 q15 q14 :); have q17 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 - ρ.2) _ (fixed α) _ q16 (@Transfer.tr_std q10 (Type u) α) :); (Transfer.doneBase q10 _ q17 :) :);
                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 (Type u) α) q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 (Type u) α) q20 :) :); have q23 := (Transfer.Prog.models_push _ (fun ρ =>
                             α) (fixed α) _ q2 _ (fun i => q4 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q5 q7) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q6 _ q8 q23 q9 :);
                             have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q22) _ q24 :); have q38 := (fun (q26 : ShelfModel.Stage) => have q36 := (fun (q27 : ShelfModel.Sample → α) (q28 : Rep q26 q2 q27) =>
                             have q31 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q27 (@Transfer.Prog.models_empty q26) q28 :); have q34 := (fun (q29 : ShelfModel.Sample → α) (q30 : Rep q26 (-q6) q29) =>
                             have q32 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (-q6) _ q29 q31 q30 :); have q33 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 + ρ.2) _ (fixed α) _ q32 (@Transfer.tr_std q26
                             (Type u) α) :); (Transfer.doneBase q26 _ q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 (Type u) α) q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 (Type u) α) q36 :) :);
                             have q46 := (fun (q39 : ShelfModel.Stage) => have q44 := (fun (q40 : ShelfModel.Sample → α) (q41 : Rep q39 q6 q40) => have q42 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q6 _ q40
                             (@Transfer.Prog.models_empty q39) q41 :); have q43 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => -ρ.2) _ (fixed α) _ q42 (@Transfer.tr_std q39 (Type u) α) :); (Transfer.doneBase q39 _ q43 :) :);
                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q39 (Type u) α) q44 :) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q6 _ q8 (@Transfer.Prog.models_empty q7.stage) q9 :);
                             have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q46) _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (-q6) _ (fun i => -q8 i) q23 q48 :);
                             have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q38) _ q49 :); (Transfer.tr_eq _ _ _ _ _ _ q25 q50 :) :);
                             (@Transfer.tr_all q3.stage (fixed α) (fun i => α) (fun b => q2 - b = q2 + -b) (fun i b => q4 i - b = q4 i + -b) (@Transfer.tr_std q3.stage (Type u) α) q51 :)
                           have q54 := Transfer.tr_all _ _ (fun a => ∀ (b : Hy α), a - b = a + -b) (fun i a => ∀ (b : α), a - b = a + -b) q1 q53
                           exact Transfer.finish _ _ q54 (fun (q55 : ShelfModel.Sample) => q0))); exact sub_eq_add_neg
  zsmul_zero' := by (suffices q0 : ∀ (a : α), @Eq α (@HSMul.hSMul ℤ α α _ 0 a) (@OfNat.ofNat α (nat_lit 0) (@Zero.toOfNat0 α (@AddZero.toZero α _))) from (by
                        set_option backward.isDefEq.respectTransparency false in
                        rename_i qi1
                        have q1 := @Transfer.tr_std ShelfModel.Stage.first (Type u) α
                        have q17 := fun (q2 : Hy α) (q3 : Reidx ShelfModel.Stage.first) (q4 : ShelfModel.Sample → α) (q5 : Rep q3.stage q2 q4) => have q13 := (fun (q6 : ShelfModel.Stage) => have q11 := (fun (q7 : ShelfModel.Sample → α)
                          (q8 : Rep q6 q2 q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q7 (@Transfer.Prog.models_empty q6) q8 :); have q10 := (Transfer.Prog.fits _ (fun ρ => α) (fun
                          (ρ : (_ : PUnit.{1}) × α) => @HSMul.hSMul ℤ α α _ 0 ρ.2) _ (fixed α) _ q9 (@Transfer.tr_std q6 (Type u) α) :); (Transfer.doneBase q6 _ q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6
                          (Type u) α) q11 :) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q4 (@Transfer.Prog.models_empty q3.stage) q5 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _
                          (Transfer.doneClose _ _ q13) _ q14 :); (Transfer.tr_eq _ _ _ _ _ _ q15 (@Transfer.tr_std q3.stage α 0) :)
                        have q18 := @Transfer.tr_all ShelfModel.Stage.first (fixed α) (fun i => α) (fun (a : Hy α) => @Eq (Hy α) (@HSMul.hSMul ℤ (Hy α) (Hy α) _ 0 a) 0) (fun (i : ShelfModel.Sample) => fun (a : α) => @Eq α
                          (@HSMul.hSMul ℤ α α _ 0 a) 0) q1 q17
                        exact Transfer.finish _ _ q18 (fun (q19 : ShelfModel.Sample) => q0))); exact SubNegMonoid.zsmul_zero'
  zsmul_succ' := by intro n; (suffices q0 : ∀ (a : α), HSMul.hSMul (α := ℤ) (Nat.cast (Nat.succ n)) a = HSMul.hSMul (α := ℤ) (Nat.cast n) a + a from (by
                                 set_option backward.isDefEq.respectTransparency false in
                                 rename_i qi1
                                 have q1 := @Transfer.tr_std ShelfModel.Stage.first (Type u) α
                                 have q41 := fun (q2 : Hy α) (q3 : Reidx ShelfModel.Stage.first) (q4 : ShelfModel.Sample → α) (q5 : Rep q3.stage q2 q4) => have q13 := (fun (q6 : ShelfModel.Stage) => have q11 := (fun
                                   (q7 : ShelfModel.Sample → α) (q8 : Rep q6 q2 q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q7 (@Transfer.Prog.models_empty q6) q8 :); have q10 := (Transfer.Prog.fits _
                                   (fun ρ => α) (fun (ρ : (_ : PUnit.{1}) × α) => HSMul.hSMul (α := ℤ) (β := α) (Nat.cast (Nat.succ n)) ρ.2) _ (fixed α) _ q9 (@Transfer.tr_std q6 (Type u) α) :); (Transfer.doneBase q6 _ q10 :) :);
                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 (Type u) α) q11 :) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q4 (@Transfer.Prog.models_empty q3.stage) q5 :);
                                   have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q13) _ q14 :); have q28 := (fun (q16 : ShelfModel.Stage) => have q26 := (fun (q17 : ShelfModel.Sample → α) (q18 : Rep q16 (α := fun
                                   (i : ShelfModel.Sample) => α) (HSMul.hSMul (α := ℤ) (Nat.cast n) q2) q17) => have q21 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (HSMul.hSMul (α := ℤ) (Nat.cast n) q2) _ q17
                                   (@Transfer.Prog.models_empty q16) q18 :); have q24 := (fun (q19 : ShelfModel.Sample → α) (q20 : Rep q16 q2 q19) => have q22 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q19 q21 q20 :);
                                   have q23 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 + ρ.2) _ (fixed α) _ q22 (@Transfer.tr_std q16 (Type u) α) :); (Transfer.doneBase q16 _ q23 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                   (@Transfer.tr_std q16 (Type u) α) q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 (Type u) α) q26 :) :); have q36 := (fun (q29 : ShelfModel.Stage) => have q34 := (fun
                                   (q30 : ShelfModel.Sample → α) (q31 : Rep q29 q2 q30) => have q32 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q30 (@Transfer.Prog.models_empty q29) q31 :);
                                   have q33 := (Transfer.Prog.fits _ (fun ρ => α) (fun (ρ : (_ : PUnit.{1}) × α) => HSMul.hSMul (α := ℤ) (β := α) (Nat.cast n) ρ.2) _ (fixed α) _ q32 (@Transfer.tr_std q29 (Type u) α) :);
                                   (Transfer.doneBase q29 _ q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q29 (Type u) α) q34 :) :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q36) _ q14 :);
                                   have q38 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (HSMul.hSMul (α := ℤ) (Nat.cast n) q2) _ (fun (i : ShelfModel.Sample) => HSMul.hSMul (α := ℤ) (Nat.cast n) (q4 i))
                                   (@Transfer.Prog.models_empty q3.stage) q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q4 q38 q5 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _
                                   (Transfer.doneClose _ _ q28) _ q39 :); (Transfer.tr_eq _ _ _ _ _ _ q15 q40 :)
                                 have q42 := @Transfer.tr_all ShelfModel.Stage.first (fixed α) (fun i => α) (fun (a : Hy α) => HSMul.hSMul (α := ℤ) (Nat.cast (Nat.succ n)) a = HSMul.hSMul (α := ℤ) (Nat.cast n) a + a) (fun
                                   (i : ShelfModel.Sample) (a : α) => HSMul.hSMul (α := ℤ) (Nat.cast (Nat.succ n)) a = HSMul.hSMul (α := ℤ) (Nat.cast n) a + a) q1 q41
                                 exact Transfer.finish _ _ q42 (fun (q43 : ShelfModel.Sample) => q0))); exact SubNegMonoid.zsmul_succ' n
  zsmul_neg' := by intro n; (suffices q0 : ∀ (a : α), Int.negSucc n • a = -HSMul.hSMul (α := ℤ) (Nat.cast (Nat.succ n)) a from (by
                                set_option backward.isDefEq.respectTransparency false in
                                rename_i qi1
                                have q1 := @Transfer.tr_std ShelfModel.Stage.first (Type u) α
                                have q35 := fun (q2 : Hy α) (q3 : Reidx ShelfModel.Stage.first) (q4 : ShelfModel.Sample → α) (q5 : Rep q3.stage q2 q4) => have q13 := (fun (q6 : ShelfModel.Stage) => have q11 := (fun
                                  (q7 : ShelfModel.Sample → α) (q8 : Rep q6 q2 q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q7 (@Transfer.Prog.models_empty q6) q8 :); have q10 := (Transfer.Prog.fits _
                                  (fun ρ => α) (fun ρ => Int.negSucc n • ρ.2) _ (fixed α) _ q9 (@Transfer.tr_std q6 (Type u) α) :); (Transfer.doneBase q6 _ q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6
                                  (Type u) α) q11 :) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q4 (@Transfer.Prog.models_empty q3.stage) q5 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _
                                  (Transfer.doneClose _ _ q13) _ q14 :); have q23 := (fun (q16 : ShelfModel.Stage) => have q21 := (fun (q17 : ShelfModel.Sample → α) (q18 : Rep q16 (α := fun (i : ShelfModel.Sample) => α) (HSMul.hSMul
                                  (α := ℤ) (Nat.cast (Nat.succ n)) q2) q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (HSMul.hSMul (α := ℤ) (Nat.cast (Nat.succ n)) q2) _ q17
                                  (@Transfer.Prog.models_empty q16) q18 :); have q20 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => -ρ.2) _ (fixed α) _ q19 (@Transfer.tr_std q16 (Type u) α) :); (Transfer.doneBase q16 _ q20 :) :);
                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 (Type u) α) q21 :) :); have q31 := (fun (q24 : ShelfModel.Stage) => have q29 := (fun (q25 : ShelfModel.Sample → α) (q26 : Rep q24 q2 q25) =>
                                  have q27 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q25 (@Transfer.Prog.models_empty q24) q26 :); have q28 := (Transfer.Prog.fits _ (fun ρ => α) (fun (ρ : (_ : PUnit.{1}) × α) =>
                                  HSMul.hSMul (α := ℤ) (β := α) (Nat.cast (Nat.succ n)) ρ.2) _ (fixed α) _ q27 (@Transfer.tr_std q24 (Type u) α) :); (Transfer.doneBase q24 _ q28 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                  (@Transfer.tr_std q24 (Type u) α) q29 :) :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q31) _ q14 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _
                                  (HSMul.hSMul (α := ℤ) (Nat.cast (Nat.succ n)) q2) _ (fun (i : ShelfModel.Sample) => HSMul.hSMul (α := ℤ) (Nat.cast (Nat.succ n)) (q4 i)) (@Transfer.Prog.models_empty q3.stage) q32 :);
                                  have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q23) _ q33 :); (Transfer.tr_eq _ _ _ _ _ _ q15 q34 :)
                                have q36 := @Transfer.tr_all ShelfModel.Stage.first (fixed α) (fun i => α) (fun (a : Hy α) => Int.negSucc n • a = -HSMul.hSMul (α := ℤ) (Nat.cast (Nat.succ n)) a) (fun (i : ShelfModel.Sample) (a : α) =>
                                  Int.negSucc n • a = -HSMul.hSMul (α := ℤ) (Nat.cast (Nat.succ n)) a) q1 q35
                                exact Transfer.finish _ _ q36 (fun (q37 : ShelfModel.Sample) => q0))); exact SubNegMonoid.zsmul_neg' n
  neg_add_cancel := by (suffices q0 : ∀ (a : α), @Eq α (-a + a) (@OfNat.ofNat α (nat_lit 0) (@Zero.toOfNat0 α (@AddZero.toZero α _))) from (by
                           set_option backward.isDefEq.respectTransparency false in
                           rename_i qi1
                           have q1 := @Transfer.tr_std ShelfModel.Stage.first (Type u) α
                           have q33 := fun (q2 : Hy α) (q3 : Reidx ShelfModel.Stage.first) (q4 : ShelfModel.Sample → α) (q5 : Rep q3.stage q2 q4) => have q18 := (fun (q6 : ShelfModel.Stage) => have q16 := (fun (q7 : ShelfModel.Sample → α)
                             (q8 : Rep q6 (-q2) q7) => have q11 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (-q2) _ q7 (@Transfer.Prog.models_empty q6) q8 :); have q14 := (fun (q9 : ShelfModel.Sample → α)
                             (q10 : Rep q6 q2 q9) => have q12 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q9 q11 q10 :); have q13 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 + ρ.2) _ (fixed α) _ q12
                             (@Transfer.tr_std q6 (Type u) α) :); (Transfer.doneBase q6 _ q13 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 (Type u) α) q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6
                             (Type u) α) q16 :) :); have q26 := (fun (q19 : ShelfModel.Stage) => have q24 := (fun (q20 : ShelfModel.Sample → α) (q21 : Rep q19 q2 q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => α)
                             (fixed α) _ q2 _ q20 (@Transfer.Prog.models_empty q19) q21 :); have q23 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => -ρ.2) _ (fixed α) _ q22 (@Transfer.tr_std q19 (Type u) α) :);
                             (Transfer.doneBase q19 _ q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19 (Type u) α) q24 :) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q4
                             (@Transfer.Prog.models_empty q3.stage) q5 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q26) _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (-q2) _
                             (fun i => -q4 i) (@Transfer.Prog.models_empty q3.stage) q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q4 q29 q5 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _
                             (Transfer.doneClose _ _ q18) _ q30 :); (Transfer.tr_eq _ _ _ _ _ _ q31 (@Transfer.tr_std q3.stage α 0) :)
                           have q34 := @Transfer.tr_all ShelfModel.Stage.first (fixed α) (fun i => α) (fun a => -a + a = 0) (fun i a => -a + a = 0) q1 q33
                           exact Transfer.finish _ _ q34 (fun (q35 : ShelfModel.Sample) => q0))); exact AddGroup.neg_add_cancel

instance [AddCommGroup α] : AddCommGroup (Hy α) where
  add_comm := by (suffices q0 : ∀ (a : α), ∀ (b : α), @Eq α (@HAdd.hAdd α α α (@instHAdd α (@AddSemigroup.toAdd α _)) a b) (@HAdd.hAdd α α α (@instHAdd α (@AddSemigroup.toAdd α _)) b a) from (by
                     set_option backward.isDefEq.respectTransparency false in
                     rename_i qi1
                     have q1 := @Transfer.tr_std ShelfModel.Stage.first (Type u) α
                     have q44 := fun (q2 : Hy α) (q3 : Reidx ShelfModel.Stage.first) (q4 : ShelfModel.Sample → α) (q5 : Rep q3.stage q2 q4) => have q42 := (fun (q6 : Hy α) (q7 : Reidx q3.stage) (q8 : ShelfModel.Sample → α)
                       (q9 : Rep q7.stage q6 q8) => have q22 := (fun (q10 : ShelfModel.Stage) => have q20 := (fun (q11 : ShelfModel.Sample → α) (q12 : Rep q10 q2 q11) => have q15 := (Transfer.Prog.models_push _ (fun ρ => α)
                       (fixed α) _ q2 _ q11 (@Transfer.Prog.models_empty q10) q12 :); have q18 := (fun (q13 : ShelfModel.Sample → α) (q14 : Rep q10 q6 q13) => have q16 := (Transfer.Prog.models_push _ (fun ρ => α)
                       (fixed α) _ q6 _ q13 q15 q14 :); have q17 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 + ρ.2) _ (fixed α) _ q16 (@Transfer.tr_std q10 (Type u) α) :); (Transfer.doneBase q10 _ q17 :) :);
                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 (Type u) α) q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 (Type u) α) q20 :) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => α)
                       (fixed α) _ q2 _ (fun i => q4 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q5 q7) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q6 _ q8 q23 q9 :);
                       have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q22) _ q24 :); have q38 := (fun (q26 : ShelfModel.Stage) => have q36 := (fun (q27 : ShelfModel.Sample → α) (q28 : Rep q26 q6 q27) =>
                       have q31 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q6 _ q27 (@Transfer.Prog.models_empty q26) q28 :); have q34 := (fun (q29 : ShelfModel.Sample → α) (q30 : Rep q26 q2 q29) =>
                       have q32 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q29 q31 q30 :); have q33 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 + ρ.2) _ (fixed α) _ q32 (@Transfer.tr_std q26 (Type u) α) :);
                       (Transfer.doneBase q26 _ q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 (Type u) α) q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 (Type u) α) q36 :) :);
                       have q39 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q6 _ q8 (@Transfer.Prog.models_empty q7.stage) q9 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ (fun i => q4
                       (q7.run i)) q39 (Rep.reidx q5 q7) :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q38) _ q40 :); (Transfer.tr_eq _ _ _ _ _ _ q25 q41 :) :);
                       (@Transfer.tr_all q3.stage (fixed α) (fun i => α) (fun b => q2 + b = b + q2) (fun i b => q4 i + b = b + q4 i) (@Transfer.tr_std q3.stage (Type u) α) q42 :)
                     have q45 := Transfer.tr_all _ _ (fun a => ∀ (b : Hy α), a + b = b + a) (fun i a => ∀ (b : α), a + b = b + a) q1 q44
                     exact Transfer.finish _ _ q45 (fun (q46 : ShelfModel.Sample) => q0))); exact add_comm

instance [Monoid α] : Monoid (Hy α) where
  mul_assoc := by (suffices q0 : ∀ (a b c : α), a * b * c = a * (b * c) from (by
                      set_option backward.isDefEq.respectTransparency false in
                      rename_i qi1
                      have q1 := @Transfer.tr_std ShelfModel.Stage.first (Type u) α
                      have q81 := fun (q2 : Hy α) (q3 : Reidx ShelfModel.Stage.first) (q4 : ShelfModel.Sample → α) (q5 : Rep q3.stage q2 q4) => have q79 := (fun (q6 : Hy α) (q7 : Reidx q3.stage) (q8 : ShelfModel.Sample → α)
                        (q9 : Rep q7.stage q6 q8) => have q39 := (fun (q27 : ShelfModel.Stage) => have q37 := (fun (q28 : ShelfModel.Sample → α) (q29 : Rep q27 q2 q28) => have q32 := (Transfer.Prog.models_push _ (fun ρ => α)
                        (fixed α) _ q2 _ q28 (@Transfer.Prog.models_empty q27) q29 :); have q35 := (fun (q30 : ShelfModel.Sample → α) (q31 : Rep q27 q6 q30) => have q33 := (Transfer.Prog.models_push _ (fun ρ => α)
                        (fixed α) _ q6 _ q30 q32 q31 :); have q34 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 * ρ.2) _ (fixed α) _ q33 (@Transfer.tr_std q27 (Type u) α) :); (Transfer.doneBase q27 _ q34 :) :);
                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q27 (Type u) α) q35 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q27 (Type u) α) q37 :) :); have q77 := (fun (q10 : Hy α) (q11 : Reidx q7.stage)
                        (q12 : ShelfModel.Sample → α) (q13 : Rep q11.stage q10 q12) => have q26 := (fun (q14 : ShelfModel.Stage) => have q24 := (fun (q15 : ShelfModel.Sample → α) (q16 : Rep q14 (q2 * q6) q15) =>
                        have q19 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (q2 * q6) _ q15 (@Transfer.Prog.models_empty q14) q16 :); have q22 := (fun (q17 : ShelfModel.Sample → α) (q18 : Rep q14 q10 q17) =>
                        have q20 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q10 _ q17 q19 q18 :); have q21 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 * ρ.2) _ (fixed α) _ q20 (@Transfer.tr_std q14 (Type u) α) :);
                        (Transfer.doneBase q14 _ q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 (Type u) α) q22 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 (Type u) α) q24 :) :);
                        have q40 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ (fun i => q4 (q7.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q5 q7) q11) :);
                        have q41 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q6 _ (fun i => q8 (q11.run i)) q40 (Rep.reidx q9 q11) :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q39) _ q41 :);
                        have q43 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (q2 * q6) _ (fun i => q4 (q7.run (q11.run i)) * q8 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) q42 :);
                        have q44 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q10 _ q12 q43 q13 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q26) _ q44 :); have q58 := (fun
                        (q46 : ShelfModel.Stage) => have q56 := (fun (q47 : ShelfModel.Sample → α) (q48 : Rep q46 q2 q47) => have q51 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q47
                        (@Transfer.Prog.models_empty q46) q48 :); have q54 := (fun (q49 : ShelfModel.Sample → α) (q50 : Rep q46 (q6 * q10) q49) => have q52 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _
                        (q6 * q10) _ q49 q51 q50 :); have q53 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 * ρ.2) _ (fixed α) _ q52 (@Transfer.tr_std q46 (Type u) α) :); (Transfer.doneBase q46 _ q53 :) :);
                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q46 (Type u) α) q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q46 (Type u) α) q56 :) :); have q71 := (fun (q59 : ShelfModel.Stage) =>
                        have q69 := (fun (q60 : ShelfModel.Sample → α) (q61 : Rep q59 q6 q60) => have q64 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q6 _ q60 (@Transfer.Prog.models_empty q59) q61 :); have q67 := (fun
                        (q62 : ShelfModel.Sample → α) (q63 : Rep q59 q10 q62) => have q65 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q10 _ q62 q64 q63 :); have q66 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 * ρ.2) _
                        (fixed α) _ q65 (@Transfer.tr_std q59 (Type u) α) :); (Transfer.doneBase q59 _ q66 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q59 (Type u) α) q67 :) :); (Transfer.dischargeFixed _ _ _ _ _
                        (@Transfer.tr_std q59 (Type u) α) q69 :) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q6 _ (fun i => q8 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q9 q11) :);
                        have q73 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q10 _ q12 q72 q13 :); have q74 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q71) _ q73 :); have q75 := (Transfer.Prog.models_push _
                        (fun ρ => α) (fixed α) _ (q6 * q10) _ (fun i => q8 (q11.run i) * q12 i) q40 q74 :); have q76 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q58) _ q75 :); (Transfer.tr_eq _ _ _ _ _ _ q45 q76 :) :);
                        (@Transfer.tr_all q7.stage (fixed α) (fun i => α) (fun c => q2 * q6 * c = q2 * (q6 * c)) (fun i c => q4 (q7.run i) * q8 i * c = q4 (q7.run i) * (q8 i * c)) (@Transfer.tr_std q7.stage (Type u) α) q77 :) :);
                        (Transfer.tr_all _ _ (fun b => ∀ (c : Hy α), q2 * b * c = q2 * (b * c)) (fun i b => ∀ (c : α), q4 i * b * c = q4 i * (b * c)) (@Transfer.tr_std q3.stage (Type u) α) q79 :)
                      have q82 := Transfer.tr_all _ _ (fun a => ∀ (b c : Hy α), a * b * c = a * (b * c)) (fun i a => ∀ (b c : α), a * b * c = a * (b * c)) q1 q81
                      exact Transfer.finish _ _ q82 (fun (q83 : ShelfModel.Sample) => q0))); exact mul_assoc
  one_mul := by (suffices q0 : ∀ (a : α), 1 * a = a from (by
                    set_option backward.isDefEq.respectTransparency false in
                    rename_i qi1
                    have q1 := @Transfer.tr_std ShelfModel.Stage.first (Type u) α
                    have q20 := fun (q2 : Hy α) (q3 : Reidx ShelfModel.Stage.first) (q4 : ShelfModel.Sample → α) (q5 : Rep q3.stage q2 q4) => have q18 := (fun (q6 : ShelfModel.Stage) => have q16 := (fun (q7 : ShelfModel.Sample → α)
                      (q8 : @Rep q6 (fixed α) (fun i => α) 1 q7) => have q11 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ 1 _ q7 (@Transfer.Prog.models_empty q6) q8 :); have q14 := (fun (q9 : ShelfModel.Sample → α)
                      (q10 : Rep q6 q2 q9) => have q12 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q9 q11 q10 :); have q13 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 * ρ.2) _ (fixed α) _ q12 (@Transfer.tr_std q6
                      (Type u) α) :); (Transfer.doneBase q6 _ q13 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 (Type u) α) q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 (Type u) α) q16 :) :);
                      have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q18) _ (@Transfer.Prog.models_push _ _ _ _ _ q2 _ q4 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _)
                      (@Transfer.tr_std _ α _)) q5) :); (Transfer.tr_eq _ _ _ _ _ _ q19 q5 :)
                    have q21 := @Transfer.tr_all ShelfModel.Stage.first (fixed α) (fun i => α) (fun a => 1 * a = a) (fun i a => 1 * a = a) q1 q20
                    exact Transfer.finish _ _ q21 (fun (q22 : ShelfModel.Sample) => q0))); exact one_mul
  mul_one := by (suffices q0 : ∀ (a : α), a * 1 = a from (by
                    set_option backward.isDefEq.respectTransparency false in
                    rename_i qi1
                    have q1 := @Transfer.tr_std ShelfModel.Stage.first (Type u) α
                    have q22 := fun (q2 : Hy α) (q3 : Reidx ShelfModel.Stage.first) (q4 : ShelfModel.Sample → α) (q5 : Rep q3.stage q2 q4) => have q18 := (fun (q6 : ShelfModel.Stage) => have q16 := (fun (q7 : ShelfModel.Sample → α)
                      (q8 : Rep q6 q2 q7) => have q11 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q7 (@Transfer.Prog.models_empty q6) q8 :); have q14 := (fun (q9 : ShelfModel.Sample → α) (q10 : @Rep q6 (fixed α) (fun i =>
                      α) 1 q9) => have q12 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ 1 _ q9 q11 q10 :); have q13 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 * ρ.2) _ (fixed α) _ q12 (@Transfer.tr_std q6
                      (Type u) α) :); (Transfer.doneBase q6 _ q13 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 (Type u) α) q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 (Type u) α) q16 :) :);
                      have q19 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q4 (@Transfer.Prog.models_empty q3.stage) q5 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ 1 _ (fun i => 1) q19
                      (@Transfer.tr_std q3.stage α 1) :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q18) _ q20 :); (Transfer.tr_eq _ _ _ _ _ _ q21 q5 :)
                    have q23 := @Transfer.tr_all ShelfModel.Stage.first (fixed α) (fun i => α) (fun a => a * 1 = a) (fun i a => a * 1 = a) q1 q22
                    exact Transfer.finish _ _ q23 (fun (q24 : ShelfModel.Sample) => q0))); exact mul_one
  npow := NPow.npow
  npow_zero := by (suffices q0 : ∀ (x : α), x ^ 0 = 1 from (by
                      set_option backward.isDefEq.respectTransparency false in
                      rename_i qi1
                      have q1 := @Transfer.tr_std ShelfModel.Stage.first (Type u) α
                      have q17 := fun (q2 : Hy α) (q3 : Reidx ShelfModel.Stage.first) (q4 : ShelfModel.Sample → α) (q5 : Rep q3.stage q2 q4) => have q13 := (fun (q6 : ShelfModel.Stage) => have q11 := (fun (q7 : ShelfModel.Sample → α)
                        (q8 : Rep q6 q2 q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q7 (@Transfer.Prog.models_empty q6) q8 :); have q10 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.2 ^ 0) _
                        (fixed α) _ q9 (@Transfer.tr_std q6 (Type u) α) :); (Transfer.doneBase q6 _ q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 (Type u) α) q11 :) :); have q14 := (Transfer.Prog.models_push _ (fun ρ =>
                        α) (fixed α) _ q2 _ q4 (@Transfer.Prog.models_empty q3.stage) q5 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q13) _ q14 :);
                        (Transfer.tr_eq _ _ _ _ _ _ q15 (@Transfer.tr_std q3.stage α 1) :)
                      have q18 := @Transfer.tr_all ShelfModel.Stage.first (fixed α) (fun i => α) (fun x => x ^ 0 = 1) (fun i x => x ^ 0 = 1) q1 q17
                      exact Transfer.finish _ _ q18 (fun (q19 : ShelfModel.Sample) => q0))); exact Monoid.npow_zero
  npow_succ := by intro n; (suffices q0 : ∀ (x : α), x ^ (n + 1) = x ^ n * x from (by
                               set_option backward.isDefEq.respectTransparency false in
                               rename_i qi1
                               have q1 := @Transfer.tr_std ShelfModel.Stage.first (Type u) α
                               have q41 := fun (q2 : Hy α) (q3 : Reidx ShelfModel.Stage.first) (q4 : ShelfModel.Sample → α) (q5 : Rep q3.stage q2 q4) => have q13 := (fun (q6 : ShelfModel.Stage) => have q11 := (fun
                                 (q7 : ShelfModel.Sample → α) (q8 : Rep q6 q2 q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q7 (@Transfer.Prog.models_empty q6) q8 :); have q10 := (Transfer.Prog.fits _
                                 (fun ρ => α) (fun ρ => ρ.2 ^ (n + 1)) _ (fixed α) _ q9 (@Transfer.tr_std q6 (Type u) α) :); (Transfer.doneBase q6 _ q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 (Type u) α) q11 :) :);
                                 have q14 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q4 (@Transfer.Prog.models_empty q3.stage) q5 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q13) _ q14 :);
                                 have q28 := (fun (q16 : ShelfModel.Stage) => have q26 := (fun (q17 : ShelfModel.Sample → α) (q18 : Rep q16 (q2 ^ n) q17) => have q21 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (q2 ^ n) _ q17
                                 (@Transfer.Prog.models_empty q16) q18 :); have q24 := (fun (q19 : ShelfModel.Sample → α) (q20 : Rep q16 q2 q19) => have q22 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q19 q21 q20 :);
                                 have q23 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 * ρ.2) _ (fixed α) _ q22 (@Transfer.tr_std q16 (Type u) α) :); (Transfer.doneBase q16 _ q23 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                 (@Transfer.tr_std q16 (Type u) α) q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 (Type u) α) q26 :) :); have q36 := (fun (q29 : ShelfModel.Stage) => have q34 := (fun
                                 (q30 : ShelfModel.Sample → α) (q31 : Rep q29 q2 q30) => have q32 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q30 (@Transfer.Prog.models_empty q29) q31 :); have q33 := (Transfer.Prog.fits _
                                 (fun ρ => α) (fun ρ => ρ.2 ^ n) _ (fixed α) _ q32 (@Transfer.tr_std q29 (Type u) α) :); (Transfer.doneBase q29 _ q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q29 (Type u) α) q34 :) :);
                                 have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q36) _ q14 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (q2 ^ n) _ (fun i => q4 i ^ n)
                                 (@Transfer.Prog.models_empty q3.stage) q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q4 q38 q5 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _
                                 (Transfer.doneClose _ _ q28) _ q39 :); (Transfer.tr_eq _ _ _ _ _ _ q15 q40 :)
                               have q42 := @Transfer.tr_all ShelfModel.Stage.first (fixed α) (fun i => α) (fun x => x ^ (n + 1) = x ^ n * x) (fun i x => x ^ (n + 1) = x ^ n * x) q1 q41
                               exact Transfer.finish _ _ q42 (fun (q43 : ShelfModel.Sample) => q0))); exact Monoid.npow_succ n

instance [CommMonoid α] : CommMonoid (Hy α) where
  mul_comm := by (suffices q0 : ∀ (a b : α), a * b = b * a from (by
                     set_option backward.isDefEq.respectTransparency false in
                     rename_i qi1
                     have q1 := @Transfer.tr_std ShelfModel.Stage.first (Type u) α
                     have q44 := fun (q2 : Hy α) (q3 : Reidx ShelfModel.Stage.first) (q4 : ShelfModel.Sample → α) (q5 : Rep q3.stage q2 q4) => have q42 := (fun (q6 : Hy α) (q7 : Reidx q3.stage) (q8 : ShelfModel.Sample → α)
                       (q9 : Rep q7.stage q6 q8) => have q22 := (fun (q10 : ShelfModel.Stage) => have q20 := (fun (q11 : ShelfModel.Sample → α) (q12 : Rep q10 q2 q11) => have q15 := (Transfer.Prog.models_push _ (fun ρ => α)
                       (fixed α) _ q2 _ q11 (@Transfer.Prog.models_empty q10) q12 :); have q18 := (fun (q13 : ShelfModel.Sample → α) (q14 : Rep q10 q6 q13) => have q16 := (Transfer.Prog.models_push _ (fun ρ => α)
                       (fixed α) _ q6 _ q13 q15 q14 :); have q17 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 * ρ.2) _ (fixed α) _ q16 (@Transfer.tr_std q10 (Type u) α) :); (Transfer.doneBase q10 _ q17 :) :);
                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 (Type u) α) q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 (Type u) α) q20 :) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => α)
                       (fixed α) _ q2 _ (fun i => q4 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q5 q7) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q6 _ q8 q23 q9 :);
                       have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q22) _ q24 :); have q38 := (fun (q26 : ShelfModel.Stage) => have q36 := (fun (q27 : ShelfModel.Sample → α) (q28 : Rep q26 q6 q27) =>
                       have q31 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q6 _ q27 (@Transfer.Prog.models_empty q26) q28 :); have q34 := (fun (q29 : ShelfModel.Sample → α) (q30 : Rep q26 q2 q29) =>
                       have q32 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q29 q31 q30 :); have q33 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 * ρ.2) _ (fixed α) _ q32 (@Transfer.tr_std q26 (Type u) α) :);
                       (Transfer.doneBase q26 _ q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 (Type u) α) q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 (Type u) α) q36 :) :);
                       have q39 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q6 _ q8 (@Transfer.Prog.models_empty q7.stage) q9 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ (fun i => q4
                       (q7.run i)) q39 (Rep.reidx q5 q7) :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q38) _ q40 :); (Transfer.tr_eq _ _ _ _ _ _ q25 q41 :) :);
                       (@Transfer.tr_all q3.stage (fixed α) (fun i => α) (fun b => q2 * b = b * q2) (fun i b => q4 i * b = b * q4 i) (@Transfer.tr_std q3.stage (Type u) α) q42 :)
                     have q45 := Transfer.tr_all _ _ (fun a => ∀ (b : Hy α), a * b = b * a) (fun i a => ∀ (b : α), a * b = b * a) q1 q44
                     exact Transfer.finish _ _ q45 (fun (q46 : ShelfModel.Sample) => q0))); exact mul_comm

instance [AddMonoidWithOne α] : AddMonoidWithOne (Hy α) where
  natCast := Nat.cast
  natCast_zero := by (suffices q0 : @Eq α (Nat.cast 0) 0 from (by
                         set_option backward.isDefEq.respectTransparency false in
                         rename_i qi1
                         have q1 := @Transfer.tr_std ShelfModel.Stage.first α (Nat.cast 0)
                         have q2 := Transfer.tr_eq _ _ _ _ _ _ q1 (@Transfer.tr_std ShelfModel.Stage.first α 0)
                         exact Transfer.finish _ _ q2 (fun (q3 : ShelfModel.Sample) => q0))); exact AddMonoidWithOne.natCast_zero
  natCast_succ := by intro n; (suffices q0 : @Eq α (Nat.cast (n + 1)) (Nat.cast n + 1) from (by
                                  set_option backward.isDefEq.respectTransparency false in
                                  rename_i qi1
                                  have q1 := @Transfer.tr_std ShelfModel.Stage.first α (Nat.cast (n + 1))
                                  have q14 := fun (q2 : ShelfModel.Stage) => have q12 := (fun (q3 : ShelfModel.Sample → α) (q4 : Rep q2 (I := fixed α) (α := fun (i : ShelfModel.Sample) => α) (Nat.cast n) q3) =>
                                    have q7 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (Nat.cast n) _ q3 (@Transfer.Prog.models_empty q2) q4 :); have q10 := (fun (q5 : ShelfModel.Sample → α) (q6 : @Rep q2 (fixed α) (fun i =>
                                    α) 1 q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ 1 _ q5 q7 q6 :); have q9 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 + ρ.2) _ (fixed α) _ q8 (@Transfer.tr_std q2
                                    (Type u) α) :); (Transfer.doneBase q2 _ q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q2 (Type u) α) q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q2 (Type u) α) q12 :)
                                  have q15 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                  have q16 := @Transfer.tr_std ShelfModel.Stage.first α (Nat.cast n)
                                  have q17 := Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (Nat.cast n) _ (fun i => Nat.cast n) q15 q16
                                  have q18 := Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ 1 _ (fun i => 1) q17 (@Transfer.tr_std ShelfModel.Stage.first α 1)
                                  have q19 := Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q14) _ q18
                                  exact Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q1 q19) (fun (q20 : ShelfModel.Sample) => q0))); exact AddMonoidWithOne.natCast_succ n

instance [AddGroupWithOne α] : AddGroupWithOne (Hy α) where
  intCast := Int.cast
  intCast_ofNat := by intro n; (suffices q0 : Eq.{u + 1} (α := α) (Int.cast (Nat.cast n)) (Nat.cast n) from (by
                                   set_option backward.isDefEq.respectTransparency false in
                                   rename_i qi1
                                   have q1 := @Transfer.tr_std ShelfModel.Stage.first α (Int.cast (Nat.cast n))
                                   have q2 := @Transfer.tr_std ShelfModel.Stage.first α (Nat.cast n)
                                   exact Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q1 q2) (fun (q3 : ShelfModel.Sample) => q0))); exact AddGroupWithOne.intCast_ofNat n
  intCast_negSucc := by intro n; (suffices q0 : Eq.{u + 1} (α := α) (Int.cast (Int.negSucc n)) (-Nat.cast (n + OfNat.ofNat (nat_lit 1))) from (by
                                     set_option backward.isDefEq.respectTransparency false in
                                     rename_i qi1
                                     have q1 := @Transfer.tr_std ShelfModel.Stage.first α (Int.cast (Int.negSucc n))
                                     have q9 := fun (q2 : ShelfModel.Stage) => have q7 := (fun (q3 : ShelfModel.Sample → α) (q4 : Rep q2 (I := fixed α) (α := fun (i : ShelfModel.Sample) => α) (Nat.cast (n + OfNat.ofNat (nat_lit 1))) q3) =>
                                       have q5 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (Nat.cast (n + 1)) _ q3 (@Transfer.Prog.models_empty q2) q4 :); have q6 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => -ρ.2) _
                                       (fixed α) _ q5 (@Transfer.tr_std q2 (Type u) α) :); (Transfer.doneBase q2 _ q6 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q2 (Type u) α) q7 :)
                                     have q10 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                     have q11 := @Transfer.tr_std ShelfModel.Stage.first α (Nat.cast (n + 1))
                                     have q12 := Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (Nat.cast (n + 1)) _ (fun i => Nat.cast (n + 1)) q10 q11
                                     have q13 := Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q9) _ q12
                                     exact Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q1 q13) (fun (q14 : ShelfModel.Sample) => q0))); exact AddGroupWithOne.intCast_negSucc n

instance [MonoidWithZero α] : MonoidWithZero (Hy α) where
  zero_mul := by (suffices q0 : ∀ (a : α), @Eq α (@HMul.hMul α α α (@instHMul α (@MulOne.toMul α (@MulOneClass.toMulOne α (@Monoid.toMulOneClass α _)))) 0 a) 0 from (by
                     set_option backward.isDefEq.respectTransparency false in
                     rename_i qi1
                     have q1 := @Transfer.tr_std ShelfModel.Stage.first (Type u) α
                     have q21 := fun (q2 : Hy α) (q3 : Reidx ShelfModel.Stage.first) (q4 : ShelfModel.Sample → α) (q5 : Rep q3.stage q2 q4) => have q18 := (fun (q6 : ShelfModel.Stage) => have q16 := (fun (q7 : ShelfModel.Sample → α)
                       (q8 : @Rep q6 (fixed α) (fun i => α) 0 q7) => have q11 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ 0 _ q7 (@Transfer.Prog.models_empty q6) q8 :); have q14 := (fun (q9 : ShelfModel.Sample → α)
                       (q10 : Rep q6 q2 q9) => have q12 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q9 q11 q10 :); have q13 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 * ρ.2) _ (fixed α) _ q12
                       (@Transfer.tr_std q6 (Type u) α) :); (Transfer.doneBase q6 _ q13 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 (Type u) α) q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6
                       (Type u) α) q16 :) :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q18) _ (@Transfer.Prog.models_push _ _ _ _ _ q2 _ q4 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                       (@Transfer.Prog.models_empty _) (@Transfer.tr_std _ α _)) q5) :); (Transfer.tr_eq _ _ _ _ _ _ q19 (@Transfer.tr_std q3.stage α 0) :)
                     have q22 := @Transfer.tr_all ShelfModel.Stage.first (fixed α) (fun i => α) (fun a => 0 * a = 0) (fun i a => 0 * a = 0) q1 q21
                     exact Transfer.finish _ _ q22 (fun (q23 : ShelfModel.Sample) => q0))); exact zero_mul
  mul_zero := by (suffices q0 : ∀ (a : α), @Eq α (@HMul.hMul α α α (@instHMul α (@MulOne.toMul α (@MulOneClass.toMulOne α (@Monoid.toMulOneClass α _)))) a 0) 0 from (by
                     set_option backward.isDefEq.respectTransparency false in
                     rename_i qi1
                     have q1 := @Transfer.tr_std ShelfModel.Stage.first (Type u) α
                     have q23 := fun (q2 : Hy α) (q3 : Reidx ShelfModel.Stage.first) (q4 : ShelfModel.Sample → α) (q5 : Rep q3.stage q2 q4) => have q18 := (fun (q6 : ShelfModel.Stage) => have q16 := (fun (q7 : ShelfModel.Sample → α)
                       (q8 : Rep q6 q2 q7) => have q11 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q7 (@Transfer.Prog.models_empty q6) q8 :); have q14 := (fun (q9 : ShelfModel.Sample → α) (q10 : @Rep q6 (fixed α) (fun i =>
                       α) 0 q9) => have q12 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ 0 _ q9 q11 q10 :); have q13 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 * ρ.2) _ (fixed α) _ q12 (@Transfer.tr_std q6
                       (Type u) α) :); (Transfer.doneBase q6 _ q13 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 (Type u) α) q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 (Type u) α) q16 :) :);
                       have q19 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q4 (@Transfer.Prog.models_empty q3.stage) q5 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ 0 _ (fun i => 0) q19
                       (@Transfer.tr_std q3.stage α 0) :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q18) _ q20 :); (Transfer.tr_eq _ _ _ _ _ _ q21 (@Transfer.tr_std q3.stage α 0) :)
                     have q24 := @Transfer.tr_all ShelfModel.Stage.first (fixed α) (fun i => α) (fun a => a * 0 = 0) (fun i a => a * 0 = 0) q1 q23
                     exact Transfer.finish _ _ q24 (fun (q25 : ShelfModel.Sample) => q0))); exact mul_zero

instance [CommMonoidWithZero α] : CommMonoidWithZero (Hy α) where
  mul_comm := by (suffices q0 : ∀ (a : α), ∀ (b : α), @Eq α (@HMul.hMul α α α (@instHMul α (@MulOne.toMul α (@MulOneClass.toMulOne α (@Monoid.toMulOneClass α _)))) a b) (@HMul.hMul α α α (@instHMul α (@MulOne.toMul α
                    (@MulOneClass.toMulOne α (@Monoid.toMulOneClass α _)))) b a) from (by
                     set_option backward.isDefEq.respectTransparency false in
                     rename_i qi1
                     have q1 := @Transfer.tr_std ShelfModel.Stage.first (Type u) α
                     have q44 := fun (q2 : Hy α) (q3 : Reidx ShelfModel.Stage.first) (q4 : ShelfModel.Sample → α) (q5 : Rep q3.stage q2 q4) => have q42 := (fun (q6 : Hy α) (q7 : Reidx q3.stage) (q8 : ShelfModel.Sample → α)
                       (q9 : Rep q7.stage q6 q8) => have q22 := (fun (q10 : ShelfModel.Stage) => have q20 := (fun (q11 : ShelfModel.Sample → α) (q12 : Rep q10 q2 q11) => have q15 := (Transfer.Prog.models_push _ (fun ρ => α)
                       (fixed α) _ q2 _ q11 (@Transfer.Prog.models_empty q10) q12 :); have q18 := (fun (q13 : ShelfModel.Sample → α) (q14 : Rep q10 q6 q13) => have q16 := (Transfer.Prog.models_push _ (fun ρ => α)
                       (fixed α) _ q6 _ q13 q15 q14 :); have q17 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 * ρ.2) _ (fixed α) _ q16 (@Transfer.tr_std q10 (Type u) α) :); (Transfer.doneBase q10 _ q17 :) :);
                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 (Type u) α) q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 (Type u) α) q20 :) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => α)
                       (fixed α) _ q2 _ (fun i => q4 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q5 q7) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q6 _ q8 q23 q9 :);
                       have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q22) _ q24 :); have q38 := (fun (q26 : ShelfModel.Stage) => have q36 := (fun (q27 : ShelfModel.Sample → α) (q28 : Rep q26 q6 q27) =>
                       have q31 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q6 _ q27 (@Transfer.Prog.models_empty q26) q28 :); have q34 := (fun (q29 : ShelfModel.Sample → α) (q30 : Rep q26 q2 q29) =>
                       have q32 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q29 q31 q30 :); have q33 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 * ρ.2) _ (fixed α) _ q32 (@Transfer.tr_std q26 (Type u) α) :);
                       (Transfer.doneBase q26 _ q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 (Type u) α) q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 (Type u) α) q36 :) :);
                       have q39 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q6 _ q8 (@Transfer.Prog.models_empty q7.stage) q9 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ (fun i => q4
                       (q7.run i)) q39 (Rep.reidx q5 q7) :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q38) _ q40 :); (Transfer.tr_eq _ _ _ _ _ _ q25 q41 :) :);
                       (@Transfer.tr_all q3.stage (fixed α) (fun i => α) (fun b => q2 * b = b * q2) (fun i b => q4 i * b = b * q4 i) (@Transfer.tr_std q3.stage (Type u) α) q42 :)
                     have q45 := Transfer.tr_all _ _ (fun a => ∀ (b : Hy α), a * b = b * a) (fun i a => ∀ (b : α), a * b = b * a) q1 q44
                     exact Transfer.finish _ _ q45 (fun (q46 : ShelfModel.Sample) => q0))); exact mul_comm

instance [Semiring α] : Semiring (Hy α) where
  left_distrib := by (suffices q0 : ∀ (a : α), ∀ (b : α), ∀ (c : α), @Eq α (@HMul.hMul α α α (@instHMul α (@MulOne.toMul α (@MulOneClass.toMulOne α (@Monoid.toMulOneClass α (@MonoidWithZero.toMonoid α _))))) a (@HAdd.hAdd α α α (@instHAdd α
                        (@AddSemigroup.toAdd α (@AddMonoid.toAddSemigroup α (@AddCommMonoid.toAddMonoid α _)))) b c)) (@HAdd.hAdd α α α (@instHAdd α (@AddSemigroup.toAdd α (@AddMonoid.toAddSemigroup α (@AddCommMonoid.toAddMonoid α _))))
                        (@HMul.hMul α α α (@instHMul α (@MulOne.toMul α (@MulOneClass.toMulOne α (@Monoid.toMulOneClass α (@MonoidWithZero.toMonoid α _))))) a b) (@HMul.hMul α α α (@instHMul α (@MulOne.toMul α (@MulOneClass.toMulOne α
                        (@Monoid.toMulOneClass α (@MonoidWithZero.toMonoid α _))))) a c)) from (by
                         set_option backward.isDefEq.respectTransparency false in
                         rename_i qi1
                         have q1 := @Transfer.tr_std ShelfModel.Stage.first (Type u) α
                         have q94 := fun (q2 : Hy α) (q3 : Reidx ShelfModel.Stage.first) (q4 : ShelfModel.Sample → α) (q5 : Rep q3.stage q2 q4) => have q92 := (fun (q6 : Hy α) (q7 : Reidx q3.stage) (q8 : ShelfModel.Sample → α)
                           (q9 : Rep q7.stage q6 q8) => have q71 := (fun (q59 : ShelfModel.Stage) => have q69 := (fun (q60 : ShelfModel.Sample → α) (q61 : Rep q59 q2 q60) => have q64 := (Transfer.Prog.models_push _ (fun ρ => α)
                           (fixed α) _ q2 _ q60 (@Transfer.Prog.models_empty q59) q61 :); have q67 := (fun (q62 : ShelfModel.Sample → α) (q63 : Rep q59 q6 q62) => have q65 := (Transfer.Prog.models_push _ (fun ρ => α)
                           (fixed α) _ q6 _ q62 q64 q63 :); have q66 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 * ρ.2) _ (fixed α) _ q65 (@Transfer.tr_std q59 (Type u) α) :); (Transfer.doneBase q59 _ q66 :) :);
                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q59 (Type u) α) q67 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q59 (Type u) α) q69 :) :); have q90 := (fun (q10 : Hy α) (q11 : Reidx q7.stage)
                           (q12 : ShelfModel.Sample → α) (q13 : Rep q11.stage q10 q12) => have q26 := (fun (q14 : ShelfModel.Stage) => have q24 := (fun (q15 : ShelfModel.Sample → α) (q16 : Rep q14 q2 q15) =>
                           have q19 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q15 (@Transfer.Prog.models_empty q14) q16 :); have q22 := (fun (q17 : ShelfModel.Sample → α) (q18 : Rep q14 (q6 + q10) q17) =>
                           have q20 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (q6 + q10) _ q17 q19 q18 :); have q21 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 * ρ.2) _ (fixed α) _ q20 (@Transfer.tr_std q14
                           (Type u) α) :); (Transfer.doneBase q14 _ q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 (Type u) α) q22 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 (Type u) α) q24 :) :);
                           have q27 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ (fun i => q4 (q7.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q5 q7) q11) :); have q40 := (fun
                           (q28 : ShelfModel.Stage) => have q38 := (fun (q29 : ShelfModel.Sample → α) (q30 : Rep q28 q6 q29) => have q33 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q6 _ q29
                           (@Transfer.Prog.models_empty q28) q30 :); have q36 := (fun (q31 : ShelfModel.Sample → α) (q32 : Rep q28 q10 q31) => have q34 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q10 _ q31 q33 q32 :);
                           have q35 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 + ρ.2) _ (fixed α) _ q34 (@Transfer.tr_std q28 (Type u) α) :); (Transfer.doneBase q28 _ q35 :) :); (Transfer.dischargeFixed _ _ _ _ _
                           (@Transfer.tr_std q28 (Type u) α) q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28 (Type u) α) q38 :) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q6 _ (fun i => q8
                           (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q9 q11) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q10 _ q12 q41 q13 :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _
                           (Transfer.doneClose _ _ q40) _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (q6 + q10) _ (fun i => q8 (q11.run i) + q12 i) q27 q43 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _
                           (Transfer.doneClose _ _ q26) _ q44 :); have q58 := (fun (q46 : ShelfModel.Stage) => have q56 := (fun (q47 : ShelfModel.Sample → α) (q48 : Rep q46 (q2 * q6) q47) => have q51 := (Transfer.Prog.models_push _
                           (fun ρ => α) (fixed α) _ (q2 * q6) _ q47 (@Transfer.Prog.models_empty q46) q48 :); have q54 := (fun (q49 : ShelfModel.Sample → α) (q50 : Rep q46 (q2 * q10) q49) => have q52 := (Transfer.Prog.models_push _
                           (fun ρ => α) (fixed α) _ (q2 * q10) _ q49 q51 q50 :); have q53 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 + ρ.2) _ (fixed α) _ q52 (@Transfer.tr_std q46 (Type u) α) :);
                           (Transfer.doneBase q46 _ q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q46 (Type u) α) q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q46 (Type u) α) q56 :) :);
                           have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q71) _ (@Transfer.Prog.models_push _ _ _ _ _ q6 _ _ q27 (Rep.reidx q9 q11)) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => α)
                           (fixed α) _ (q2 * q6) _ (fun i => q4 (q7.run (q11.run i)) * q8 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) q72 :); have q86 := (fun (q74 : ShelfModel.Stage) => have q84 := (fun
                           (q75 : ShelfModel.Sample → α) (q76 : Rep q74 q2 q75) => have q79 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q75 (@Transfer.Prog.models_empty q74) q76 :); have q82 := (fun
                           (q77 : ShelfModel.Sample → α) (q78 : Rep q74 q10 q77) => have q80 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q10 _ q77 q79 q78 :); have q81 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ =>
                           ρ.1.2 * ρ.2) _ (fixed α) _ q80 (@Transfer.tr_std q74 (Type u) α) :); (Transfer.doneBase q74 _ q81 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q74 (Type u) α) q82 :) :);
                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q74 (Type u) α) q84 :) :); have q87 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q86) _
                           (@Transfer.Prog.models_push _ _ _ _ _ q10 _ q12 q27 q13) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (q2 * q10) _ (fun i => q4 (q7.run (q11.run i)) * q12 i) q73 q87 :);
                           have q89 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q58) _ q88 :); (Transfer.tr_eq _ _ _ _ _ _ q45 q89 :) :); (@Transfer.tr_all q7.stage (fixed α) (fun i => α) (fun c =>
                           q2 * (q6 + c) = q2 * q6 + q2 * c) (fun i c => q4 (q7.run i) * (q8 i + c) = q4 (q7.run i) * q8 i + q4 (q7.run i) * c) (@Transfer.tr_std q7.stage (Type u) α) q90 :) :);
                           (Transfer.tr_all _ _ (fun b => ∀ (c : Hy α), q2 * (b + c) = q2 * b + q2 * c) (fun i b => ∀ (c : α), q4 i * (b + c) = q4 i * b + q4 i * c) (@Transfer.tr_std q3.stage (Type u) α) q92 :)
                         have q95 := Transfer.tr_all _ _ (fun a => ∀ (b c : Hy α), a * (b + c) = a * b + a * c) (fun i a => ∀ (b c : α), a * (b + c) = a * b + a * c) q1 q94
                         exact Transfer.finish _ _ q95 (fun (q96 : ShelfModel.Sample) => q0))); exact Distrib.left_distrib
  right_distrib := by (suffices q0 : ∀ (a : α), ∀ (b : α), ∀ (c : α), @Eq α (@HMul.hMul α α α (@instHMul α (@MulOne.toMul α (@MulOneClass.toMulOne α (@Monoid.toMulOneClass α (@MonoidWithZero.toMonoid α _))))) (@HAdd.hAdd α α α (@instHAdd α
                         (@AddSemigroup.toAdd α (@AddMonoid.toAddSemigroup α (@AddCommMonoid.toAddMonoid α _)))) a b) c) (@HAdd.hAdd α α α (@instHAdd α (@AddSemigroup.toAdd α (@AddMonoid.toAddSemigroup α (@AddCommMonoid.toAddMonoid α _))))
                         (@HMul.hMul α α α (@instHMul α (@MulOne.toMul α (@MulOneClass.toMulOne α (@Monoid.toMulOneClass α (@MonoidWithZero.toMonoid α _))))) a c) (@HMul.hMul α α α (@instHMul α (@MulOne.toMul α (@MulOneClass.toMulOne α
                         (@Monoid.toMulOneClass α (@MonoidWithZero.toMonoid α _))))) b c)) from (by
                          set_option backward.isDefEq.respectTransparency false in
                          rename_i qi1
                          have q1 := @Transfer.tr_std ShelfModel.Stage.first (Type u) α
                          have q96 := fun (q2 : Hy α) (q3 : Reidx ShelfModel.Stage.first) (q4 : ShelfModel.Sample → α) (q5 : Rep q3.stage q2 q4) => have q94 := (fun (q6 : Hy α) (q7 : Reidx q3.stage) (q8 : ShelfModel.Sample → α)
                            (q9 : Rep q7.stage q6 q8) => have q39 := (fun (q27 : ShelfModel.Stage) => have q37 := (fun (q28 : ShelfModel.Sample → α) (q29 : Rep q27 q2 q28) => have q32 := (Transfer.Prog.models_push _ (fun ρ => α)
                            (fixed α) _ q2 _ q28 (@Transfer.Prog.models_empty q27) q29 :); have q35 := (fun (q30 : ShelfModel.Sample → α) (q31 : Rep q27 q6 q30) => have q33 := (Transfer.Prog.models_push _ (fun ρ => α)
                            (fixed α) _ q6 _ q30 q32 q31 :); have q34 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 + ρ.2) _ (fixed α) _ q33 (@Transfer.tr_std q27 (Type u) α) :); (Transfer.doneBase q27 _ q34 :) :);
                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q27 (Type u) α) q35 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q27 (Type u) α) q37 :) :); have q92 := (fun (q10 : Hy α) (q11 : Reidx q7.stage)
                            (q12 : ShelfModel.Sample → α) (q13 : Rep q11.stage q10 q12) => have q26 := (fun (q14 : ShelfModel.Stage) => have q24 := (fun (q15 : ShelfModel.Sample → α) (q16 : Rep q14 (q2 + q6) q15) =>
                            have q19 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (q2 + q6) _ q15 (@Transfer.Prog.models_empty q14) q16 :); have q22 := (fun (q17 : ShelfModel.Sample → α) (q18 : Rep q14 q10 q17) =>
                            have q20 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q10 _ q17 q19 q18 :); have q21 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 * ρ.2) _ (fixed α) _ q20 (@Transfer.tr_std q14
                            (Type u) α) :); (Transfer.doneBase q14 _ q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 (Type u) α) q22 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 (Type u) α) q24 :) :);
                            have q40 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ (fun i => q4 (q7.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q5 q7) q11) :);
                            have q41 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q6 _ (fun i => q8 (q11.run i)) q40 (Rep.reidx q9 q11) :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q39) _ q41 :);
                            have q43 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (q2 + q6) _ (fun i => q4 (q7.run (q11.run i)) + q8 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) q42 :);
                            have q44 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q10 _ q12 q43 q13 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q26) _ q44 :); have q58 := (fun
                            (q46 : ShelfModel.Stage) => have q56 := (fun (q47 : ShelfModel.Sample → α) (q48 : Rep q46 (q2 * q10) q47) => have q51 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (q2 * q10) _ q47
                            (@Transfer.Prog.models_empty q46) q48 :); have q54 := (fun (q49 : ShelfModel.Sample → α) (q50 : Rep q46 (q6 * q10) q49) => have q52 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _
                            (q6 * q10) _ q49 q51 q50 :); have q53 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 + ρ.2) _ (fixed α) _ q52 (@Transfer.tr_std q46 (Type u) α) :); (Transfer.doneBase q46 _ q53 :) :);
                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q46 (Type u) α) q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q46 (Type u) α) q56 :) :); have q71 := (fun (q59 : ShelfModel.Stage) =>
                            have q69 := (fun (q60 : ShelfModel.Sample → α) (q61 : Rep q59 q2 q60) => have q64 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q60 (@Transfer.Prog.models_empty q59) q61 :); have q67 := (fun
                            (q62 : ShelfModel.Sample → α) (q63 : Rep q59 q10 q62) => have q65 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q10 _ q62 q64 q63 :); have q66 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ =>
                            ρ.1.2 * ρ.2) _ (fixed α) _ q65 (@Transfer.tr_std q59 (Type u) α) :); (Transfer.doneBase q59 _ q66 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q59 (Type u) α) q67 :) :);
                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q59 (Type u) α) q69 :) :); have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q71) _
                            (@Transfer.Prog.models_push _ _ _ _ _ q10 _ q12 q40 q13) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (q2 * q10) _ (fun i => q4 (q7.run (q11.run i)) * q12 i)
                            (@Transfer.Prog.models_empty q11.stage) q72 :); have q86 := (fun (q74 : ShelfModel.Stage) => have q84 := (fun (q75 : ShelfModel.Sample → α) (q76 : Rep q74 q6 q75) => have q79 := (Transfer.Prog.models_push _
                            (fun ρ => α) (fixed α) _ q6 _ q75 (@Transfer.Prog.models_empty q74) q76 :); have q82 := (fun (q77 : ShelfModel.Sample → α) (q78 : Rep q74 q10 q77) => have q80 := (Transfer.Prog.models_push _ (fun ρ => α)
                            (fixed α) _ q10 _ q77 q79 q78 :); have q81 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 * ρ.2) _ (fixed α) _ q80 (@Transfer.tr_std q74 (Type u) α) :); (Transfer.doneBase q74 _ q81 :) :);
                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q74 (Type u) α) q82 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q74 (Type u) α) q84 :) :); have q87 := (Transfer.Prog.models_push _ (fun ρ =>
                            α) (fixed α) _ q6 _ (fun i => q8 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q9 q11) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q10 _ q12 q87 q13 :);
                            have q89 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q86) _ q88 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (q6 * q10) _ (fun i => q8 (q11.run i) * q12 i) q73 q89 :);
                            have q91 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q58) _ q90 :); (Transfer.tr_eq _ _ _ _ _ _ q45 q91 :) :); (@Transfer.tr_all q7.stage (fixed α) (fun i => α) (fun c =>
                            (q2 + q6) * c = q2 * c + q6 * c) (fun i c => (q4 (q7.run i) + q8 i) * c = q4 (q7.run i) * c + q8 i * c) (@Transfer.tr_std q7.stage (Type u) α) q92 :) :);
                            (Transfer.tr_all _ _ (fun b => ∀ (c : Hy α), (q2 + b) * c = q2 * c + b * c) (fun i b => ∀ (c : α), (q4 i + b) * c = q4 i * c + b * c) (@Transfer.tr_std q3.stage (Type u) α) q94 :)
                          have q97 := Transfer.tr_all _ _ (fun a => ∀ (b c : Hy α), (a + b) * c = a * c + b * c) (fun i a => ∀ (b c : α), (a + b) * c = a * c + b * c) q1 q96
                          exact Transfer.finish _ _ q97 (fun (q98 : ShelfModel.Sample) => q0))); exact Distrib.right_distrib

instance [CommSemiring α] : CommSemiring (Hy α) where
  mul_comm := by (suffices q0 : ∀ (a : α), ∀ (b : α), @Eq α (@HMul.hMul α α α (@instHMul α (@MulOne.toMul α (@MulOneClass.toMulOne α (@Monoid.toMulOneClass α (@MonoidWithZero.toMonoid α _))))) a b) (@HMul.hMul α α α (@instHMul α
                    (@MulOne.toMul α (@MulOneClass.toMulOne α (@Monoid.toMulOneClass α (@MonoidWithZero.toMonoid α _))))) b a) from (by
                     set_option backward.isDefEq.respectTransparency false in
                     rename_i qi1
                     have q1 := @Transfer.tr_std ShelfModel.Stage.first (Type u) α
                     have q44 := fun (q2 : Hy α) (q3 : Reidx ShelfModel.Stage.first) (q4 : ShelfModel.Sample → α) (q5 : Rep q3.stage q2 q4) => have q42 := (fun (q6 : Hy α) (q7 : Reidx q3.stage) (q8 : ShelfModel.Sample → α)
                       (q9 : Rep q7.stage q6 q8) => have q22 := (fun (q10 : ShelfModel.Stage) => have q20 := (fun (q11 : ShelfModel.Sample → α) (q12 : Rep q10 q2 q11) => have q15 := (Transfer.Prog.models_push _ (fun ρ => α)
                       (fixed α) _ q2 _ q11 (@Transfer.Prog.models_empty q10) q12 :); have q18 := (fun (q13 : ShelfModel.Sample → α) (q14 : Rep q10 q6 q13) => have q16 := (Transfer.Prog.models_push _ (fun ρ => α)
                       (fixed α) _ q6 _ q13 q15 q14 :); have q17 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 * ρ.2) _ (fixed α) _ q16 (@Transfer.tr_std q10 (Type u) α) :); (Transfer.doneBase q10 _ q17 :) :);
                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 (Type u) α) q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 (Type u) α) q20 :) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => α)
                       (fixed α) _ q2 _ (fun i => q4 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q5 q7) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q6 _ q8 q23 q9 :);
                       have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q22) _ q24 :); have q38 := (fun (q26 : ShelfModel.Stage) => have q36 := (fun (q27 : ShelfModel.Sample → α) (q28 : Rep q26 q6 q27) =>
                       have q31 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q6 _ q27 (@Transfer.Prog.models_empty q26) q28 :); have q34 := (fun (q29 : ShelfModel.Sample → α) (q30 : Rep q26 q2 q29) =>
                       have q32 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q29 q31 q30 :); have q33 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 * ρ.2) _ (fixed α) _ q32 (@Transfer.tr_std q26 (Type u) α) :);
                       (Transfer.doneBase q26 _ q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 (Type u) α) q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 (Type u) α) q36 :) :);
                       have q39 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q6 _ q8 (@Transfer.Prog.models_empty q7.stage) q9 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ (fun i => q4
                       (q7.run i)) q39 (Rep.reidx q5 q7) :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q38) _ q40 :); (Transfer.tr_eq _ _ _ _ _ _ q25 q41 :) :);
                       (@Transfer.tr_all q3.stage (fixed α) (fun i => α) (fun b => q2 * b = b * q2) (fun i b => q4 i * b = b * q4 i) (@Transfer.tr_std q3.stage (Type u) α) q42 :)
                     have q45 := Transfer.tr_all _ _ (fun a => ∀ (b : Hy α), a * b = b * a) (fun i a => ∀ (b : α), a * b = b * a) q1 q44
                     exact Transfer.finish _ _ q45 (fun (q46 : ShelfModel.Sample) => q0))); exact mul_comm

instance [Ring α] : Ring (Hy α) :=
  { (inferInstance : Semiring (Hy α)), (inferInstance : AddGroupWithOne (Hy α)) with }

instance [CommRing α] : CommRing (Hy α) where
  mul_comm := by (suffices q0 : ∀ (a : α), ∀ (b : α), @Eq α (@HMul.hMul α α α (@instHMul α (@MulOne.toMul α (@MulOneClass.toMulOne α (@Monoid.toMulOneClass α (@MonoidWithZero.toMonoid α (@Semiring.toMonoidWithZero α
                    (@Ring.toSemiring α _))))))) a b) (@HMul.hMul α α α (@instHMul α (@MulOne.toMul α (@MulOneClass.toMulOne α (@Monoid.toMulOneClass α (@MonoidWithZero.toMonoid α (@Semiring.toMonoidWithZero α
                    (@Ring.toSemiring α _))))))) b a) from (by
                     set_option backward.isDefEq.respectTransparency false in
                     rename_i qi1
                     have q1 := @Transfer.tr_std ShelfModel.Stage.first (Type u) α
                     have q44 := fun (q2 : Hy α) (q3 : Reidx ShelfModel.Stage.first) (q4 : ShelfModel.Sample → α) (q5 : Rep q3.stage q2 q4) => have q42 := (fun (q6 : Hy α) (q7 : Reidx q3.stage) (q8 : ShelfModel.Sample → α)
                       (q9 : Rep q7.stage q6 q8) => have q22 := (fun (q10 : ShelfModel.Stage) => have q20 := (fun (q11 : ShelfModel.Sample → α) (q12 : Rep q10 q2 q11) => have q15 := (Transfer.Prog.models_push _ (fun ρ => α)
                       (fixed α) _ q2 _ q11 (@Transfer.Prog.models_empty q10) q12 :); have q18 := (fun (q13 : ShelfModel.Sample → α) (q14 : Rep q10 q6 q13) => have q16 := (Transfer.Prog.models_push _ (fun ρ => α)
                       (fixed α) _ q6 _ q13 q15 q14 :); have q17 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 * ρ.2) _ (fixed α) _ q16 (@Transfer.tr_std q10 (Type u) α) :); (Transfer.doneBase q10 _ q17 :) :);
                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 (Type u) α) q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 (Type u) α) q20 :) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => α)
                       (fixed α) _ q2 _ (fun i => q4 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q5 q7) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q6 _ q8 q23 q9 :);
                       have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q22) _ q24 :); have q38 := (fun (q26 : ShelfModel.Stage) => have q36 := (fun (q27 : ShelfModel.Sample → α) (q28 : Rep q26 q6 q27) =>
                       have q31 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q6 _ q27 (@Transfer.Prog.models_empty q26) q28 :); have q34 := (fun (q29 : ShelfModel.Sample → α) (q30 : Rep q26 q2 q29) =>
                       have q32 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q29 q31 q30 :); have q33 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 * ρ.2) _ (fixed α) _ q32 (@Transfer.tr_std q26 (Type u) α) :);
                       (Transfer.doneBase q26 _ q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 (Type u) α) q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 (Type u) α) q36 :) :);
                       have q39 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q6 _ q8 (@Transfer.Prog.models_empty q7.stage) q9 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ (fun i => q4
                       (q7.run i)) q39 (Rep.reidx q5 q7) :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q38) _ q40 :); (Transfer.tr_eq _ _ _ _ _ _ q25 q41 :) :);
                       (@Transfer.tr_all q3.stage (fixed α) (fun i => α) (fun b => q2 * b = b * q2) (fun i b => q4 i * b = b * q4 i) (@Transfer.tr_std q3.stage (Type u) α) q42 :)
                     have q45 := Transfer.tr_all _ _ (fun a => ∀ (b : Hy α), a * b = b * a) (fun i a => ∀ (b : α), a * b = b * a) q1 q44
                     exact Transfer.finish _ _ q45 (fun (q46 : ShelfModel.Sample) => q0))); exact mul_comm

instance [DivInvMonoid α] : DivInvMonoid (Hy α) where
  div := (· / ·)
  div_eq_mul_inv := by (suffices q0 : ∀ (a b : α), a / b = a * b⁻¹ from (by
                           set_option backward.isDefEq.respectTransparency false in
                           rename_i qi1
                           have q1 := @Transfer.tr_std ShelfModel.Stage.first (Type u) α
                           have q53 := fun (q2 : Hy α) (q3 : Reidx ShelfModel.Stage.first) (q4 : ShelfModel.Sample → α) (q5 : Rep q3.stage q2 q4) => have q51 := (fun (q6 : Hy α) (q7 : Reidx q3.stage) (q8 : ShelfModel.Sample → α)
                             (q9 : Rep q7.stage q6 q8) => have q22 := (fun (q10 : ShelfModel.Stage) => have q20 := (fun (q11 : ShelfModel.Sample → α) (q12 : Rep q10 q2 q11) => have q15 := (Transfer.Prog.models_push _ (fun ρ => α)
                             (fixed α) _ q2 _ q11 (@Transfer.Prog.models_empty q10) q12 :); have q18 := (fun (q13 : ShelfModel.Sample → α) (q14 : Rep q10 q6 q13) => have q16 := (Transfer.Prog.models_push _ (fun ρ => α)
                             (fixed α) _ q6 _ q13 q15 q14 :); have q17 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 / ρ.2) _ (fixed α) _ q16 (@Transfer.tr_std q10 (Type u) α) :); (Transfer.doneBase q10 _ q17 :) :);
                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 (Type u) α) q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 (Type u) α) q20 :) :); have q23 := (Transfer.Prog.models_push _ (fun ρ =>
                             α) (fixed α) _ q2 _ (fun i => q4 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q5 q7) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q6 _ q8 q23 q9 :);
                             have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q22) _ q24 :); have q38 := (fun (q26 : ShelfModel.Stage) => have q36 := (fun (q27 : ShelfModel.Sample → α) (q28 : Rep q26 q2 q27) =>
                             have q31 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q27 (@Transfer.Prog.models_empty q26) q28 :); have q34 := (fun (q29 : ShelfModel.Sample → α) (q30 : Rep q26 q6⁻¹ q29) =>
                             have q32 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (q6⁻¹) _ q29 q31 q30 :); have q33 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 * ρ.2) _ (fixed α) _ q32 (@Transfer.tr_std q26
                             (Type u) α) :); (Transfer.doneBase q26 _ q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 (Type u) α) q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 (Type u) α) q36 :) :);
                             have q46 := (fun (q39 : ShelfModel.Stage) => have q44 := (fun (q40 : ShelfModel.Sample → α) (q41 : Rep q39 q6 q40) => have q42 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q6 _ q40
                             (@Transfer.Prog.models_empty q39) q41 :); have q43 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.2⁻¹) _ (fixed α) _ q42 (@Transfer.tr_std q39 (Type u) α) :); (Transfer.doneBase q39 _ q43 :) :);
                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q39 (Type u) α) q44 :) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q6 _ q8 (@Transfer.Prog.models_empty q7.stage) q9 :);
                             have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q46) _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (q6⁻¹) _ (fun i => (q8 i)⁻¹) q23 q48 :);
                             have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q38) _ q49 :); (Transfer.tr_eq _ _ _ _ _ _ q25 q50 :) :);
                             (@Transfer.tr_all q3.stage (fixed α) (fun i => α) (fun b => q2 / b = q2 * b⁻¹) (fun i b => q4 i / b = q4 i * b⁻¹) (@Transfer.tr_std q3.stage (Type u) α) q51 :)
                           have q54 := Transfer.tr_all _ _ (fun a => ∀ (b : Hy α), a / b = a * b⁻¹) (fun i a => ∀ (b : α), a / b = a * b⁻¹) q1 q53
                           exact Transfer.finish _ _ q54 (fun (q55 : ShelfModel.Sample) => q0))); exact DivInvMonoid.div_eq_mul_inv
  zpow := ZPow.zpow
  zpow_zero' := by (suffices q0 : ∀ (a : α), @Eq α (@HPow.hPow α ℤ α _ a 0) 1 from (by
                       set_option backward.isDefEq.respectTransparency false in
                       rename_i qi1
                       have q1 := @Transfer.tr_std ShelfModel.Stage.first (Type u) α
                       have q17 := fun (q2 : Hy α) (q3 : Reidx ShelfModel.Stage.first) (q4 : ShelfModel.Sample → α) (q5 : Rep q3.stage q2 q4) => have q13 := (fun (q6 : ShelfModel.Stage) => have q11 := (fun (q7 : ShelfModel.Sample → α)
                         (q8 : Rep q6 q2 q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q7 (@Transfer.Prog.models_empty q6) q8 :); have q10 := (Transfer.Prog.fits _ (fun ρ => α) (fun
                         (ρ : (_ : PUnit.{1}) × α) => @HPow.hPow α ℤ α _ ρ.2 0) _ (fixed α) _ q9 (@Transfer.tr_std q6 (Type u) α) :); (Transfer.doneBase q6 _ q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6
                         (Type u) α) q11 :) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q4 (@Transfer.Prog.models_empty q3.stage) q5 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _
                         (Transfer.doneClose _ _ q13) _ q14 :); (Transfer.tr_eq _ _ _ _ _ _ q15 (@Transfer.tr_std q3.stage α 1) :)
                       have q18 := @Transfer.tr_all ShelfModel.Stage.first (fixed α) (fun i => α) (fun (a : Hy α) => @Eq (Hy α) (@HPow.hPow (Hy α) ℤ (Hy α) _ a 0) 1) (fun (i : ShelfModel.Sample) => fun (a : α) => @Eq α
                         (@HPow.hPow α ℤ α _ a 0) 1) q1 q17
                       exact Transfer.finish _ _ q18 (fun (q19 : ShelfModel.Sample) => q0))); exact DivInvMonoid.zpow_zero'
  zpow_succ' := by intro n; (suffices q0 : ∀ (a : α), HPow.hPow (β := ℤ) a (Nat.cast (Nat.succ n)) = HPow.hPow (β := ℤ) a (Nat.cast n) * a from (by
                                set_option backward.isDefEq.respectTransparency false in
                                rename_i qi1
                                have q1 := @Transfer.tr_std ShelfModel.Stage.first (Type u) α
                                have q41 := fun (q2 : Hy α) (q3 : Reidx ShelfModel.Stage.first) (q4 : ShelfModel.Sample → α) (q5 : Rep q3.stage q2 q4) => have q13 := (fun (q6 : ShelfModel.Stage) => have q11 := (fun
                                  (q7 : ShelfModel.Sample → α) (q8 : Rep q6 q2 q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q7 (@Transfer.Prog.models_empty q6) q8 :); have q10 := (Transfer.Prog.fits _
                                  (fun ρ => α) (fun (ρ : (_ : PUnit.{1}) × α) => HPow.hPow (α := α) (β := ℤ) ρ.2 (Nat.cast (Nat.succ n))) _ (fixed α) _ q9 (@Transfer.tr_std q6 (Type u) α) :); (Transfer.doneBase q6 _ q10 :) :);
                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 (Type u) α) q11 :) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q4 (@Transfer.Prog.models_empty q3.stage) q5 :);
                                  have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q13) _ q14 :); have q28 := (fun (q16 : ShelfModel.Stage) => have q26 := (fun (q17 : ShelfModel.Sample → α) (q18 : Rep q16 (α := fun
                                  (i : ShelfModel.Sample) => α) (HPow.hPow (β := ℤ) q2 (Nat.cast n)) q17) => have q21 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (HPow.hPow (β := ℤ) q2 (Nat.cast n)) _ q17
                                  (@Transfer.Prog.models_empty q16) q18 :); have q24 := (fun (q19 : ShelfModel.Sample → α) (q20 : Rep q16 q2 q19) => have q22 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q19 q21 q20 :);
                                  have q23 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 * ρ.2) _ (fixed α) _ q22 (@Transfer.tr_std q16 (Type u) α) :); (Transfer.doneBase q16 _ q23 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                  (@Transfer.tr_std q16 (Type u) α) q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 (Type u) α) q26 :) :); have q36 := (fun (q29 : ShelfModel.Stage) => have q34 := (fun
                                  (q30 : ShelfModel.Sample → α) (q31 : Rep q29 q2 q30) => have q32 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q30 (@Transfer.Prog.models_empty q29) q31 :); have q33 := (Transfer.Prog.fits _
                                  (fun ρ => α) (fun (ρ : (_ : PUnit.{1}) × α) => HPow.hPow (α := α) (β := ℤ) ρ.2 (Nat.cast n)) _ (fixed α) _ q32 (@Transfer.tr_std q29 (Type u) α) :); (Transfer.doneBase q29 _ q33 :) :);
                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q29 (Type u) α) q34 :) :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q36) _ q14 :); have q38 := (Transfer.Prog.models_push _
                                  (fun ρ => α) (fixed α) _ (HPow.hPow (β := ℤ) q2 (Nat.cast n)) _ (fun (i : ShelfModel.Sample) => HPow.hPow (β := ℤ) (q4 i) (Nat.cast n)) (@Transfer.Prog.models_empty q3.stage) q37 :);
                                  have q39 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q4 q38 q5 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q28) _ q39 :);
                                  (Transfer.tr_eq _ _ _ _ _ _ q15 q40 :)
                                have q42 := @Transfer.tr_all ShelfModel.Stage.first (fixed α) (fun i => α) (fun (a : Hy α) => HPow.hPow (β := ℤ) a (Nat.cast (Nat.succ n)) = HPow.hPow (β := ℤ) a (Nat.cast n) * a) (fun (i : ShelfModel.Sample)
                                  (a : α) => HPow.hPow (β := ℤ) a (Nat.cast (Nat.succ n)) = HPow.hPow (β := ℤ) a (Nat.cast n) * a) q1 q41
                                exact Transfer.finish _ _ q42 (fun (q43 : ShelfModel.Sample) => q0))); exact DivInvMonoid.zpow_succ' n
  zpow_neg' := by intro n; (suffices q0 : ∀ (a : α), a ^ Int.negSucc n = (HPow.hPow (β := ℤ) a (Nat.cast (Nat.succ n)))⁻¹ from (by
                               set_option backward.isDefEq.respectTransparency false in
                               rename_i qi1
                               have q1 := @Transfer.tr_std ShelfModel.Stage.first (Type u) α
                               have q35 := fun (q2 : Hy α) (q3 : Reidx ShelfModel.Stage.first) (q4 : ShelfModel.Sample → α) (q5 : Rep q3.stage q2 q4) => have q13 := (fun (q6 : ShelfModel.Stage) => have q11 := (fun
                                 (q7 : ShelfModel.Sample → α) (q8 : Rep q6 q2 q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q7 (@Transfer.Prog.models_empty q6) q8 :); have q10 := (Transfer.Prog.fits _
                                 (fun ρ => α) (fun ρ => ρ.2 ^ Int.negSucc n) _ (fixed α) _ q9 (@Transfer.tr_std q6 (Type u) α) :); (Transfer.doneBase q6 _ q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6
                                 (Type u) α) q11 :) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q4 (@Transfer.Prog.models_empty q3.stage) q5 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _
                                 (Transfer.doneClose _ _ q13) _ q14 :); have q23 := (fun (q16 : ShelfModel.Stage) => have q21 := (fun (q17 : ShelfModel.Sample → α) (q18 : Rep q16 (α := fun (i : ShelfModel.Sample) => α) (HPow.hPow
                                 (β := ℤ) q2 (Nat.cast (Nat.succ n))) q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (HPow.hPow (β := ℤ) q2 (Nat.cast (Nat.succ n))) _ q17 (@Transfer.Prog.models_empty q16) q18 :);
                                 have q20 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.2⁻¹) _ (fixed α) _ q19 (@Transfer.tr_std q16 (Type u) α) :); (Transfer.doneBase q16 _ q20 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                 (@Transfer.tr_std q16 (Type u) α) q21 :) :); have q31 := (fun (q24 : ShelfModel.Stage) => have q29 := (fun (q25 : ShelfModel.Sample → α) (q26 : Rep q24 q2 q25) => have q27 := (Transfer.Prog.models_push _
                                 (fun ρ => α) (fixed α) _ q2 _ q25 (@Transfer.Prog.models_empty q24) q26 :); have q28 := (Transfer.Prog.fits _ (fun ρ => α) (fun (ρ : (_ : PUnit.{1}) × α) => HPow.hPow (α := α) (β := ℤ) ρ.2 (Nat.cast
                                 (Nat.succ n))) _ (fixed α) _ q27 (@Transfer.tr_std q24 (Type u) α) :); (Transfer.doneBase q24 _ q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24 (Type u) α) q29 :) :);
                                 have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q31) _ q14 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (HPow.hPow (β := ℤ) q2 (Nat.cast (Nat.succ n))) _ (fun
                                 (i : ShelfModel.Sample) => HPow.hPow (β := ℤ) (q4 i) (Nat.cast (Nat.succ n))) (@Transfer.Prog.models_empty q3.stage) q32 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _
                                 (Transfer.doneClose _ _ q23) _ q33 :); (Transfer.tr_eq _ _ _ _ _ _ q15 q34 :)
                               have q36 := @Transfer.tr_all ShelfModel.Stage.first (fixed α) (fun i => α) (fun (a : Hy α) => a ^ Int.negSucc n = (HPow.hPow (β := ℤ) a (Nat.cast (Nat.succ n)))⁻¹) (fun (i : ShelfModel.Sample) (a : α) =>
                                 a ^ Int.negSucc n = (HPow.hPow (β := ℤ) a (Nat.cast (Nat.succ n)))⁻¹) q1 q35
                               exact Transfer.finish _ _ q36 (fun (q37 : ShelfModel.Sample) => q0))); exact DivInvMonoid.zpow_neg' n

instance [Group α] : Group (Hy α) where
  inv_mul_cancel := by (suffices q0 : ∀ (a : α), @Eq α (@HMul.hMul α α α _ (@Inv.inv α (@DivInvMonoid.toInv α _) a) a) (@OfNat.ofNat α (nat_lit 1) (@One.toOfNat1 α (@MulOne.toOne α _))) from (by
                           set_option backward.isDefEq.respectTransparency false in
                           rename_i qi1
                           have q1 := @Transfer.tr_std ShelfModel.Stage.first (Type u) α
                           have q33 := fun (q2 : Hy α) (q3 : Reidx ShelfModel.Stage.first) (q4 : ShelfModel.Sample → α) (q5 : Rep q3.stage q2 q4) => have q18 := (fun (q6 : ShelfModel.Stage) => have q16 := (fun (q7 : ShelfModel.Sample → α)
                             (q8 : Rep q6 q2⁻¹ q7) => have q11 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (q2⁻¹) _ q7 (@Transfer.Prog.models_empty q6) q8 :); have q14 := (fun (q9 : ShelfModel.Sample → α)
                             (q10 : Rep q6 q2 q9) => have q12 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q9 q11 q10 :); have q13 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 * ρ.2) _ (fixed α) _ q12
                             (@Transfer.tr_std q6 (Type u) α) :); (Transfer.doneBase q6 _ q13 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 (Type u) α) q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6
                             (Type u) α) q16 :) :); have q26 := (fun (q19 : ShelfModel.Stage) => have q24 := (fun (q20 : ShelfModel.Sample → α) (q21 : Rep q19 q2 q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => α)
                             (fixed α) _ q2 _ q20 (@Transfer.Prog.models_empty q19) q21 :); have q23 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.2⁻¹) _ (fixed α) _ q22 (@Transfer.tr_std q19 (Type u) α) :);
                             (Transfer.doneBase q19 _ q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19 (Type u) α) q24 :) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q4
                             (@Transfer.Prog.models_empty q3.stage) q5 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q26) _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (q2⁻¹) _
                             (fun i => (q4 i)⁻¹) (@Transfer.Prog.models_empty q3.stage) q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q4 q29 q5 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _
                             (Transfer.doneClose _ _ q18) _ q30 :); (Transfer.tr_eq _ _ _ _ _ _ q31 (@Transfer.tr_std q3.stage α 1) :)
                           have q34 := @Transfer.tr_all ShelfModel.Stage.first (fixed α) (fun i => α) (fun a => a⁻¹ * a = 1) (fun i a => a⁻¹ * a = 1) q1 q33
                           exact Transfer.finish _ _ q34 (fun (q35 : ShelfModel.Sample) => q0))); exact Group.inv_mul_cancel

instance [CommGroup α] : CommGroup (Hy α) where
  mul_comm := by (suffices q0 : ∀ (a b : α), a * b = b * a from (by
                     set_option backward.isDefEq.respectTransparency false in
                     rename_i qi1
                     have q1 := @Transfer.tr_std ShelfModel.Stage.first (Type u) α
                     have q44 := fun (q2 : Hy α) (q3 : Reidx ShelfModel.Stage.first) (q4 : ShelfModel.Sample → α) (q5 : Rep q3.stage q2 q4) => have q42 := (fun (q6 : Hy α) (q7 : Reidx q3.stage) (q8 : ShelfModel.Sample → α)
                       (q9 : Rep q7.stage q6 q8) => have q22 := (fun (q10 : ShelfModel.Stage) => have q20 := (fun (q11 : ShelfModel.Sample → α) (q12 : Rep q10 q2 q11) => have q15 := (Transfer.Prog.models_push _ (fun ρ => α)
                       (fixed α) _ q2 _ q11 (@Transfer.Prog.models_empty q10) q12 :); have q18 := (fun (q13 : ShelfModel.Sample → α) (q14 : Rep q10 q6 q13) => have q16 := (Transfer.Prog.models_push _ (fun ρ => α)
                       (fixed α) _ q6 _ q13 q15 q14 :); have q17 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 * ρ.2) _ (fixed α) _ q16 (@Transfer.tr_std q10 (Type u) α) :); (Transfer.doneBase q10 _ q17 :) :);
                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 (Type u) α) q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 (Type u) α) q20 :) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => α)
                       (fixed α) _ q2 _ (fun i => q4 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q5 q7) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q6 _ q8 q23 q9 :);
                       have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q22) _ q24 :); have q38 := (fun (q26 : ShelfModel.Stage) => have q36 := (fun (q27 : ShelfModel.Sample → α) (q28 : Rep q26 q6 q27) =>
                       have q31 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q6 _ q27 (@Transfer.Prog.models_empty q26) q28 :); have q34 := (fun (q29 : ShelfModel.Sample → α) (q30 : Rep q26 q2 q29) =>
                       have q32 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q29 q31 q30 :); have q33 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 * ρ.2) _ (fixed α) _ q32 (@Transfer.tr_std q26 (Type u) α) :);
                       (Transfer.doneBase q26 _ q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 (Type u) α) q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 (Type u) α) q36 :) :);
                       have q39 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q6 _ q8 (@Transfer.Prog.models_empty q7.stage) q9 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ (fun i => q4
                       (q7.run i)) q39 (Rep.reidx q5 q7) :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q38) _ q40 :); (Transfer.tr_eq _ _ _ _ _ _ q25 q41 :) :);
                       (@Transfer.tr_all q3.stage (fixed α) (fun i => α) (fun b => q2 * b = b * q2) (fun i b => q4 i * b = b * q4 i) (@Transfer.tr_std q3.stage (Type u) α) q42 :)
                     have q45 := Transfer.tr_all _ _ (fun a => ∀ (b : Hy α), a * b = b * a) (fun i a => ∀ (b : α), a * b = b * a) q1 q44
                     exact Transfer.finish _ _ q45 (fun (q46 : ShelfModel.Sample) => q0))); exact mul_comm

instance [Nontrivial α] : Nontrivial (Hy α) where
  exists_pair_ne := by (suffices q0 : ∃ (x : α) (y : α), ¬x = y from (by
                           set_option backward.isDefEq.respectTransparency false in
                           have q1 := @Transfer.tr_std ShelfModel.Stage.first (Type u) α
                           have q13 := fun (q2 : Hy α) (q3 : Reidx ShelfModel.Stage.first) (q4 : ShelfModel.Sample → α) (q5 : Rep q3.stage q2 q4) => have q11 := (fun (q6 : Hy α) (q7 : Reidx q3.stage) (q8 : ShelfModel.Sample → α)
                             (q9 : Rep q7.stage q6 q8) => Transfer.tr_not _ _ (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx q5 q7) q9) :); (Transfer.tr_ex _ _ (fun y => q2 ≠ y) (fun i y => ¬q4 i = y) (@Transfer.tr_std q3.stage (Type u) α) q11 :)
                           have q14 := Transfer.tr_ex _ _ (fun x => ∃ y, x ≠ y) (fun i x => ∃ y, ¬x = y) q1 q13
                           exact Transfer.finish _ _ q14 (fun (q15 : ShelfModel.Sample) => q0))); exact Nontrivial.exists_pair_ne

instance [DivisionRing α] : DivisionRing (Hy α) where
  mul_inv_cancel := by (suffices q0 : ∀ (a : α), (@Not (@Eq α a (@OfNat.ofNat α (nat_lit 0) (@Zero.toOfNat0 α (@AddZero.toZero α (@AddZeroClass.toAddZero α (@AddMonoid.toAddZeroClass α (@AddCommMonoid.toAddMonoid α
                          (@Semiring.toAddCommMonoid α (@Ring.toSemiring α _)))))))))) → @Eq α (@HMul.hMul α α α (@instHMul α (@MulOne.toMul α (@MulOneClass.toMulOne α (@Monoid.toMulOneClass α (@MonoidWithZero.toMonoid α
                          (@Semiring.toMonoidWithZero α (@Ring.toSemiring α _))))))) a (@Inv.inv α (@DivInvMonoid.toInv α _) a)) (@OfNat.ofNat α (nat_lit 1) (@One.toOfNat1 α (@MulOne.toOne α (@MulOneClass.toMulOne α (@Monoid.toMulOneClass α
                          (@MonoidWithZero.toMonoid α (@Semiring.toMonoidWithZero α (@Ring.toSemiring α _)))))))) from (by
                           set_option backward.isDefEq.respectTransparency false in
                           rename_i qi1
                           have q1 := @Transfer.tr_std ShelfModel.Stage.first (Type u) α
                           have q34 := fun (q2 : Hy α) (q3 : Reidx ShelfModel.Stage.first) (q4 : ShelfModel.Sample → α) (q5 : Rep q3.stage q2 q4) => have q6 := (Transfer.tr_eq _ _ _ _ _ _ q5 (@Transfer.tr_std q3.stage α 0) :);
                             have q19 := (fun (q7 : ShelfModel.Stage) => have q17 := (fun (q8 : ShelfModel.Sample → α) (q9 : Rep q7 q2 q8) => have q12 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q8
                             (@Transfer.Prog.models_empty q7) q9 :); have q15 := (fun (q10 : ShelfModel.Sample → α) (q11 : Rep q7 q2⁻¹ q10) => have q13 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (q2⁻¹) _ q10 q12 q11 :);
                             have q14 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 * ρ.2) _ (fixed α) _ q13 (@Transfer.tr_std q7 (Type u) α) :); (Transfer.doneBase q7 _ q14 :) :); (Transfer.dischargeFixed _ _ _ _ _
                             (@Transfer.tr_std q7 (Type u) α) q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 (Type u) α) q17 :) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q4
                             (@Transfer.Prog.models_empty q3.stage) q5 :); have q28 := (fun (q21 : ShelfModel.Stage) => have q26 := (fun (q22 : ShelfModel.Sample → α) (q23 : Rep q21 q2 q22) => have q24 := (Transfer.Prog.models_push _
                             (fun ρ => α) (fixed α) _ q2 _ q22 (@Transfer.Prog.models_empty q21) q23 :); have q25 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.2⁻¹) _ (fixed α) _ q24 (@Transfer.tr_std q21 (Type u) α) :);
                             (Transfer.doneBase q21 _ q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21 (Type u) α) q26 :) :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q28) _ q20 :);
                             have q30 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (q2⁻¹) _ (fun i => (q4 i)⁻¹) q20 q29 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q19) _ q30 :);
                             have q32 := (Transfer.tr_eq _ _ _ _ _ _ q31 (@Transfer.tr_std q3.stage α 1) :); (Transfer.tr_arrow _ _ _ _ (Transfer.tr_not _ _ q6) q32 :)
                           have q35 := Transfer.tr_all _ _ (fun a => a ≠ 0 → a * a⁻¹ = 1) (fun i a => ¬a = 0 → a * a⁻¹ = 1) q1 q34
                           exact Transfer.finish _ _ q35 (fun (q36 : ShelfModel.Sample) => q0))); exact DivisionRing.mul_inv_cancel
  inv_zero := by (suffices q0 : @Eq α (@Inv.inv α (@DivInvMonoid.toInv α _) (@OfNat.ofNat α (nat_lit 0) (@Zero.toOfNat0 α (@AddZero.toZero α (@AddZeroClass.toAddZero α (@AddMonoid.toAddZeroClass α (@AddCommMonoid.toAddMonoid α
                    (@Semiring.toAddCommMonoid α (@Ring.toSemiring α _))))))))) (@OfNat.ofNat α (nat_lit 0) (@Zero.toOfNat0 α (@AddZero.toZero α (@AddZeroClass.toAddZero α (@AddMonoid.toAddZeroClass α (@AddCommMonoid.toAddMonoid α
                    (@Semiring.toAddCommMonoid α (@Ring.toSemiring α _)))))))) from (by
                     set_option backward.isDefEq.respectTransparency false in
                     rename_i qi1
                     have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → α) (q3 : @Rep q1 (fixed α) (fun i => α) 0 q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ 0 _ q2
                       (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.2⁻¹) _ (fixed α) _ q4 (@Transfer.tr_std q1 (Type u) α) :); (Transfer.doneBase q1 _ q5 :) :);
                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type u) α) q6 :)
                     have q9 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                     have q10 := Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ 0 _ (fun i => 0) q9 (@Transfer.tr_std ShelfModel.Stage.first α 0)
                     have q11 := Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q8) _ q10
                     have q12 := Transfer.tr_eq _ _ _ _ _ _ q11 (@Transfer.tr_std ShelfModel.Stage.first α 0)
                     exact Transfer.finish _ _ q12 (fun (q13 : ShelfModel.Sample) => q0))); exact DivisionRing.inv_zero
  nnratCast := NNRat.cast
  ratCast := Rat.cast
  nnratCast_def := by intro n; (suffices q0 : @Eq α (NNRat.cast n) (@HDiv.hDiv α α α _ (@Nat.cast α (@AddMonoidWithOne.toNatCast α (@AddCommMonoidWithOne.toAddMonoidWithOne α (@NonAssocSemiring.toAddCommMonoidWithOne α
                                  (@Semiring.toNonAssocSemiring α (@Ring.toSemiring α _))))) (NNRat.num n)) (@Nat.cast α (@AddMonoidWithOne.toNatCast α (@AddCommMonoidWithOne.toAddMonoidWithOne α (@NonAssocSemiring.toAddCommMonoidWithOne α
                                  (@Semiring.toNonAssocSemiring α (@Ring.toSemiring α _))))) (NNRat.den n))) from (by
                                   set_option backward.isDefEq.respectTransparency false in
                                   rename_i qi1
                                   have q1 := @Transfer.tr_std ShelfModel.Stage.first α (NNRat.cast n)
                                   have q14 := fun (q2 : ShelfModel.Stage) => have q12 := (fun (q3 : ShelfModel.Sample → α) (q4 : Rep q2 (I := fixed α) (α := fun (i : ShelfModel.Sample) => α) (Nat.cast (NNRat.num n)) q3) =>
                                     have q7 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (Nat.cast (NNRat.num n)) _ q3 (@Transfer.Prog.models_empty q2) q4 :); have q10 := (fun (q5 : ShelfModel.Sample → α) (q6 : Rep q2
                                     (I := fixed α) (α := fun (i : ShelfModel.Sample) => α) (Nat.cast (NNRat.den n)) q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (Nat.cast (NNRat.den n)) _ q5 q7 q6 :);
                                     have q9 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 / ρ.2) _ (fixed α) _ q8 (@Transfer.tr_std q2 (Type u) α) :); (Transfer.doneBase q2 _ q9 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                     (@Transfer.tr_std q2 (Type u) α) q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q2 (Type u) α) q12 :)
                                   have q15 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                   have q16 := @Transfer.tr_std ShelfModel.Stage.first α (Nat.cast (NNRat.num n))
                                   have q17 := Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (Nat.cast (NNRat.num n)) _ (fun i => Nat.cast (NNRat.num n)) q15 q16
                                   have q18 := @Transfer.tr_std ShelfModel.Stage.first α (Nat.cast (NNRat.den n))
                                   have q19 := Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (Nat.cast (NNRat.den n)) _ (fun i => Nat.cast (NNRat.den n)) q17 q18
                                   have q20 := Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q14) _ q19
                                   exact Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q1 q20) (fun (q21 : ShelfModel.Sample) => q0))); exact DivisionRing.nnratCast_def n
  ratCast_def := by intro n; (suffices q0 : @Eq α (Rat.cast n) (@HDiv.hDiv α α α _ (Int.cast n.num) (@Nat.cast α (@AddMonoidWithOne.toNatCast α (@AddCommMonoidWithOne.toAddMonoidWithOne α (@NonAssocSemiring.toAddCommMonoidWithOne α
                                (@Semiring.toNonAssocSemiring α (@Ring.toSemiring α _))))) n.den)) from (by
                                 set_option backward.isDefEq.respectTransparency false in
                                 rename_i qi1
                                 have q1 := @Transfer.tr_std ShelfModel.Stage.first α (Rat.cast n)
                                 have q14 := fun (q2 : ShelfModel.Stage) => have q12 := (fun (q3 : ShelfModel.Sample → α) (q4 : Rep q2 (I := fixed α) (α := fun (i : ShelfModel.Sample) => α) (Int.cast n.num) q3) =>
                                   have q7 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (Int.cast n.num) _ q3 (@Transfer.Prog.models_empty q2) q4 :); have q10 := (fun (q5 : ShelfModel.Sample → α) (q6 : Rep q2 (I := fixed α)
                                   (α := fun (i : ShelfModel.Sample) => α) (Nat.cast n.den) q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (Nat.cast n.den) _ q5 q7 q6 :); have q9 := (Transfer.Prog.fits _ (fun ρ =>
                                   α) (fun ρ => ρ.1.2 / ρ.2) _ (fixed α) _ q8 (@Transfer.tr_std q2 (Type u) α) :); (Transfer.doneBase q2 _ q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q2 (Type u) α) q10 :) :);
                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q2 (Type u) α) q12 :)
                                 have q15 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                 have q16 := @Transfer.tr_std ShelfModel.Stage.first α (Int.cast n.num)
                                 have q17 := Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (Int.cast n.num) _ (fun i => Int.cast n.num) q15 q16
                                 have q18 := @Transfer.tr_std ShelfModel.Stage.first α (Nat.cast n.den)
                                 have q19 := Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (Nat.cast n.den) _ (fun i => Nat.cast n.den) q17 q18
                                 have q20 := Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q14) _ q19
                                 exact Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q1 q20) (fun (q21 : ShelfModel.Sample) => q0))); exact DivisionRing.ratCast_def n
  nnqsmul q x := Transfer.Prog.read ((_ : PUnit.{1}) × α) (fun ρ => α) (fun ρ => q • (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => α) (fixed α) Transfer.Prog.empty x) (fixed α) (by
                     (set_option backward.isDefEq.respectTransparency false in
                      rename_i qqi1
                      have qq8 := fun (qq1 : ShelfModel.Stage) => have qq6 := (fun (qq2 : ShelfModel.Sample → α) (qq3 : Rep qq1 x qq2) => have qq4 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ x _ qq2
                        (@Transfer.Prog.models_empty qq1) qq3 :); have qq5 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => q • ρ.2) _ (fixed α) _ qq4 (@Transfer.tr_std qq1 (Type u) α) :); (Transfer.doneBase qq1 _ qq5 :) :);
                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type u) α) qq6 :)
                      exact Transfer.doneClose _ _ qq8))
  qsmul q x := Transfer.Prog.read ((_ : PUnit.{1}) × α) (fun ρ => α) (fun ρ => q • (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => α) (fixed α) Transfer.Prog.empty x) (fixed α) (by
                   (set_option backward.isDefEq.respectTransparency false in
                    rename_i qqi1
                    have qq8 := fun (qq1 : ShelfModel.Stage) => have qq6 := (fun (qq2 : ShelfModel.Sample → α) (qq3 : Rep qq1 x qq2) => have qq4 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ x _ qq2
                      (@Transfer.Prog.models_empty qq1) qq3 :); have qq5 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => q • ρ.2) _ (fixed α) _ qq4 (@Transfer.tr_std qq1 (Type u) α) :); (Transfer.doneBase qq1 _ qq5 :) :);
                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type u) α) qq6 :)
                    exact Transfer.doneClose _ _ qq8))
  nnqsmul_def := by intro n; (suffices q0 : ∀ (a : α), @Eq α (n • a) (@HMul.hMul α α α (@instHMul α (@MulOne.toMul α (@MulOneClass.toMulOne α (@Monoid.toMulOneClass α (@MonoidWithZero.toMonoid α (@Semiring.toMonoidWithZero α
                                (@Ring.toSemiring α _))))))) (NNRat.cast n) a) from (by
                                 set_option backward.isDefEq.respectTransparency false in
                                 rename_i qi1
                                 have q1 := @Transfer.tr_std ShelfModel.Stage.first (Type u) α
                                 have q30 := fun (q2 : Hy α) (q3 : Reidx ShelfModel.Stage.first) (q4 : ShelfModel.Sample → α) (q5 : Rep q3.stage q2 q4) => have q13 := (fun (q6 : ShelfModel.Stage) => have q11 := (fun
                                   (q7 : ShelfModel.Sample → α) (q8 : Rep q6 q2 q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q7 (@Transfer.Prog.models_empty q6) q8 :); have q10 := (Transfer.Prog.fits _
                                   (fun ρ => α) (fun ρ => n • ρ.2) _ (fixed α) _ q9 (@Transfer.tr_std q6 (Type u) α) :); (Transfer.doneBase q6 _ q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 (Type u) α) q11 :) :);
                                   have q14 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q4 (@Transfer.Prog.models_empty q3.stage) q5 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q13) _ q14 :);
                                   have q28 := (fun (q16 : ShelfModel.Stage) => have q26 := (fun (q17 : ShelfModel.Sample → α) (q18 : Rep q16 (I := fixed α) (α := fun (i : ShelfModel.Sample) => α) (NNRat.cast n) q17) =>
                                   have q21 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (NNRat.cast n) _ q17 (@Transfer.Prog.models_empty q16) q18 :); have q24 := (fun (q19 : ShelfModel.Sample → α) (q20 : Rep q16 q2 q19) =>
                                   have q22 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q19 q21 q20 :); have q23 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 * ρ.2) _ (fixed α) _ q22 (@Transfer.tr_std q16
                                   (Type u) α) :); (Transfer.doneBase q16 _ q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 (Type u) α) q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16
                                   (Type u) α) q26 :) :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q28) _ (@Transfer.Prog.models_push _ _ _ _ _ q2 _ q4 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                   (@Transfer.Prog.models_empty q3.stage) (@Transfer.tr_std _ α _)) q5) :); (Transfer.tr_eq _ _ _ _ _ _ q15 q29 :)
                                 have q31 := @Transfer.tr_all ShelfModel.Stage.first (fixed α) (fun i => α) (fun a => Transfer.Prog.read ((_ : PUnit.{1}) × α) (fun ρ => α) (fun ρ => n • ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => α)
                                   (fixed α) Transfer.Prog.empty a) (fixed α) (Transfer.doneClose (Transfer.charge ShelfModel.Stage.first (fixed α) a) (Transfer.Prog.Fits ((_ : PUnit.{1}) × α) (fun ρ => α) (fun ρ => n • ρ.2)
                                   (Transfer.Prog.push PUnit.{1} (fun ρ => α) (fixed α) Transfer.Prog.empty a) (fixed α)) fun j => Transfer.dischargeFixed ShelfModel.Stage.first (Transfer.Prog.Fits ((_ : PUnit.{1}) × α) (fun ρ => α)
                                   (fun ρ => n • ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => α) (fixed α) Transfer.Prog.empty a) (fixed α)) (fixed α) a α (Transfer.tr_std (Type u) α) fun y h => Transfer.doneBase j (Transfer.Prog.Fits
                                   ((_ : PUnit.{1}) × α) (fun ρ => α) (fun ρ => n • ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => α) (fixed α) Transfer.Prog.empty a) (fixed α)) (Transfer.Prog.fits ((_ : PUnit.{1}) × α) (fun ρ => α) (fun ρ =>
                                   n • ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => α) (fixed α) Transfer.Prog.empty a) (fixed α) (fun i => ⟨PUnit.unit, y i⟩) (Transfer.Prog.models_push PUnit.{1} (fun ρ => α) (fixed α) Transfer.Prog.empty a
                                   (fun i => PUnit.unit) y Transfer.Prog.models_empty h) (Transfer.tr_std (Type u) α))) = NNRat.cast n * a) (fun i a => n • a = NNRat.cast n * a) q1 q30
                                 exact Transfer.finish _ _ q31 (fun (q32 : ShelfModel.Sample) => q0))); exact DivisionRing.nnqsmul_def n
  qsmul_def := by intro n; (suffices q0 : ∀ (x : α), @Eq α (n • x) (@HMul.hMul α α α (@instHMul α (@MulOne.toMul α (@MulOneClass.toMulOne α (@Monoid.toMulOneClass α (@MonoidWithZero.toMonoid α (@Semiring.toMonoidWithZero α
                              (@Ring.toSemiring α _))))))) (Rat.cast n) x) from (by
                               set_option backward.isDefEq.respectTransparency false in
                               rename_i qi1
                               have q1 := @Transfer.tr_std ShelfModel.Stage.first (Type u) α
                               have q30 := fun (q2 : Hy α) (q3 : Reidx ShelfModel.Stage.first) (q4 : ShelfModel.Sample → α) (q5 : Rep q3.stage q2 q4) => have q13 := (fun (q6 : ShelfModel.Stage) => have q11 := (fun
                                 (q7 : ShelfModel.Sample → α) (q8 : Rep q6 q2 q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q7 (@Transfer.Prog.models_empty q6) q8 :); have q10 := (Transfer.Prog.fits _
                                 (fun ρ => α) (fun ρ => n • ρ.2) _ (fixed α) _ q9 (@Transfer.tr_std q6 (Type u) α) :); (Transfer.doneBase q6 _ q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 (Type u) α) q11 :) :);
                                 have q14 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q4 (@Transfer.Prog.models_empty q3.stage) q5 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q13) _ q14 :);
                                 have q28 := (fun (q16 : ShelfModel.Stage) => have q26 := (fun (q17 : ShelfModel.Sample → α) (q18 : Rep q16 (I := fixed α) (α := fun (i : ShelfModel.Sample) => α) (Rat.cast n) q17) =>
                                 have q21 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (Rat.cast n) _ q17 (@Transfer.Prog.models_empty q16) q18 :); have q24 := (fun (q19 : ShelfModel.Sample → α) (q20 : Rep q16 q2 q19) =>
                                 have q22 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q19 q21 q20 :); have q23 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 * ρ.2) _ (fixed α) _ q22 (@Transfer.tr_std q16
                                 (Type u) α) :); (Transfer.doneBase q16 _ q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 (Type u) α) q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16
                                 (Type u) α) q26 :) :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q28) _ (@Transfer.Prog.models_push _ _ _ _ _ q2 _ q4 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                 (@Transfer.Prog.models_empty q3.stage) (@Transfer.tr_std _ α _)) q5) :); (Transfer.tr_eq _ _ _ _ _ _ q15 q29 :)
                               have q31 := @Transfer.tr_all ShelfModel.Stage.first (fixed α) (fun i => α) (fun x => Transfer.Prog.read ((_ : PUnit.{1}) × α) (fun ρ => α) (fun ρ => n • ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => α)
                                 (fixed α) Transfer.Prog.empty x) (fixed α) (Transfer.doneClose (Transfer.charge ShelfModel.Stage.first (fixed α) x) (Transfer.Prog.Fits ((_ : PUnit.{1}) × α) (fun ρ => α) (fun ρ => n • ρ.2)
                                 (Transfer.Prog.push PUnit.{1} (fun ρ => α) (fixed α) Transfer.Prog.empty x) (fixed α)) fun j => Transfer.dischargeFixed ShelfModel.Stage.first (Transfer.Prog.Fits ((_ : PUnit.{1}) × α) (fun ρ => α) (fun ρ =>
                                 n • ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => α) (fixed α) Transfer.Prog.empty x) (fixed α)) (fixed α) x α (Transfer.tr_std (Type u) α) fun y h => Transfer.doneBase j (Transfer.Prog.Fits
                                 ((_ : PUnit.{1}) × α) (fun ρ => α) (fun ρ => n • ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => α) (fixed α) Transfer.Prog.empty x) (fixed α)) (Transfer.Prog.fits ((_ : PUnit.{1}) × α) (fun ρ => α) (fun ρ =>
                                 n • ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => α) (fixed α) Transfer.Prog.empty x) (fixed α) (fun i => ⟨PUnit.unit, y i⟩) (Transfer.Prog.models_push PUnit.{1} (fun ρ => α) (fixed α) Transfer.Prog.empty x
                                 (fun i => PUnit.unit) y Transfer.Prog.models_empty h) (Transfer.tr_std (Type u) α))) = Rat.cast n * x) (fun i x => n • x = Rat.cast n * x) q1 q30
                               exact Transfer.finish _ _ q31 (fun (q32 : ShelfModel.Sample) => q0))); exact DivisionRing.qsmul_def n

instance [Field α] : Field (Hy α) :=
  { (inferInstance : DivisionRing (Hy α)), (inferInstance : CommRing (Hy α)) with }

instance [Preorder α] : Preorder (Hy α) where
  le_refl := by (suffices q0 : ∀ (a : α), a ≤ a from (by
                    set_option backward.isDefEq.respectTransparency false in
                    rename_i qi1
                    have q1 := @Transfer.tr_std ShelfModel.Stage.first (Type u) α
                    have q9 := fun (q2 : Hy α) (q3 : Reidx ShelfModel.Stage.first) (q4 : ShelfModel.Sample → α) (q5 : Rep q3.stage q2 q4) => have q6 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q4
                      (@Transfer.Prog.models_empty q3.stage) q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q4 q6 q5 :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q7 :)
                    have q10 := @Transfer.tr_all ShelfModel.Stage.first (fixed α) (fun i => α) (fun a => a ≤ a) (fun i a => a ≤ a) q1 q9
                    exact Transfer.finish _ _ q10 (fun (q11 : ShelfModel.Sample) => q0))); exact Preorder.le_refl
  le_trans := by (suffices q0 : ∀ (a b c : α), a ≤ b → b ≤ c → a ≤ c from (by
                     set_option backward.isDefEq.respectTransparency false in
                     rename_i qi1
                     have q1 := @Transfer.tr_std ShelfModel.Stage.first (Type u) α
                     have q27 := fun (q2 : Hy α) (q3 : Reidx ShelfModel.Stage.first) (q4 : ShelfModel.Sample → α) (q5 : Rep q3.stage q2 q4) => have q25 := (fun (q6 : Hy α) (q7 : Reidx q3.stage) (q8 : ShelfModel.Sample → α)
                       (q9 : Rep q7.stage q6 q8) => have q23 := (fun (q10 : Hy α) (q11 : Reidx q7.stage) (q12 : ShelfModel.Sample → α) (q13 : Rep q11.stage q10 q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _
                       (fun i => q4 (q7.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q5 q7) q11) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q6 _ (fun i => q8 (q11.run i)) q14
                       (Rep.reidx q9 q11) :); have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q6 _ (fun i => q8 (q11.run i))
                       (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q9 q11) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q10 _ q12 q17 q13 :); have q19 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                       ρ.1.2 ≤ ρ.2) _ _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q10 _ q12 q14 q13 :); have q21 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q20 :);
                       (Transfer.tr_arrow _ _ _ _ q16 (Transfer.tr_arrow _ _ _ _ q19 q21) :) :); (Transfer.tr_all _ _ (fun c => q2 ≤ q6 → q6 ≤ c → q2 ≤ c) (fun i c => q4 (q7.run i) ≤ q8 i → q8 i ≤ c → q4 (q7.run i) ≤ c)
                       (@Transfer.tr_std q7.stage (Type u) α) q23 :) :); (Transfer.tr_all _ _ (fun b => ∀ (c : Hy α), q2 ≤ b → b ≤ c → q2 ≤ c) (fun i b => ∀ (c : α), q4 i ≤ b → b ≤ c → q4 i ≤ c) (@Transfer.tr_std q3.stage (Type u) α) q25 :)
                     have q28 := Transfer.tr_all _ _ (fun a => ∀ (b c : Hy α), a ≤ b → b ≤ c → a ≤ c) (fun i a => ∀ (b c : α), a ≤ b → b ≤ c → a ≤ c) q1 q27
                     exact Transfer.finish _ _ q28 (fun (q29 : ShelfModel.Sample) => q0))); exact Preorder.le_trans
  lt := (· < ·)
  lt_iff_le_not_ge := by (suffices q0 : ∀ (a b : α), a < b ↔ a ≤ b ∧ ¬b ≤ a from (by
                             set_option backward.isDefEq.respectTransparency false in
                             rename_i qi1
                             have q1 := @Transfer.tr_std ShelfModel.Stage.first (Type u) α
                             have q20 := fun (q2 : Hy α) (q3 : Reidx ShelfModel.Stage.first) (q4 : ShelfModel.Sample → α) (q5 : Rep q3.stage q2 q4) => have q18 := (fun (q6 : Hy α) (q7 : Reidx q3.stage) (q8 : ShelfModel.Sample → α)
                               (q9 : Rep q7.stage q6 q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ (fun i => q4 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q5 q7) :);
                               have q11 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q6 _ q8 q10 q9 :); have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q11 :); have q13 := (Transfer.Prog.models_push _
                               (fun ρ => α) (fixed α) _ q6 _ q8 (@Transfer.Prog.models_empty q7.stage) q9 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ (fun i => q4 (q7.run i)) q13 (Rep.reidx q5 q7) :);
                               have q15 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q14 :); have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q11 :); have q17 := (Transfer.tr_and _ _ _ _ q16
                               (Transfer.tr_not _ _ q15) :); (Transfer.tr_iff _ _ _ _ q12 q17 :) :); (Transfer.tr_all _ _ (fun b => q2 < b ↔ q2 ≤ b ∧ ¬b ≤ q2) (fun i b => q4 i < b ↔ q4 i ≤ b ∧ ¬b ≤ q4 i) (@Transfer.tr_std q3.stage
                                                                                                        (Type u) α) q18 :)
                             have q21 := Transfer.tr_all _ _ (fun a => ∀ (b : Hy α), a < b ↔ a ≤ b ∧ ¬b ≤ a) (fun i a => ∀ (b : α), a < b ↔ a ≤ b ∧ ¬b ≤ a) q1 q20
                             exact Transfer.finish _ _ q21 (fun (q22 : ShelfModel.Sample) => q0))); exact Preorder.lt_iff_le_not_ge

instance [PartialOrder α] : PartialOrder (Hy α) where
  le_antisymm := by (suffices q0 : ∀ (a b : α), a ≤ b → b ≤ a → a = b from (by
                        set_option backward.isDefEq.respectTransparency false in
                        rename_i qi1
                        have q1 := @Transfer.tr_std ShelfModel.Stage.first (Type u) α
                        have q19 := fun (q2 : Hy α) (q3 : Reidx ShelfModel.Stage.first) (q4 : ShelfModel.Sample → α) (q5 : Rep q3.stage q2 q4) => have q17 := (fun (q6 : Hy α) (q7 : Reidx q3.stage) (q8 : ShelfModel.Sample → α)
                          (q9 : Rep q7.stage q6 q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ (fun i => q4 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q5 q7) :);
                          have q11 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q6 _ q8 q10 q9 :); have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => α)
                          (fixed α) _ q6 _ q8 (@Transfer.Prog.models_empty q7.stage) q9 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ (fun i => q4 (q7.run i)) q13 (Rep.reidx q5 q7) :);
                          have q15 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q14 :); have q16 := (Transfer.tr_arrow _ _ _ _ q15 (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx q5 q7) q9) :); (Transfer.tr_arrow _ _ _ _ q12 q16 :) :);
                          (Transfer.tr_all _ _ (fun b => q2 ≤ b → b ≤ q2 → q2 = b) (fun i b => q4 i ≤ b → b ≤ q4 i → q4 i = b) (@Transfer.tr_std q3.stage (Type u) α) q17 :)
                        have q20 := Transfer.tr_all _ _ (fun a => ∀ (b : Hy α), a ≤ b → b ≤ a → a = b) (fun i a => ∀ (b : α), a ≤ b → b ≤ a → a = b) q1 q19
                        exact Transfer.finish _ _ q20 (fun (q21 : ShelfModel.Sample) => q0))); exact PartialOrder.le_antisymm

set_option maxHeartbeats 4000000 in
instance [LinearOrder α] : LinearOrder (Hy α) where
  le_total := by (suffices q0 : ∀ (a b : α), a ≤ b ∨ b ≤ a from (by
                     set_option backward.isDefEq.respectTransparency false in
                     rename_i qi1
                     have q1 := @Transfer.tr_std ShelfModel.Stage.first (Type u) α
                     have q18 := fun (q2 : Hy α) (q3 : Reidx ShelfModel.Stage.first) (q4 : ShelfModel.Sample → α) (q5 : Rep q3.stage q2 q4) => have q16 := (fun (q6 : Hy α) (q7 : Reidx q3.stage) (q8 : ShelfModel.Sample → α)
                       (q9 : Rep q7.stage q6 q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ (fun i => q4 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q5 q7) :);
                       have q11 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q6 _ q8 q10 q9 :); have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => α)
                       (fixed α) _ q6 _ q8 (@Transfer.Prog.models_empty q7.stage) q9 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ (fun i => q4 (q7.run i)) q13 (Rep.reidx q5 q7) :);
                       have q15 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q14 :); (Transfer.tr_or _ _ _ _ q12 q15 :) :);
                       (@Transfer.tr_all q3.stage (fixed α) (fun i => α) (fun b => q2 ≤ b ∨ b ≤ q2) (fun i b => q4 i ≤ b ∨ b ≤ q4 i) (@Transfer.tr_std q3.stage (Type u) α) q16 :)
                     have q19 := Transfer.tr_all _ _ (fun a => ∀ (b : Hy α), a ≤ b ∨ b ≤ a) (fun i a => ∀ (b : α), a ≤ b ∨ b ≤ a) q1 q18
                     exact Transfer.finish _ _ q19 (fun (q20 : ShelfModel.Sample) => q0))); exact LinearOrder.le_total
  min := Min.min
  max := Max.max
  toDecidableLE := fun _ _ => Classical.propDecidable _
  min_def := by
    (suffices q0 : ∀ (a : α), ∀ (b : α), @Eq α (min a b) (@ite α (a ≤ b) (Classical.propDecidable (a ≤ b)) a b) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        have q1 := @Transfer.tr_std ShelfModel.Stage.first (Type u) α
        have q36 := fun (q2 : Hy α) (q3 : Reidx ShelfModel.Stage.first) (q4 : ShelfModel.Sample → α) (q5 : Rep q3.stage q2 q4) => have q34 := (fun (q6 : Hy α) (q7 : Reidx q3.stage) (q8 : ShelfModel.Sample → α) (q9 : Rep q7.stage q6 q8) =>
          have q22 := (fun (q10 : ShelfModel.Stage) => have q20 := (fun (q11 : ShelfModel.Sample → α) (q12 : Rep q10 q2 q11) => have q15 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q11
          (@Transfer.Prog.models_empty q10) q12 :); have q18 := (fun (q13 : ShelfModel.Sample → α) (q14 : Rep q10 q6 q13) => have q16 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q6 _ q13 q15 q14 :);
          have q17 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => min ρ.1.2 ρ.2) _ (fixed α) _ q16 (@Transfer.tr_std q10 (Type u) α) :); (Transfer.doneBase q10 _ q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10
          (Type u) α) q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 (Type u) α) q20 :) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ (fun i => q4 (q7.run i))
          (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q5 q7) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q6 _ q8 q23 q9 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q22) _ q24 :);
          have q26 := (@ite_internal (fixed α) (q2 ≤ q6) (Classical.propDecidable (q2 ≤ q6)) q2 q6 :); have q27 := (@icond._proof_1 (fixed α) (truthData (q2 ≤ q6)) q2 q6 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type u)
          (GermKit.U.standard (Type u)) _ (fixed α) _ (fun i => α) (@Transfer.Prog.models_empty q7.stage) (@Transfer.tr_std q7.stage (Type u) α) :); have q29 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q24 :);
          have q30 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (truthData (q2 ≤ q6)) _ (fun i => q4 (q7.run i) ≤ q8 i) q28 (Transfer.rep_truthData _ _ q29) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2)
          (fixed α) _ q2 _ (fun i => q4 (q7.run i)) q30 (Rep.reidx q5 q7) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed α) _ q6 _ q8 q31 q9 :); have q33 := (Transfer.rep_rewrite _ _ _ q26 _ _
          (Transfer.Prog.rep_read _ _ _ _ _ q27 _ q32) :); (Transfer.tr_eq _ _ _ _ _ _ q25 q33 :) :);
          (@Transfer.tr_all q3.stage (fixed α) (fun i => α) (fun b => min q2 b = @ite _ (q2 ≤ b) (Classical.propDecidable (q2 ≤ b)) q2 b) (fun (i : ShelfModel.Sample) => fun (b : α) => @Eq α (min (q4 i) b) (@ite α (q4 i ≤ b)
             (Classical.propDecidable (q4 i ≤ b)) (q4 i) b)) (@Transfer.tr_std q3.stage (Type u) α) q34 :)
        have q37 := Transfer.tr_all _ _ (fun a => ∀ (b : Hy α), min a b = @ite _ (a ≤ b) (Classical.propDecidable (a ≤ b)) a b) (fun (i : ShelfModel.Sample) => fun (a : α) => ∀ (b : α), @Eq α (min a b) (@ite α (a ≤ b)
          (Classical.propDecidable (a ≤ b)) a b)) q1 q36
        exact Transfer.finish _ _ q37 (fun (q38 : ShelfModel.Sample) => q0)))
    intro a b
    rw [LinearOrder.min_def]
    congr
  max_def := by
    (suffices q0 : ∀ (a : α), ∀ (b : α), @Eq α (max a b) (@ite α (a ≤ b) (Classical.propDecidable (a ≤ b)) b a) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        have q1 := @Transfer.tr_std ShelfModel.Stage.first (Type u) α
        have q36 := fun (q2 : Hy α) (q3 : Reidx ShelfModel.Stage.first) (q4 : ShelfModel.Sample → α) (q5 : Rep q3.stage q2 q4) => have q34 := (fun (q6 : Hy α) (q7 : Reidx q3.stage) (q8 : ShelfModel.Sample → α) (q9 : Rep q7.stage q6 q8) =>
          have q22 := (fun (q10 : ShelfModel.Stage) => have q20 := (fun (q11 : ShelfModel.Sample → α) (q12 : Rep q10 q2 q11) => have q15 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q11
          (@Transfer.Prog.models_empty q10) q12 :); have q18 := (fun (q13 : ShelfModel.Sample → α) (q14 : Rep q10 q6 q13) => have q16 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q6 _ q13 q15 q14 :);
          have q17 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => max ρ.1.2 ρ.2) _ (fixed α) _ q16 (@Transfer.tr_std q10 (Type u) α) :); (Transfer.doneBase q10 _ q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10
          (Type u) α) q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 (Type u) α) q20 :) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ (fun i => q4 (q7.run i))
          (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q5 q7) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q6 _ q8 q23 q9 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q22) _ q24 :);
          have q26 := (@ite_internal (fixed α) (q2 ≤ q6) (Classical.propDecidable (q2 ≤ q6)) q6 q2 :); have q27 := (@icond._proof_1 (fixed α) (truthData (q2 ≤ q6)) q6 q2 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type u)
          (GermKit.U.standard (Type u)) _ (fixed α) _ (fun i => α) (@Transfer.Prog.models_empty q7.stage) (@Transfer.tr_std q7.stage (Type u) α) :); have q29 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q24 :);
          have q30 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (truthData (q2 ≤ q6)) _ (fun i => q4 (q7.run i) ≤ q8 i) q28 (Transfer.rep_truthData _ _ q29) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2)
          (fixed α) _ q6 _ q8 q30 q9 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed α) _ q2 _ (fun i => q4 (q7.run i)) q31 (Rep.reidx q5 q7) :); have q33 := (Transfer.rep_rewrite _ _ _ q26 _ _
          (Transfer.Prog.rep_read _ _ _ _ _ q27 _ q32) :); (Transfer.tr_eq _ _ _ _ _ _ q25 q33 :) :);
          (@Transfer.tr_all q3.stage (fixed α) (fun i => α) (fun b => max q2 b = @ite _ (q2 ≤ b) (Classical.propDecidable (q2 ≤ b)) b q2) (fun (i : ShelfModel.Sample) => fun (b : α) => @Eq α (max (q4 i) b) (@ite α (q4 i ≤ b)
             (Classical.propDecidable (q4 i ≤ b)) b (q4 i))) (@Transfer.tr_std q3.stage (Type u) α) q34 :)
        have q37 := Transfer.tr_all _ _ (fun a => ∀ (b : Hy α), max a b = @ite _ (a ≤ b) (Classical.propDecidable (a ≤ b)) b a) (fun (i : ShelfModel.Sample) => fun (a : α) => ∀ (b : α), @Eq α (max a b) (@ite α (a ≤ b)
          (Classical.propDecidable (a ≤ b)) b a)) q1 q36
        exact Transfer.finish _ _ q37 (fun (q38 : ShelfModel.Sample) => q0)))
    intro a b
    rw [LinearOrder.max_def]
    congr

instance [AddCommMonoid α] [PartialOrder α] [IsOrderedAddMonoid α] : IsOrderedAddMonoid (Hy α) where
  add_le_add_left := by (suffices q0 : ∀ (a : α), ∀ (b : α), (a ≤ b) → ∀ (c : α), @LE.le α _ (@HAdd.hAdd α α α (@instHAdd α (@AddSemigroup.toAdd α _)) a c) (@HAdd.hAdd α α α (@instHAdd α (@AddSemigroup.toAdd α _)) b c) from (by
                            set_option backward.isDefEq.respectTransparency false in
                            rename_i qi1 qi2 _
                            have q1 := @Transfer.tr_std ShelfModel.Stage.first (Type u) α
                            have q54 := fun (q2 : Hy α) (q3 : Reidx ShelfModel.Stage.first) (q4 : ShelfModel.Sample → α) (q5 : Rep q3.stage q2 q4) => have q52 := (fun (q6 : Hy α) (q7 : Reidx q3.stage) (q8 : ShelfModel.Sample → α)
                              (q9 : Rep q7.stage q6 q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ (fun i => q4 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q5 q7) :);
                              have q11 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q6 _ q8 q10 q9 :); have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q11 :); have q50 := (fun (q13 : Hy α)
                              (q14 : Reidx q7.stage) (q15 : ShelfModel.Sample → α) (q16 : Rep q14.stage q13 q15) => have q29 := (fun (q17 : ShelfModel.Stage) => have q27 := (fun (q18 : ShelfModel.Sample → α) (q19 : Rep q17 q2 q18) =>
                              have q22 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q18 (@Transfer.Prog.models_empty q17) q19 :); have q25 := (fun (q20 : ShelfModel.Sample → α) (q21 : Rep q17 q13 q20) =>
                              have q23 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q13 _ q20 q22 q21 :); have q24 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 + ρ.2) _ (fixed α) _ q23 (@Transfer.tr_std q17
                              (Type u) α) :); (Transfer.doneBase q17 _ q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17 (Type u) α) q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17
                              (Type u) α) q27 :) :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q29) _ (@Transfer.Prog.models_push _ _ _ _ _ q13 _ q15 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q2 _ _
                              (@Transfer.Prog.models_empty q14.stage) (@Rep.reidx _ _ _ q2 _ (Rep.reidx q5 q7) q14)) q16) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (q2 + q13) _ (fun i => q4 (q7.run
                              (q14.run i)) + q15 i) (@Transfer.Prog.models_empty q14.stage) q30 :); have q44 := (fun (q32 : ShelfModel.Stage) => have q42 := (fun (q33 : ShelfModel.Sample → α) (q34 : Rep q32 q6 q33) =>
                              have q37 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q6 _ q33 (@Transfer.Prog.models_empty q32) q34 :); have q40 := (fun (q35 : ShelfModel.Sample → α) (q36 : Rep q32 q13 q35) =>
                              have q38 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q13 _ q35 q37 q36 :); have q39 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 + ρ.2) _ (fixed α) _ q38 (@Transfer.tr_std q32
                              (Type u) α) :); (Transfer.doneBase q32 _ q39 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q32 (Type u) α) q40 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q32
                              (Type u) α) q42 :) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q6 _ (fun i => q8 (q14.run i)) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q9 q14) :);
                              have q46 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q13 _ q15 q45 q16 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q44) _ q46 :);
                              have q48 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (q6 + q13) _ (fun i => q8 (q14.run i) + q15 i) q31 q47 :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q48 :) :);
                              have q51 := (@Transfer.tr_all q7.stage (fixed α) (fun i => α) (fun c => q2 + c ≤ q6 + c) (fun i c => q4 (q7.run i) + c ≤ q8 i + c) (@Transfer.tr_std q7.stage (Type u) α) q50 :);
                              (Transfer.tr_arrow _ _ _ _ q12 q51 :) :); (Transfer.tr_all _ _ (fun b => q2 ≤ b → ∀ (c : Hy α), q2 + c ≤ b + c) (fun i b => q4 i ≤ b → ∀ (c : α), q4 i + c ≤ b + c) (@Transfer.tr_std q3.stage (Type u) α) q52 :)
                            have q55 := Transfer.tr_all _ _ (fun a => ∀ (b : Hy α), a ≤ b → ∀ (c : Hy α), a + c ≤ b + c) (fun i a => ∀ (b : α), a ≤ b → ∀ (c : α), a + c ≤ b + c) q1 q54
                            exact Transfer.finish _ _ q55 (fun (q56 : ShelfModel.Sample) => q0))); exact IsOrderedAddMonoid.add_le_add_left

instance [AddCommMonoid α] [PartialOrder α] [IsOrderedCancelAddMonoid α] : IsOrderedCancelAddMonoid (Hy α) where
  le_of_add_le_add_left := by (suffices q0 : ∀ (a : α), ∀ (b : α), ∀ (c : α), (@LE.le α _ (@HAdd.hAdd α α α (@instHAdd α (@AddSemigroup.toAdd α _)) a b) (@HAdd.hAdd α α α (@instHAdd α (@AddSemigroup.toAdd α _)) a c)) → b ≤ c from (by
                                  set_option backward.isDefEq.respectTransparency false in
                                  rename_i qi1 qi2 _
                                  have q1 := @Transfer.tr_std ShelfModel.Stage.first (Type u) α
                                  have q54 := fun (q2 : Hy α) (q3 : Reidx ShelfModel.Stage.first) (q4 : ShelfModel.Sample → α) (q5 : Rep q3.stage q2 q4) => have q52 := (fun (q6 : Hy α) (q7 : Reidx q3.stage) (q8 : ShelfModel.Sample → α)
                                    (q9 : Rep q7.stage q6 q8) => have q26 := (fun (q14 : ShelfModel.Stage) => have q24 := (fun (q15 : ShelfModel.Sample → α) (q16 : Rep q14 q2 q15) => have q19 := (Transfer.Prog.models_push _ (fun ρ => α)
                                    (fixed α) _ q2 _ q15 (@Transfer.Prog.models_empty q14) q16 :); have q22 := (fun (q17 : ShelfModel.Sample → α) (q18 : Rep q14 q6 q17) => have q20 := (Transfer.Prog.models_push _ (fun ρ => α)
                                    (fixed α) _ q6 _ q17 q19 q18 :); have q21 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 + ρ.2) _ (fixed α) _ q20 (@Transfer.tr_std q14 (Type u) α) :); (Transfer.doneBase q14 _ q21 :) :);
                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 (Type u) α) q22 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 (Type u) α) q24 :) :); have q50 := (fun (q10 : Hy α)
                                    (q11 : Reidx q7.stage) (q12 : ShelfModel.Sample → α) (q13 : Rep q11.stage q10 q12) => have q27 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ (fun i => q4 (q7.run (q11.run i)))
                                    (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q5 q7) q11) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q6 _ (fun i => q8 (q11.run i)) q27 (Rep.reidx q9 q11) :);
                                    have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q26) _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (q2 + q6) _ (fun i => q4 (q7.run (q11.run i)) + q8
                                    (q11.run i)) (@Transfer.Prog.models_empty q11.stage) q29 :); have q43 := (fun (q31 : ShelfModel.Stage) => have q41 := (fun (q32 : ShelfModel.Sample → α) (q33 : Rep q31 q2 q32) =>
                                    have q36 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q32 (@Transfer.Prog.models_empty q31) q33 :); have q39 := (fun (q34 : ShelfModel.Sample → α) (q35 : Rep q31 q10 q34) =>
                                    have q37 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q10 _ q34 q36 q35 :); have q38 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 + ρ.2) _ (fixed α) _ q37 (@Transfer.tr_std q31
                                    (Type u) α) :); (Transfer.doneBase q31 _ q38 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 (Type u) α) q39 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31
                                    (Type u) α) q41 :) :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q43) _ (@Transfer.Prog.models_push _ _ _ _ _ q10 _ q12 q27 q13) :); have q45 := (Transfer.Prog.models_push _
                                    (fun ρ => α) (fixed α) _ (q2 + q10) _ (fun i => q4 (q7.run (q11.run i)) + q12 i) q30 q44 :); have q46 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q45 :);
                                    have q47 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q6 _ (fun i => q8 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q9 q11) :); have q48 := (Transfer.Prog.models_push _
                                    (fun ρ => α) (fixed α) _ q10 _ q12 q47 q13 :); have q49 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q48 :); (Transfer.tr_arrow _ _ _ _ q46 q49 :) :); (Transfer.tr_all _ _ (fun c =>
                                    q2 + q6 ≤ q2 + c → q6 ≤ c) (fun i c => q4 (q7.run i) + q8 i ≤ q4 (q7.run i) + c → q8 i ≤ c) (@Transfer.tr_std q7.stage (Type u) α) q50 :) :);
                                    (Transfer.tr_all _ _ (fun b => ∀ (c : Hy α), q2 + b ≤ q2 + c → b ≤ c) (fun i b => ∀ (c : α), q4 i + b ≤ q4 i + c → b ≤ c) (@Transfer.tr_std q3.stage (Type u) α) q52 :)
                                  have q55 := Transfer.tr_all _ _ (fun a => ∀ (b c : Hy α), a + b ≤ a + c → b ≤ c) (fun i a => ∀ (b c : α), a + b ≤ a + c → b ≤ c) q1 q54
                                  exact Transfer.finish _ _ q55 (fun (q56 : ShelfModel.Sample) => q0))); exact IsOrderedCancelAddMonoid.le_of_add_le_add_left

instance [Zero α] [One α] [LE α] [ZeroLEOneClass α] : ZeroLEOneClass (Hy α) where
  zero_le_one := by (suffices q0 : @LE.le α _ 0 1 from (by
                        set_option backward.isDefEq.respectTransparency false in
                        rename_i qi1 qi2 qi3 _
                        have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                        have q2 := Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ 0 _ (fun i => 0) q1 (@Transfer.tr_std ShelfModel.Stage.first α 0)
                        have q3 := Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ 1 _ (fun i => 1) q2 (@Transfer.tr_std ShelfModel.Stage.first α 1)
                        have q4 := Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q3
                        exact Transfer.finish _ _ q4 (fun (q5 : ShelfModel.Sample) => q0))); exact ZeroLEOneClass.zero_le_one

instance [Semiring α] [PartialOrder α] [IsStrictOrderedRing α] : IsStrictOrderedRing (Hy α) where
  mul_lt_mul_of_pos_left := by (suffices q0 : ∀ ⦃a : α⦄, (@LT.lt α _ (@OfNat.ofNat α (nat_lit 0) (@Zero.toOfNat0 α (@AddZero.toZero α (@AddZeroClass.toAddZero α (@AddMonoid.toAddZeroClass α
                                  (@AddCommMonoid.toAddMonoid α _)))))) a) → ∀ ⦃b : α⦄, ∀ ⦃c : α⦄, (b < c) → @LT.lt α _ (@HMul.hMul α α α (@instHMul α (@MulOne.toMul α (@MulOneClass.toMulOne α (@Monoid.toMulOneClass α
                                  (@MonoidWithZero.toMonoid α _))))) a b) (@HMul.hMul α α α (@instHMul α (@MulOne.toMul α (@MulOneClass.toMulOne α (@Monoid.toMulOneClass α (@MonoidWithZero.toMonoid α _))))) a c) from (by
                                   set_option backward.isDefEq.respectTransparency false in
                                   rename_i qi1 qi2 _
                                   have q1 := @Transfer.tr_std ShelfModel.Stage.first (Type u) α
                                   have q57 := fun (q2 : Hy α) (q3 : Reidx ShelfModel.Stage.first) (q4 : ShelfModel.Sample → α) (q5 : Rep q3.stage q2 q4) => have q6 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ 0 _ (fun i => 0)
                                     (@Transfer.Prog.models_empty q3.stage) (@Transfer.tr_std q3.stage α 0) :); have q7 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q4 q6 q5 :); have q8 := (Transfer.Prog.tr_readProp _
                                     (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :); have q55 := (fun (q9 : Hy α) (q10 : Reidx q3.stage) (q11 : ShelfModel.Sample → α) (q12 : Rep q10.stage q9 q11) => have q32 := (fun (q20 : ShelfModel.Stage) =>
                                     have q30 := (fun (q21 : ShelfModel.Sample → α) (q22 : Rep q20 q2 q21) => have q25 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q21 (@Transfer.Prog.models_empty q20) q22 :);
                                     have q28 := (fun (q23 : ShelfModel.Sample → α) (q24 : Rep q20 q9 q23) => have q26 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q9 _ q23 q25 q24 :); have q27 := (Transfer.Prog.fits _ (fun ρ =>
                                     α) (fun ρ => ρ.1.2 * ρ.2) _ (fixed α) _ q26 (@Transfer.tr_std q20 (Type u) α) :); (Transfer.doneBase q20 _ q27 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20 (Type u) α) q28 :) :);
                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20 (Type u) α) q30 :) :); have q53 := (fun (q13 : Hy α) (q14 : Reidx q10.stage) (q15 : ShelfModel.Sample → α) (q16 : Rep q14.stage q13 q15) =>
                                     have q17 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q9 _ (fun i => q11 (q14.run i)) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q12 q14) :); have q18 := (Transfer.Prog.models_push _
                                     (fun ρ => α) (fixed α) _ q13 _ q15 q17 q16 :); have q19 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q18 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ (fun i =>
                                     q4 (q10.run (q14.run i))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx q5 q10) q14) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q9 _ (fun i => q11
                                     (q14.run i)) q33 (Rep.reidx q12 q14) :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q32) _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (q2 * q9) _
                                     (fun i => q4 (q10.run (q14.run i)) * q11 (q14.run i)) (@Transfer.Prog.models_empty q14.stage) q35 :); have q49 := (fun (q37 : ShelfModel.Stage) => have q47 := (fun (q38 : ShelfModel.Sample → α)
                                     (q39 : Rep q37 q2 q38) => have q42 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q38 (@Transfer.Prog.models_empty q37) q39 :); have q45 := (fun (q40 : ShelfModel.Sample → α)
                                     (q41 : Rep q37 q13 q40) => have q43 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q13 _ q40 q42 q41 :); have q44 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 * ρ.2) _ (fixed α) _ q43
                                     (@Transfer.tr_std q37 (Type u) α) :); (Transfer.doneBase q37 _ q44 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q37 (Type u) α) q45 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                     (@Transfer.tr_std q37 (Type u) α) q47 :) :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q49) _ (@Transfer.Prog.models_push _ _ _ _ _ q13 _ q15 q33 q16) :);
                                     have q51 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (q2 * q13) _ (fun i => q4 (q10.run (q14.run i)) * q15 i) q36 q50 :); have q52 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                     ρ.1.2 < ρ.2) _ _ q51 :); (Transfer.tr_arrow _ _ _ _ q19 q52 :) :); (Transfer.tr_all _ _ (fun ⦃c⦄ => q9 < c → q2 * q9 < q2 * c) (fun i ⦃c⦄ => q11 i < c → q4 (q10.run i) * q11 i < q4 (q10.run i) * c)
                                     (@Transfer.tr_std q10.stage (Type u) α) q53 :) :); have q56 := (Transfer.tr_all _ _ (fun ⦃b⦄ => ∀ ⦃c : Hy α⦄, b < c → q2 * b < q2 * c) (fun i ⦃b⦄ => ∀ ⦃c : α⦄, b < c → q4 i * b < q4 i * c)
                                     (@Transfer.tr_std q3.stage (Type u) α) q55 :); (Transfer.tr_arrow _ _ _ _ q8 q56 :)
                                   have q58 := Transfer.tr_all _ _ (fun ⦃a⦄ => 0 < a → ∀ ⦃b c : Hy α⦄, b < c → a * b < a * c) (fun i ⦃a⦄ => 0 < a → ∀ ⦃b c : α⦄, b < c → a * b < a * c) q1 q57
                                   exact Transfer.finish _ _ q58 (fun (q59 : ShelfModel.Sample) => q0))); exact PosMulStrictMono.mul_lt_mul_of_pos_left
  mul_lt_mul_of_pos_right := by (suffices q0 : ∀ ⦃c : α⦄, (@LT.lt α _ (@OfNat.ofNat α (nat_lit 0) (@Zero.toOfNat0 α (@AddZero.toZero α (@AddZeroClass.toAddZero α (@AddMonoid.toAddZeroClass α
                                   (@AddCommMonoid.toAddMonoid α _)))))) c) → ∀ ⦃a : α⦄, ∀ ⦃b : α⦄, (a < b) → @LT.lt α _ (@HMul.hMul α α α (@instHMul α (@MulOne.toMul α (@MulOneClass.toMulOne α (@Monoid.toMulOneClass α
                                   (@MonoidWithZero.toMonoid α _))))) a c) (@HMul.hMul α α α (@instHMul α (@MulOne.toMul α (@MulOneClass.toMulOne α (@Monoid.toMulOneClass α (@MonoidWithZero.toMonoid α _))))) b c) from (by
                                    set_option backward.isDefEq.respectTransparency false in
                                    rename_i qi1 qi2 _
                                    have q1 := @Transfer.tr_std ShelfModel.Stage.first (Type u) α
                                    have q58 := fun (q2 : Hy α) (q3 : Reidx ShelfModel.Stage.first) (q4 : ShelfModel.Sample → α) (q5 : Rep q3.stage q2 q4) => have q6 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ 0 _ (fun i => 0)
                                      (@Transfer.Prog.models_empty q3.stage) (@Transfer.tr_std q3.stage α 0) :); have q7 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q4 q6 q5 :); have q8 := (Transfer.Prog.tr_readProp _
                                      (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :); have q56 := (fun (q9 : Hy α) (q10 : Reidx q3.stage) (q11 : ShelfModel.Sample → α) (q12 : Rep q10.stage q9 q11) => have q32 := (fun (q20 : ShelfModel.Stage) =>
                                      have q30 := (fun (q21 : ShelfModel.Sample → α) (q22 : Rep q20 q9 q21) => have q25 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q9 _ q21 (@Transfer.Prog.models_empty q20) q22 :);
                                      have q28 := (fun (q23 : ShelfModel.Sample → α) (q24 : Rep q20 q2 q23) => have q26 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q23 q25 q24 :); have q27 := (Transfer.Prog.fits _
                                      (fun ρ => α) (fun ρ => ρ.1.2 * ρ.2) _ (fixed α) _ q26 (@Transfer.tr_std q20 (Type u) α) :); (Transfer.doneBase q20 _ q27 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20
                                      (Type u) α) q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20 (Type u) α) q30 :) :); have q54 := (fun (q13 : Hy α) (q14 : Reidx q10.stage) (q15 : ShelfModel.Sample → α)
                                      (q16 : Rep q14.stage q13 q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q9 _ (fun i => q11 (q14.run i)) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q12 q14) :);
                                      have q18 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q13 _ q15 q17 q16 :); have q19 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q18 :);
                                      have q33 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ (fun i => q4 (q10.run (q14.run i))) q17 (Rep.reidx (Rep.reidx q5 q10) q14) :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _
                                      (Transfer.doneClose _ _ q32) _ q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (q9 * q2) _ (fun i => q11 (q14.run i) * q4 (q10.run (q14.run i)))
                                      (@Transfer.Prog.models_empty q14.stage) q34 :); have q48 := (fun (q36 : ShelfModel.Stage) => have q46 := (fun (q37 : ShelfModel.Sample → α) (q38 : Rep q36 q13 q37) =>
                                      have q41 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q13 _ q37 (@Transfer.Prog.models_empty q36) q38 :); have q44 := (fun (q39 : ShelfModel.Sample → α) (q40 : Rep q36 q2 q39) =>
                                      have q42 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q39 q41 q40 :); have q43 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 * ρ.2) _ (fixed α) _ q42 (@Transfer.tr_std q36
                                      (Type u) α) :); (Transfer.doneBase q36 _ q43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q36 (Type u) α) q44 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q36
                                      (Type u) α) q46 :) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q13 _ q15 (@Transfer.Prog.models_empty q14.stage) q16 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => α)
                                      (fixed α) _ q2 _ (fun i => q4 (q10.run (q14.run i))) q49 (Rep.reidx (Rep.reidx q5 q10) q14) :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q48) _ q50 :);
                                      have q52 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (q13 * q2) _ (fun i => q15 i * q4 (q10.run (q14.run i))) q35 q51 :); have q53 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                      ρ.1.2 < ρ.2) _ _ q52 :); (Transfer.tr_arrow _ _ _ _ q19 q53 :) :); (Transfer.tr_all _ _ (fun ⦃b⦄ => q9 < b → q9 * q2 < b * q2) (fun i ⦃b⦄ => q11 i < b → q11 i * q4 (q10.run i) < b * q4 (q10.run i))
                                      (@Transfer.tr_std q10.stage (Type u) α) q54 :) :); have q57 := (Transfer.tr_all _ _ (fun ⦃a⦄ => ∀ ⦃b : Hy α⦄, a < b → a * q2 < b * q2) (fun i ⦃a⦄ => ∀ ⦃b : α⦄, a < b → a * q4 i < b * q4 i)
                                      (@Transfer.tr_std q3.stage (Type u) α) q56 :); (Transfer.tr_arrow _ _ _ _ q8 q57 :)
                                    have q59 := Transfer.tr_all _ _ (fun ⦃c⦄ => 0 < c → ∀ ⦃a b : Hy α⦄, a < b → a * c < b * c) (fun i ⦃c⦄ => 0 < c → ∀ ⦃a b : α⦄, a < b → a * c < b * c) q1 q58
                                    exact Transfer.finish _ _ q59 (fun (q60 : ShelfModel.Sample) => q0))); exact MulPosStrictMono.mul_lt_mul_of_pos_right

instance [Add α] [LE α] [ExistsAddOfLE α] : ExistsAddOfLE (Hy α) where
  exists_add_of_le := by (suffices q0 : ∀ {a b : α}, a ≤ b → ∃ c, b = a + c from (by
                             set_option backward.isDefEq.respectTransparency false in
                             rename_i qi1 qi2 _
                             have q1 := @Transfer.tr_std ShelfModel.Stage.first (Type u) α
                             have q36 := fun (q2 : Hy α) (q3 : Reidx ShelfModel.Stage.first) (q4 : ShelfModel.Sample → α) (q5 : Rep q3.stage q2 q4) => have q34 := (fun (q6 : Hy α) (q7 : Reidx q3.stage) (q8 : ShelfModel.Sample → α)
                               (q9 : Rep q7.stage q6 q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ (fun i => q4 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q5 q7) :);
                               have q11 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q6 _ q8 q10 q9 :); have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q11 :); have q32 := (fun (q13 : Hy α)
                               (q14 : Reidx q7.stage) (q15 : ShelfModel.Sample → α) (q16 : Rep q14.stage q13 q15) => have q29 := (fun (q17 : ShelfModel.Stage) => have q27 := (fun (q18 : ShelfModel.Sample → α) (q19 : Rep q17 q2 q18) =>
                               have q22 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q18 (@Transfer.Prog.models_empty q17) q19 :); have q25 := (fun (q20 : ShelfModel.Sample → α) (q21 : Rep q17 q13 q20) =>
                               have q23 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q13 _ q20 q22 q21 :); have q24 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 + ρ.2) _ (fixed α) _ q23 (@Transfer.tr_std q17
                               (Type u) α) :); (Transfer.doneBase q17 _ q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17 (Type u) α) q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17
                               (Type u) α) q27 :) :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q29) _ (@Transfer.Prog.models_push _ _ _ _ _ q13 _ q15 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q2 _ _
                               (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ q2 _ (Rep.reidx q5 q7) q14)) q16) :); (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx q9 q14) q30 :) :); have q33 := (@Transfer.tr_ex q7.stage (fixed α) (fun i => α)
                               (fun c => q6 = q2 + c) (fun i c => q8 i = q4 (q7.run i) + c) (@Transfer.tr_std q7.stage (Type u) α) q32 :); (Transfer.tr_arrow _ _ _ _ q12 q33 :) :);
                               (Transfer.tr_all _ _ (fun {b} => q2 ≤ b → ∃ c, b = q2 + c) (fun i {b} => q4 i ≤ b → ∃ c, b = q4 i + c) (@Transfer.tr_std q3.stage (Type u) α) q34 :)
                             have q37 := Transfer.tr_all _ _ (fun {a} => ∀ {b : Hy α}, a ≤ b → ∃ c, b = a + c) (fun i {a} => ∀ {b : α}, a ≤ b → ∃ c, b = a + c) q1 q36
                             exact @Transfer.finish _ _ _ q37 (fun (q38 : ShelfModel.Sample) => @q0))); exact ExistsAddOfLE.exists_add_of_le

instance [Add α] [LE α] [CanonicallyOrderedAdd α] : CanonicallyOrderedAdd (Hy α) where
  le_add_self := by (suffices q0 : ∀ (a b : α), a ≤ b + a from (by
                        set_option backward.isDefEq.respectTransparency false in
                        rename_i qi1 qi2 _
                        have q1 := @Transfer.tr_std ShelfModel.Stage.first (Type u) α
                        have q31 := fun (q2 : Hy α) (q3 : Reidx ShelfModel.Stage.first) (q4 : ShelfModel.Sample → α) (q5 : Rep q3.stage q2 q4) => have q29 := (fun (q6 : Hy α) (q7 : Reidx q3.stage) (q8 : ShelfModel.Sample → α)
                          (q9 : Rep q7.stage q6 q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ (fun i => q4 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q5 q7) :); have q23 := (fun
                          (q11 : ShelfModel.Stage) => have q21 := (fun (q12 : ShelfModel.Sample → α) (q13 : Rep q11 q6 q12) => have q16 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q6 _ q12
                          (@Transfer.Prog.models_empty q11) q13 :); have q19 := (fun (q14 : ShelfModel.Sample → α) (q15 : Rep q11 q2 q14) => have q17 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q14 q16 q15 :);
                          have q18 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 + ρ.2) _ (fixed α) _ q17 (@Transfer.tr_std q11 (Type u) α) :); (Transfer.doneBase q11 _ q18 :) :); (Transfer.dischargeFixed _ _ _ _ _
                          (@Transfer.tr_std q11 (Type u) α) q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 (Type u) α) q21 :) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q6 _ q8
                          (@Transfer.Prog.models_empty q7.stage) q9 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ (fun i => q4 (q7.run i)) q24 (Rep.reidx q5 q7) :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _
                          (Transfer.doneClose _ _ q23) _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (q6 + q2) _ (fun i => q8 i + q4 (q7.run i)) q10 q26 :); (Transfer.Prog.tr_readProp _ (fun ρ =>
                          ρ.1.2 ≤ ρ.2) _ _ q27 :) :); (@Transfer.tr_all q3.stage (fixed α) (fun i => α) (fun b => q2 ≤ b + q2) (fun i b => q4 i ≤ b + q4 i) (@Transfer.tr_std q3.stage (Type u) α) q29 :)
                        have q32 := Transfer.tr_all _ _ (fun a => ∀ (b : Hy α), a ≤ b + a) (fun i a => ∀ (b : α), a ≤ b + a) q1 q31
                        exact Transfer.finish _ _ q32 (fun (q33 : ShelfModel.Sample) => q0))); exact CanonicallyOrderedAdd.le_add_self
  le_self_add := by (suffices q0 : ∀ (a b : α), a ≤ a + b from (by
                        set_option backward.isDefEq.respectTransparency false in
                        rename_i qi1 qi2 _
                        have q1 := @Transfer.tr_std ShelfModel.Stage.first (Type u) α
                        have q30 := fun (q2 : Hy α) (q3 : Reidx ShelfModel.Stage.first) (q4 : ShelfModel.Sample → α) (q5 : Rep q3.stage q2 q4) => have q28 := (fun (q6 : Hy α) (q7 : Reidx q3.stage) (q8 : ShelfModel.Sample → α)
                          (q9 : Rep q7.stage q6 q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ (fun i => q4 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q5 q7) :); have q23 := (fun
                          (q11 : ShelfModel.Stage) => have q21 := (fun (q12 : ShelfModel.Sample → α) (q13 : Rep q11 q2 q12) => have q16 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q12
                          (@Transfer.Prog.models_empty q11) q13 :); have q19 := (fun (q14 : ShelfModel.Sample → α) (q15 : Rep q11 q6 q14) => have q17 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q6 _ q14 q16 q15 :);
                          have q18 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 + ρ.2) _ (fixed α) _ q17 (@Transfer.tr_std q11 (Type u) α) :); (Transfer.doneBase q11 _ q18 :) :); (Transfer.dischargeFixed _ _ _ _ _
                          (@Transfer.tr_std q11 (Type u) α) q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 (Type u) α) q21 :) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q6 _ q8 q10 q9 :);
                          have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q23) _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (q2 + q6) _ (fun i => q4 (q7.run i) + q8 i) q10 q25 :);
                          (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q26 :) :); (@Transfer.tr_all q3.stage (fixed α) (fun i => α) (fun b => q2 ≤ q2 + b) (fun i b => q4 i ≤ q4 i + b) (@Transfer.tr_std q3.stage (Type u) α) q28 :)
                        have q31 := Transfer.tr_all _ _ (fun a => ∀ (b : Hy α), a ≤ a + b) (fun i a => ∀ (b : α), a ≤ a + b) q1 q30
                        exact Transfer.finish _ _ q31 (fun (q32 : ShelfModel.Sample) => q0))); exact CanonicallyOrderedAdd.le_self_add

instance [Add α] [LE α] [Sub α] [OrderedSub α] : OrderedSub (Hy α) where
  tsub_le_iff_right := by (suffices q0 : ∀ (a b c : α), a - b ≤ c ↔ a ≤ c + b from (by
                              set_option backward.isDefEq.respectTransparency false in
                              rename_i qi1 qi2 qi3 _
                              have q1 := @Transfer.tr_std ShelfModel.Stage.first (Type u) α
                              have q55 := fun (q2 : Hy α) (q3 : Reidx ShelfModel.Stage.first) (q4 : ShelfModel.Sample → α) (q5 : Rep q3.stage q2 q4) => have q53 := (fun (q6 : Hy α) (q7 : Reidx q3.stage) (q8 : ShelfModel.Sample → α)
                                (q9 : Rep q7.stage q6 q8) => have q26 := (fun (q14 : ShelfModel.Stage) => have q24 := (fun (q15 : ShelfModel.Sample → α) (q16 : Rep q14 q2 q15) => have q19 := (Transfer.Prog.models_push _ (fun ρ => α)
                                (fixed α) _ q2 _ q15 (@Transfer.Prog.models_empty q14) q16 :); have q22 := (fun (q17 : ShelfModel.Sample → α) (q18 : Rep q14 q6 q17) => have q20 := (Transfer.Prog.models_push _ (fun ρ => α)
                                (fixed α) _ q6 _ q17 q19 q18 :); have q21 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 - ρ.2) _ (fixed α) _ q20 (@Transfer.tr_std q14 (Type u) α) :); (Transfer.doneBase q14 _ q21 :) :);
                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 (Type u) α) q22 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 (Type u) α) q24 :) :); have q51 := (fun (q10 : Hy α)
                                (q11 : Reidx q7.stage) (q12 : ShelfModel.Sample → α) (q13 : Rep q11.stage q10 q12) => have q27 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ (fun i => q4 (q7.run (q11.run i)))
                                (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q5 q7) q11) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q6 _ (fun i => q8 (q11.run i)) q27 (Rep.reidx q9 q11) :);
                                have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q26) _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (q2 - q6) _ (fun i => q4 (q7.run (q11.run i)) - q8
                                (q11.run i)) (@Transfer.Prog.models_empty q11.stage) q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q10 _ q12 q30 q13 :); have q32 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                ρ.1.2 ≤ ρ.2) _ _ q31 :); have q45 := (fun (q33 : ShelfModel.Stage) => have q43 := (fun (q34 : ShelfModel.Sample → α) (q35 : Rep q33 q10 q34) => have q38 := (Transfer.Prog.models_push _ (fun ρ => α)
                                (fixed α) _ q10 _ q34 (@Transfer.Prog.models_empty q33) q35 :); have q41 := (fun (q36 : ShelfModel.Sample → α) (q37 : Rep q33 q6 q36) => have q39 := (Transfer.Prog.models_push _ (fun ρ => α)
                                (fixed α) _ q6 _ q36 q38 q37 :); have q40 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 + ρ.2) _ (fixed α) _ q39 (@Transfer.tr_std q33 (Type u) α) :); (Transfer.doneBase q33 _ q40 :) :);
                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q33 (Type u) α) q41 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q33 (Type u) α) q43 :) :); have q46 := (Transfer.Prog.models_push _
                                (fun ρ => α) (fixed α) _ q10 _ q12 (@Transfer.Prog.models_empty q11.stage) q13 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q6 _ (fun i => q8 (q11.run i)) q46 (Rep.reidx q9 q11) :);
                                have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q45) _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (q10 + q6) _ (fun i => q12 i + q8
                                (q11.run i)) q27 q48 :); have q50 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q49 :); (Transfer.tr_iff _ _ _ _ q32 q50 :) :); (Transfer.tr_all _ _ (fun c => q2 - q6 ≤ c ↔ q2 ≤ c + q6)
                                (fun i c => q4 (q7.run i) - q8 i ≤ c ↔ q4 (q7.run i) ≤ c + q8 i) (@Transfer.tr_std q7.stage (Type u) α) q51 :) :);
                                (Transfer.tr_all _ _ (fun b => ∀ (c : Hy α), q2 - b ≤ c ↔ q2 ≤ c + b) (fun i b => ∀ (c : α), q4 i - b ≤ c ↔ q4 i ≤ c + b) (@Transfer.tr_std q3.stage (Type u) α) q53 :)
                              have q56 := Transfer.tr_all _ _ (fun a => ∀ (b c : Hy α), a - b ≤ c ↔ a ≤ c + b) (fun i a => ∀ (b c : α), a - b ≤ c ↔ a ≤ c + b) q1 q55
                              exact Transfer.finish _ _ q56 (fun (q57 : ShelfModel.Sample) => q0))); exact OrderedSub.tsub_le_iff_right

instance [Mul α] [Zero α] [NoZeroDivisors α] : NoZeroDivisors (Hy α) where
  eq_zero_or_eq_zero_of_mul_eq_zero := by (suffices q0 : ∀ {a b : α}, a * b = 0 → a = 0 ∨ b = 0 from (by
                                              set_option backward.isDefEq.respectTransparency false in
                                              rename_i qi1 qi2 _
                                              have q1 := @Transfer.tr_std ShelfModel.Stage.first (Type u) α
                                              have q32 := fun (q2 : Hy α) (q3 : Reidx ShelfModel.Stage.first) (q4 : ShelfModel.Sample → α) (q5 : Rep q3.stage q2 q4) => have q30 := (fun (q6 : Hy α) (q7 : Reidx q3.stage)
                                                (q8 : ShelfModel.Sample → α) (q9 : Rep q7.stage q6 q8) => have q22 := (fun (q10 : ShelfModel.Stage) => have q20 := (fun (q11 : ShelfModel.Sample → α) (q12 : Rep q10 q2 q11) =>
                                                have q15 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ q11 (@Transfer.Prog.models_empty q10) q12 :); have q18 := (fun (q13 : ShelfModel.Sample → α) (q14 : Rep q10 q6 q13) =>
                                                have q16 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q6 _ q13 q15 q14 :); have q17 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 * ρ.2) _ (fixed α) _ q16
                                                (@Transfer.tr_std q10 (Type u) α) :); (Transfer.doneBase q10 _ q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 (Type u) α) q18 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                (@Transfer.tr_std q10 (Type u) α) q20 :) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q2 _ (fun i => q4 (q7.run i)) (@Transfer.Prog.models_empty q7.stage)
                                                (Rep.reidx q5 q7) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q6 _ q8 q23 q9 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q22) _ q24 :);
                                                have q26 := (Transfer.tr_eq _ _ _ _ _ _ q25 (@Transfer.tr_std q7.stage α 0) :); have q27 := (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx q5 q7) (@Transfer.tr_std q7.stage α 0) :);
                                                have q28 := (Transfer.tr_eq _ _ _ _ _ _ q9 (@Transfer.tr_std q7.stage α 0) :); (Transfer.tr_arrow _ _ _ _ q26 (Transfer.tr_or _ _ _ _ q27 q28) :) :);
                                                (Transfer.tr_all _ _ (fun {b} => q2 * b = 0 → q2 = 0 ∨ b = 0) (fun i {b} => q4 i * b = 0 → q4 i = 0 ∨ b = 0) (@Transfer.tr_std q3.stage (Type u) α) q30 :)
                                              have q33 := Transfer.tr_all _ _ (fun {a} => ∀ {b : Hy α}, a * b = 0 → a = 0 ∨ b = 0) (fun i {a} => ∀ {b : α}, a * b = 0 → a = 0 ∨ b = 0) q1 q32
                                              exact @Transfer.finish _ _ _ q33 (fun (q34 : ShelfModel.Sample) => @q0))); exact NoZeroDivisors.eq_zero_or_eq_zero_of_mul_eq_zero

theorem internal_abs [LinearOrder α] [AddGroup α] (x : Hy α) :
    |x| = (Transfer.Prog.read ((_ : PUnit.{1}) × α) (fun ρ => α) (fun ρ => |(delta% ρ.2)|) (Transfer.Prog.push PUnit.{1} (fun ρ => α) (fixed α) Transfer.Prog.empty x) (fixed α) (by
              (set_option backward.isDefEq.respectTransparency false in
               rename_i qi1 qi2
               have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → α) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                 have q5 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => |ρ.2|) _ (fixed α) _ q4 (@Transfer.tr_std q1 (Type u) α) :); (Transfer.doneBase q1 _ q5 :) :);
                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type u) α) q6 :)
               exact Transfer.doneClose _ _ q8))) := by
  unfold abs
  (suffices q0 : ∀ (x : α), max x (-x) = max x (-x) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2
      have q16 := fun (q4 : ShelfModel.Stage) => have q14 := (fun (q5 : ShelfModel.Sample → α) (q6 : Rep q4 x q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ x _ q5 (@Transfer.Prog.models_empty q4) q6 :);
        have q12 := (fun (q7 : ShelfModel.Sample → α) (q8 : Rep q4 (-x) q7) => have q10 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (-x) _ q7 q9 q8 :); have q11 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => max ρ.1.2 ρ.2) _
        (fixed α) _ q10 (@Transfer.tr_std q4 (Type u) α) :); (Transfer.doneBase q4 _ q11 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 (Type u) α) q12 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 (Type u) α) q14 :)
      have q25 := fun (q18 : ShelfModel.Stage) => have q23 := (fun (q19 : ShelfModel.Sample → α) (q20 : Rep q18 x q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ x _ q19 (@Transfer.Prog.models_empty q18) q20 :);
        have q22 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => -ρ.2) _ (fixed α) _ q21 (@Transfer.tr_std q18 (Type u) α) :); (Transfer.doneBase q18 _ q22 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 (Type u) α) q23 :)
      have q36 := fun (q29 : ShelfModel.Stage) => have q34 := (fun (q30 : ShelfModel.Sample → α) (q31 : Rep q29 x q30) => have q32 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ x _ q30 (@Transfer.Prog.models_empty q29) q31 :);
        have q33 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => max ρ.2 (-ρ.2)) _ (fixed α) _ q32 (@Transfer.tr_std q29 (Type u) α) :); (Transfer.doneBase q29 _ q33 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q29 (Type u) α) q34 :)
      have q42 := fun (q1 : ShelfModel.Stage) => have q40 := (fun (q2 : ShelfModel.Sample → α) (q3 : Rep q1 x q2) => have q17 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q25) _ q17 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (-x) _ (fun i => -q2 i) q17 q26 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q16) _ q27 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q36) _ q17 :); have q39 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q28 q37) (fun (q38 : ShelfModel.Sample) => q0
        (q2 q38)) :); (Transfer.doneBase q1 _ q39 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type u) α) q40 :)
      exact Transfer.doneClose _ _ q42); clear x; intro x)
  rfl

theorem legal_abs [LinearOrder α] [AddGroup α] :
    Legal (abs : Hy α → _) := by unfold abs; exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × α) × α) (fun ρ => α) (fun ρ => max ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × α) (fun ρ => α)
      (Transfer.Prog.plot_push PUnit.{1} (fun ρ => α) (legal_auto Transfer.Prog.empty J) ‹Plot x›) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × α) (fun ρ => α) (fun ρ => -ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => α)
      (legal_auto Transfer.Prog.empty J) ‹Plot x›)))

theorem internal_dvd [Monoid α] (x y : Hy α) :
    (x ∣ y) = (Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × α) × α) (fun ρ => (delta% (delta% ρ.1).2) ∣ (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × α) (fun ρ => α) (fixed α) (Transfer.Prog.push PUnit.{1} (fun ρ => α)
      (fixed α) Transfer.Prog.empty x) y)) := by
  apply propext
  (suffices q0 : ∀ (y x : α), (∃ c, y = x * c) ↔ x ∣ y from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      have q38 := fun (q1 : ShelfModel.Stage) => have q36 := (fun (q2 : ShelfModel.Sample → α) (q3 : Rep q1 y q2) => have q34 := (fun (q4 : ShelfModel.Sample → α) (q5 : Rep q1 x q4) => have q26 := (fun (q6 : Hy α) (q7 : Reidx q1)
        (q8 : ShelfModel.Sample → α) (q9 : Rep q7.stage q6 q8) => have q22 := (fun (q10 : ShelfModel.Stage) => have q20 := (fun (q11 : ShelfModel.Sample → α) (q12 : Rep q10 x q11) => have q15 := (Transfer.Prog.models_push _ (fun ρ => α)
        (fixed α) _ x _ q11 (@Transfer.Prog.models_empty q10) q12 :); have q18 := (fun (q13 : ShelfModel.Sample → α) (q14 : Rep q10 q6 q13) => have q16 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q6 _ q13 q15 q14 :);
        have q17 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 * ρ.2) _ (fixed α) _ q16 (@Transfer.tr_std q10 (Type u) α) :); (Transfer.doneBase q10 _ q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10
        (Type u) α) q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 (Type u) α) q20 :) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ x _ (fun i => q4 (q7.run i))
        (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q5 q7) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ q6 _ q8 q23 q9 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q22) _ q24 :);
        (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx q3 q7) q25 :) :); have q27 := (@Transfer.tr_ex q1 (fixed α) (fun i => α) (fun c => y = x * c) (fun i c => q2 i = q4 i * c) (@Transfer.tr_std q1 (Type u) α) q26 :);
        have q28 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ x _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ y _ q2 q28 q3 :);
        have q30 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ∣ ρ.2) _ _ q29 :); have q32 := (fun (q31 : ShelfModel.Sample) => q0 (q2 q31) (q4 q31) :); have q33 := (Transfer.finish _ _ (Transfer.tr_iff _ _ _ _ q27 q30) q32 :);
        (Transfer.doneBase q1 _ q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type u) α) q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type u) α) q36 :)
      exact Transfer.doneClose _ _ q38); clear x y; intro y x)
  rfl

instance {β : Type v} [Pow α β] : Pow (Hy α) (Hy β) := ⟨fun x y => Transfer.Prog.read ((_ : (_ : PUnit.{1}) × α) × β) (fun ρ => α) (fun ρ => (delta% (delta% ρ.1).2) ^ (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × α) (fun ρ => β)
  (fixed β) (Transfer.Prog.push PUnit.{1} (fun ρ => α) (fixed α) Transfer.Prog.empty x) y) (fixed α) (by
                                                                       (set_option backward.isDefEq.respectTransparency false in
                                                                        rename_i qi1
                                                                        have q13 := fun (q1 : ShelfModel.Stage) => have q11 := (fun (q2 : ShelfModel.Sample → α) (q3 : Rep q1 x q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => α)
                                                                          (fixed α) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q9 := (fun (q4 : ShelfModel.Sample → β) (q5 : Rep q1 y q4) => have q7 := (Transfer.Prog.models_push _
                                                                          (fun ρ => β) (fixed β) _ y _ q4 q6 q5 :); have q8 := (Transfer.Prog.fits _ (fun ρ => α) ((fun ρ => ρ.1.2 ^ ρ.2 : ((_ : (_ : PUnit.{1}) × α) × β → α)) :) _
                                                                          (fixed α) _ q7 (@Transfer.tr_std q1 (Type u) α) :); (Transfer.doneBase q1 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type v) β) q9 :) :);
                                                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type u) α) q11 :)
                                                                        exact Transfer.doneClose _ _ q13))⟩

@[simp] theorem std_inj {x y : α} : std x = std y ↔ x = y := by
  change _ ↔ Transfer.Use _
  (suffices q0 : x = y ↔ x = y from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := Transfer.tr_eq _ _ _ _ _ _ (@Transfer.tr_std ShelfModel.Stage.first α x) (@Transfer.tr_std ShelfModel.Stage.first α y)
      have q2 := @Transfer.tr_const ShelfModel.Stage.first (x = y)
      have q3 := Transfer.tr_iff _ (Transfer.Use (x = y)) _ _ q1 q2
      exact Transfer.finish _ _ q3 (fun (q4 : ShelfModel.Sample) => q0)))
  rfl

theorem std_injective : Function.Injective (@std α) := fun _ _ => std_inj.mp

@[simp] theorem std_le [LE α] {x y : α} : std x ≤ std y ↔ x ≤ y := by
  change _ ↔ Transfer.Use _
  (suffices q0 : x ≤ y ↔ x ≤ y from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
      have q2 := Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (std x) _ (fun i => x) q1 (@Transfer.tr_std ShelfModel.Stage.first α x)
      have q3 := Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (std y) _ (fun i => y) q2 (@Transfer.tr_std ShelfModel.Stage.first α y)
      have q4 := Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q3
      have q5 := @Transfer.tr_const ShelfModel.Stage.first (x ≤ y)
      have q6 := Transfer.tr_iff _ (Transfer.Use (x ≤ y)) _ _ q4 q5
      exact Transfer.finish _ _ q6 (fun (q7 : ShelfModel.Sample) => q0)))
  rfl

@[simp] theorem std_lt [LT α] {x y : α} : std x < std y ↔ x < y := by
  change _ ↔ Transfer.Use _
  (suffices q0 : x < y ↔ x < y from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
      have q2 := Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (std x) _ (fun i => x) q1 (@Transfer.tr_std ShelfModel.Stage.first α x)
      have q3 := Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (std y) _ (fun i => y) q2 (@Transfer.tr_std ShelfModel.Stage.first α y)
      have q4 := Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q3
      have q5 := @Transfer.tr_const ShelfModel.Stage.first (x < y)
      have q6 := Transfer.tr_iff _ (Transfer.Use (x < y)) _ _ q4 q5
      exact Transfer.finish _ _ q6 (fun (q7 : ShelfModel.Sample) => q0)))
  rfl

theorem std_strictMono [Preorder α] : StrictMono (@std α) := fun _ _ => std_lt.mpr

instance [AddMonoidWithOne α] [CharZero α] : CharZero (Hy α) where
  cast_injective := std_injective.comp (Nat.cast_injective (R:=α))

@[simp] theorem std_zero [Zero α] : std (0:α) = 0 := rfl
@[simp] theorem std_one [One α] : std (1:α) = 1 := rfl
@[simp] theorem std_natCast [NatCast α] (n : ℕ) : std (n:α) = n := rfl
@[simp] theorem std_intCast [IntCast α] (n : ℤ) : std (n:α) = n := rfl
@[simp] theorem std_ofNat [NatCast α] (n : ℕ) [n.AtLeastTwo] : std (ofNat(n):α) = ofNat(n) := rfl

theorem std_add [Add α] (x y : α) :
    std (x+y) = std x+std y := by (suffices q0 : x + y = x + y from (by
                                      set_option backward.isDefEq.respectTransparency false in
                                      rename_i qi1
                                      have q1 := @Transfer.tr_std ShelfModel.Stage.first α (x + y)
                                      have q14 := fun (q2 : ShelfModel.Stage) => have q12 := (fun (q3 : ShelfModel.Sample → α) (q4 : Rep q2 (std x) q3) => have q7 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (std x) _ q3
                                        (@Transfer.Prog.models_empty q2) q4 :); have q10 := (fun (q5 : ShelfModel.Sample → α) (q6 : Rep q2 (std y) q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _
                                        (std y) _ q5 q7 q6 :); have q9 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 + ρ.2) _ (fixed α) _ q8 (@Transfer.tr_std q2 (Type u) α) :); (Transfer.doneBase q2 _ q9 :) :);
                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q2 (Type u) α) q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q2 (Type u) α) q12 :)
                                      have q15 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                      have q16 := Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (std x) _ (fun i => x) q15 (@Transfer.tr_std ShelfModel.Stage.first α x)
                                      have q17 := Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (std y) _ (fun i => y) q16 (@Transfer.tr_std ShelfModel.Stage.first α y)
                                      have q18 := Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q14) _ q17
                                      exact Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q1 q18) (fun (q19 : ShelfModel.Sample) => q0))); rfl
theorem std_sub [Sub α] (x y : α) :
    std (x-y) = std x-std y := by (suffices q0 : x - y = x - y from (by
                                      set_option backward.isDefEq.respectTransparency false in
                                      rename_i qi1
                                      have q1 := @Transfer.tr_std ShelfModel.Stage.first α (x - y)
                                      have q14 := fun (q2 : ShelfModel.Stage) => have q12 := (fun (q3 : ShelfModel.Sample → α) (q4 : Rep q2 (std x) q3) => have q7 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (std x) _ q3
                                        (@Transfer.Prog.models_empty q2) q4 :); have q10 := (fun (q5 : ShelfModel.Sample → α) (q6 : Rep q2 (std y) q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _
                                        (std y) _ q5 q7 q6 :); have q9 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 - ρ.2) _ (fixed α) _ q8 (@Transfer.tr_std q2 (Type u) α) :); (Transfer.doneBase q2 _ q9 :) :);
                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q2 (Type u) α) q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q2 (Type u) α) q12 :)
                                      have q15 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                      have q16 := Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (std x) _ (fun i => x) q15 (@Transfer.tr_std ShelfModel.Stage.first α x)
                                      have q17 := Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (std y) _ (fun i => y) q16 (@Transfer.tr_std ShelfModel.Stage.first α y)
                                      have q18 := Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q14) _ q17
                                      exact Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q1 q18) (fun (q19 : ShelfModel.Sample) => q0))); rfl
theorem std_mul [Mul α] (x y : α) :
    std (x*y) = std x*std y := by (suffices q0 : x * y = x * y from (by
                                      set_option backward.isDefEq.respectTransparency false in
                                      rename_i qi1
                                      have q1 := @Transfer.tr_std ShelfModel.Stage.first α (x * y)
                                      have q14 := fun (q2 : ShelfModel.Stage) => have q12 := (fun (q3 : ShelfModel.Sample → α) (q4 : Rep q2 (std x) q3) => have q7 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (std x) _ q3
                                        (@Transfer.Prog.models_empty q2) q4 :); have q10 := (fun (q5 : ShelfModel.Sample → α) (q6 : Rep q2 (std y) q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _
                                        (std y) _ q5 q7 q6 :); have q9 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 * ρ.2) _ (fixed α) _ q8 (@Transfer.tr_std q2 (Type u) α) :); (Transfer.doneBase q2 _ q9 :) :);
                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q2 (Type u) α) q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q2 (Type u) α) q12 :)
                                      have q15 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                      have q16 := Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (std x) _ (fun i => x) q15 (@Transfer.tr_std ShelfModel.Stage.first α x)
                                      have q17 := Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (std y) _ (fun i => y) q16 (@Transfer.tr_std ShelfModel.Stage.first α y)
                                      have q18 := Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q14) _ q17
                                      exact Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q1 q18) (fun (q19 : ShelfModel.Sample) => q0))); rfl
theorem std_div [Div α] (x y : α) :
    std (x/y) = std x/std y := by (suffices q0 : x / y = x / y from (by
                                      set_option backward.isDefEq.respectTransparency false in
                                      rename_i qi1
                                      have q1 := @Transfer.tr_std ShelfModel.Stage.first α (x / y)
                                      have q14 := fun (q2 : ShelfModel.Stage) => have q12 := (fun (q3 : ShelfModel.Sample → α) (q4 : Rep q2 (std x) q3) => have q7 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (std x) _ q3
                                        (@Transfer.Prog.models_empty q2) q4 :); have q10 := (fun (q5 : ShelfModel.Sample → α) (q6 : Rep q2 (std y) q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _
                                        (std y) _ q5 q7 q6 :); have q9 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.1.2 / ρ.2) _ (fixed α) _ q8 (@Transfer.tr_std q2 (Type u) α) :); (Transfer.doneBase q2 _ q9 :) :);
                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q2 (Type u) α) q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q2 (Type u) α) q12 :)
                                      have q15 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                      have q16 := Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (std x) _ (fun i => x) q15 (@Transfer.tr_std ShelfModel.Stage.first α x)
                                      have q17 := Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (std y) _ (fun i => y) q16 (@Transfer.tr_std ShelfModel.Stage.first α y)
                                      have q18 := Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q14) _ q17
                                      exact Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q1 q18) (fun (q19 : ShelfModel.Sample) => q0))); rfl
theorem std_neg [Neg α] (x : α) :
    std (-x) = -std x := by (suffices q0 : -x = -x from (by
                                set_option backward.isDefEq.respectTransparency false in
                                rename_i qi1
                                have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → α) (q3 : Rep q1 (std x) q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (std x) _ q2
                                  (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => -ρ.2) _ (fixed α) _ q4 (@Transfer.tr_std q1 (Type u) α) :); (Transfer.doneBase q1 _ q5 :) :);
                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type u) α) q6 :)
                                have q9 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                have q10 := Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (std x) _ (fun i => x) q9 (@Transfer.tr_std ShelfModel.Stage.first α x)
                                have q11 := Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q8) _ q10
                                have q12 := Transfer.tr_eq _ _ _ _ _ _ (@Transfer.tr_std ShelfModel.Stage.first α (-x)) q11
                                exact Transfer.finish _ _ q12 (fun (q13 : ShelfModel.Sample) => q0))); rfl
theorem std_inv [Inv α] (x : α) :
    std (x⁻¹) = (std x)⁻¹ := by (suffices q0 : x⁻¹ = x⁻¹ from (by
                                    set_option backward.isDefEq.respectTransparency false in
                                    rename_i qi1
                                    have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → α) (q3 : Rep q1 (std x) q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (std x) _ q2
                                      (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.2⁻¹) _ (fixed α) _ q4 (@Transfer.tr_std q1 (Type u) α) :); (Transfer.doneBase q1 _ q5 :) :);
                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type u) α) q6 :)
                                    have q9 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                    have q10 := Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (std x) _ (fun i => x) q9 (@Transfer.tr_std ShelfModel.Stage.first α x)
                                    have q11 := Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q8) _ q10
                                    have q12 := Transfer.tr_eq _ _ _ _ _ _ (@Transfer.tr_std ShelfModel.Stage.first α (x⁻¹)) q11
                                    exact Transfer.finish _ _ q12 (fun (q13 : ShelfModel.Sample) => q0))); rfl
theorem std_pow [NPow α] (x : α) (n : ℕ) :
    std (x^n) = std x^n := by (suffices q0 : x ^ n = x ^ n from (by
                                  set_option backward.isDefEq.respectTransparency false in
                                  rename_i qi1
                                  have q1 := @Transfer.tr_std ShelfModel.Stage.first α (x ^ n)
                                  have q9 := fun (q2 : ShelfModel.Stage) => have q7 := (fun (q3 : ShelfModel.Sample → α) (q4 : Rep q2 (std x) q3) => have q5 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (std x) _ q3
                                    (@Transfer.Prog.models_empty q2) q4 :); have q6 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.2 ^ n) _ (fixed α) _ q5 (@Transfer.tr_std q2 (Type u) α) :); (Transfer.doneBase q2 _ q6 :) :);
                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q2 (Type u) α) q7 :)
                                  have q10 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                  have q11 := Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (std x) _ (fun i => x) q10 (@Transfer.tr_std ShelfModel.Stage.first α x)
                                  have q12 := Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q9) _ q11
                                  exact Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q1 q12) (fun (q13 : ShelfModel.Sample) => q0))); rfl
theorem std_zpow [ZPow α] (x : α) (n : ℤ) :
    std (x^n) = std x^n := by (suffices q0 : x ^ n = x ^ n from (by
                                  set_option backward.isDefEq.respectTransparency false in
                                  rename_i qi1
                                  have q1 := @Transfer.tr_std ShelfModel.Stage.first α (x ^ n)
                                  have q9 := fun (q2 : ShelfModel.Stage) => have q7 := (fun (q3 : ShelfModel.Sample → α) (q4 : Rep q2 (std x) q3) => have q5 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (std x) _ q3
                                    (@Transfer.Prog.models_empty q2) q4 :); have q6 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => ρ.2 ^ n) _ (fixed α) _ q5 (@Transfer.tr_std q2 (Type u) α) :); (Transfer.doneBase q2 _ q6 :) :);
                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q2 (Type u) α) q7 :)
                                  have q10 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                  have q11 := Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (std x) _ (fun i => x) q10 (@Transfer.tr_std ShelfModel.Stage.first α x)
                                  have q12 := Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q9) _ q11
                                  exact Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q1 q12) (fun (q13 : ShelfModel.Sample) => q0))); rfl
theorem std_abs [LinearOrder α] [AddGroup α] (x : α) :
    std (|x|) = |std x| := by (suffices q0 : |x| = |x| from (by
                                  set_option backward.isDefEq.respectTransparency false in
                                  rename_i qi1 qi2
                                  have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → α) (q3 : Rep q1 (std x) q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (std x) _ q2
                                    (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => |ρ.2|) _ (fixed α) _ q4 (@Transfer.tr_std q1 (Type u) α) :); (Transfer.doneBase q1 _ q5 :) :);
                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type u) α) q6 :)
                                  have q9 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                  have q10 := Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (std x) _ (fun i => x) q9 (@Transfer.tr_std ShelfModel.Stage.first α x)
                                  have q11 := Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q8) _ q10
                                  have q12 := Transfer.rep_rewrite _ _ _ (@internal_abs α qi1 qi2 (std x)) _ _ q11
                                  have q13 := Transfer.tr_eq _ _ _ _ _ _ (@Transfer.tr_std ShelfModel.Stage.first α (|x|)) q12
                                  exact Transfer.finish _ _ q13 (fun (q14 : ShelfModel.Sample) => q0))); rfl

abbrev stdRingHom (α : Type u) [Semiring α] : α →+* Hy α where
  toFun := std
  map_zero' := rfl
  map_one' := rfl
  map_add' := std_add
  map_mul' := std_mul

@[simp] theorem stdRingHom_apply [Semiring α] (x : α) : stdRingHom _ x = std x := rfl

@[coe] def hnatCast [NatCast α] (x : ℕˢ) : Hy α := Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => α) (fun ρ => Nat.cast (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty x) (fixed α) (by
                                                       (set_option backward.isDefEq.respectTransparency false in
                                                        rename_i qi1
                                                        have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ x _ q2
                                                          (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => Nat.cast ρ.2) _ (fixed α) _ q4 (@Transfer.tr_std q1 (Type u) α) :);
                                                          (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q6 :)
                                                        exact Transfer.doneClose _ _ q8))
instance [NatCast α] : CoeHTCT ℕˢ (Hy α) := ⟨hnatCast⟩

@[coe] def hintCast [IntCast α] (x : ℤˢ) : Hy α := Transfer.Prog.read ((_ : PUnit.{1}) × ℤ) (fun ρ => α) (fun ρ => Int.cast (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty x) (fixed α) (by
                                                       (set_option backward.isDefEq.respectTransparency false in
                                                        rename_i qi1
                                                        have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → ℤ) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ x _ q2
                                                          (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => Int.cast ρ.2) _ (fixed α) _ q4 (@Transfer.tr_std q1 (Type u) α) :);
                                                          (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q6 :)
                                                        exact Transfer.doneClose _ _ q8))
instance [IntCast α] : CoeHTCT ℤˢ (Hy α) := ⟨hintCast⟩

@[coe] def hratCast [RatCast α] (x : ℚˢ) : Hy α := Transfer.Prog.read ((_ : PUnit.{1}) × ℚ) (fun ρ => α) (fun ρ => Rat.cast (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => ℚ) (fixed ℚ) Transfer.Prog.empty x) (fixed α) (by
                                                       (set_option backward.isDefEq.respectTransparency false in
                                                        rename_i qi1
                                                        have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → ℚ) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℚ) (fixed ℚ) _ x _ q2
                                                          (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => α) (fun ρ => Rat.cast ρ.2) _ (fixed α) _ q4 (@Transfer.tr_std q1 (Type u) α) :);
                                                          (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℚ) q6 :)
                                                        exact Transfer.doneClose _ _ q8))
instance [RatCast α] : CoeHTCT ℚˢ (Hy α) := ⟨hratCast⟩

end OAI.NumberTheory.RankCircuits.NSA
