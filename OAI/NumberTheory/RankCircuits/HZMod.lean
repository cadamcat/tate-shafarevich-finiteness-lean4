-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.NSA.Algebra
public import Mathlib.Data.ZMod.Basic

/-!
Internal ZMod type. Limited notation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA


def HZMod (n : ℕˢ) : Obj := Transfer.Prog.readType ((_ : PUnit.{1}) × ℕ) (fun ρ => ZMod (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n)

variable (n : ℕˢ)

instance : Zero (HZMod n) := ⟨(Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => ZMod (delta% ρ.2)) (fun ρ => 0) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) (HZMod n) (by
                                  (set_option backward.isDefEq.respectTransparency false in
                                   have q9 := fun (q1 : ShelfModel.Stage) => have q7 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
                                     (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => ZMod ρ.2) _ _ q4 :); have q6 := (@Transfer.Prog.fits q1 ((_ : PUnit.{1}) × ℕ) (fun ρ => ZMod ρ.2) (fun ρ => 0)
                                     (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) (HZMod n) (fun i => ⟨PUnit.unit, q2 i⟩) q4 q5 :); (Transfer.doneBase q1 _ q6 :) :);
                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q7 :)
                                   exact Transfer.doneClose _ _ q9)))⟩
instance : Add (HZMod n) := ⟨fun x y => Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × ℕ) × ZMod (delta% ρ.2)) × ZMod (delta% (delta% ρ.1).2)) (fun ρ => ZMod (delta% (delta% (delta% ρ.1).1).2)) (fun ρ =>
  (delta% (delta% ρ.1).2) + (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × ℕ) × ZMod (delta% ρ.2)) (fun ρ => ZMod (delta% (delta% ρ.1).2)) (HZMod n) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ZMod (delta% ρ.2)) (HZMod n)
  (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) x) y) (HZMod n) (by
                                            (set_option backward.isDefEq.respectTransparency false in
                                             have q23 := fun (q1 : ShelfModel.Stage) => have q21 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
                                               (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => ZMod ρ.2) _ _ q4 :); have q20 := (fun (q6 : Reidx q1) (q7 : (i : ShelfModel.Sample) → ZMod (q2
                                               (q6.run i))) (q8 : Rep q6.stage x q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage)
                                               (Rep.reidx q3 q6) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ZMod ρ.2) _ _ q9 :); have q19 := (fun (q11 : Reidx q6.stage) (q12 : (i : ShelfModel.Sample) → ZMod (q2 (q6.run
                                               (q11.run i)))) (q13 : Rep q11.stage y q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q6.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage)
                                               (Rep.reidx (Rep.reidx q3 q6) q11) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ZMod ρ.2) (HZMod n) _ x _ (fun i => q7 (q11.run i)) q14 (Rep.reidx q8 q11) :);
                                               have q16 := (Transfer.Prog.models_push _ (fun ρ => ZMod ρ.1.2) (HZMod n) _ y _ q12 q15 q13 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ZMod ρ.2) _ _ q14 :);
                                               have q18 := (@Transfer.Prog.fits q11.stage ((ρ : (ρ : (_ : PUnit.{1}) × ℕ) × ZMod ρ.2) × ZMod ρ.1.2) (fun ρ => ZMod ρ.1.1.2) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.push
                                               ((ρ : (_ : PUnit.{1}) × ℕ) × ZMod ρ.2) (fun ρ => ZMod ρ.1.2) (HZMod n) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ZMod ρ.2) (HZMod n) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
                                               (fixed ℕ) Transfer.Prog.empty n) x) y) (HZMod n) (fun i => ⟨⟨⟨PUnit.unit, q2 (q6.run (q11.run i))⟩, q7 (q11.run i)⟩, q12 i⟩) q16 q17 :); (Transfer.doneBase q11.stage _ q18 :) :);
                                               (Transfer.discharge _ _ (HZMod n) _ _ q10 q19 :) :); (Transfer.discharge _ _ (HZMod n) _ _ q5 q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q21 :)
                                             exact Transfer.doneClose _ _ q23))⟩
instance : Neg (HZMod n) := ⟨fun x => Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × ℕ) × ZMod (delta% ρ.2)) (fun ρ => ZMod (delta% (delta% ρ.1).2)) (fun ρ => -(delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ZMod (delta% ρ.2))
  (HZMod n) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) x) (HZMod n) (by
                                          (set_option backward.isDefEq.respectTransparency false in
                                           have q16 := fun (q1 : ShelfModel.Stage) => have q14 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
                                             (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => ZMod ρ.2) _ _ q4 :); have q13 := (fun (q6 : Reidx q1) (q7 : (i : ShelfModel.Sample) → ZMod (q2
                                             (q6.run i))) (q8 : Rep q6.stage x q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :);
                                             have q10 := (Transfer.Prog.models_push _ (fun ρ => ZMod ρ.2) (HZMod n) _ x _ q7 q9 q8 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ZMod ρ.2) _ _ q9 :);
                                             have q12 := (@Transfer.Prog.fits q6.stage ((ρ : (_ : PUnit.{1}) × ℕ) × ZMod ρ.2) (fun ρ => ZMod ρ.1.2) (fun ρ => -ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ZMod ρ.2) (HZMod n)
                                             (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) x) (HZMod n) (fun i => ⟨⟨PUnit.unit, q2 (q6.run i)⟩, q7 i⟩) q10 q11 :); (Transfer.doneBase q6.stage _ q12 :) :);
                                             (Transfer.discharge _ _ (HZMod n) _ _ q5 q13 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q14 :)
                                           exact Transfer.doneClose _ _ q16))⟩
instance : Sub (HZMod n) := ⟨fun x y => Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × ℕ) × ZMod (delta% ρ.2)) × ZMod (delta% (delta% ρ.1).2)) (fun ρ => ZMod (delta% (delta% (delta% ρ.1).1).2)) (fun ρ =>
  (delta% (delta% ρ.1).2) - (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × ℕ) × ZMod (delta% ρ.2)) (fun ρ => ZMod (delta% (delta% ρ.1).2)) (HZMod n) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ZMod (delta% ρ.2)) (HZMod n)
  (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) x) y) (HZMod n) (by
                                            (set_option backward.isDefEq.respectTransparency false in
                                             have q23 := fun (q1 : ShelfModel.Stage) => have q21 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
                                               (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => ZMod ρ.2) _ _ q4 :); have q20 := (fun (q6 : Reidx q1) (q7 : (i : ShelfModel.Sample) → ZMod (q2
                                               (q6.run i))) (q8 : Rep q6.stage x q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage)
                                               (Rep.reidx q3 q6) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ZMod ρ.2) _ _ q9 :); have q19 := (fun (q11 : Reidx q6.stage) (q12 : (i : ShelfModel.Sample) → ZMod (q2 (q6.run
                                               (q11.run i)))) (q13 : Rep q11.stage y q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q6.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage)
                                               (Rep.reidx (Rep.reidx q3 q6) q11) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ZMod ρ.2) (HZMod n) _ x _ (fun i => q7 (q11.run i)) q14 (Rep.reidx q8 q11) :);
                                               have q16 := (Transfer.Prog.models_push _ (fun ρ => ZMod ρ.1.2) (HZMod n) _ y _ q12 q15 q13 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ZMod ρ.2) _ _ q14 :);
                                               have q18 := (@Transfer.Prog.fits q11.stage ((ρ : (ρ : (_ : PUnit.{1}) × ℕ) × ZMod ρ.2) × ZMod ρ.1.2) (fun ρ => ZMod ρ.1.1.2) (fun ρ => ρ.1.2 - ρ.2) (Transfer.Prog.push
                                               ((ρ : (_ : PUnit.{1}) × ℕ) × ZMod ρ.2) (fun ρ => ZMod ρ.1.2) (HZMod n) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ZMod ρ.2) (HZMod n) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
                                               (fixed ℕ) Transfer.Prog.empty n) x) y) (HZMod n) (fun i => ⟨⟨⟨PUnit.unit, q2 (q6.run (q11.run i))⟩, q7 (q11.run i)⟩, q12 i⟩) q16 q17 :); (Transfer.doneBase q11.stage _ q18 :) :);
                                               (Transfer.discharge _ _ (HZMod n) _ _ q10 q19 :) :); (Transfer.discharge _ _ (HZMod n) _ _ q5 q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q21 :)
                                             exact Transfer.doneClose _ _ q23))⟩

instance : Nonempty (HZMod n) := ⟨0⟩

theorem HZMod.finite (h : n ≠ 0) : HFinite (HZMod n) := by
  (suffices q0 : ∀ (x3 : ℕ), (@Not (@Eq ℕ x3 (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0))) → Finite (ZMod x3) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q17 := fun (q1 : ShelfModel.Stage) => have q15 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.tr_eq _ _ _ _ _ _ q3 (@Transfer.tr_std q1 ℕ 0) :); have q13 := (fun (q5 : Reidx q1)
        (q6 : ∀ (i : ShelfModel.Sample), ¬q2 (q5.run i) = 0) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :);
        have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ZMod ρ.2) _ _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HZMod n) _ (fun i => ZMod (q2 (q5.run i)))
        (@Transfer.Prog.models_empty q5.stage) q8 :); have q10 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q9 :); have q12 := (Transfer.finish _ _ (Transfer.tr_fact (IsHFinite (HZMod n)) _ q10) (fun
        (q11 : ShelfModel.Sample) => q0 _ (q6 q11)) :); (Transfer.doneBase q5.stage _ q12 :) :); (Transfer.dischargeProof _ _ _ h _ (Transfer.tr_not _ _ q4) q13 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q15 :)
      exact Transfer.doneClose _ _ q17); clear n finite h; intro n h)
  let : NeZero n := ⟨h⟩
  infer_instance

instance [h : NeZero n] : HFinite (HZMod n) :=
  HZMod.finite n (NeZero.ne _)

instance : One (HZMod n) := ⟨(Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => ZMod (delta% ρ.2)) (fun ρ => 1) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) (HZMod n) (by
                                 (set_option backward.isDefEq.respectTransparency false in
                                  have q9 := fun (q1 : ShelfModel.Stage) => have q7 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
                                    (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => ZMod ρ.2) _ _ q4 :); have q6 := (@Transfer.Prog.fits q1 ((_ : PUnit.{1}) × ℕ) (fun ρ => ZMod ρ.2) (fun ρ => 1)
                                    (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) (HZMod n) (fun i => ⟨PUnit.unit, q2 i⟩) q4 q5 :); (Transfer.doneBase q1 _ q6 :) :);
                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q7 :)
                                  exact Transfer.doneClose _ _ q9)))⟩
instance : Mul (HZMod n) := ⟨fun x y => Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × ℕ) × ZMod (delta% ρ.2)) × ZMod (delta% (delta% ρ.1).2)) (fun ρ => ZMod (delta% (delta% (delta% ρ.1).1).2)) (fun ρ =>
  (delta% (delta% ρ.1).2) * (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × ℕ) × ZMod (delta% ρ.2)) (fun ρ => ZMod (delta% (delta% ρ.1).2)) (HZMod n) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ZMod (delta% ρ.2)) (HZMod n)
  (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) x) y) (HZMod n) (by
                                            (set_option backward.isDefEq.respectTransparency false in
                                             have q23 := fun (q1 : ShelfModel.Stage) => have q21 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
                                               (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => ZMod ρ.2) _ _ q4 :); have q20 := (fun (q6 : Reidx q1) (q7 : (i : ShelfModel.Sample) → ZMod (q2
                                               (q6.run i))) (q8 : Rep q6.stage x q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage)
                                               (Rep.reidx q3 q6) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ZMod ρ.2) _ _ q9 :); have q19 := (fun (q11 : Reidx q6.stage) (q12 : (i : ShelfModel.Sample) → ZMod (q2 (q6.run
                                               (q11.run i)))) (q13 : Rep q11.stage y q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q6.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage)
                                               (Rep.reidx (Rep.reidx q3 q6) q11) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ZMod ρ.2) (HZMod n) _ x _ (fun i => q7 (q11.run i)) q14 (Rep.reidx q8 q11) :);
                                               have q16 := (Transfer.Prog.models_push _ (fun ρ => ZMod ρ.1.2) (HZMod n) _ y _ q12 q15 q13 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ZMod ρ.2) _ _ q14 :);
                                               have q18 := (@Transfer.Prog.fits q11.stage ((ρ : (ρ : (_ : PUnit.{1}) × ℕ) × ZMod ρ.2) × ZMod ρ.1.2) (fun ρ => ZMod ρ.1.1.2) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.push
                                               ((ρ : (_ : PUnit.{1}) × ℕ) × ZMod ρ.2) (fun ρ => ZMod ρ.1.2) (HZMod n) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ZMod ρ.2) (HZMod n) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
                                               (fixed ℕ) Transfer.Prog.empty n) x) y) (HZMod n) (fun i => ⟨⟨⟨PUnit.unit, q2 (q6.run (q11.run i))⟩, q7 (q11.run i)⟩, q12 i⟩) q16 q17 :); (Transfer.doneBase q11.stage _ q18 :) :);
                                               (Transfer.discharge _ _ (HZMod n) _ _ q10 q19 :) :); (Transfer.discharge _ _ (HZMod n) _ _ q5 q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q21 :)
                                             exact Transfer.doneClose _ _ q23))⟩

def HZMod.val {n : ℕˢ} (x : HZMod n) : ℕˢ := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × ℕ) × ZMod (delta% ρ.2)) (fun ρ => ℕ) (fun ρ => ZMod.val (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ZMod (delta% ρ.2)) (HZMod n)
  (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) x) (fixed ℕ) (by
                                                 (set_option backward.isDefEq.respectTransparency false in
                                                  have q15 := fun (q1 : ShelfModel.Stage) => have q13 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
                                                    (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => ZMod ρ.2) _ _ q4 :); have q12 := (fun (q6 : Reidx q1) (q7 : (i : ShelfModel.Sample) → ZMod (q2
                                                    (q6.run i))) (q8 : Rep q6.stage x q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage)
                                                    (Rep.reidx q3 q6) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ZMod ρ.2) (HZMod n) _ x _ q7 q9 q8 :); have q11 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ZMod.val ρ.2) _
                                                    (fixed ℕ) _ q10 (@Transfer.tr_std q6.stage Type ℕ) :); (Transfer.doneBase q6.stage _ q11 :) :); (Transfer.discharge _ _ (HZMod n) _ _ q5 q12 :) :);
                                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q13 :)
                                                  exact Transfer.doneClose _ _ q15))

theorem HZMod.card (h : n ≠ 0) : hcard (HZMod n) = n := by
  (suffices q0 : ∀ (x3 : ℕ), (@Not (@Eq ℕ x3 (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0))) → Nat.card (ZMod x3) = x3 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q18 := fun (q1 : ShelfModel.Stage) => have q16 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.tr_eq _ _ _ _ _ _ q3 (@Transfer.tr_std q1 ℕ 0) :); have q14 := (fun (q5 : Reidx q1)
        (q6 : ∀ (i : ShelfModel.Sample), ¬q2 (q5.run i) = 0) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :);
        have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ZMod ρ.2) _ _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HZMod n) _ (fun i => ZMod (q2 (q5.run i)))
        (@Transfer.Prog.models_empty q5.stage) q8 :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (HZMod n)) _ q9 :); have q11 := (Transfer.tr_eq _ _ (hcard (HZMod n)) _ _ _ q10 (Rep.reidx q3 q5) :);
        have q13 := (Transfer.finish _ _ q11 (fun (q12 : ShelfModel.Sample) => q0 _ (q6 q12)) :); (Transfer.doneBase q5.stage _ q13 :) :); (Transfer.dischargeProof _ _ _ h _ (Transfer.tr_not _ _ q4) q14 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q16 :)
      exact Transfer.doneClose _ _ q18); clear n card h; intro n h)
  let : NeZero n := ⟨h⟩
  exact Nat.card_eq_fintype_card.trans (ZMod.card _)

end OAI.NumberTheory.RankCircuits.NSA
