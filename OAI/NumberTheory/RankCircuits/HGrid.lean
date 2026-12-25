-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.NSA.Algebra
public import OAI.NumberTheory.RankCircuits.EC.Torus

/-!
Internal Grid type. Limited notation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

open NSA

def HGrid (n : ℕˢ) : Obj := Transfer.Prog.readType ((_ : PUnit.{1}) × ℕ) (fun ρ => Grid (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n)

variable (n : ℕˢ)

instance : Zero (HGrid n) := ⟨(Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => Grid (delta% ρ.2)) (fun ρ => 0) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) (HGrid n) (by
                                  (set_option backward.isDefEq.respectTransparency false in
                                   have q9 := fun (q1 : ShelfModel.Stage) => have q7 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
                                     (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Grid ρ.2) _ _ q4 :); have q6 := (@Transfer.Prog.fits q1 ((_ : PUnit.{1}) × ℕ) (fun ρ => Grid ρ.2) (fun ρ => 0)
                                     (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) (HGrid n) (fun i => ⟨PUnit.unit, q2 i⟩) q4 q5 :); (Transfer.doneBase q1 _ q6 :) :);
                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q7 :)
                                   exact Transfer.doneClose _ _ q9)))⟩
instance : Add (HGrid n) := ⟨fun x y => Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × ℕ) × Grid (delta% ρ.2)) × Grid (delta% (delta% ρ.1).2)) (fun ρ => Grid (delta% (delta% (delta% ρ.1).1).2)) (fun ρ =>
  (delta% (delta% ρ.1).2) + (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × ℕ) × Grid (delta% ρ.2)) (fun ρ => Grid (delta% (delta% ρ.1).2)) (HGrid n) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Grid (delta% ρ.2)) (HGrid n)
  (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) x) y) (HGrid n) (by
                                            (set_option backward.isDefEq.respectTransparency false in
                                             have q22 := fun (q1 : ShelfModel.Stage) => have q20 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
                                               (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Grid ρ.2) _ _ q4 :); have q19 := (fun (q6 : Reidx q1) (q7 : (i : ShelfModel.Sample) → Grid (q2
                                               (q6.run i))) (q8 : Rep q6.stage x q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage)
                                               (Rep.reidx q3 q6) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Grid ρ.2) _ _ q9 :); have q18 := (fun (q11 : Reidx q6.stage) (q12 : (i : ShelfModel.Sample) → Grid (q2 (q6.run
                                               (q11.run i)))) (q13 : Rep q11.stage y q12) => have q14 := (@Transfer.Prog.models_push q11.stage ((ρ : (_ : PUnit.{1}) × ℕ) × Grid ρ.2) (fun ρ => Grid ρ.1.2) (HGrid n) (Transfer.Prog.push
                                               ((_ : PUnit.{1}) × ℕ) (fun ρ => Grid ρ.2) (HGrid n) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) x) y (fun i => ⟨⟨PUnit.unit, q2 (q6.run (q11.run i))⟩, q7
                                               (q11.run i)⟩) q12 (@Transfer.Prog.models_push _ _ _ _ _ x _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ n _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ n _ (Rep.reidx q3 q6) q11))
                                               (@Rep.reidx _ _ _ x q7 q8 q11)) q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q6.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage)
                                               (Rep.reidx (Rep.reidx q3 q6) q11) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Grid ρ.2) _ _ q15 :); have q17 := (@Transfer.Prog.fits q11.stage
                                               ((ρ : (ρ : (_ : PUnit.{1}) × ℕ) × Grid ρ.2) × Grid ρ.1.2) (fun ρ => Grid ρ.1.1.2) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × ℕ) × Grid ρ.2) (fun ρ => Grid ρ.1.2)
                                               (HGrid n) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Grid ρ.2) (HGrid n) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) x) y) (HGrid n) (fun i =>
                                               ⟨⟨⟨PUnit.unit, q2 (q6.run (q11.run i))⟩, q7 (q11.run i)⟩, q12 i⟩) q14 q16 :); (Transfer.doneBase q11.stage _ q17 :) :); (Transfer.discharge _ _ (HGrid n) _ _ q10 q18 :) :);
                                               (Transfer.discharge _ _ (HGrid n) _ _ q5 q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q20 :)
                                             exact Transfer.doneClose _ _ q22))⟩
instance : Neg (HGrid n) := ⟨fun x => Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × ℕ) × Grid (delta% ρ.2)) (fun ρ => Grid (delta% (delta% ρ.1).2)) (fun ρ => -(delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Grid (delta% ρ.2))
  (HGrid n) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) x) (HGrid n) (by
                                          (set_option backward.isDefEq.respectTransparency false in
                                           have q16 := fun (q1 : ShelfModel.Stage) => have q14 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
                                             (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Grid ρ.2) _ _ q4 :); have q13 := (fun (q6 : Reidx q1) (q7 : (i : ShelfModel.Sample) → Grid (q2
                                             (q6.run i))) (q8 : Rep q6.stage x q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :);
                                             have q10 := (@Transfer.Prog.models_push q6.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Grid ρ.2) (HGrid n) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) x (fun i =>
                                             ⟨PUnit.unit, q2 (q6.run i)⟩) q7 q9 q8 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Grid ρ.2) _ _ q9 :); have q12 := (@Transfer.Prog.fits q6.stage ((ρ : (_ : PUnit.{1}) × ℕ) × Grid ρ.2)
                                             (fun ρ => Grid ρ.1.2) (fun ρ => -ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Grid ρ.2) (HGrid n) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) x)
                                             (HGrid n) (fun i => ⟨⟨PUnit.unit, q2 (q6.run i)⟩, q7 i⟩) q10 q11 :); (Transfer.doneBase q6.stage _ q12 :) :); (Transfer.discharge _ _ (HGrid n) _ _ q5 q13 :) :);
                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q14 :)
                                           exact Transfer.doneClose _ _ q16))⟩
instance : Sub (HGrid n) := ⟨fun x y => Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × ℕ) × Grid (delta% ρ.2)) × Grid (delta% (delta% ρ.1).2)) (fun ρ => Grid (delta% (delta% (delta% ρ.1).1).2)) (fun ρ =>
  (delta% (delta% ρ.1).2) - (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × ℕ) × Grid (delta% ρ.2)) (fun ρ => Grid (delta% (delta% ρ.1).2)) (HGrid n) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Grid (delta% ρ.2)) (HGrid n)
  (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) x) y) (HGrid n) (by
                                            (set_option backward.isDefEq.respectTransparency false in
                                             have q22 := fun (q1 : ShelfModel.Stage) => have q20 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
                                               (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Grid ρ.2) _ _ q4 :); have q19 := (fun (q6 : Reidx q1) (q7 : (i : ShelfModel.Sample) → Grid (q2
                                               (q6.run i))) (q8 : Rep q6.stage x q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage)
                                               (Rep.reidx q3 q6) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Grid ρ.2) _ _ q9 :); have q18 := (fun (q11 : Reidx q6.stage) (q12 : (i : ShelfModel.Sample) → Grid (q2 (q6.run
                                               (q11.run i)))) (q13 : Rep q11.stage y q12) => have q14 := (@Transfer.Prog.models_push q11.stage ((ρ : (_ : PUnit.{1}) × ℕ) × Grid ρ.2) (fun ρ => Grid ρ.1.2) (HGrid n) (Transfer.Prog.push
                                               ((_ : PUnit.{1}) × ℕ) (fun ρ => Grid ρ.2) (HGrid n) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) x) y (fun i => ⟨⟨PUnit.unit, q2 (q6.run (q11.run i))⟩, q7
                                               (q11.run i)⟩) q12 (@Transfer.Prog.models_push _ _ _ _ _ x _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ n _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ n _ (Rep.reidx q3 q6) q11))
                                               (@Rep.reidx _ _ _ x q7 q8 q11)) q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q6.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage)
                                               (Rep.reidx (Rep.reidx q3 q6) q11) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Grid ρ.2) _ _ q15 :); have q17 := (@Transfer.Prog.fits q11.stage
                                               ((ρ : (ρ : (_ : PUnit.{1}) × ℕ) × Grid ρ.2) × Grid ρ.1.2) (fun ρ => Grid ρ.1.1.2) (fun ρ => ρ.1.2 - ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × ℕ) × Grid ρ.2) (fun ρ => Grid ρ.1.2)
                                               (HGrid n) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Grid ρ.2) (HGrid n) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) x) y) (HGrid n) (fun i =>
                                               ⟨⟨⟨PUnit.unit, q2 (q6.run (q11.run i))⟩, q7 (q11.run i)⟩, q12 i⟩) q14 q16 :); (Transfer.doneBase q11.stage _ q17 :) :); (Transfer.discharge _ _ (HGrid n) _ _ q10 q18 :) :);
                                               (Transfer.discharge _ _ (HGrid n) _ _ q5 q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q20 :)
                                             exact Transfer.doneClose _ _ q22))⟩

instance : Nonempty (HGrid n) := ⟨0⟩

theorem HGrid.finite (h : n ≠ 0) : HFinite (HGrid n) := by
  (suffices q0 : ∀ (x3 : ℕ), (@Not (@Eq ℕ x3 (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0))) → Finite (Grid x3) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q17 := fun (q1 : ShelfModel.Stage) => have q15 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.tr_eq _ _ _ _ _ _ q3 (@Transfer.tr_std q1 ℕ 0) :); have q13 := (fun (q5 : Reidx q1)
        (q6 : ∀ (i : ShelfModel.Sample), ¬q2 (q5.run i) = 0) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :);
        have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Grid ρ.2) _ _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HGrid n) _ (fun i => Grid (q2 (q5.run i)))
        (@Transfer.Prog.models_empty q5.stage) q8 :); have q10 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q9 :); have q12 := (Transfer.finish _ _ (Transfer.tr_fact (IsHFinite (HGrid n)) _ q10) (fun
        (q11 : ShelfModel.Sample) => q0 _ (q6 q11)) :); (Transfer.doneBase q5.stage _ q12 :) :); (Transfer.dischargeProof _ _ _ h _ (Transfer.tr_not _ _ q4) q13 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q15 :)
      exact Transfer.doneClose _ _ q17); clear n finite h; intro n h)
  let : NeZero n := ⟨h⟩
  infer_instance

instance [h : NeZero n] : HFinite (HGrid n) :=
  HGrid.finite n (NeZero.ne _)

def HGrid.val {n : ℕˢ} (x : HGrid n) : Hy Pt := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × ℕ) × Grid (delta% ρ.2)) (fun ρ => Pt) (fun ρ => (delta% ρ.2).val) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Grid (delta% ρ.2)) (HGrid n)
  (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) x) (fixed Pt) (by
                                                    (set_option backward.isDefEq.respectTransparency false in
                                                     have q15 := fun (q1 : ShelfModel.Stage) => have q13 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
                                                       (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Grid ρ.2) _ _ q4 :); have q12 := (fun (q6 : Reidx q1) (q7 : (i : ShelfModel.Sample) → Grid (q2
                                                       (q6.run i))) (q8 : Rep q6.stage x q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage)
                                                       (Rep.reidx q3 q6) :); have q10 := (@Transfer.Prog.models_push q6.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Grid ρ.2) (HGrid n) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
                                                       (fixed ℕ) Transfer.Prog.empty n) x (fun i => ⟨PUnit.unit, q2 (q6.run i)⟩) q7 q9 q8 :); have q11 := (Transfer.Prog.fits _ (fun ρ => Pt) (fun ρ => ρ.2.val) _ (fixed Pt) _ q10
                                                       (@Transfer.tr_std q6.stage Type Pt) :); (Transfer.doneBase q6.stage _ q11 :) :); (Transfer.discharge _ _ (HGrid n) _ _ q5 q12 :) :);
                                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q13 :)
                                                     exact Transfer.doneClose _ _ q15))

theorem HGrid.card (h : n ≠ 0) : hcard (HGrid n) = n ^ 2 := by
  (suffices q0 : ∀ (x3 : ℕ), (@Not (@Eq ℕ x3 (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0))) → Nat.card (Grid x3) = x3 ^ 2 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q19 := fun (q1 : ShelfModel.Stage) => have q17 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.tr_eq _ _ _ _ _ _ q3 (@Transfer.tr_std q1 ℕ 0) :); have q15 := (fun (q5 : Reidx q1)
        (q6 : ∀ (i : ShelfModel.Sample), ¬q2 (q5.run i) = 0) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :);
        have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Grid ρ.2) _ _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HGrid n) _ (fun i => Grid (q2 (q5.run i)))
        (@Transfer.Prog.models_empty q5.stage) q8 :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (HGrid n)) _ q9 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow 2 n) _ q7 :); have q12 := (Transfer.tr_eq _ _ (hcard (HGrid n)) _ _ _ q10 q11 :); have q14 := (Transfer.finish _ _ q12 (fun (q13 : ShelfModel.Sample) => q0 _ (q6 q13)) :);
        (Transfer.doneBase q5.stage _ q14 :) :); (Transfer.dischargeProof _ _ _ h _ (Transfer.tr_not _ _ q4) q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q17 :)
      exact Transfer.doneClose _ _ q19); clear n card h; intro n h)
  let : NeZero n := ⟨h⟩
  exact Nat.card_eq_fintype_card.trans Grid.card

end OAI.NumberTheory.RankCircuits.EC
