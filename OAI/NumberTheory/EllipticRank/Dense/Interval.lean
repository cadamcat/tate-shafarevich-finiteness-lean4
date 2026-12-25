-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.RankCircuits.NSA.RSum
public import OAI.NumberTheory.RankCircuits.NSA.Cast

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA.Dense
open Growth

variable {G : Scale} {n : ℕˢ}

def low (i : HFin n) : HFin (n+1) := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin (delta% ρ.2)) (fun ρ => Fin ((delta% (delta% ρ.1).2) + 1)) (fun ρ => Fin.castSucc (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin
  (delta% ρ.2)) (HFin n) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) i) (HFin (n + 1)) (by
                                         (set_option backward.isDefEq.respectTransparency false in
                                          have q19 := fun (q1 : ShelfModel.Stage) => have q17 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
                                            (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q16 := (fun (q6 : Reidx q1) (q7 : (i : ShelfModel.Sample) → Fin (q2 (q6.run i)))
                                            (q8 : Rep q6.stage i q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :);
                                            have q10 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ i _ q7 q9 q8 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q9
                                            (@Transfer.tr_std q6.stage ℕ 1) :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat n 1) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                            (n + 1) _ (fun i => q2 (q6.run i) + 1) (@Transfer.Prog.models_empty q6.stage) q12 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q13 :);
                                            have q15 := (@Transfer.Prog.fits q6.stage ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => Fin (ρ.1.2 + 1)) (fun ρ => Fin.castSucc ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2)
                                            (HFin n) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) i) (HFin (n + 1)) (fun i => ⟨⟨PUnit.unit, q2 (q6.run i)⟩, q7 i⟩) q10 q14 :);
                                            (Transfer.doneBase q6.stage _ q15 :) :); (Transfer.discharge _ _ (HFin n) _ _ q5 q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q17 :)
                                          exact Transfer.doneClose _ _ q19))
def high (i : HFin n) : HFin (n+1) := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin (delta% ρ.2)) (fun ρ => Fin ((delta% (delta% ρ.1).2) + 1)) (fun ρ => Fin.succ (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin
  (delta% ρ.2)) (HFin n) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) i) (HFin (n + 1)) (by
                                          (set_option backward.isDefEq.respectTransparency false in
                                           have q19 := fun (q1 : ShelfModel.Stage) => have q17 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
                                             (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q16 := (fun (q6 : Reidx q1) (q7 : (i : ShelfModel.Sample) → Fin (q2
                                             (q6.run i))) (q8 : Rep q6.stage i q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :);
                                             have q10 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ i _ q7 q9 q8 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q9
                                             (@Transfer.tr_std q6.stage ℕ 1) :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat n 1) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                             (fixed ℕ) _ (n + 1) _ (fun i => q2 (q6.run i) + 1) (@Transfer.Prog.models_empty q6.stage) q12 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q13 :);
                                             have q15 := (@Transfer.Prog.fits q6.stage ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => Fin (ρ.1.2 + 1)) (fun ρ => Fin.succ ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2)
                                             (HFin n) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) i) (HFin (n + 1)) (fun i => ⟨⟨PUnit.unit, q2 (q6.run i)⟩, q7 i⟩) q10 q14 :);
                                             (Transfer.doneBase q6.stage _ q15 :) :); (Transfer.discharge _ _ (HFin n) _ _ q5 q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q17 :)
                                           exact Transfer.doneClose _ _ q19))
def first (n : ℕˢ) : HFin (n+1) := @Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => @Fin (@HAdd.hAdd ℕ ℕ ℕ _ (delta% ρ.2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (fun (ρ : (_ : PUnit.{1}) × ℕ) => @OfNat.ofNat
  (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (delta% ρ.2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (nat_lit 0) (@Fin.instOfNat (@HAdd.hAdd ℕ ℕ ℕ _ (delta% ρ.2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) (((fun hpb0 => (by
                                       (set_option backward.isDefEq.respectTransparency false in
                                        exact @instNeZeroNatHAdd_1 hpb0.snd _
                                          (@Nat.instNeZeroSucc 0)))) : ∀ (ρ : (_ : PUnit.{1}) × ℕ), @NeZero ℕ Zero.ofOfNat0 (@HAdd.hAdd ℕ ℕ ℕ _ (delta% ρ.2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) ρ) (nat_lit 0))) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) (HFin (n + 1)) (by
                                       (set_option backward.isDefEq.respectTransparency false in
                                        have q9 := @Nat.instNeZeroSucc 0
                                        have q13 := fun (q1 : ShelfModel.Stage) => have q11 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
                                          (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q4 (@Transfer.tr_std q1 ℕ 1) :);
                                          have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat n 1) _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n + 1) _ (fun i => q2 i + 1)
                                          (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q7 :); have q10 := (@Transfer.Prog.fits q1 ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin (ρ.2 + 1))
                                          (fun ρ => 0) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) (HFin (n + 1)) (fun i => ⟨PUnit.unit, q2 i⟩) q4 q8 :); (Transfer.doneBase q1 _ q10 :) :);
                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q11 :)
                                        exact Transfer.doneClose _ _ q13))
def last (n : ℕˢ) : HFin (n+1) := Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ((delta% ρ.2) + 1)) (fun ρ => Fin.last (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) (HFin (n + 1)) (by
                                      (set_option backward.isDefEq.respectTransparency false in
                                       have q12 := fun (q1 : ShelfModel.Stage) => have q10 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
                                         (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q4 (@Transfer.tr_std q1 ℕ 1) :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _
                                         (@instAddHy._proof_1 ℕ instAddNat n 1) _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n + 1) _ (fun i => q2 i + 1) (@Transfer.Prog.models_empty q1) q6 :);
                                         have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q7 :); have q9 := (@Transfer.Prog.fits q1 ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin (ρ.2 + 1)) (fun ρ => Fin.last ρ.2)
                                         (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) (HFin (n + 1)) (fun i => ⟨PUnit.unit, q2 i⟩) q4 q8 :); (Transfer.doneBase q1 _ q9 :) :);
                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q10 :)
                                       exact Transfer.doneClose _ _ q12))

@[simp] lemma low_val (i : HFin n) : hval (low i) = hval i := by (suffices q0 : ∀ {n : ℕ} (i : Fin n), (Fin.castSucc i).val = i.val from (by
                                                                     set_option backward.isDefEq.respectTransparency false in
                                                                     let q9 := n + 1
                                                                     have q30 := fun (q14 : ShelfModel.Stage) => have q28 := (fun (q15 : ShelfModel.Sample → ℕ) (q16 : Rep q14 n q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                       (fixed ℕ) _ n _ q15 (@Transfer.Prog.models_empty q14) q16 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q17 :); have q27 := (fun (q19 : Reidx q14)
                                                                       (q20 : (i : ShelfModel.Sample) → Fin (q15 (q19.run i))) (q21 : Rep q19.stage i q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i =>
                                                                       q15 (q19.run i)) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx q16 q19) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2)
                                                                       (HFin n) _ i _ q20 q22 q21 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ (fun i => q15 (q19.run i) + 1)
                                                                       (@Transfer.Prog.models_empty q19.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat n 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q22
                                                                       (@Transfer.tr_std _ ℕ _))) :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q24 :); have q26 := (@Transfer.Prog.fits q19.stage
                                                                       ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => Fin (ρ.1.2 + 1)) (fun ρ => Fin.castSucc ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (HFin n)
                                                                       (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) i) (HFin q9) (fun i => ⟨⟨PUnit.unit, q15 (q19.run i)⟩, q20 i⟩) q23 q25 :);
                                                                       (Transfer.doneBase q19.stage _ q26 :) :); (Transfer.discharge _ _ (HFin n) _ _ q18 q27 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 Type ℕ) q28 :)
                                                                     have q43 := fun (q1 : ShelfModel.Stage) => have q41 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                       (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q40 := (fun (q6 : Reidx q1)
                                                                       (q7 : (i : ShelfModel.Sample) → Fin (q2 (q6.run i))) (q8 : Rep q6.stage i q7) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2
                                                                       (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q10
                                                                       (@Transfer.tr_std q6.stage ℕ 1) :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat n 1) _ q11 :);
                                                                       have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ (fun i => q2 (q6.run i) + 1) (@Transfer.Prog.models_empty q6.stage) q12 :);
                                                                       have q31 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ i _ q7 q10 q8 :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                       (Transfer.doneClose _ _ q30) _ q31 :); have q33 := (@Transfer.Prog.models_push q6.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (HFin q9)
                                                                       (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q9) (low i) (fun i => ⟨PUnit.unit, q2 (q6.run i) + 1⟩) (fun i => Fin.castSucc
                                                                       (q7 i)) q13 q32 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q9 (low i)) _ q33 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                       (@hval._proof_1 n i) _ q31 :); have q36 := (Transfer.tr_eq _ _ (hval (low i)) (hval i) _ _ q34 q35 :); have q38 := (fun (q37 : ShelfModel.Sample) => @q0 (q2
                                                                       (q6.run q37)) (q7 q37) :); (Transfer.doneBase q6.stage _ (Transfer.finish _ _ q36 q38) :) :); (Transfer.discharge _ _ (HFin n) _ _ q5 q40 :) :);
                                                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q41 :)
                                                                     exact Transfer.doneClose _ _ q43); clear n low_val i; intro n i); rfl
@[simp] lemma high_val (i : HFin n) : hval (high i) = hval i + 1 := by (suffices q0 : ∀ {x3 : ℕ}, ∀ (x4 : Fin x3), @Eq ℕ ((Fin.succ x4).val) (@HAdd.hAdd ℕ ℕ ℕ _ x4.val (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) from (by
                                                                           set_option backward.isDefEq.respectTransparency false in
                                                                           let q9 := n + 1
                                                                           have q30 := fun (q14 : ShelfModel.Stage) => have q28 := (fun (q15 : ShelfModel.Sample → ℕ) (q16 : Rep q14 n q15) => have q17 := (Transfer.Prog.models_push _
                                                                             (fun ρ => ℕ) (fixed ℕ) _ n _ q15 (@Transfer.Prog.models_empty q14) q16 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q17 :);
                                                                             have q27 := (fun (q19 : Reidx q14) (q20 : (i : ShelfModel.Sample) → Fin (q15 (q19.run i))) (q21 : Rep q19.stage i q20) => have q22 := (Transfer.Prog.models_push _
                                                                             (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q15 (q19.run i)) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx q16 q19) :); have q23 := (Transfer.Prog.models_push _
                                                                             (fun ρ => Fin ρ.2) (HFin n) _ i _ q20 q22 q21 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ (fun i => q15 (q19.run i) + 1)
                                                                             (@Transfer.Prog.models_empty q19.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat n 1) _
                                                                             (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q22 (@Transfer.tr_std _ ℕ _))) :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q24 :);
                                                                             have q26 := (@Transfer.Prog.fits q19.stage ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => Fin (ρ.1.2 + 1)) (fun ρ => Fin.succ ρ.2) (Transfer.Prog.push
                                                                             ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (HFin n) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) i) (HFin q9) (fun i =>
                                                                             ⟨⟨PUnit.unit, q15 (q19.run i)⟩, q20 i⟩) q23 q25 :); (Transfer.doneBase q19.stage _ q26 :) :); (Transfer.discharge _ _ (HFin n) _ _ q18 q27 :) :);
                                                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 Type ℕ) q28 :)
                                                                           have q45 := fun (q1 : ShelfModel.Stage) => have q43 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                             (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q42 := (fun (q6 : Reidx q1)
                                                                             (q7 : (i : ShelfModel.Sample) → Fin (q2 (q6.run i))) (q8 : Rep q6.stage i q7) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2
                                                                             (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q10
                                                                             (@Transfer.tr_std q6.stage ℕ 1) :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat n 1) _ q11 :);
                                                                             have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ (fun i => q2 (q6.run i) + 1) (@Transfer.Prog.models_empty q6.stage) q12 :);
                                                                             have q31 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ i _ q7 q10 q8 :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                             (Transfer.doneClose _ _ q30) _ q31 :); have q33 := (@Transfer.Prog.models_push q6.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (HFin q9)
                                                                             (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q9) (high i) (fun i => ⟨PUnit.unit, q2 (q6.run i) + 1⟩) (fun i => Fin.succ
                                                                             (q7 i)) q13 q32 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q9 (high i)) _ q33 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                             (@hval._proof_1 n i) _ q31 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q7 i).val)
                                                                             (@Transfer.Prog.models_empty q6.stage) q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q36
                                                                             (@Transfer.tr_std q6.stage ℕ 1) :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (hval i) 1) _ q37 :); have q40 := (fun
                                                                             (q39 : ShelfModel.Sample) => @q0 (q2 (q6.run q39)) (q7 q39) :); have q41 := (Transfer.finish _ _ (Transfer.tr_eq _ _ (hval (high i)) _ _ _ q34 q38) q40 :);
                                                                             (Transfer.doneBase q6.stage _ q41 :) :); (Transfer.discharge _ _ (HFin n) _ _ q5 q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q43 :)
                                                                           exact Transfer.doneClose _ _ q45); clear n high_val i; intro n i); rfl

set_option maxHeartbeats 4000000 in
lemma sum_first [G.Small (HFin n)] [G.Small (HFin (n+1))]
    (f : HFin (n+1) → G.R) (lf : Legal f) :
    Scale.sum f = f (first n) + Scale.sum (fun i => f (high i)) := by
  obtain ⟨g,h,rfl⟩ := lf.liftRes
  set a := fun i => g (high i)
  have eqn : hsum g = g (first n) + hsum a := by
    unfold a; (suffices q0 : ∀ {n : Nat} (capture : Finite.{1} (Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (@One.toOfNat1.{0} Nat Nat.instOne))))) (g : Fin
                 (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (@One.toOfNat1.{0} Nat Nat.instOne))) → Real) (capture_1 : Finite.{1} (Fin n)), @Eq.{1} Real (@FMeasure.eval.{0} (Fin
                 (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (@One.toOfNat1.{0} Nat Nat.instOne)))) (@FMeasure.count.{0} (Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat
                 (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (@One.toOfNat1.{0} Nat Nat.instOne)))) (@Finset.univ.{0} (Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat
                 (nat_lit 1) (@One.toOfNat1.{0} Nat Nat.instOne)))) (@Fintype.ofFinite.{0} (Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (@One.toOfNat1.{0} Nat Nat.instOne))))
                 (HFinset.univ._proof_1.{0} (@Subtype.mk.{2} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finite.{1} ρ.2) (@Sigma.mk.{0, 1} PUnit.{1} (fun
                 (ρ : PUnit.{1}) => Type) PUnit.unit.{1} (Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (@One.toOfNat1.{0} Nat Nat.instOne))))) capture))))) fun (x : Fin
                 (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (@One.toOfNat1.{0} Nat Nat.instOne)))) => g x) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (g
                 (@OfNat.ofNat.{0} (Fin (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (@One.toOfNat1.{0} Nat Nat.instOne)))) (nat_lit 0) (@Fin.instOfNat
                 (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n (@OfNat.ofNat.{0} Nat (nat_lit 1) (@One.toOfNat1.{0} Nat Nat.instOne))) (first._proof_1 (@Sigma.mk.{0, 0} PUnit.{1} (fun (ρ : PUnit.{1}) =>
                 Nat) PUnit.unit.{1} n)) (nat_lit 0)))) (@FMeasure.eval.{0} (Fin n) (@FMeasure.count.{0} (Fin n) (@Finset.univ.{0} (Fin n) (@Fintype.ofFinite.{0} (Fin n)
                 (HFinset.univ._proof_1.{0} (@Subtype.mk.{2} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finite.{1} ρ.2) (@Sigma.mk.{0, 1} PUnit.{1} (fun
                 (ρ : PUnit.{1}) => Type) PUnit.unit.{1} (Fin n)) capture_1))))) fun (i : Fin n) => g (@Fin.succ n i))) from (by
                  set_option backward.isDefEq.respectTransparency false in
                  let q4 := n + 1
                  let q10 := GermKit.U.standard Type
                  let q11 := HFin q4
                  let q22 := fixed ℝ
                  let q28 := Arr q11 q22
                  have q33 := instHFiniteHFin q4
                  let q34 := HFinset.univ q11
                  let q35 := HMeasure.count q34
                  let q36 := HFinset.pred (HMeasure.supp q35)
                  let q37 := opackOn q36 (ieval g)
                  let q47 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) q10 Transfer.Prog.empty q11
                  have q69 := instHFiniteHFin n
                  have q70 := @instAddHy._proof_1 ℝ Real.instAdd (ieval g (first n)) (hsum fun i => ieval g (high i))
                  have q77 := @Nat.instNeZeroSucc 0
                  have q81 := fun (q71 : ShelfModel.Stage) => have q79 := (fun (q72 : ShelfModel.Sample → ℕ) (q73 : Rep q71 n q72) => have q74 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q72
                    (@Transfer.Prog.models_empty q71) q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q72 i + 1) (@Transfer.Prog.models_empty q71) (@Transfer.Prog.rep_read q71 _ _ _ _ _
                    (@instAddHy._proof_1 ℕ instAddNat n 1) _ (@Transfer.Prog.models_push q71 _ _ _ _ _ _ _ q74 (@Transfer.tr_std q71 ℕ _))) :); have q76 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q75 :);
                    have q78 := (@Transfer.Prog.fits q71 ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin (ρ.2 + 1)) (fun ρ => 0) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) q11 (fun i => ⟨PUnit.unit, q72 i⟩) q74 q76 :);
                    (Transfer.doneBase q71 _ q78 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q71 Type ℕ) q79 :)
                  let q85 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q28 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q10 q47 q22) g
                  let q89 := HMeasure.count (HFinset.univ (HFin n))
                  let q90 := opackOn (HFinset.pred (HMeasure.supp q89)) fun i => ieval g (high i)
                  have q91 := @HMeasure.count._proof_1 (HFin n) (HFinset.univ (HFin n))
                  let q92 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) q10 Transfer.Prog.empty (HFin n)
                  have q148 := fun (q1 : ShelfModel.Stage) => have q146 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
                    (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q5 (@Transfer.tr_std q1 ℕ 1) :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _
                    (@instAddHy._proof_1 ℕ instAddNat n 1) _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 i + 1) (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.rep_readType _
                    (fun ρ => Fin ρ.2) _ _ q8 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q11 _ (fun i => Fin (q2 i + 1)) (@Transfer.Prog.models_empty q1) q9 :); have q13 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                    Finite ρ.2) _ _ q12 :); have q144 := (fun (q14 : Reidx q1) (q15 : ∀ (i : ShelfModel.Sample), Finite (Fin (q2 (q14.run i) + 1))) => have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2
                    (q14.run i)) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q3 q14) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q16 (@Transfer.tr_std q14.stage ℕ 1) :);
                    have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat n 1) _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q14.run i) + 1)
                    (@Transfer.Prog.models_empty q14.stage) q18 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q11 _ (fun i => Fin (q2
                    (q14.run i) + 1)) (@Transfer.Prog.models_empty q14.stage) q20 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q22 _ (fun i => ℝ) q21 (@Transfer.tr_std q14.stage Type ℝ) :);
                    have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q23 :); have q143 := (fun (q25 : Reidx q14.stage) (q26 : (i : ShelfModel.Sample) → Fin (q2 (q14.run (q25.run i)) + 1) → ℝ)
                    (q27 : Rep q25.stage g q26) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ (HFin n) _ (fun i => Fin (q2 (q14.run (q25.run i)))) (@Transfer.Prog.models_empty q25.stage)
                    (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ n _ _ (@Transfer.Prog.models_empty q25.stage) (@Rep.reidx _ _ _ n _ (Rep.reidx q3 q14) q25))) :);
                    have q30 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q29 :);
                    have q141 : (∀ (q31 : Reidx q25.stage), (∀ (i : ShelfModel.Sample), Finite (Fin (q2 (q14.run (q25.run (q31.run i)))))) → Transfer.Need q31.stage ShelfModel.Stage.first (hsum (ieval g) = Transfer.Prog.read
                      ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) q22 (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) q22 Transfer.Prog.empty (ieval g (first n)))
                      (hsum fun i => ieval g (high i))) q22 q70)) := (fun (q31 : Reidx q25.stage) (q32 : ∀ (i : ShelfModel.Sample), Finite (Fin (q2 (q14.run (q25.run (q31.run i)))))) => let q38 := (q31.stage :);
                    have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q14.run (q25.run (q31.run i)))) (@Transfer.Prog.models_empty q38) (Rep.reidx (Rep.reidx (Rep.reidx q3 q14) q25) q31) :);
                    have q40 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q39 (@Transfer.tr_std q38 ℕ 1) :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat n 1) _ q40 :);
                    have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q14.run (q25.run (q31.run i))) + 1) (@Transfer.Prog.models_empty q38) q41 :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ =>
                    Fin ρ.2) _ _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q11 _ (fun i => Fin (q2 (q14.run (q25.run (q31.run i))) + 1)) (@Transfer.Prog.models_empty q38) q43 :); have q46 := (fun
                    (q45 : ShelfModel.Sample) => q15 (q25.run (q31.run q45)) :); have q48 := (@Transfer.Prog.models_assumeProof q38 ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _ q47 q33 (fun i => ⟨PUnit.unit, Fin (q2 (q14.run (q25.run
                    (q31.run i))) + 1)⟩) q46 q44 :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.univ._proof_2 _ q33) _ q48 :); have q50 := (@Transfer.Prog.models_push q38 ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2)
                    (HFinset q11) q47 q34 (fun i => ⟨PUnit.unit, Fin (q2 (q14.run (q25.run (q31.run i))) + 1)⟩) (fun (i : ShelfModel.Sample) => @Finset.univ (Fin (q2 (q14.run (q25.run (q31.run i))) + 1)) (Fintype.ofFinite (Fin (q2 (q14.run
                    (q25.run (q31.run i))) + 1)))) q44 q49 :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.count._proof_1 q11 q34) _ q50 :); have q52 := (@Transfer.Prog.models_push q38 ((_ : PUnit.{1}) × Type) (fun ρ =>
                    FMeasure ρ.2) (HMeasure q11) q47 q35 (fun i => ⟨PUnit.unit, Fin (q2 (q14.run (q25.run (q31.run i))) + 1)⟩) (fun (i : ShelfModel.Sample) => @FMeasure.count (Fin (q2 (q14.run (q25.run (q31.run i))) + 1)) (@Finset.univ (Fin
                    (q2 (q14.run (q25.run (q31.run i))) + 1)) (Fintype.ofFinite (Fin (q2 (q14.run (q25.run (q31.run i))) + 1))))) q44 q51 :); have q65 := (fun (q53 : Obj.El q11) (q54 : Reidx q38) (q55 : (i : ShelfModel.Sample) → Fin (q2
                    (q14.run (q25.run (q31.run (q54.run i)))) + 1)) (q56 : Rep q54.stage q53 q55) => have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat n 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _
                    (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ n _ _ (@Transfer.Prog.models_empty q54.stage) (@Rep.reidx q38 _ _ n _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q14) q25) q31) q54)) (@Transfer.tr_std _ ℕ _)) :);
                    have q58 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q14.run (q25.run (q31.run (q54.run i)))) + 1) (@Transfer.Prog.models_empty q54.stage) q57 :); have q59 := (Transfer.Prog.rep_readType _
                    (fun ρ => Fin ρ.2) _ _ q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q11 _ (fun i => Fin (q2 (q14.run (q25.run (q31.run (q54.run i)))) + 1)) (@Transfer.Prog.models_empty q54.stage) q59 :);
                    have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q22 _ (fun i => ℝ) q60 (@Transfer.tr_std q54.stage Type ℝ) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q28 _ g _ (fun i => q26
                    (q31.run (q54.run i))) q61 (@Rep.reidx q38 q28 _ g _ (@Rep.reidx _ q28 _ g q26 q27 q31) q54) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q11 _ q53 _ q55 q62 q56 :); (Transfer.Prog.rep_read _ _ _ _ _
                    (@ieval._proof_1 q11 q22 g q53) _ q63 :) :); have q66 := (opackOn_rep q11 _ (ieval g) _ _ (fun i x => q26 (q31.run i) x) q43 (@Transfer.tr_std q38 Type ℝ) q65 q36 :); have q67 := (Transfer.Prog.models_push _ (fun ρ =>
                    ρ.1.2 → ℝ) q28 _ q37 _ (fun i x => q26 (q31.run i) x) q52 q66 :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.eval._proof_1 q11 q35 q37) _ q67 :); have q82 := (Transfer.Prog.rep_read _ _ _ _ _
                    (Transfer.doneClose _ _ q81) _ q39 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q22 _ (fun i => ℝ) q44 (@Transfer.tr_std q38 Type ℝ) :); have q84 := (Transfer.Prog.models_push _ (fun ρ =>
                    ρ.1.2 → ρ.2) q28 _ g _ (fun i => q26 (q31.run i)) q83 (Rep.reidx q27 q31) :); have q86 := (@Transfer.Prog.models_push q38 ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q11 q85 (first n)
                    (fun i => ⟨⟨⟨PUnit.unit, Fin (q2 (q14.run (q25.run (q31.run i))) + 1)⟩, ℝ⟩, q26 (q31.run i)⟩) (fun i => 0) q84 q82 :); have q87 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q11 q22 g (first n)) _ q86 :);
                    have q88 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q22 _ (ieval g (first n)) _ (fun i => q26 (q31.run i) 0) (@Transfer.Prog.models_empty q38) q87 :); have q93 := (@Transfer.Prog.models_assumeProof q38
                    ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _ q92 q69 (fun i => ⟨PUnit.unit, Fin (q2 (q14.run (q25.run (q31.run i))))⟩) q32 (@Transfer.Prog.models_push q38 (PUnit.{1}) _ q10 _ _ _ _ (@Transfer.Prog.models_empty q38)
                    (@Transfer.Prog.rep_readType q38 _ _ _ _ q39)) :); have q94 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.univ._proof_2 _ q69) _ q93 :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ (HFin n) _
                    (fun i => Fin (q2 (q14.run (q25.run (q31.run i))))) (@Transfer.Prog.models_empty q38) (@Transfer.Prog.rep_readType q38 _ _ _ _ q39) :); have q96 := (@Transfer.Prog.models_push q38 ((_ : PUnit.{1}) × Type) (fun ρ =>
                    Finset ρ.2) (HFinset (HFin n)) q92 (HFinset.univ (HFin n)) (fun i => ⟨PUnit.unit, Fin (q2 (q14.run (q25.run (q31.run i))))⟩) (fun (i : ShelfModel.Sample) => @Finset.univ (Fin (q2 (q14.run (q25.run (q31.run i)))))
                    (Fintype.ofFinite (Fin (q2 (q14.run (q25.run (q31.run i))))))) q95 q94 :); have q97 := (@Transfer.Prog.models_push q38 ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2) (HMeasure (HFin n)) q92 q89 (fun i =>
                    ⟨PUnit.unit, Fin (q2 (q14.run (q25.run (q31.run i))))⟩) (fun (i : ShelfModel.Sample) => @FMeasure.count (Fin (q2 (q14.run (q25.run (q31.run i))))) (@Finset.univ (Fin (q2 (q14.run (q25.run (q31.run i)))))
                    (Fintype.ofFinite (Fin (q2 (q14.run (q25.run (q31.run i)))))))) q95 (Transfer.Prog.rep_read _ _ _ _ _ q91 _ q96) :); have q131 := (fun (q98 : Obj.El (HFin n)) (q99 : Reidx q38) (q100 : (i : ShelfModel.Sample) → Fin (q2
                    (q14.run (q25.run (q31.run (q99.run i)))))) (q101 : Rep q99.stage q98 q100) => have q102 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat n 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _
                    (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ n _ _ (@Transfer.Prog.models_empty q99.stage) (@Rep.reidx q38 _ _ n _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q14) q25) q31) q99)) (@Transfer.tr_std _ ℕ _)) :);
                    have q103 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q14.run (q25.run (q31.run (q99.run i)))) + 1) (@Transfer.Prog.models_empty q99.stage) q102 :);
                    have q104 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q103 :); have q105 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q11 _ (fun i => Fin (q2 (q14.run (q25.run (q31.run (q99.run i)))) + 1))
                    (@Transfer.Prog.models_empty q99.stage) q104 :); have q106 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q22 _ (fun i => ℝ) q105 (@Transfer.tr_std q99.stage Type ℝ) :); have q107 := (Transfer.Prog.models_push _
                    (fun ρ => ρ.1.2 → ρ.2) q28 _ g _ (fun i => q26 (q31.run (q99.run i))) q106 (@Rep.reidx q38 q28 _ g _ (Rep.reidx q27 q31) q99) :); have q124 := (fun (q108 : ShelfModel.Stage) => have q122 := (fun
                    (q109 : ShelfModel.Sample → ℕ) (q110 : Rep q108 n q109) => have q111 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q109 (@Transfer.Prog.models_empty q108) q110 :);
                    have q112 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q111 :); have q121 := (fun (q113 : Reidx q108) (q114 : (i : ShelfModel.Sample) → Fin (q109 (q113.run i))) (q115 : Rep q113.stage q98 q114) =>
                    have q116 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q109 (q113.run i)) (@Transfer.Prog.models_empty q113.stage) (Rep.reidx q110 q113) :); have q117 := (Transfer.Prog.models_push _ (fun ρ =>
                    Fin ρ.2) (HFin n) _ q98 _ q114 q116 q115 :); have q118 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q109 (q113.run i) + 1) (@Transfer.Prog.models_empty q113.stage)
                    (@Transfer.Prog.rep_read _ _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat n 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q116 (@Transfer.tr_std _ ℕ _))) :); have q119 := (Transfer.Prog.rep_readType _ (fun ρ =>
                    Fin ρ.2) _ _ q118 :); have q120 := (@Transfer.Prog.fits q113.stage ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => Fin (ρ.1.2 + 1)) (fun ρ => Fin.succ ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2)
                    (HFin n) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) q98) q11 (fun i => ⟨⟨PUnit.unit, q109 (q113.run i)⟩, q114 i⟩) q117 q119 :); (Transfer.doneBase q113.stage _ q120 :) :);
                    (Transfer.discharge _ _ (HFin n) _ _ q112 q121 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q108 Type ℕ) q122 :) :); have q125 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q14) q25) q31) q99 :);
                    have q126 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q14.run (q25.run (q31.run (q99.run i))))) (@Transfer.Prog.models_empty q99.stage) q125 :); have q127 := (Transfer.Prog.models_push _
                    (fun ρ => Fin ρ.2) (HFin n) _ q98 _ q100 q126 q101 :); have q128 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q124) _ q127 :); have q129 := (@Transfer.Prog.models_push q99.stage
                    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q11 q85 (high q98) (fun i => ⟨⟨⟨PUnit.unit, Fin (q2 (q14.run (q25.run (q31.run (q99.run i)))) + 1)⟩, ℝ⟩, q26 (q31.run (q99.run i))⟩)
                    (fun i => Fin.succ (q100 i)) q107 q128 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q11 q22 g (high q98)) _ q129 :) :); have q132 := (opackOn_rep (HFin n) _ (fun i => ieval g (high i)) _ _ (fun i i_1 => q26
                    (q31.run i) (Fin.succ i_1)) (@Transfer.Prog.rep_readType q38 _ _ _ _ q39) (@Transfer.tr_std q38 Type ℝ) q131 (HFinset.pred (HMeasure.supp q89)) :); have q133 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr
                    (HFin n) q22) _ q90 _ (fun i i_1 => q26 (q31.run i) (Fin.succ i_1)) q97 q132 :); have q134 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.eval._proof_1 (HFin n) q89 q90) _ q133 :);
                    have q135 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q22 _ (hsum fun i => ieval g (high i)) _ (fun (i : ShelfModel.Sample) => @FMeasure.eval (Fin (q2 (q14.run (q25.run (q31.run i))))) (@FMeasure.count (Fin (q2 (q14.run
                    (q25.run (q31.run i))))) (@Finset.univ (Fin (q2 (q14.run (q25.run (q31.run i))))) (Fintype.ofFinite (Fin (q2 (q14.run (q25.run (q31.run i)))))))) (fun i_1 => q26 (q31.run i) (Fin.succ i_1))) q88 q134 :);
                    have q136 := (Transfer.tr_eq _ _ (hsum (ieval g)) _ _ _ q68 (Transfer.Prog.rep_read _ _ _ _ _ q70 _ q135) :); have q139 := (fun (q137 : ShelfModel.Sample) => q0 (q15 (q25.run (q31.run q137))) (q26 (q31.run q137))
                    (q32 q137) :); (Transfer.doneBase q38 _ (Transfer.finish _ _ q136 q139) :) :); (Transfer.dischargeProof _ _ _ (id (instHFiniteHFin n)) _ (Transfer.tr_fact (IsHFinite (HFin n)) _ q30) q141 :) :);
                    (Transfer.discharge _ _ q28 _ _ q24 q143 :) :); (Transfer.dischargeProof _ _ _ (id (instHFiniteHFin q4)) _ (Transfer.tr_fact (IsHFinite q11) _ q13) q144 :) :);
                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q146 :)
                  exact Transfer.doneClose _ _ q148); rename_i qc1 qc0; clear n sum_first qc1 qc0 g h lf a; intro n capture g capture)
    simp only [FMeasure.eval_count]
    convert! Fin.sum_univ_succ g

  have ha : ∀ i, G.Mod (a i) := fun i => h _
  have ha' : G.Mod (hsum a) := heval_mod _ (by exact fun I => plot_fun fun J r x a => Plot.app (legal_ieval_const g J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => Fin (ρ.1.2 + 1)) (fun ρ => Fin.succ ρ.2)
    (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J) ‹Plot x›))) (fun i _ => ha i)
  rw [Scale.sum_res (by exact fun I => legal_ieval_const g I) h, Scale.sum_res (by exact fun I => plot_fun fun J r x a => Plot.app (legal_ieval_const g J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => Fin
    (ρ.1.2 + 1)) (fun ρ => Fin.succ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J) ‹Plot x›))) ha, eqn]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := ieval g (first n)
   have q3 := instHFiniteHFin n
   let q4 := q2 + hsum a
   let q5 := Scale.res G q2
   let q6 := q5 + Scale.res G (hsum a)
   have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q9 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
   let q10 := Tropic.Step.two q9
   let q11 := Scale.R.val (Scale.res G q4)
   let q12 := Scale.R.val (Scale.res G (hsum a))
   let q13 := Tropic.Op.sub q9 q11 (Scale.R.val q5 + q12)
   let q14 := Tropic.Step.one q9
   let q15 := q4 - q11
   let q16 := q2 - Scale.R.val q5
   let q17 : (Tropic.Basis q9) := { base := 23, env := Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => hsum a - q12) (Tropic.fork q9 1 (fun h => q14) fun h => q13)) (Tropic.fork q9 3 (fun h => Scale.R.val q5)
                                      (Tropic.fork q9 4 (fun h => q12) fun h => Scale.R.val q5 + q12))) (Tropic.fork q9 8 (Tropic.fork q9 6 (fun h => q11) (Tropic.fork q9 7 (fun h => q2) fun h => hsum a)) (Tropic.fork q9 9 (fun h => q4)
     (Tropic.fork q9 10 (fun h => q15) fun h => q16))) }
   have q18 := Tropic.spot_intro q9 q17 5 (Scale.R.val q5 + q12) 23 rfl rfl
   have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q17 2 q13 23 rfl rfl) _ _ q18 _ _ (Tropic.spot_intro q9 q17 6 q11 23 rfl rfl) (Tropic.Op.subRow q9 q11 (Scale.R.val q5 + q12))
   have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q17 7 q2 23 rfl rfl) _ _ (Tropic.spot_intro q9 q17 8 (hsum a) 23 rfl rfl) _ _ (Tropic.spot_intro q9 q17 9 q4 23 rfl rfl) rfl
   have q21 := Tropic.Lin.rzPlus _ _ _ q19 _ (Tropic.Lin.rzNeg _ _ _ q20)
   have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q9 _ _ _ (@Tropic.spot_intro q9 _ 3 _ 23 rfl rfl) q12 _ (@Tropic.spot_intro q9 _ 4 q12 23 rfl rfl) _ _ (@Tropic.spot_intro q9 _ 5 _ 23 rfl rfl) rfl) _ q21
   have q23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q17 10 q15 23 rfl rfl) _ _ (Tropic.spot_intro q9 q17 6 q11 23 rfl rfl) _ _ (Tropic.spot_intro q9 q17 9 q4 23 rfl rfl) (Tropic.Op.subRow q9 q4 q11)
   have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q17 _ (@Tropic.Lin.radd q9 q17 q16 _ (@Tropic.spot_intro q9 q17 11 q16 23 rfl rfl) _ _ (@Tropic.spot_intro q9 q17 3 _ 23 rfl rfl) q2 _ (Tropic.spot_intro q9 q17 7 q2 23 rfl rfl)
     (@Tropic.Op.subRow q9 q2 _))) _ (@Tropic.Lin.rzNeg q9 q17 _ (@Tropic.Lin.radd q9 q17 _ _ (@Tropic.spot_intro q9 q17 0 _ 23 rfl rfl) q12 _ (@Tropic.spot_intro q9 q17 4 q12 23 rfl rfl) _ _ (Tropic.spot_intro q9 q17 8 (hsum a) 23 rfl rfl)
     (@Tropic.Op.subRow q9 _ q12)))
   have q25 := Tropic.Lin.rzPlus _ _ _ q22 _ (Tropic.Lin.rzPlus _ _ _ q23 _ q24)
   have q28 := Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (h (first n))
   have q29 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v G) q14 q16) (@Iff.refl _) q28
   have q30 := Tropic.spot_intro q9 q17 0 (hsum a - q12) 23 rfl rfl
   have q32 := Tropic.Lin.ofZero _ _ false q4 _ (@Tropic.Lin.rzPlus q9 q17 _ q20 _ (@Tropic.Lin.radd q9 q17 _ _ q30 q12 _ (@Tropic.spot_intro q9 q17 4 q12 23 rfl rfl) _ _ (Tropic.spot_intro q9 q17 8 (hsum a) 23 rfl rfl)
     (@Tropic.Op.subRow q9 _ q12)))
   have q52 := fun (q27 : ¬Tropic.Cmp q9 (Scale.v G) q4 q14) => have q38 := (fun (q33 : Tropic.Cmp q9 q10 q4 q12) => have q34 := (Tropic.Step.cmp_link _ _ _ _ q33 (Tropic.Step.cmp_z _ _ _ _ q27) :); have q35 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q9 q17 4 q12 23 rfl rfl) _ _ (Tropic.spot_intro q9 q17 1 q14 23 rfl rfl) (@Scale.R.mod G (Scale.res G (hsum a))) q34 (Tropic.Mag.rootMark q9 (Scale.v G)) :); have q36 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q9 q17 9 q4 23 rfl rfl) _ _ (Tropic.spot_intro q9 q17 4 q12 23 rfl rfl) q33 (Tropic.Step.cmp_z _ _ _ _ q27) (Tropic.Mag.twoMark q9 (Scale.v G)) :); have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q9 q17 1 q14 23 rfl rfl) _ _ (Tropic.spot_intro q9 q17 9 q4 23 rfl rfl) q27 (Tropic.Step.cmp_z _ _ _ _ q29) _ (Tropic.Mag.plus _ _ _ _ q35 _ q36) (@Tropic.checked q9 q17 _ 23 rfl rfl) :);
     (Tropic.Mag.finish _ _ q37 :) :); have q39 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q9 q17 4 q12 23 rfl rfl) q38 :); have q40 := (Tropic.Lin.plus _ _ _ _ _ q32 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 4))) q39 :); have q43 := (fun (q41 : Tropic.Cmp q9 q10 q4 q2) => have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q17 1 q14 23 rfl rfl) _ _ (Tropic.spot_intro q9 q17 9 q4 23 rfl rfl) q27
     (Tropic.Step.cmp_z _ _ _ _ q29) _ (@Tropic.Mag.plus q9 q17 _ _ (@Tropic.Mag.weak q9 q17 _ _ q2 _ (Tropic.spot_intro q9 q17 7 q2 23 rfl rfl) q14 _ (Tropic.spot_intro q9 q17 1 q14 23 rfl rfl) (h (first n))
     (@Tropic.Step.cmp_link q9 q10 q4 q2 q41 (Tropic.Step.cmp_z _ _ _ _ q27)) (Tropic.Mag.rootMark q9 (Scale.v G))) _ (@Tropic.Mag.weak q9 q17 _ q10 q4 _ (Tropic.spot_intro q9 q17 9 q4 23 rfl rfl) q2 _
     (Tropic.spot_intro q9 q17 7 q2 23 rfl rfl) q41 (Tropic.Step.cmp_z _ _ _ _ q27) (Tropic.Mag.twoMark q9 (Scale.v G)))) (@Tropic.checked q9 q17 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q42 :) :);
     have q44 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q9 q17 7 q2 23 rfl rfl) q43 :); have q47 := (fun (q31 : ¬Tropic.Cmp q9 q10 q4 (hsum a - q12)) => have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 7))) q44 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q30 q31) :); (Tropic.Lin.finish q9 q17 false q4 true (Tropic.Pack.spot (Nat.pow 23 9))
     (Tropic.spot_intro q9 q17 9 q4 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))) (Tropic.Lin.plus _ _ _ _ _ q40 _ q45) 0 (@Tropic.checked q9 q17 _ 23 rfl rfl)
     (Tropic.Step.cmp_z _ _ _ _ q27) :) :); have q48 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q47) (Tropic.Step.cmp_z _ _ _ _ q27) :); have q49 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ q30 _ _
     (Tropic.spot_intro q9 q17 1 q14 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) ha')) q48 :); have q50 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q17 9 q4 23 rfl rfl) _ _ q30
     (Classical.byContradiction q47) (Tropic.Step.cmp_z _ _ _ _ q27) (Tropic.Mag.twoMark q9 (Scale.v G)) :); have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q17 1 q14 23 rfl rfl) _ _
     (Tropic.spot_intro q9 q17 9 q4 23 rfl rfl) q27 (Tropic.Step.cmp_z _ _ _ _ q29) _ (Tropic.Mag.plus _ _ _ _ q49 _ q50) (@Tropic.checked q9 q17 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q51 :)
   have q53 := Tropic.Op.impApp _ _ (@Scale.res_approx G q4) (Classical.byContradiction q52)
   have q54 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v G) q14 q15) (@Iff.refl _) q53
   let q60 := Scale.R.val q6
   have q80 := fun (q1 : ¬Scale.res G q4 = q6) => have q57 := (fun (q55 : Tropic.Good q9 false false q13) => q1 (@Iff.mpr _ _ (@RTrop.eq G _ q6) (@Iff.mpr _ _ (@Tropic.Op.eqSub q9 q11 _) q55)) :); have q61 := (fun (q59 : q11 = q60) => q1
     (@Iff.mpr _ _ (@RTrop.eq G _ q6) q59) :); have q62 := (Tropic.Op.impApp _ _ (@Scale.R.gap G _ q6) (Iff.mpr (@Iff.refl _) q61) :); have q64 := (fun (q58 : ¬Tropic.Cmp q9 (Scale.v G) q14 q13) => @Iff.mp _ (¬¬Grow (Scale.v G) 1
     (q11 - q60)) (@Iff.refl _) q62 (@Iff.mpr _ _ (@Iff.refl _) q58) :); have q65 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q17 1 q14 23 rfl rfl) _ _ (Tropic.spot_intro q9 q17 2 q13 23 rfl rfl) (Classical.byContradiction q64)
     (Tropic.Step.cmp_z _ _ _ _ q29) (Tropic.Mag.rootMark q9 (Scale.v G)) :); have q68 := (fun (q26 : Tropic.Cmp q9 q10 q13 q15) => have q66 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q17 2 q13 23 rfl rfl) _ _
     (Tropic.spot_intro q9 q17 10 q15 23 rfl rfl) q26 q57 (Tropic.Mag.twoMark q9 (Scale.v G)) :); have q67 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q17 10 q15 23 rfl rfl) _ _ (Tropic.spot_intro q9 q17 1 q14 23 rfl rfl) q54
     (Tropic.Step.cmp_link _ _ _ _ q26 q57) _ (Tropic.Mag.plus _ _ _ _ q65 _ q66) (@Tropic.checked q9 q17 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q67 :) :); have q69 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q9 q17 10 q15 23 rfl rfl) q68 :); have q70 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q13 _ q25) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) q69 :); have q73 := (fun
     (q71 : Tropic.Cmp q9 q10 q13 q16) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q9 q17 _ _ q16 _ (Tropic.spot_intro q9 q17 11 q16 23 rfl rfl) q14 _ (Tropic.spot_intro q9 q17 1 q14 23 rfl rfl) q29
     (@Tropic.Step.cmp_link q9 q10 q13 q16 q71 q57) _ (@Tropic.Mag.plus q9 q17 _ _ q65 _ (@Tropic.Mag.weak q9 q17 _ q10 q13 _ (Tropic.spot_intro q9 q17 2 q13 23 rfl rfl) q16 _ (Tropic.spot_intro q9 q17 11 q16 23 rfl rfl) q71 q57
     (Tropic.Mag.twoMark q9 (Scale.v G)))) (@Tropic.checked q9 q17 _ 23 rfl rfl)) :); have q74 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q17 11 q16 23 rfl rfl) q73 :); have q77 := (fun (q7 : ¬Tropic.Cmp q9 q10 q13
     (hsum a - q12)) => have q75 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 11)) q74 (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q30 q7) :); (Tropic.Lin.finish q9 q17 false q13 false
     (Tropic.Pack.spot (Nat.pow 23 2)) (@Tropic.spot_intro q9 _ 2 q13 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3))
     (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot
     (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 0))))
     (Tropic.Lin.plus _ _ _ _ _ q70 _ q75) 0 (@Tropic.checked q9 q17 _ 23 rfl rfl) q57 :) :); have q78 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q77) q57 :); have q79 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro _ _ 0 _ 23 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) ha')) q78 _ (@Tropic.Mag.plus q9 q17 _ _ q65 _
     (@Tropic.Mag.weak q9 q17 _ q10 q13 _ (Tropic.spot_intro q9 q17 2 q13 23 rfl rfl) _ _ q30 (Classical.byContradiction q77) q57 (Tropic.Mag.twoMark q9 (Scale.v G)))) (@Tropic.checked q9 q17 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q79 :)
   exact Classical.byContradiction q80)

set_option maxHeartbeats 4000000 in
lemma sum_last [G.Small (HFin n)] [G.Small (HFin (n+1))]
    (f : HFin (n+1) → G.R) (lf : Legal f) :
    Scale.sum f = f (last n) + Scale.sum (fun i => f (low i)) := by
  obtain ⟨g,h,rfl⟩ := lf.liftRes
  set a := fun i => g (low i)
  have eqn : hsum g = g (last n) + hsum a := by
    unfold a; (suffices q0 : ∀ {x11 : ℕ}, ∀ (capture : @Finite (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ x11 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)))), ∀ (x13 : (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ x11 (@OfNat.ofNat ℕ
                 (nat_lit 1) One.toOfNat1))) → ℝ), ∀ (x14 : Finite (Fin x11)), @Eq ℝ (@FMeasure.eval (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ x11 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (@FMeasure.count (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ x11 (@OfNat.ofNat ℕ
                 (nat_lit 1) One.toOfNat1))) (@Finset.univ (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ x11 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (@Fintype.ofFinite (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ x11 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)))
                 (HFinset.univ._proof_1 ⟨⟨PUnit.unit, Fin (x11 + 1)⟩, capture⟩)))) (fun x => x13 x)) (@HAdd.hAdd ℝ ℝ ℝ _ (x13 (Fin.last x11)) (@FMeasure.eval (Fin x11) (@FMeasure.count (Fin x11) (@Finset.univ (Fin x11) (@Fintype.ofFinite
                 (Fin x11) (HFinset.univ._proof_1 ⟨⟨PUnit.unit, Fin x11⟩, x14⟩)))) (fun i => x13 (Fin.castSucc i)))) from (by
                  set_option backward.isDefEq.respectTransparency false in
                  let q4 := n + 1
                  let q10 := GermKit.U.standard Type
                  let q11 := HFin q4
                  let q22 := fixed ℝ
                  let q28 := Arr q11 q22
                  have q33 := instHFiniteHFin q4
                  let q34 := HFinset.univ q11
                  let q35 := HMeasure.count q34
                  let q36 := HFinset.pred (HMeasure.supp q35)
                  let q37 := opackOn q36 (ieval g)
                  let q47 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) q10 Transfer.Prog.empty q11
                  have q69 := instHFiniteHFin n
                  have q70 := @instAddHy._proof_1 ℝ Real.instAdd (ieval g (last n)) (hsum fun i => ieval g (low i))
                  have q80 := fun (q71 : ShelfModel.Stage) => have q78 := (fun (q72 : ShelfModel.Sample → ℕ) (q73 : Rep q71 n q72) => have q74 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q72
                    (@Transfer.Prog.models_empty q71) q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q72 i + 1) (@Transfer.Prog.models_empty q71) (@Transfer.Prog.rep_read q71 _ _ _ _ _
                    (@instAddHy._proof_1 ℕ instAddNat n 1) _ (@Transfer.Prog.models_push q71 _ _ _ _ _ _ _ q74 (@Transfer.tr_std q71 ℕ _))) :); have q76 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q75 :);
                    have q77 := (@Transfer.Prog.fits q71 ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin (ρ.2 + 1)) (fun ρ => Fin.last ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) q11 (fun i =>
                    ⟨PUnit.unit, q72 i⟩) q74 q76 :); (Transfer.doneBase q71 _ q77 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q71 Type ℕ) q78 :)
                  let q84 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q28 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q10 q47 q22) g
                  let q88 := HMeasure.count (HFinset.univ (HFin n))
                  let q89 := opackOn (HFinset.pred (HMeasure.supp q88)) fun i => ieval g (low i)
                  have q90 := @HMeasure.count._proof_1 (HFin n) (HFinset.univ (HFin n))
                  let q91 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) q10 Transfer.Prog.empty (HFin n)
                  have q147 := fun (q1 : ShelfModel.Stage) => have q145 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
                    (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q5 (@Transfer.tr_std q1 ℕ 1) :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _
                    (@instAddHy._proof_1 ℕ instAddNat n 1) _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 i + 1) (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.rep_readType _
                    (fun ρ => Fin ρ.2) _ _ q8 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q11 _ (fun i => Fin (q2 i + 1)) (@Transfer.Prog.models_empty q1) q9 :); have q13 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                    Finite ρ.2) _ _ q12 :); have q143 := (fun (q14 : Reidx q1) (q15 : ∀ (i : ShelfModel.Sample), Finite (Fin (q2 (q14.run i) + 1))) => have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2
                    (q14.run i)) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q3 q14) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q16 (@Transfer.tr_std q14.stage ℕ 1) :);
                    have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat n 1) _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q14.run i) + 1)
                    (@Transfer.Prog.models_empty q14.stage) q18 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q11 _ (fun i => Fin (q2
                    (q14.run i) + 1)) (@Transfer.Prog.models_empty q14.stage) q20 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q22 _ (fun i => ℝ) q21 (@Transfer.tr_std q14.stage Type ℝ) :);
                    have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q23 :); have q142 := (fun (q25 : Reidx q14.stage) (q26 : (i : ShelfModel.Sample) → Fin (q2 (q14.run (q25.run i)) + 1) → ℝ)
                    (q27 : Rep q25.stage g q26) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ (HFin n) _ (fun i => Fin (q2 (q14.run (q25.run i)))) (@Transfer.Prog.models_empty q25.stage)
                    (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ n _ _ (@Transfer.Prog.models_empty q25.stage) (@Rep.reidx _ _ _ n _ (Rep.reidx q3 q14) q25))) :);
                    have q30 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q29 :);
                    have q140 : (∀ (q31 : Reidx q25.stage), (∀ (i : ShelfModel.Sample), Finite (Fin (q2 (q14.run (q25.run (q31.run i)))))) → Transfer.Need q31.stage ShelfModel.Stage.first (hsum (ieval g) = Transfer.Prog.read
                      ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) q22 (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) q22 Transfer.Prog.empty (ieval g (last n)))
                      (hsum fun i => ieval g (low i))) q22 q70)) := (fun (q31 : Reidx q25.stage) (q32 : ∀ (i : ShelfModel.Sample), Finite (Fin (q2 (q14.run (q25.run (q31.run i)))))) => let q38 := (q31.stage :);
                    have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q14.run (q25.run (q31.run i)))) (@Transfer.Prog.models_empty q38) (Rep.reidx (Rep.reidx (Rep.reidx q3 q14) q25) q31) :);
                    have q40 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q39 (@Transfer.tr_std q38 ℕ 1) :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat n 1) _ q40 :);
                    have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q14.run (q25.run (q31.run i))) + 1) (@Transfer.Prog.models_empty q38) q41 :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ =>
                    Fin ρ.2) _ _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q11 _ (fun i => Fin (q2 (q14.run (q25.run (q31.run i))) + 1)) (@Transfer.Prog.models_empty q38) q43 :); have q46 := (fun
                    (q45 : ShelfModel.Sample) => q15 (q25.run (q31.run q45)) :); have q48 := (@Transfer.Prog.models_assumeProof q38 ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _ q47 q33 (fun i => ⟨PUnit.unit, Fin (q2 (q14.run (q25.run
                    (q31.run i))) + 1)⟩) q46 q44 :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.univ._proof_2 _ q33) _ q48 :); have q50 := (@Transfer.Prog.models_push q38 ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2)
                    (HFinset q11) q47 q34 (fun i => ⟨PUnit.unit, Fin (q2 (q14.run (q25.run (q31.run i))) + 1)⟩) (fun (i : ShelfModel.Sample) => @Finset.univ (Fin (q2 (q14.run (q25.run (q31.run i))) + 1)) (Fintype.ofFinite (Fin (q2 (q14.run
                    (q25.run (q31.run i))) + 1)))) q44 q49 :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.count._proof_1 q11 q34) _ q50 :); have q52 := (@Transfer.Prog.models_push q38 ((_ : PUnit.{1}) × Type) (fun ρ =>
                    FMeasure ρ.2) (HMeasure q11) q47 q35 (fun i => ⟨PUnit.unit, Fin (q2 (q14.run (q25.run (q31.run i))) + 1)⟩) (fun (i : ShelfModel.Sample) => @FMeasure.count (Fin (q2 (q14.run (q25.run (q31.run i))) + 1)) (@Finset.univ (Fin
                    (q2 (q14.run (q25.run (q31.run i))) + 1)) (Fintype.ofFinite (Fin (q2 (q14.run (q25.run (q31.run i))) + 1))))) q44 q51 :); have q65 := (fun (q53 : Obj.El q11) (q54 : Reidx q38) (q55 : (i : ShelfModel.Sample) → Fin (q2
                    (q14.run (q25.run (q31.run (q54.run i)))) + 1)) (q56 : Rep q54.stage q53 q55) => have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat n 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _
                    (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ n _ _ (@Transfer.Prog.models_empty q54.stage) (@Rep.reidx q38 _ _ n _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q14) q25) q31) q54)) (@Transfer.tr_std _ ℕ _)) :);
                    have q58 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q14.run (q25.run (q31.run (q54.run i)))) + 1) (@Transfer.Prog.models_empty q54.stage) q57 :); have q59 := (Transfer.Prog.rep_readType _
                    (fun ρ => Fin ρ.2) _ _ q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q11 _ (fun i => Fin (q2 (q14.run (q25.run (q31.run (q54.run i)))) + 1)) (@Transfer.Prog.models_empty q54.stage) q59 :);
                    have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q22 _ (fun i => ℝ) q60 (@Transfer.tr_std q54.stage Type ℝ) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q28 _ g _ (fun i => q26
                    (q31.run (q54.run i))) q61 (@Rep.reidx q38 q28 _ g _ (@Rep.reidx _ q28 _ g q26 q27 q31) q54) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q11 _ q53 _ q55 q62 q56 :); (Transfer.Prog.rep_read _ _ _ _ _
                    (@ieval._proof_1 q11 q22 g q53) _ q63 :) :); have q66 := (opackOn_rep q11 _ (ieval g) _ _ (fun i x => q26 (q31.run i) x) q43 (@Transfer.tr_std q38 Type ℝ) q65 q36 :); have q67 := (Transfer.Prog.models_push _ (fun ρ =>
                    ρ.1.2 → ℝ) q28 _ q37 _ (fun i x => q26 (q31.run i) x) q52 q66 :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.eval._proof_1 q11 q35 q37) _ q67 :); have q81 := (Transfer.Prog.rep_read _ _ _ _ _
                    (Transfer.doneClose _ _ q80) _ q39 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q22 _ (fun i => ℝ) q44 (@Transfer.tr_std q38 Type ℝ) :); have q83 := (Transfer.Prog.models_push _ (fun ρ =>
                    ρ.1.2 → ρ.2) q28 _ g _ (fun i => q26 (q31.run i)) q82 (Rep.reidx q27 q31) :); have q85 := (@Transfer.Prog.models_push q38 ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q11 q84 (last n)
                    (fun i => ⟨⟨⟨PUnit.unit, Fin (q2 (q14.run (q25.run (q31.run i))) + 1)⟩, ℝ⟩, q26 (q31.run i)⟩) (fun i => Fin.last (q2 (q14.run (q25.run (q31.run i))))) q83 q81 :); have q86 := (Transfer.Prog.rep_read _ _ _ _ _
                    (@ieval._proof_1 q11 q22 g (last n)) _ q85 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q22 _ (ieval g (last n)) _ (fun i => q26 (q31.run i) (Fin.last (q2 (q14.run (q25.run (q31.run i))))))
                    (@Transfer.Prog.models_empty q38) q86 :); have q92 := (@Transfer.Prog.models_assumeProof q38 ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _ q91 q69 (fun i => ⟨PUnit.unit, Fin (q2 (q14.run (q25.run (q31.run i))))⟩) q32
                    (@Transfer.Prog.models_push q38 (PUnit.{1}) _ q10 _ _ _ _ (@Transfer.Prog.models_empty q38) (@Transfer.Prog.rep_readType q38 _ _ _ _ q39)) :); have q93 := (Transfer.Prog.rep_read _ _ _ _ _
                    (@HFinset.univ._proof_2 _ q69) _ q92 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ (HFin n) _ (fun i => Fin (q2 (q14.run (q25.run (q31.run i))))) (@Transfer.Prog.models_empty q38)
                    (@Transfer.Prog.rep_readType q38 _ _ _ _ q39) :); have q95 := (@Transfer.Prog.models_push q38 ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset (HFin n)) q91 (HFinset.univ (HFin n)) (fun i => ⟨PUnit.unit, Fin (q2
                    (q14.run (q25.run (q31.run i))))⟩) (fun (i : ShelfModel.Sample) => @Finset.univ (Fin (q2 (q14.run (q25.run (q31.run i))))) (Fintype.ofFinite (Fin (q2 (q14.run (q25.run (q31.run i))))))) q94 q93 :);
                    have q96 := (@Transfer.Prog.models_push q38 ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2) (HMeasure (HFin n)) q91 q88 (fun i => ⟨PUnit.unit, Fin (q2 (q14.run (q25.run (q31.run i))))⟩) (fun (i : ShelfModel.Sample) =>
                    @FMeasure.count (Fin (q2 (q14.run (q25.run (q31.run i))))) (@Finset.univ (Fin (q2 (q14.run (q25.run (q31.run i))))) (Fintype.ofFinite (Fin (q2 (q14.run (q25.run (q31.run i)))))))) q94
                    (Transfer.Prog.rep_read _ _ _ _ _ q90 _ q95) :); have q130 := (fun (q97 : Obj.El (HFin n)) (q98 : Reidx q38) (q99 : (i : ShelfModel.Sample) → Fin (q2 (q14.run (q25.run (q31.run (q98.run i))))))
                    (q100 : Rep q98.stage q97 q99) => have q101 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat n 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ n _ _
                    (@Transfer.Prog.models_empty q98.stage) (@Rep.reidx q38 _ _ n _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q14) q25) q31) q98)) (@Transfer.tr_std _ ℕ _)) :); have q102 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                    (fixed ℕ) _ q4 _ (fun i => q2 (q14.run (q25.run (q31.run (q98.run i)))) + 1) (@Transfer.Prog.models_empty q98.stage) q101 :); have q103 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q102 :);
                    have q104 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q11 _ (fun i => Fin (q2 (q14.run (q25.run (q31.run (q98.run i)))) + 1)) (@Transfer.Prog.models_empty q98.stage) q103 :);
                    have q105 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ q22 _ (fun i => ℝ) q104 (@Transfer.tr_std q98.stage Type ℝ) :); have q106 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q28 _ g _ (fun i => q26
                    (q31.run (q98.run i))) q105 (@Rep.reidx q38 q28 _ g _ (Rep.reidx q27 q31) q98) :); have q123 := (fun (q107 : ShelfModel.Stage) => have q121 := (fun (q108 : ShelfModel.Sample → ℕ) (q109 : Rep q107 n q108) =>
                    have q110 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q108 (@Transfer.Prog.models_empty q107) q109 :); have q111 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q110 :); have q120 := (fun
                    (q112 : Reidx q107) (q113 : (i : ShelfModel.Sample) → Fin (q108 (q112.run i))) (q114 : Rep q112.stage q97 q113) => have q115 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q108 (q112.run i))
                    (@Transfer.Prog.models_empty q112.stage) (Rep.reidx q109 q112) :); have q116 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ q97 _ q113 q115 q114 :); have q117 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                    (fixed ℕ) _ q4 _ (fun i => q108 (q112.run i) + 1) (@Transfer.Prog.models_empty q112.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat n 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q115
                    (@Transfer.tr_std _ ℕ _))) :); have q118 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q117 :); have q119 := (@Transfer.Prog.fits q112.stage ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => Fin (ρ.1.2 + 1))
                    (fun ρ => Fin.castSucc ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (HFin n) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) q97) q11 (fun i => ⟨⟨PUnit.unit, q108
                    (q112.run i)⟩, q113 i⟩) q116 q118 :); (Transfer.doneBase q112.stage _ q119 :) :); (Transfer.discharge _ _ (HFin n) _ _ q111 q120 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q107 Type ℕ) q121 :) :);
                    have q124 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q14) q25) q31) q98 :); have q125 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q14.run (q25.run (q31.run (q98.run i)))))
                    (@Transfer.Prog.models_empty q98.stage) q124 :); have q126 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ q97 _ q99 q125 q100 :); have q127 := (Transfer.Prog.rep_read _ _ _ _ _
                    (Transfer.doneClose _ _ q123) _ q126 :); have q128 := (@Transfer.Prog.models_push q98.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q11 q84 (low q97) (fun i => ⟨⟨⟨PUnit.unit, Fin
                    (q2 (q14.run (q25.run (q31.run (q98.run i)))) + 1)⟩, ℝ⟩, q26 (q31.run (q98.run i))⟩) (fun i => Fin.castSucc (q99 i)) q106 q127 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q11 q22 g (low q97)) _ q128 :) :);
                    have q131 := (opackOn_rep (HFin n) _ (fun i => ieval g (low i)) _ _ (fun i i_1 => q26 (q31.run i) (Fin.castSucc i_1)) (@Transfer.Prog.rep_readType q38 _ _ _ _ q39) (@Transfer.tr_std q38 Type ℝ) q130 (HFinset.pred
                    (HMeasure.supp q88)) :); have q132 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr (HFin n) q22) _ q89 _ (fun i i_1 => q26 (q31.run i) (Fin.castSucc i_1)) q96 q131 :);
                    have q133 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.eval._proof_1 (HFin n) q88 q89) _ q132 :); have q134 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q22 _ (hsum fun i => ieval g (low i)) _ (fun
                    (i : ShelfModel.Sample) => @FMeasure.eval (Fin (q2 (q14.run (q25.run (q31.run i))))) (@FMeasure.count (Fin (q2 (q14.run (q25.run (q31.run i))))) (@Finset.univ (Fin (q2 (q14.run (q25.run (q31.run i))))) (Fintype.ofFinite
                    (Fin (q2 (q14.run (q25.run (q31.run i)))))))) (fun i_1 => q26 (q31.run i) (Fin.castSucc i_1))) q87 q133 :); have q135 := (Transfer.tr_eq _ _ (hsum (ieval g)) _ _ _ q68 (Transfer.Prog.rep_read _ _ _ _ _ q70 _ q134) :);
                    have q138 := (fun (q136 : ShelfModel.Sample) => q0 (q15 (q25.run (q31.run q136))) (q26 (q31.run q136)) (q32 q136) :); (Transfer.doneBase q38 _ (Transfer.finish _ _ q135 q138) :) :); (Transfer.dischargeProof _ _ _ (id
                    (instHFiniteHFin n)) _ (Transfer.tr_fact (IsHFinite (HFin n)) _ q30) q140 :) :); (Transfer.discharge _ _ q28 _ _ q24 q142 :) :); (Transfer.dischargeProof _ _ _ (id (instHFiniteHFin q4)) _ (Transfer.tr_fact
                    (IsHFinite q11) _ q13) q143 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q145 :)
                  exact Transfer.doneClose _ _ q147); rename_i qc1 qc0; clear n sum_last qc1 qc0 g h lf a; intro n capture g capture)
    simp only [FMeasure.eval_count]
    rw [add_comm (g _)]; convert! Fin.sum_univ_castSucc g

  have ha : ∀ i, G.Mod (a i) := fun i => h _
  have ha' : G.Mod (hsum a) := heval_mod _ (by exact fun I => plot_fun fun J r x a => Plot.app (legal_ieval_const g J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => Fin (ρ.1.2 + 1)) (fun ρ => Fin.castSucc ρ.2)
    (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J) ‹Plot x›))) (fun i _ => ha i)
  rw [Scale.sum_res (by exact fun I => legal_ieval_const g I) h, Scale.sum_res (by exact fun I => plot_fun fun J r x a => Plot.app (legal_ieval_const g J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => Fin
    (ρ.1.2 + 1)) (fun ρ => Fin.castSucc ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J) ‹Plot x›))) ha, eqn]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := ieval g (last n)
   have q3 := instHFiniteHFin n
   let q4 := q2 + hsum a
   let q5 := Scale.res G q2
   let q6 := q5 + Scale.res G (hsum a)
   have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q9 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
   let q10 := Tropic.Step.two q9
   let q11 := Scale.R.val (Scale.res G q4)
   let q12 := Scale.R.val (Scale.res G (hsum a))
   let q13 := Tropic.Op.sub q9 q11 (Scale.R.val q5 + q12)
   let q14 := Tropic.Step.one q9
   let q15 := q4 - q11
   let q16 := q2 - Scale.R.val q5
   let q17 : (Tropic.Basis q9) := { base := 23, env := Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => hsum a - q12) (Tropic.fork q9 1 (fun h => q14) fun h => q13)) (Tropic.fork q9 3 (fun h => Scale.R.val q5)
                                      (Tropic.fork q9 4 (fun h => q12) fun h => Scale.R.val q5 + q12))) (Tropic.fork q9 8 (Tropic.fork q9 6 (fun h => q11) (Tropic.fork q9 7 (fun h => q2) fun h => hsum a)) (Tropic.fork q9 9 (fun h => q4)
     (Tropic.fork q9 10 (fun h => q15) fun h => q16))) }
   have q18 := Tropic.spot_intro q9 q17 5 (Scale.R.val q5 + q12) 23 rfl rfl
   have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q17 2 q13 23 rfl rfl) _ _ q18 _ _ (Tropic.spot_intro q9 q17 6 q11 23 rfl rfl) (Tropic.Op.subRow q9 q11 (Scale.R.val q5 + q12))
   have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q17 7 q2 23 rfl rfl) _ _ (Tropic.spot_intro q9 q17 8 (hsum a) 23 rfl rfl) _ _ (Tropic.spot_intro q9 q17 9 q4 23 rfl rfl) rfl
   have q21 := Tropic.Lin.rzPlus _ _ _ q19 _ (Tropic.Lin.rzNeg _ _ _ q20)
   have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q9 _ _ _ (@Tropic.spot_intro q9 _ 3 _ 23 rfl rfl) q12 _ (@Tropic.spot_intro q9 _ 4 q12 23 rfl rfl) _ _ (@Tropic.spot_intro q9 _ 5 _ 23 rfl rfl) rfl) _ q21
   have q23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q17 10 q15 23 rfl rfl) _ _ (Tropic.spot_intro q9 q17 6 q11 23 rfl rfl) _ _ (Tropic.spot_intro q9 q17 9 q4 23 rfl rfl) (Tropic.Op.subRow q9 q4 q11)
   have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q17 _ (@Tropic.Lin.radd q9 q17 q16 _ (@Tropic.spot_intro q9 q17 11 q16 23 rfl rfl) _ _ (@Tropic.spot_intro q9 q17 3 _ 23 rfl rfl) q2 _ (Tropic.spot_intro q9 q17 7 q2 23 rfl rfl)
     (@Tropic.Op.subRow q9 q2 _))) _ (@Tropic.Lin.rzNeg q9 q17 _ (@Tropic.Lin.radd q9 q17 _ _ (@Tropic.spot_intro q9 q17 0 _ 23 rfl rfl) q12 _ (@Tropic.spot_intro q9 q17 4 q12 23 rfl rfl) _ _ (Tropic.spot_intro q9 q17 8 (hsum a) 23 rfl rfl)
     (@Tropic.Op.subRow q9 _ q12)))
   have q25 := Tropic.Lin.rzPlus _ _ _ q22 _ (Tropic.Lin.rzPlus _ _ _ q23 _ q24)
   have q28 := Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (h (last n))
   have q29 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v G) q14 q16) (@Iff.refl _) q28
   have q30 := Tropic.spot_intro q9 q17 0 (hsum a - q12) 23 rfl rfl
   have q32 := Tropic.Lin.ofZero _ _ false q4 _ (@Tropic.Lin.rzPlus q9 q17 _ q20 _ (@Tropic.Lin.radd q9 q17 _ _ q30 q12 _ (@Tropic.spot_intro q9 q17 4 q12 23 rfl rfl) _ _ (Tropic.spot_intro q9 q17 8 (hsum a) 23 rfl rfl)
     (@Tropic.Op.subRow q9 _ q12)))
   have q52 := fun (q27 : ¬Tropic.Cmp q9 (Scale.v G) q4 q14) => have q38 := (fun (q33 : Tropic.Cmp q9 q10 q4 q12) => have q34 := (Tropic.Step.cmp_link _ _ _ _ q33 (Tropic.Step.cmp_z _ _ _ _ q27) :); have q35 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q9 q17 4 q12 23 rfl rfl) _ _ (Tropic.spot_intro q9 q17 1 q14 23 rfl rfl) (@Scale.R.mod G (Scale.res G (hsum a))) q34 (Tropic.Mag.rootMark q9 (Scale.v G)) :); have q36 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q9 q17 9 q4 23 rfl rfl) _ _ (Tropic.spot_intro q9 q17 4 q12 23 rfl rfl) q33 (Tropic.Step.cmp_z _ _ _ _ q27) (Tropic.Mag.twoMark q9 (Scale.v G)) :); have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q9 q17 1 q14 23 rfl rfl) _ _ (Tropic.spot_intro q9 q17 9 q4 23 rfl rfl) q27 (Tropic.Step.cmp_z _ _ _ _ q29) _ (Tropic.Mag.plus _ _ _ _ q35 _ q36) (@Tropic.checked q9 q17 _ 23 rfl rfl) :);
     (Tropic.Mag.finish _ _ q37 :) :); have q39 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q9 q17 4 q12 23 rfl rfl) q38 :); have q40 := (Tropic.Lin.plus _ _ _ _ _ q32 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 4))) q39 :); have q43 := (fun (q41 : Tropic.Cmp q9 q10 q4 q2) => have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q17 1 q14 23 rfl rfl) _ _ (Tropic.spot_intro q9 q17 9 q4 23 rfl rfl) q27
     (Tropic.Step.cmp_z _ _ _ _ q29) _ (@Tropic.Mag.plus q9 q17 _ _ (@Tropic.Mag.weak q9 q17 _ _ q2 _ (Tropic.spot_intro q9 q17 7 q2 23 rfl rfl) q14 _ (Tropic.spot_intro q9 q17 1 q14 23 rfl rfl) (h (last n))
     (@Tropic.Step.cmp_link q9 q10 q4 q2 q41 (Tropic.Step.cmp_z _ _ _ _ q27)) (Tropic.Mag.rootMark q9 (Scale.v G))) _ (@Tropic.Mag.weak q9 q17 _ q10 q4 _ (Tropic.spot_intro q9 q17 9 q4 23 rfl rfl) q2 _
     (Tropic.spot_intro q9 q17 7 q2 23 rfl rfl) q41 (Tropic.Step.cmp_z _ _ _ _ q27) (Tropic.Mag.twoMark q9 (Scale.v G)))) (@Tropic.checked q9 q17 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q42 :) :);
     have q44 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q9 q17 7 q2 23 rfl rfl) q43 :); have q47 := (fun (q31 : ¬Tropic.Cmp q9 q10 q4 (hsum a - q12)) => have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 7))) q44 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q30 q31) :); (Tropic.Lin.finish q9 q17 false q4 true (Tropic.Pack.spot (Nat.pow 23 9))
     (Tropic.spot_intro q9 q17 9 q4 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))) (Tropic.Lin.plus _ _ _ _ _ q40 _ q45) 0 (@Tropic.checked q9 q17 _ 23 rfl rfl)
     (Tropic.Step.cmp_z _ _ _ _ q27) :) :); have q48 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q47) (Tropic.Step.cmp_z _ _ _ _ q27) :); have q49 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ q30 _ _
     (Tropic.spot_intro q9 q17 1 q14 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) ha')) q48 :); have q50 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q17 9 q4 23 rfl rfl) _ _ q30
     (Classical.byContradiction q47) (Tropic.Step.cmp_z _ _ _ _ q27) (Tropic.Mag.twoMark q9 (Scale.v G)) :); have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q17 1 q14 23 rfl rfl) _ _
     (Tropic.spot_intro q9 q17 9 q4 23 rfl rfl) q27 (Tropic.Step.cmp_z _ _ _ _ q29) _ (Tropic.Mag.plus _ _ _ _ q49 _ q50) (@Tropic.checked q9 q17 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q51 :)
   have q53 := Tropic.Op.impApp _ _ (@Scale.res_approx G q4) (Classical.byContradiction q52)
   have q54 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v G) q14 q15) (@Iff.refl _) q53
   let q60 := Scale.R.val q6
   have q80 := fun (q1 : ¬Scale.res G q4 = q6) => have q57 := (fun (q55 : Tropic.Good q9 false false q13) => q1 (@Iff.mpr _ _ (@RTrop.eq G _ q6) (@Iff.mpr _ _ (@Tropic.Op.eqSub q9 q11 _) q55)) :); have q61 := (fun (q59 : q11 = q60) => q1
     (@Iff.mpr _ _ (@RTrop.eq G _ q6) q59) :); have q62 := (Tropic.Op.impApp _ _ (@Scale.R.gap G _ q6) (Iff.mpr (@Iff.refl _) q61) :); have q64 := (fun (q58 : ¬Tropic.Cmp q9 (Scale.v G) q14 q13) => @Iff.mp _ (¬¬Grow (Scale.v G) 1
     (q11 - q60)) (@Iff.refl _) q62 (@Iff.mpr _ _ (@Iff.refl _) q58) :); have q65 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q17 1 q14 23 rfl rfl) _ _ (Tropic.spot_intro q9 q17 2 q13 23 rfl rfl) (Classical.byContradiction q64)
     (Tropic.Step.cmp_z _ _ _ _ q29) (Tropic.Mag.rootMark q9 (Scale.v G)) :); have q68 := (fun (q26 : Tropic.Cmp q9 q10 q13 q15) => have q66 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q17 2 q13 23 rfl rfl) _ _
     (Tropic.spot_intro q9 q17 10 q15 23 rfl rfl) q26 q57 (Tropic.Mag.twoMark q9 (Scale.v G)) :); have q67 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q17 10 q15 23 rfl rfl) _ _ (Tropic.spot_intro q9 q17 1 q14 23 rfl rfl) q54
     (Tropic.Step.cmp_link _ _ _ _ q26 q57) _ (Tropic.Mag.plus _ _ _ _ q65 _ q66) (@Tropic.checked q9 q17 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q67 :) :); have q69 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q9 q17 10 q15 23 rfl rfl) q68 :); have q70 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q13 _ q25) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) q69 :); have q73 := (fun
     (q71 : Tropic.Cmp q9 q10 q13 q16) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q9 q17 _ _ q16 _ (Tropic.spot_intro q9 q17 11 q16 23 rfl rfl) q14 _ (Tropic.spot_intro q9 q17 1 q14 23 rfl rfl) q29
     (@Tropic.Step.cmp_link q9 q10 q13 q16 q71 q57) _ (@Tropic.Mag.plus q9 q17 _ _ q65 _ (@Tropic.Mag.weak q9 q17 _ q10 q13 _ (Tropic.spot_intro q9 q17 2 q13 23 rfl rfl) q16 _ (Tropic.spot_intro q9 q17 11 q16 23 rfl rfl) q71 q57
     (Tropic.Mag.twoMark q9 (Scale.v G)))) (@Tropic.checked q9 q17 _ 23 rfl rfl)) :); have q74 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q17 11 q16 23 rfl rfl) q73 :); have q77 := (fun (q7 : ¬Tropic.Cmp q9 q10 q13
     (hsum a - q12)) => have q75 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 11)) q74 (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q30 q7) :); (Tropic.Lin.finish q9 q17 false q13 false
     (Tropic.Pack.spot (Nat.pow 23 2)) (@Tropic.spot_intro q9 _ 2 q13 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3))
     (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot
     (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 0))))
     (Tropic.Lin.plus _ _ _ _ _ q70 _ q75) 0 (@Tropic.checked q9 q17 _ 23 rfl rfl) q57 :) :); have q78 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q77) q57 :); have q79 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro _ _ 0 _ 23 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) ha')) q78 _ (@Tropic.Mag.plus q9 q17 _ _ q65 _
     (@Tropic.Mag.weak q9 q17 _ q10 q13 _ (Tropic.spot_intro q9 q17 2 q13 23 rfl rfl) _ _ q30 (Classical.byContradiction q77) q57 (Tropic.Mag.twoMark q9 (Scale.v G)))) (@Tropic.checked q9 q17 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q79 :)
   exact Classical.byContradiction q80)

def even (i : HFin n) : HFin (n*2) := @Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin (delta% ρ.2)) (fun (ρ : (ρ : (_ : PUnit.{1}) × ℕ) × Fin (delta% ρ.2)) => Fin ((delta% (delta% ρ.1).2) * Nat.cast (nat_lit 2))) (fun
  (ρ : (ρ : (_ : PUnit.{1}) × ℕ) × Fin (delta% ρ.2)) => @DFunLike.coe (Fin (delta% (delta% ρ.1).2) × Fin (Nat.cast (nat_lit 2)) ≃ Fin ((delta% (delta% ρ.1).2) * Nat.cast (nat_lit 2))) (Fin (delta% (delta% ρ.1).2) × Fin (Nat.cast
  (nat_lit 2))) (fun (x : Fin (delta% (delta% ρ.1).2) × Fin (Nat.cast (nat_lit 2))) => Fin ((delta% (delta% ρ.1).2) * Nat.cast (nat_lit 2))) _ finProdFinEquiv (@Prod.mk (Fin (delta% (delta% ρ.1).2)) (Fin (Nat.cast (nat_lit 2))) (delta% ρ.2)
  (@OfNat.ofNat (Fin 2) (nat_lit 0) (@Fin.instOfNat 2 (by
                                          (set_option backward.isDefEq.respectTransparency false in
                                           exact @Nat.instNeZeroSucc 1)) (nat_lit 0))))) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin (delta% ρ.2)) (HFin n) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) i) (@HFin (@HMul.hMul (Obj.El (fixed ℕ)) (Obj.El (fixed ℕ)) (Obj.El (fixed ℕ)) _ n (@OfNat.ofNat (Obj.El (fixed ℕ)) (nat_lit 2) (@instOfNatAtLeastTwo (Obj.El (fixed ℕ)) (nat_lit 2) _ (by
                                          (set_option backward.isDefEq.respectTransparency false in
                                           exact @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0))))))) (by
                                          (set_option backward.isDefEq.respectTransparency false in
                                           have q11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                           have q16 := @Nat.instNeZeroSucc 1
                                           have q21 := fun (q1 : ShelfModel.Stage) => have q19 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
                                             (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q18 := (fun (q6 : Reidx q1) (q7 : (i : ShelfModel.Sample) → Fin (q2
                                             (q6.run i))) (q8 : Rep q6.stage i q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :);
                                             have q10 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ i _ q7 q9 q8 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) q9
                                             (@Transfer.tr_std q6.stage ℕ (Nat.cast 2)) :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat n 2) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                             (fixed ℕ) _ (n * 2) _ (fun i => q2 (q6.run i) * Nat.cast 2) (@Transfer.Prog.models_empty q6.stage) q13 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q14 :);
                                             have q17 := (Transfer.Prog.fits _ (fun ρ => Fin (ρ.1.2 * Nat.cast 2)) (fun (ρ : (ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) => @DFunLike.coe (Fin ρ.1.2 × Fin (Nat.cast 2) ≃ Fin (ρ.1.2 * Nat.cast 2))
                                             (Fin ρ.1.2 × Fin (Nat.cast 2)) (fun x => Fin (ρ.1.2 * Nat.cast 2)) _ finProdFinEquiv (@Prod.mk (Fin ρ.1.2) (Fin (Nat.cast 2)) ρ.2 (@OfNat.ofNat (Fin 2) (nat_lit 0) _))) _ (HFin
                                             (n * 2)) _ q10 q15 :); (Transfer.doneBase q6.stage _ q17 :) :); (Transfer.discharge _ _ (HFin n) _ _ q5 q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q19 :)
                                           exact Transfer.doneClose _ _ q21))
def odd (i : HFin n) : HFin (n*2) := @Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin (delta% ρ.2)) (fun (ρ : (ρ : (_ : PUnit.{1}) × ℕ) × Fin (delta% ρ.2)) => Fin ((delta% (delta% ρ.1).2) * Nat.cast (nat_lit 2))) (fun
  (ρ : (ρ : (_ : PUnit.{1}) × ℕ) × Fin (delta% ρ.2)) => @DFunLike.coe (Fin (delta% (delta% ρ.1).2) × Fin (Nat.cast (nat_lit 2)) ≃ Fin ((delta% (delta% ρ.1).2) * Nat.cast (nat_lit 2))) (Fin (delta% (delta% ρ.1).2) × Fin (Nat.cast
  (nat_lit 2))) (fun (x : Fin (delta% (delta% ρ.1).2) × Fin (Nat.cast (nat_lit 2))) => Fin ((delta% (delta% ρ.1).2) * Nat.cast (nat_lit 2))) _ finProdFinEquiv (@Prod.mk (Fin (delta% (delta% ρ.1).2)) (Fin (Nat.cast (nat_lit 2))) (delta% ρ.2)
  (@OfNat.ofNat (Fin 2) (nat_lit 1) (@Fin.instOfNat 2 (by
                                         (set_option backward.isDefEq.respectTransparency false in
                                          exact @Nat.instNeZeroSucc 1)) (nat_lit 1))))) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin (delta% ρ.2)) (HFin n) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) i) (@HFin (@HMul.hMul (Obj.El (fixed ℕ)) (Obj.El (fixed ℕ)) (Obj.El (fixed ℕ)) _ n (@OfNat.ofNat (Obj.El (fixed ℕ)) (nat_lit 2) (@instOfNatAtLeastTwo (Obj.El (fixed ℕ)) (nat_lit 2) _ (by
                                         (set_option backward.isDefEq.respectTransparency false in
                                          exact @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0))))))) (by
                                         (set_option backward.isDefEq.respectTransparency false in
                                          have q11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                          have q16 := @Nat.instNeZeroSucc 1
                                          have q21 := fun (q1 : ShelfModel.Stage) => have q19 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
                                            (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q18 := (fun (q6 : Reidx q1) (q7 : (i : ShelfModel.Sample) → Fin (q2 (q6.run i)))
                                            (q8 : Rep q6.stage i q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :);
                                            have q10 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ i _ q7 q9 q8 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) q9
                                            (@Transfer.tr_std q6.stage ℕ (Nat.cast 2)) :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat n 2) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                            (fixed ℕ) _ (n * 2) _ (fun i => q2 (q6.run i) * Nat.cast 2) (@Transfer.Prog.models_empty q6.stage) q13 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q14 :);
                                            have q17 := (Transfer.Prog.fits _ (fun ρ => Fin (ρ.1.2 * Nat.cast 2)) (fun (ρ : (ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) => @DFunLike.coe (Fin ρ.1.2 × Fin (Nat.cast 2) ≃ Fin (ρ.1.2 * Nat.cast 2))
                                            (Fin ρ.1.2 × Fin (Nat.cast 2)) (fun x => Fin (ρ.1.2 * Nat.cast 2)) _ finProdFinEquiv (@Prod.mk (Fin ρ.1.2) (Fin (Nat.cast 2)) ρ.2 (@OfNat.ofNat (Fin 2) (nat_lit 1) _))) _ (HFin
                                            (n * 2)) _ q10 q15 :); (Transfer.doneBase q6.stage _ q17 :) :); (Transfer.discharge _ _ (HFin n) _ _ q5 q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q19 :)
                                          exact Transfer.doneClose _ _ q21))

lemma even_val (i : HFin n) : hval (even i) = hval i * 2 := by (suffices q0 : ∀ {x3 : ℕ}, ∀ (x4 : Fin x3), @Eq ℕ (@Fin.val (x3 * Nat.cast (nat_lit 2)) (@DFunLike.coe (Fin x3 × Fin (Nat.cast (nat_lit 2)) ≃ Fin (x3 * Nat.cast (nat_lit 2)))
                                                                  (Fin x3 × Fin (Nat.cast (nat_lit 2))) (fun (x : Fin x3 × Fin (Nat.cast (nat_lit 2))) => Fin (x3 * Nat.cast (nat_lit 2))) _ finProdFinEquiv (@Prod.mk (Fin x3) (Fin (Nat.cast
                                                                  (nat_lit 2))) x4 (@OfNat.ofNat (Fin 2) (nat_lit 0) (@Fin.instOfNat 2 even._proof_1 (nat_lit 0)))))) (x4.val * Nat.cast (nat_lit 2)) from (by
                                                                   set_option backward.isDefEq.respectTransparency false in
                                                                   have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                   let q10 := n * 2
                                                                   have q27 := @Nat.instNeZeroSucc 1
                                                                   have q32 := fun (q15 : ShelfModel.Stage) => have q30 := (fun (q16 : ShelfModel.Sample → ℕ) (q17 : Rep q15 n q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                     (fixed ℕ) _ n _ q16 (@Transfer.Prog.models_empty q15) q17 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q18 :); have q29 := (fun (q20 : Reidx q15)
                                                                     (q21 : (i : ShelfModel.Sample) → Fin (q16 (q20.run i))) (q22 : Rep q20.stage i q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q16
                                                                     (q20.run i)) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx q17 q20) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ i _ q21 q23 q22 :);
                                                                     have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q10 _ (fun i => q16 (q20.run i) * Nat.cast 2) (@Transfer.Prog.models_empty q20.stage)
                                                                     (@Transfer.Prog.rep_read _ _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat n 2) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q23 (@Transfer.tr_std _ ℕ _))) :);
                                                                     have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q25 :); have q28 := (Transfer.Prog.fits _ (fun ρ => Fin (ρ.1.2 * Nat.cast 2)) (fun
                                                                     (ρ : (ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) => @DFunLike.coe (Fin ρ.1.2 × Fin (Nat.cast 2) ≃ Fin (ρ.1.2 * Nat.cast 2)) (Fin ρ.1.2 × Fin (Nat.cast 2)) (fun x => Fin
                                                                     (ρ.1.2 * Nat.cast 2)) _ finProdFinEquiv (@Prod.mk (Fin ρ.1.2) (Fin (Nat.cast 2)) ρ.2 (@OfNat.ofNat (Fin 2) (nat_lit 0) _))) _ (HFin q10) _ q24 q26 :);
                                                                     (Transfer.doneBase q20.stage _ q28 :) :); (Transfer.discharge _ _ (HFin n) _ _ q19 q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15 Type ℕ) q30 :)
                                                                   have q47 := fun (q1 : ShelfModel.Stage) => have q45 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                     (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q44 := (fun (q6 : Reidx q1)
                                                                     (q7 : (i : ShelfModel.Sample) → Fin (q2 (q6.run i))) (q8 : Rep q6.stage i q7) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2
                                                                     (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) q11
                                                                     (@Transfer.tr_std q6.stage ℕ (Nat.cast 2)) :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat n 2) _ q12 :);
                                                                     have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q10 _ (fun i => q2 (q6.run i) * Nat.cast 2) (@Transfer.Prog.models_empty q6.stage) q13 :);
                                                                     have q33 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ i _ q7 q11 q8 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                     (Transfer.doneClose _ _ q32) _ q33 :); have q35 := (@Transfer.Prog.models_push q6.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (HFin q10)
                                                                     (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q10) (even i) (fun i => ⟨PUnit.unit, q2 (q6.run i) * Nat.cast 2⟩) (fun
                                                                     (x22 : ShelfModel.Sample) => @DFunLike.coe (Fin (q2 (q6.run x22)) × Fin (Nat.cast 2) ≃ Fin (q2 (q6.run x22) * Nat.cast 2)) (Fin (q2 (q6.run x22)) × Fin (Nat.cast 2))
                                                                     (fun x => Fin (q2 (q6.run x22) * Nat.cast 2)) _ finProdFinEquiv (@Prod.mk (Fin (q2 (q6.run x22))) (Fin (Nat.cast 2)) (q7 x22) (@OfNat.ofNat (Fin 2)
                                                                     (nat_lit 0) _))) q14 q34 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q10 (even i)) _ q35 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                     (@hval._proof_1 n i) _ q33 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q7 i).val)
                                                                     (@Transfer.Prog.models_empty q6.stage) q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) q38 (@Transfer.tr_std q6.stage ℕ
                                                                     (Nat.cast 2)) :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat (hval i) 2) _ q39 :); have q42 := (fun (q41 : ShelfModel.Sample) => @q0
                                                                     (q2 (q6.run q41)) (q7 q41) :); have q43 := (Transfer.finish _ _ (Transfer.tr_eq _ _ (hval (even i)) _ _ _ q36 q40) q42 :); (Transfer.doneBase q6.stage _ q43 :) :);
                                                                     (Transfer.discharge _ _ (HFin n) _ _ q5 q44 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q45 :)
                                                                   exact Transfer.doneClose _ _ q47); clear n even_val i; intro n i); simp [mul_comm]
lemma odd_val (i : HFin n) : hval (odd i) = hval i * 2 + 1 := by (suffices q0 : ∀ {x3 : ℕ}, ∀ (x4 : Fin x3), @Eq ℕ (@Fin.val (x3 * Nat.cast (nat_lit 2)) (@DFunLike.coe (Fin x3 × Fin (Nat.cast (nat_lit 2)) ≃ Fin (x3 * Nat.cast (nat_lit 2)))
                                                                    (Fin x3 × Fin (Nat.cast (nat_lit 2))) (fun (x : Fin x3 × Fin (Nat.cast (nat_lit 2))) => Fin (x3 * Nat.cast (nat_lit 2))) _ finProdFinEquiv (@Prod.mk (Fin x3) (Fin (Nat.cast
                                                                    (nat_lit 2))) x4 (@OfNat.ofNat (Fin 2) (nat_lit 1) (@Fin.instOfNat 2 even._proof_1 (nat_lit 1)))))) (@HAdd.hAdd ℕ ℕ ℕ _ (x4.val * Nat.cast (nat_lit 2)) (@OfNat.ofNat ℕ
                                                                    (nat_lit 1) One.toOfNat1)) from (by
                                                                     set_option backward.isDefEq.respectTransparency false in
                                                                     have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                     let q10 := n * 2
                                                                     have q27 := @Nat.instNeZeroSucc 1
                                                                     have q32 := fun (q15 : ShelfModel.Stage) => have q30 := (fun (q16 : ShelfModel.Sample → ℕ) (q17 : Rep q15 n q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                       (fixed ℕ) _ n _ q16 (@Transfer.Prog.models_empty q15) q17 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q18 :); have q29 := (fun (q20 : Reidx q15)
                                                                       (q21 : (i : ShelfModel.Sample) → Fin (q16 (q20.run i))) (q22 : Rep q20.stage i q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i =>
                                                                       q16 (q20.run i)) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx q17 q20) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2)
                                                                       (HFin n) _ i _ q21 q23 q22 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q10 _ (fun i => q16 (q20.run i) * Nat.cast 2)
                                                                       (@Transfer.Prog.models_empty q20.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat n 2) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q23
                                                                       (@Transfer.tr_std _ ℕ _))) :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q25 :); have q28 := (Transfer.Prog.fits _ (fun ρ => Fin
                                                                       (ρ.1.2 * Nat.cast 2)) (fun (ρ : (ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) => @DFunLike.coe (Fin ρ.1.2 × Fin (Nat.cast 2) ≃ Fin (ρ.1.2 * Nat.cast 2)) (Fin ρ.1.2 × Fin
                                                                       (Nat.cast 2)) (fun x => Fin (ρ.1.2 * Nat.cast 2)) _ finProdFinEquiv (@Prod.mk (Fin ρ.1.2) (Fin (Nat.cast 2)) ρ.2 (@OfNat.ofNat (Fin 2) (nat_lit 1) _))) _
                                                                       (HFin q10) _ q24 q26 :); (Transfer.doneBase q20.stage _ q28 :) :); (Transfer.discharge _ _ (HFin n) _ _ q19 q29 :) :);
                                                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15 Type ℕ) q30 :)
                                                                     have q50 := fun (q1 : ShelfModel.Stage) => have q48 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                       (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q47 := (fun (q6 : Reidx q1)
                                                                       (q7 : (i : ShelfModel.Sample) → Fin (q2 (q6.run i))) (q8 : Rep q6.stage i q7) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2
                                                                       (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) q11
                                                                       (@Transfer.tr_std q6.stage ℕ (Nat.cast 2)) :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat n 2) _ q12 :);
                                                                       have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q10 _ (fun i => q2 (q6.run i) * Nat.cast 2) (@Transfer.Prog.models_empty q6.stage) q13 :);
                                                                       have q33 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ i _ q7 q11 q8 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                       (Transfer.doneClose _ _ q32) _ q33 :); have q35 := (@Transfer.Prog.models_push q6.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (HFin q10)
                                                                       (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q10) (odd i) (fun i => ⟨PUnit.unit, q2 (q6.run i) * Nat.cast 2⟩) (fun
                                                                       (x22 : ShelfModel.Sample) => @DFunLike.coe (Fin (q2 (q6.run x22)) × Fin (Nat.cast 2) ≃ Fin (q2 (q6.run x22) * Nat.cast 2)) (Fin (q2 (q6.run x22)) × Fin (Nat.cast 2))
                                                                       (fun x => Fin (q2 (q6.run x22) * Nat.cast 2)) _ finProdFinEquiv (@Prod.mk (Fin (q2 (q6.run x22))) (Fin (Nat.cast 2)) (q7 x22) (@OfNat.ofNat (Fin 2)
                                                                       (nat_lit 1) _))) q14 q34 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q10 (odd i)) _ q35 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                       (@hval._proof_1 n i) _ q33 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q7 i).val)
                                                                       (@Transfer.Prog.models_empty q6.stage) q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) q38
                                                                       (@Transfer.tr_std q6.stage ℕ (Nat.cast 2)) :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat (hval i) 2) _ q39 :);
                                                                       have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i * 2) _ (fun i => (q7 i).val * Nat.cast 2) (@Transfer.Prog.models_empty q6.stage) q40 :);
                                                                       have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q41 (@Transfer.tr_std q6.stage ℕ 1) :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                       (@instAddHy._proof_1 ℕ instAddNat (hval i * 2) 1) _ q42 :); have q45 := (fun (q44 : ShelfModel.Sample) => @q0 (q2 (q6.run q44)) (q7 q44) :);
                                                                       have q46 := (Transfer.finish _ _ (Transfer.tr_eq _ _ (hval (odd i)) _ _ _ q36 q43) q45 :); (Transfer.doneBase q6.stage _ q46 :) :); (Transfer.discharge _ _
                                                                       (HFin n) _ _ q5 q47 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q48 :)
                                                                     exact Transfer.doneClose _ _ q50); clear n odd_val i; intro n i); simp [add_comm,mul_comm]

set_option maxHeartbeats 4000000 in
lemma sum_two [G.Small (HFin n)] [G.Small (HFin (n*2))]
    (f : HFin (n*2) → G.R) (lf : Legal f) :
    Scale.sum f = Scale.sum (fun i => f (even i)) + Scale.sum (fun i => f (odd i)) := by
  obtain ⟨g,h,rfl⟩ := lf.liftRes
  set a := fun i => g (even i)
  set b := fun i => g (odd i)
  have eqn : hsum g = hsum a + hsum b := by
    unfold a b
    (suffices q0 : ∀ {n : Nat} (capture : Finite.{1} (Fin (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) n (@Nat.cast.{0} Nat instNatCastNat (nat_lit 2))))) (g : Fin (@HMul.hMul.{0, 0, 0} Nat Nat Nat
       (@instHMul.{0} Nat instMulNat) n (@Nat.cast.{0} Nat instNatCastNat (nat_lit 2))) → Real) (capture_1 : Finite.{1} (Fin n)), @Eq.{1} Real (@FMeasure.eval.{0} (Fin (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) n
       (@Nat.cast.{0} Nat instNatCastNat (nat_lit 2)))) (@FMeasure.count.{0} (Fin (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) n (@Nat.cast.{0} Nat instNatCastNat (nat_lit 2)))) (@Finset.univ.{0} (Fin
       (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) n (@Nat.cast.{0} Nat instNatCastNat (nat_lit 2)))) (@Fintype.ofFinite.{0} (Fin (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) n
       (@Nat.cast.{0} Nat instNatCastNat (nat_lit 2)))) (HFinset.univ._proof_1.{0} (@Subtype.mk.{2} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finite.{1} ρ.2)
       (@Sigma.mk.{0, 1} PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit.{1} (Fin (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) n (@Nat.cast.{0} Nat instNatCastNat (nat_lit 2))))) capture))))) fun (x : Fin
       (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) n (@Nat.cast.{0} Nat instNatCastNat (nat_lit 2)))) => g x) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (@FMeasure.eval.{0} (Fin n)
       (@FMeasure.count.{0} (Fin n) (@Finset.univ.{0} (Fin n) (@Fintype.ofFinite.{0} (Fin n) (HFinset.univ._proof_1.{0} (@Subtype.mk.{2} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma.{0, 1} PUnit.{1} fun
       (ρ : PUnit.{1}) => Type) => Finite.{1} ρ.2) (@Sigma.mk.{0, 1} PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit.{1} (Fin n)) capture_1))))) fun (i : Fin n) => g (@DFunLike.coe.{1, 1, 1} (Equiv.{1, 1} (Prod.{0, 0} (Fin n) (Fin
       (@Nat.cast.{0} Nat instNatCastNat (nat_lit 2)))) (Fin (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) n (@Nat.cast.{0} Nat instNatCastNat (nat_lit 2))))) (Prod.{0, 0} (Fin n) (Fin (@Nat.cast.{0} Nat instNatCastNat
       (nat_lit 2)))) (fun (x : Prod.{0, 0} (Fin n) (Fin (@Nat.cast.{0} Nat instNatCastNat (nat_lit 2)))) => Fin (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) n (@Nat.cast.{0} Nat instNatCastNat (nat_lit 2))))
       (@EquivLike.toFunLike.{1, 1, 1} (Equiv.{1, 1} (Prod.{0, 0} (Fin n) (Fin (@Nat.cast.{0} Nat instNatCastNat (nat_lit 2)))) (Fin (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) n (@Nat.cast.{0} Nat instNatCastNat
       (nat_lit 2))))) (Prod.{0, 0} (Fin n) (Fin (@Nat.cast.{0} Nat instNatCastNat (nat_lit 2)))) (Fin (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) n (@Nat.cast.{0} Nat instNatCastNat (nat_lit 2))))
       (@Equiv.instEquivLike.{1, 1} (Prod.{0, 0} (Fin n) (Fin (@Nat.cast.{0} Nat instNatCastNat (nat_lit 2)))) (Fin (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) n (@Nat.cast.{0} Nat instNatCastNat (nat_lit 2))))))
       (@finProdFinEquiv n (@Nat.cast.{0} Nat instNatCastNat (nat_lit 2))) (@Prod.mk.{0, 0} (Fin n) (Fin (@Nat.cast.{0} Nat instNatCastNat (nat_lit 2))) i (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
       (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) even._proof_1 (nat_lit 0)))))) (@FMeasure.eval.{0} (Fin n) (@FMeasure.count.{0} (Fin n) (@Finset.univ.{0} (Fin n)
       (@Fintype.ofFinite.{0} (Fin n) (HFinset.univ._proof_1.{0} (@Subtype.mk.{2} (@Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma.{0, 1} PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finite.{1} ρ.2)
       (@Sigma.mk.{0, 1} PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit.{1} (Fin n)) capture_1))))) fun (i : Fin n) => g (@DFunLike.coe.{1, 1, 1} (Equiv.{1, 1} (Prod.{0, 0} (Fin n) (Fin (@Nat.cast.{0} Nat instNatCastNat (nat_lit 2))))
       (Fin (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) n (@Nat.cast.{0} Nat instNatCastNat (nat_lit 2))))) (Prod.{0, 0} (Fin n) (Fin (@Nat.cast.{0} Nat instNatCastNat (nat_lit 2)))) (fun (x : Prod.{0, 0} (Fin n) (Fin
       (@Nat.cast.{0} Nat instNatCastNat (nat_lit 2)))) => Fin (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) n (@Nat.cast.{0} Nat instNatCastNat (nat_lit 2))))
       (@EquivLike.toFunLike.{1, 1, 1} (Equiv.{1, 1} (Prod.{0, 0} (Fin n) (Fin (@Nat.cast.{0} Nat instNatCastNat (nat_lit 2)))) (Fin (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) n (@Nat.cast.{0} Nat instNatCastNat
       (nat_lit 2))))) (Prod.{0, 0} (Fin n) (Fin (@Nat.cast.{0} Nat instNatCastNat (nat_lit 2)))) (Fin (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) n (@Nat.cast.{0} Nat instNatCastNat (nat_lit 2))))
       (@Equiv.instEquivLike.{1, 1} (Prod.{0, 0} (Fin n) (Fin (@Nat.cast.{0} Nat instNatCastNat (nat_lit 2)))) (Fin (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) n (@Nat.cast.{0} Nat instNatCastNat (nat_lit 2))))))
       (@finProdFinEquiv n (@Nat.cast.{0} Nat instNatCastNat (nat_lit 2))) (@Prod.mk.{0, 0} (Fin n) (Fin (@Nat.cast.{0} Nat instNatCastNat (nat_lit 2))) i (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
       (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) even._proof_1 (nat_lit 1))))))) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        let q5 := n * 2
        let q11 := GermKit.U.standard Type
        let q12 := HFin q5
        let q23 := fixed ℝ
        let q29 := Arr q12 q23
        have q34 := instHFiniteHFin q5
        let q35 := HFinset.univ q12
        let q36 := HMeasure.count q35
        let q37 := HFinset.pred (HMeasure.supp q36)
        let q38 := opackOn q37 (ieval g)
        let q48 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) q11 Transfer.Prog.empty q12
        have q70 := instHFiniteHFin n
        have q71 := @instAddHy._proof_1 ℝ Real.instAdd (hsum fun i => ieval g (even i)) (hsum fun i => ieval g (odd i))
        let q72 := HMeasure.count (HFinset.univ (HFin n))
        let q73 := HFinset.pred (HMeasure.supp q72)
        let q74 := opackOn q73 fun i => ieval g (even i)
        have q75 := @HMeasure.count._proof_1 (HFin n) (HFinset.univ (HFin n))
        let q76 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) q11 Transfer.Prog.empty (HFin n)
        have q104 := @Nat.instNeZeroSucc 1
        let q114 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q29 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q11 q48 q23) g
        let q122 := opackOn q73 fun i => ieval g (odd i)
        have q173 := fun (q1 : ShelfModel.Stage) => have q171 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) q6 (@Transfer.tr_std q1 ℕ (Nat.cast 2)) :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat n 2) _ q7 :);
          have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q5 _ (fun i => q2 i * Nat.cast 2) (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q9 :);
          have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q12 _ (fun i => Fin (q2 i * Nat.cast 2)) (@Transfer.Prog.models_empty q1) q10 :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q13 :);
          have q169 := (fun (q15 : Reidx q1) (q16 : ∀ (i : ShelfModel.Sample), Finite (Fin (q2 (q15.run i) * Nat.cast 2))) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q15.run i))
          (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q3 q15) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) q17 (@Transfer.tr_std q15.stage ℕ (Nat.cast 2)) :);
          have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat n 2) _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q5 _ (fun i => q2 (q15.run i) * Nat.cast 2)
          (@Transfer.Prog.models_empty q15.stage) q19 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q12 _ (fun i => Fin (q2
          (q15.run i) * Nat.cast 2)) (@Transfer.Prog.models_empty q15.stage) q21 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q23 _ (fun i => ℝ) q22 (@Transfer.tr_std q15.stage Type ℝ) :);
          have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q24 :); have q168 := (fun (q26 : Reidx q15.stage) (q27 : (i : ShelfModel.Sample) → Fin (q2 (q15.run (q26.run i)) * Nat.cast 2) → ℝ)
          (q28 : Rep q26.stage g q27) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ (HFin n) _ (fun i => Fin (q2 (q15.run (q26.run i)))) (@Transfer.Prog.models_empty q26.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ n _ _ (@Transfer.Prog.models_empty q26.stage) (@Rep.reidx _ _ _ n _ (Rep.reidx q3 q15) q26))) :); have q31 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q30 :);
          have q166 : (∀ (q32 : Reidx q26.stage), (∀ (i : ShelfModel.Sample), Finite (Fin (q2 (q15.run (q26.run (q32.run i)))))) → Transfer.Need q32.stage ShelfModel.Stage.first (hsum (ieval g) = Transfer.Prog.read
            ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) q23 (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) q23 Transfer.Prog.empty (hsum fun i => ieval g (even i)))
            (hsum fun i => ieval g (odd i))) q23 q71)) := (fun (q32 : Reidx q26.stage) (q33 : ∀ (i : ShelfModel.Sample), Finite (Fin (q2 (q15.run (q26.run (q32.run i)))))) => let q39 := (q32.stage :);
          have q40 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q15.run (q26.run (q32.run i)))) (@Transfer.Prog.models_empty q39) (Rep.reidx (Rep.reidx (Rep.reidx q3 q15) q26) q32) :);
          have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) q40 (@Transfer.tr_std q39 ℕ (Nat.cast 2)) :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instMulHy._proof_1 ℕ instMulNat n 2) _ q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q5 _ (fun i => q2 (q15.run (q26.run (q32.run i))) * Nat.cast 2) (@Transfer.Prog.models_empty q39) q42 :);
          have q44 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q12 _ (fun i => Fin (q2 (q15.run (q26.run (q32.run i))) * Nat.cast 2))
          (@Transfer.Prog.models_empty q39) q44 :); have q47 := (fun (q46 : ShelfModel.Sample) => q16 (q26.run (q32.run q46)) :); have q49 := (@Transfer.Prog.models_assumeProof q39 ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _ q48 q34
          (fun i => ⟨PUnit.unit, Fin (q2 (q15.run (q26.run (q32.run i))) * Nat.cast 2)⟩) q47 q45 :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.univ._proof_2 _ q34) _ q49 :); have q51 := (@Transfer.Prog.models_push q39
          ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset q12) q48 q35 (fun i => ⟨PUnit.unit, Fin (q2 (q15.run (q26.run (q32.run i))) * Nat.cast 2)⟩) (fun (i : ShelfModel.Sample) => @Finset.univ (Fin (q2 (q15.run (q26.run
          (q32.run i))) * Nat.cast 2)) (Fintype.ofFinite (Fin (q2 (q15.run (q26.run (q32.run i))) * Nat.cast 2)))) q45 q50 :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.count._proof_1 q12 q35) _ q51 :);
          have q53 := (@Transfer.Prog.models_push q39 ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2) (HMeasure q12) q48 q36 (fun i => ⟨PUnit.unit, Fin (q2 (q15.run (q26.run (q32.run i))) * Nat.cast 2)⟩) (fun (i : ShelfModel.Sample) =>
          @FMeasure.count (Fin (q2 (q15.run (q26.run (q32.run i))) * Nat.cast 2)) (@Finset.univ (Fin (q2 (q15.run (q26.run (q32.run i))) * Nat.cast 2)) (Fintype.ofFinite (Fin (q2 (q15.run (q26.run (q32.run i))) * Nat.cast 2))))) q45 q52 :);
          have q66 := (fun (q54 : Obj.El q12) (q55 : Reidx q39) (q56 : (i : ShelfModel.Sample) → Fin (q2 (q15.run (q26.run (q32.run (q55.run i)))) * Nat.cast 2)) (q57 : Rep q55.stage q54 q56) => have q58 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instMulHy._proof_1 ℕ instMulNat n 2) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ n _ _ (@Transfer.Prog.models_empty q55.stage) (@Rep.reidx q39 _ _ n _ (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q15) q26) q32) q55)) (@Transfer.tr_std _ ℕ _)) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q5 _ (fun i => q2 (q15.run (q26.run (q32.run (q55.run i)))) * Nat.cast 2)
          (@Transfer.Prog.models_empty q55.stage) q58 :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q12 _ (fun i => Fin (q2 (q15.run (q26.run
          (q32.run (q55.run i)))) * Nat.cast 2)) (@Transfer.Prog.models_empty q55.stage) q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q23 _ (fun i => ℝ) q61 (@Transfer.tr_std q55.stage Type ℝ) :);
          have q63 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q29 _ g _ (fun i => q27 (q32.run (q55.run i))) q62 (@Rep.reidx q39 q29 _ g _ (@Rep.reidx _ q29 _ g q27 q28 q32) q55) :); have q64 := (Transfer.Prog.models_push _
          (fun ρ => ρ.1.1.2) q12 _ q54 _ q56 q63 q57 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q12 q23 g q54) _ q64 :) :); have q67 := (opackOn_rep q12 _ (ieval g) _ _ (fun i x => q27 (q32.run i) x) q44
          (@Transfer.tr_std q39 Type ℝ) q66 q37 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) q29 _ q38 _ (fun i x => q27 (q32.run i) x) q53 q67 :); have q69 := (Transfer.Prog.rep_read _ _ _ _ _
          (@HMeasure.eval._proof_1 q12 q36 q38) _ q68 :); have q77 := (@Transfer.Prog.models_assumeProof q39 ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _ q76 q70 (fun i => ⟨PUnit.unit, Fin (q2 (q15.run (q26.run (q32.run i))))⟩) q33
          (@Transfer.Prog.models_push q39 (PUnit.{1}) _ q11 _ _ _ _ (@Transfer.Prog.models_empty q39) (@Transfer.Prog.rep_readType q39 _ _ _ _ q40)) :); have q78 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.univ._proof_2 _ q70) _ q77 :);
          have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ (HFin n) _ (fun i => Fin (q2 (q15.run (q26.run (q32.run i))))) (@Transfer.Prog.models_empty q39) (@Transfer.Prog.rep_readType q39 _ _ _ _ q40) :);
          have q80 := (@Transfer.Prog.models_push q39 ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset (HFin n)) q76 (HFinset.univ (HFin n)) (fun i => ⟨PUnit.unit, Fin (q2 (q15.run (q26.run (q32.run i))))⟩) (fun
          (i : ShelfModel.Sample) => @Finset.univ (Fin (q2 (q15.run (q26.run (q32.run i))))) (Fintype.ofFinite (Fin (q2 (q15.run (q26.run (q32.run i))))))) q79 q78 :); have q81 := (@Transfer.Prog.models_push q39 ((_ : PUnit.{1}) × Type)
          (fun ρ => FMeasure ρ.2) (HMeasure (HFin n)) q76 q72 (fun i => ⟨PUnit.unit, Fin (q2 (q15.run (q26.run (q32.run i))))⟩) (fun (i : ShelfModel.Sample) => @FMeasure.count (Fin (q2 (q15.run (q26.run (q32.run i))))) (@Finset.univ (Fin
          (q2 (q15.run (q26.run (q32.run i))))) (Fintype.ofFinite (Fin (q2 (q15.run (q26.run (q32.run i)))))))) q79 (Transfer.Prog.rep_read _ _ _ _ _ q75 _ q80) :); have q117 := (fun (q82 : Obj.El (HFin n)) (q83 : Reidx q39)
          (q84 : (i : ShelfModel.Sample) → Fin (q2 (q15.run (q26.run (q32.run (q83.run i)))))) (q85 : Rep q83.stage q82 q84) => have q86 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat n 2) _
          (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ n _ _ (@Transfer.Prog.models_empty q83.stage) (@Rep.reidx q39 _ _ n _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q15) q26) q32) q83))
          (@Transfer.tr_std _ ℕ _)) :); have q87 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q5 _ (fun i => q2 (q15.run (q26.run (q32.run (q83.run i)))) * Nat.cast 2) (@Transfer.Prog.models_empty q83.stage) q86 :);
          have q88 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q87 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q12 _ (fun i => Fin (q2 (q15.run (q26.run (q32.run (q83.run i)))) * Nat.cast 2))
          (@Transfer.Prog.models_empty q83.stage) q88 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q23 _ (fun i => ℝ) q89 (@Transfer.tr_std q83.stage Type ℝ) :); have q91 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.2 → ρ.2) q29 _ g _ (fun i => q27 (q32.run (q83.run i))) q90 (@Rep.reidx q39 q29 _ g _ (@Rep.reidx _ q29 _ g q27 q28 q32) q83) :); have q109 := (fun (q92 : ShelfModel.Stage) => have q107 := (fun (q93 : ShelfModel.Sample → ℕ)
          (q94 : Rep q92 n q93) => have q95 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q93 (@Transfer.Prog.models_empty q92) q94 :); have q96 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q95 :);
          have q106 := (fun (q97 : Reidx q92) (q98 : (i : ShelfModel.Sample) → Fin (q93 (q97.run i))) (q99 : Rep q97.stage q82 q98) => have q100 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q93 (q97.run i))
          (@Transfer.Prog.models_empty q97.stage) (Rep.reidx q94 q97) :); have q101 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ q82 _ q98 q100 q99 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q5 _
          (fun i => q93 (q97.run i) * Nat.cast 2) (@Transfer.Prog.models_empty q97.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat n 2) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q100
          (@Transfer.tr_std _ ℕ _))) :); have q103 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q102 :); have q105 := (Transfer.Prog.fits _ (fun ρ => Fin (ρ.1.2 * Nat.cast 2)) (fun (ρ : (ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) =>
          @DFunLike.coe (Fin ρ.1.2 × Fin (Nat.cast 2) ≃ Fin (ρ.1.2 * Nat.cast 2)) (Fin ρ.1.2 × Fin (Nat.cast 2)) (fun x => Fin (ρ.1.2 * Nat.cast 2)) _ finProdFinEquiv (@Prod.mk (Fin ρ.1.2) (Fin (Nat.cast 2)) ρ.2 (@OfNat.ofNat (Fin 2)
          (nat_lit 0) _))) _ q12 _ q101 q103 :); (Transfer.doneBase q97.stage _ q105 :) :); (Transfer.discharge _ _ (HFin n) _ _ q96 q106 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q92 Type ℕ) q107 :) :);
          have q110 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q15) q26) q32) q83 :); have q111 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q15.run (q26.run (q32.run (q83.run i)))))
          (@Transfer.Prog.models_empty q83.stage) q110 :); have q112 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ q82 _ q84 q111 q85 :); have q113 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q109) _ q112 :); have q115 := (@Transfer.Prog.models_push q83.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q12 q114 (even q82) (fun i => ⟨⟨⟨PUnit.unit, Fin (q2
          (q15.run (q26.run (q32.run (q83.run i)))) * Nat.cast 2)⟩, ℝ⟩, q27 (q32.run (q83.run i))⟩) (fun (i : ShelfModel.Sample) => @DFunLike.coe (Fin (q2 (q15.run (q26.run (q32.run (q83.run i))))) × Fin (Nat.cast 2) ≃ Fin (q2 (q15.run
          (q26.run (q32.run (q83.run i)))) * Nat.cast 2)) (Fin (q2 (q15.run (q26.run (q32.run (q83.run i))))) × Fin (Nat.cast 2)) (fun x => Fin (q2 (q15.run (q26.run (q32.run (q83.run i)))) * Nat.cast 2)) _ finProdFinEquiv (@Prod.mk (Fin
          (q2 (q15.run (q26.run (q32.run (q83.run i)))))) (Fin (Nat.cast 2)) (q84 i) (@OfNat.ofNat (Fin 2) (nat_lit 0) _))) q91 q113 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q12 q23 g (even q82)) _ q115 :) :);
          have q118 := (opackOn_rep (HFin n) _ (fun i => ieval g (even i)) _ _ (fun (i : ShelfModel.Sample) (i_1 : Fin (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage
          (@Reidx.stage q1 q15) q26) q32 i))))) => q27 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i) (@DFunLike.coe (Equiv (Prod (Fin (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage
          (@Reidx.stage q1 q15) q26) q32 i))))) (Fin (@Nat.cast Nat instNatCastNat (nat_lit 2)))) (Fin (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage
          (@Reidx.stage q1 q15) q26) q32 i)))) (@Nat.cast Nat instNatCastNat (nat_lit 2))))) (Prod (Fin (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i))))) (Fin
          (@Nat.cast Nat instNatCastNat (nat_lit 2)))) (fun (x : Prod (Fin (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i))))) (Fin (@Nat.cast Nat instNatCastNat
          (nat_lit 2)))) => Fin (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i)))) (@Nat.cast Nat instNatCastNat
          (nat_lit 2)))) (@EquivLike.toFunLike (Equiv (Prod (Fin (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i))))) (Fin (@Nat.cast Nat instNatCastNat (nat_lit 2))))
          (Fin (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i)))) (@Nat.cast Nat instNatCastNat (nat_lit 2)))))
          (Prod (Fin (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i))))) (Fin (@Nat.cast Nat instNatCastNat (nat_lit 2)))) (Fin (@HMul.hMul Nat Nat Nat
          (@instHMul Nat instMulNat) (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i)))) (@Nat.cast Nat instNatCastNat (nat_lit 2)))) (@Equiv.instEquivLike (Prod (Fin
          (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i))))) (Fin (@Nat.cast Nat instNatCastNat (nat_lit 2)))) (Fin (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
          (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i)))) (@Nat.cast Nat instNatCastNat (nat_lit 2)))))) (@finProdFinEquiv (q2 (@Reidx.run q1 q15 (@Reidx.run
          (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i)))) (@Nat.cast Nat instNatCastNat (nat_lit 2))) (@Prod.mk (Fin (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run
          (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i))))) (Fin (@Nat.cast Nat instNatCastNat (nat_lit 2))) i_1 (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat
          (nat_lit 2) (instOfNatNat (nat_lit 2))) q104 (nat_lit 0)))))) (@Transfer.Prog.rep_readType q39 _ _ _ _ q40) (@Transfer.tr_std q39 Type ℝ) q117 q73 :); have q119 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr
          (HFin n) q23) _ q74 _ (fun (i : ShelfModel.Sample) (i_1 : Fin (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i))))) => q27 (@Reidx.run (@Reidx.stage
          (@Reidx.stage q1 q15) q26) q32 i) (@DFunLike.coe (Equiv (Prod (Fin (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i))))) (Fin (@Nat.cast Nat instNatCastNat
          (nat_lit 2)))) (Fin (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i)))) (@Nat.cast Nat instNatCastNat
          (nat_lit 2))))) (Prod (Fin (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i))))) (Fin (@Nat.cast Nat instNatCastNat (nat_lit 2)))) (fun (x : Prod (Fin (q2
          (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i))))) (Fin (@Nat.cast Nat instNatCastNat (nat_lit 2)))) => Fin (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
          (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i)))) (@Nat.cast Nat instNatCastNat (nat_lit 2)))) (@EquivLike.toFunLike (Equiv (Prod (Fin (q2
          (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i))))) (Fin (@Nat.cast Nat instNatCastNat (nat_lit 2)))) (Fin (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (q2
          (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i)))) (@Nat.cast Nat instNatCastNat (nat_lit 2))))) (Prod (Fin (q2 (@Reidx.run q1 q15 (@Reidx.run
          (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i))))) (Fin (@Nat.cast Nat instNatCastNat (nat_lit 2)))) (Fin (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (q2 (@Reidx.run q1 q15 (@Reidx.run
          (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i)))) (@Nat.cast Nat instNatCastNat (nat_lit 2)))) (@Equiv.instEquivLike (Prod (Fin (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26
          (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i))))) (Fin (@Nat.cast Nat instNatCastNat (nat_lit 2)))) (Fin (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26
          (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i)))) (@Nat.cast Nat instNatCastNat (nat_lit 2)))))) (@finProdFinEquiv (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage
          (@Reidx.stage q1 q15) q26) q32 i)))) (@Nat.cast Nat instNatCastNat (nat_lit 2))) (@Prod.mk (Fin (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i))))) (Fin
          (@Nat.cast Nat instNatCastNat (nat_lit 2))) i_1 (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) q104
          (nat_lit 0)))))) q81 q118 :); have q120 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.eval._proof_1 (HFin n) q72 q74) _ q119 :); have q121 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q23 _ (hsum fun i => ieval g (even i)) _
          (fun (i : ShelfModel.Sample) => @FMeasure.eval (Fin (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i))))) (@FMeasure.count (Fin (q2 (@Reidx.run q1 q15
          (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i))))) (@Finset.univ (Fin (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage
          (@Reidx.stage q1 q15) q26) q32 i))))) (@Fintype.ofFinite (Fin (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i))))) (HFinset.univ._proof_1 (@Subtype.mk
          (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finite ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit (Fin (q2 (@Reidx.run q1 q15 (@Reidx.run
          (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i)))))) (q33 i)))))) fun (i_1 : Fin (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage
          (@Reidx.stage q1 q15) q26) q32 i))))) => q27 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i) (@DFunLike.coe (Equiv (Prod (Fin (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage
          (@Reidx.stage q1 q15) q26) q32 i))))) (Fin (@Nat.cast Nat instNatCastNat (nat_lit 2)))) (Fin (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage
          (@Reidx.stage q1 q15) q26) q32 i)))) (@Nat.cast Nat instNatCastNat (nat_lit 2))))) (Prod (Fin (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i))))) (Fin
          (@Nat.cast Nat instNatCastNat (nat_lit 2)))) (fun (x : Prod (Fin (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i))))) (Fin (@Nat.cast Nat instNatCastNat
          (nat_lit 2)))) => Fin (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i)))) (@Nat.cast Nat instNatCastNat
          (nat_lit 2)))) (@EquivLike.toFunLike (Equiv (Prod (Fin (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i))))) (Fin (@Nat.cast Nat instNatCastNat (nat_lit 2))))
          (Fin (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i)))) (@Nat.cast Nat instNatCastNat (nat_lit 2)))))
          (Prod (Fin (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i))))) (Fin (@Nat.cast Nat instNatCastNat (nat_lit 2)))) (Fin (@HMul.hMul Nat Nat Nat
          (@instHMul Nat instMulNat) (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i)))) (@Nat.cast Nat instNatCastNat (nat_lit 2)))) (@Equiv.instEquivLike (Prod (Fin
          (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i))))) (Fin (@Nat.cast Nat instNatCastNat (nat_lit 2)))) (Fin (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
          (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i)))) (@Nat.cast Nat instNatCastNat (nat_lit 2)))))) (@finProdFinEquiv (q2 (@Reidx.run q1 q15 (@Reidx.run
          (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i)))) (@Nat.cast Nat instNatCastNat (nat_lit 2))) (@Prod.mk (Fin (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run
          (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i))))) (Fin (@Nat.cast Nat instNatCastNat (nat_lit 2))) i_1 (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat
          (nat_lit 2) (instOfNatNat (nat_lit 2))) q104 (nat_lit 0)))))) (@Transfer.Prog.models_empty q39) q120 :); have q156 := (fun (q123 : Obj.El (HFin n)) (q124 : Reidx q39) (q125 : (i : ShelfModel.Sample) → Fin (q2 (q15.run (q26.run
          (q32.run (q124.run i)))))) (q126 : Rep q124.stage q123 q125) => have q127 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat n 2) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ _ _ n _ _ (@Transfer.Prog.models_empty q124.stage) (@Rep.reidx q39 _ _ n _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q15) q26) q32) q124)) (@Transfer.tr_std _ ℕ _)) :); have q128 := (Transfer.Prog.models_push _ (fun ρ =>
          ℕ) (fixed ℕ) _ q5 _ (fun i => q2 (q15.run (q26.run (q32.run (q124.run i)))) * Nat.cast 2) (@Transfer.Prog.models_empty q124.stage) q127 :); have q129 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q128 :);
          have q130 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q12 _ (fun i => Fin (q2 (q15.run (q26.run (q32.run (q124.run i)))) * Nat.cast 2)) (@Transfer.Prog.models_empty q124.stage) q129 :);
          have q131 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q23 _ (fun i => ℝ) q130 (@Transfer.tr_std q124.stage Type ℝ) :); have q132 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q29 _ g _ (fun i => q27 (q32.run
          (q124.run i))) q131 (@Rep.reidx q39 q29 _ g _ (@Rep.reidx _ q29 _ g q27 q28 q32) q124) :); have q149 := (fun (q133 : ShelfModel.Stage) => have q147 := (fun (q134 : ShelfModel.Sample → ℕ) (q135 : Rep q133 n q134) =>
          have q136 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q134 (@Transfer.Prog.models_empty q133) q135 :); have q137 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q136 :); have q146 := (fun
          (q138 : Reidx q133) (q139 : (i : ShelfModel.Sample) → Fin (q134 (q138.run i))) (q140 : Rep q138.stage q123 q139) => have q141 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q134 (q138.run i))
          (@Transfer.Prog.models_empty q138.stage) (Rep.reidx q135 q138) :); have q142 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ q123 _ q139 q141 q140 :); have q143 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ q5 _ (fun i => q134 (q138.run i) * Nat.cast 2) (@Transfer.Prog.models_empty q138.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat n 2) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q141
          (@Transfer.tr_std _ ℕ _))) :); have q144 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q143 :); have q145 := (Transfer.Prog.fits _ (fun ρ => Fin (ρ.1.2 * Nat.cast 2)) (fun (ρ : (ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) =>
          @DFunLike.coe (Fin ρ.1.2 × Fin (Nat.cast 2) ≃ Fin (ρ.1.2 * Nat.cast 2)) (Fin ρ.1.2 × Fin (Nat.cast 2)) (fun x => Fin (ρ.1.2 * Nat.cast 2)) _ finProdFinEquiv (@Prod.mk (Fin ρ.1.2) (Fin (Nat.cast 2)) ρ.2 (@OfNat.ofNat (Fin 2)
          (nat_lit 1) _))) _ q12 _ q142 q144 :); (Transfer.doneBase q138.stage _ q145 :) :); (Transfer.discharge _ _ (HFin n) _ _ q137 q146 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q133 Type ℕ) q147 :) :);
          have q150 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q15) q26) q32) q124 :); have q151 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q15.run (q26.run (q32.run (q124.run i)))))
          (@Transfer.Prog.models_empty q124.stage) q150 :); have q152 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ q123 _ q125 q151 q126 :); have q153 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q149) _ q152 :); have q154 := (@Transfer.Prog.models_push q124.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q12 q114 (odd q123) (fun i => ⟨⟨⟨PUnit.unit, Fin (q2
          (q15.run (q26.run (q32.run (q124.run i)))) * Nat.cast 2)⟩, ℝ⟩, q27 (q32.run (q124.run i))⟩) (fun (i : ShelfModel.Sample) => @DFunLike.coe (Fin (q2 (q15.run (q26.run (q32.run (q124.run i))))) × Fin (Nat.cast 2) ≃ Fin (q2 (q15.run
          (q26.run (q32.run (q124.run i)))) * Nat.cast 2)) (Fin (q2 (q15.run (q26.run (q32.run (q124.run i))))) × Fin (Nat.cast 2)) (fun x => Fin (q2 (q15.run (q26.run (q32.run (q124.run i)))) * Nat.cast 2)) _ finProdFinEquiv (@Prod.mk (Fin
          (q2 (q15.run (q26.run (q32.run (q124.run i)))))) (Fin (Nat.cast 2)) (q125 i) (@OfNat.ofNat (Fin 2) (nat_lit 1) _))) q132 q153 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q12 q23 g (odd q123)) _ q154 :) :);
          have q157 := (opackOn_rep (HFin n) _ (fun i => ieval g (odd i)) _ _ (fun (i : ShelfModel.Sample) (i_1 : Fin (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage
          (@Reidx.stage q1 q15) q26) q32 i))))) => q27 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i) (@DFunLike.coe (Equiv (Prod (Fin (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage
          (@Reidx.stage q1 q15) q26) q32 i))))) (Fin (@Nat.cast Nat instNatCastNat (nat_lit 2)))) (Fin (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage
          (@Reidx.stage q1 q15) q26) q32 i)))) (@Nat.cast Nat instNatCastNat (nat_lit 2))))) (Prod (Fin (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i))))) (Fin
          (@Nat.cast Nat instNatCastNat (nat_lit 2)))) (fun (x : Prod (Fin (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i))))) (Fin (@Nat.cast Nat instNatCastNat
          (nat_lit 2)))) => Fin (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i)))) (@Nat.cast Nat instNatCastNat
          (nat_lit 2)))) (@EquivLike.toFunLike (Equiv (Prod (Fin (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i))))) (Fin (@Nat.cast Nat instNatCastNat (nat_lit 2))))
          (Fin (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i)))) (@Nat.cast Nat instNatCastNat (nat_lit 2)))))
          (Prod (Fin (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i))))) (Fin (@Nat.cast Nat instNatCastNat (nat_lit 2)))) (Fin (@HMul.hMul Nat Nat Nat
          (@instHMul Nat instMulNat) (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i)))) (@Nat.cast Nat instNatCastNat (nat_lit 2)))) (@Equiv.instEquivLike (Prod (Fin
          (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i))))) (Fin (@Nat.cast Nat instNatCastNat (nat_lit 2)))) (Fin (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
          (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i)))) (@Nat.cast Nat instNatCastNat (nat_lit 2)))))) (@finProdFinEquiv (q2 (@Reidx.run q1 q15 (@Reidx.run
          (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i)))) (@Nat.cast Nat instNatCastNat (nat_lit 2))) (@Prod.mk (Fin (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run
          (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i))))) (Fin (@Nat.cast Nat instNatCastNat (nat_lit 2))) i_1 (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat
          (nat_lit 2) (instOfNatNat (nat_lit 2))) q104 (nat_lit 1)))))) (@Transfer.Prog.rep_readType q39 _ _ _ _ q40) (@Transfer.tr_std q39 Type ℝ) q156 q73 :); have q158 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr
          (HFin n) q23) _ q122 _ (fun (i : ShelfModel.Sample) (i_1 : Fin (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i))))) => q27 (@Reidx.run (@Reidx.stage
          (@Reidx.stage q1 q15) q26) q32 i) (@DFunLike.coe (Equiv (Prod (Fin (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i))))) (Fin (@Nat.cast Nat instNatCastNat
          (nat_lit 2)))) (Fin (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i)))) (@Nat.cast Nat instNatCastNat
          (nat_lit 2))))) (Prod (Fin (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i))))) (Fin (@Nat.cast Nat instNatCastNat (nat_lit 2)))) (fun (x : Prod (Fin (q2
          (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i))))) (Fin (@Nat.cast Nat instNatCastNat (nat_lit 2)))) => Fin (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
          (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i)))) (@Nat.cast Nat instNatCastNat (nat_lit 2)))) (@EquivLike.toFunLike (Equiv (Prod (Fin (q2
          (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i))))) (Fin (@Nat.cast Nat instNatCastNat (nat_lit 2)))) (Fin (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (q2
          (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i)))) (@Nat.cast Nat instNatCastNat (nat_lit 2))))) (Prod (Fin (q2 (@Reidx.run q1 q15 (@Reidx.run
          (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i))))) (Fin (@Nat.cast Nat instNatCastNat (nat_lit 2)))) (Fin (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (q2 (@Reidx.run q1 q15 (@Reidx.run
          (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i)))) (@Nat.cast Nat instNatCastNat (nat_lit 2)))) (@Equiv.instEquivLike (Prod (Fin (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26
          (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i))))) (Fin (@Nat.cast Nat instNatCastNat (nat_lit 2)))) (Fin (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26
          (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i)))) (@Nat.cast Nat instNatCastNat (nat_lit 2)))))) (@finProdFinEquiv (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage
          (@Reidx.stage q1 q15) q26) q32 i)))) (@Nat.cast Nat instNatCastNat (nat_lit 2))) (@Prod.mk (Fin (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i))))) (Fin
          (@Nat.cast Nat instNatCastNat (nat_lit 2))) i_1 (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) q104
          (nat_lit 1)))))) q81 q157 :); have q159 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.eval._proof_1 (HFin n) q72 q122) _ q158 :); have q160 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q23 _ (hsum fun i => ieval g (odd i)) _
          (fun (i : ShelfModel.Sample) => @FMeasure.eval (Fin (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i))))) (@FMeasure.count (Fin (q2 (@Reidx.run q1 q15
          (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i))))) (@Finset.univ (Fin (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage
          (@Reidx.stage q1 q15) q26) q32 i))))) (@Fintype.ofFinite (Fin (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i))))) (HFinset.univ._proof_1 (@Subtype.mk
          (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finite ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit (Fin (q2 (@Reidx.run q1 q15 (@Reidx.run
          (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i)))))) (q33 i)))))) fun (i_1 : Fin (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage
          (@Reidx.stage q1 q15) q26) q32 i))))) => q27 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i) (@DFunLike.coe (Equiv (Prod (Fin (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage
          (@Reidx.stage q1 q15) q26) q32 i))))) (Fin (@Nat.cast Nat instNatCastNat (nat_lit 2)))) (Fin (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage
          (@Reidx.stage q1 q15) q26) q32 i)))) (@Nat.cast Nat instNatCastNat (nat_lit 2))))) (Prod (Fin (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i))))) (Fin
          (@Nat.cast Nat instNatCastNat (nat_lit 2)))) (fun (x : Prod (Fin (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i))))) (Fin (@Nat.cast Nat instNatCastNat
          (nat_lit 2)))) => Fin (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i)))) (@Nat.cast Nat instNatCastNat
          (nat_lit 2)))) (@EquivLike.toFunLike (Equiv (Prod (Fin (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i))))) (Fin (@Nat.cast Nat instNatCastNat (nat_lit 2))))
          (Fin (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i)))) (@Nat.cast Nat instNatCastNat (nat_lit 2)))))
          (Prod (Fin (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i))))) (Fin (@Nat.cast Nat instNatCastNat (nat_lit 2)))) (Fin (@HMul.hMul Nat Nat Nat
          (@instHMul Nat instMulNat) (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i)))) (@Nat.cast Nat instNatCastNat (nat_lit 2)))) (@Equiv.instEquivLike (Prod (Fin
          (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i))))) (Fin (@Nat.cast Nat instNatCastNat (nat_lit 2)))) (Fin (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
          (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i)))) (@Nat.cast Nat instNatCastNat (nat_lit 2)))))) (@finProdFinEquiv (q2 (@Reidx.run q1 q15 (@Reidx.run
          (@Reidx.stage q1 q15) q26 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i)))) (@Nat.cast Nat instNatCastNat (nat_lit 2))) (@Prod.mk (Fin (q2 (@Reidx.run q1 q15 (@Reidx.run (@Reidx.stage q1 q15) q26 (@Reidx.run
          (@Reidx.stage (@Reidx.stage q1 q15) q26) q32 i))))) (Fin (@Nat.cast Nat instNatCastNat (nat_lit 2))) i_1 (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat
          (nat_lit 2) (instOfNatNat (nat_lit 2))) q104 (nat_lit 1)))))) q121 q159 :); have q161 := (Transfer.tr_eq _ _ (hsum (ieval g)) _ _ _ q69 (Transfer.Prog.rep_read _ _ _ _ _ q71 _ q160) :); have q164 := (fun
          (q162 : ShelfModel.Sample) => q0 (q16 (q26.run (q32.run q162))) (q27 (q32.run q162)) (q33 q162) :); (Transfer.doneBase q39 _ (Transfer.finish _ _ q161 q164) :) :); (Transfer.dischargeProof _ _ _ (id (instHFiniteHFin n)) _
          (Transfer.tr_fact (IsHFinite (HFin n)) _ q31) q166 :) :); (Transfer.discharge _ _ q29 _ _ q25 q168 :) :); (Transfer.dischargeProof _ _ _ (id (instHFiniteHFin q5)) _ (Transfer.tr_fact (IsHFinite q12) _ q14) q169 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q171 :)
        exact Transfer.doneClose _ _ q173); rename_i qc1 qc0; clear n sum_two qc1 qc0 g h lf a b; intro n capture g capture)
    have e := (finProdFinEquiv (n:=2)).sum_comp g
    simp_rw [Fintype.sum_prod_type,Fin.sum_univ_two,Finset.sum_add_distrib] at e
    simp only [FMeasure.eval_count]
    convert! e.symm

  have ha : ∀ i, G.Mod (a i) := fun i => h _
  have ha' : G.Mod (hsum a) := heval_mod _ (by exact fun I => plot_fun fun J r x a => Plot.app (legal_ieval_const g J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => Fin (ρ.1.2 * ↑2)) (fun ρ => finProdFinEquiv
    (ρ.2, 0)) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J) ‹Plot x›))) (fun i _ => ha i)
  have hb : ∀ i, G.Mod (b i) := fun i => h _
  have hb' : G.Mod (hsum b) := heval_mod _ (by exact fun I => plot_fun fun J r x a => Plot.app (legal_ieval_const g J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => Fin (ρ.1.2 * ↑2)) (fun ρ => finProdFinEquiv
    (ρ.2, 1)) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J) ‹Plot x›))) (fun i _ => hb i)
  rw [Scale.sum_res (by exact fun I => legal_ieval_const g I) h, Scale.sum_res (by exact fun I => plot_fun fun J r x a => Plot.app (legal_ieval_const g J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => Fin
    (ρ.1.2 * ↑2)) (fun ρ => finProdFinEquiv (ρ.2, 0)) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J) ‹Plot x›))) ha, Scale.sum_res
    (by exact fun I => plot_fun fun J r x a => Plot.app (legal_ieval_const g J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => Fin (ρ.1.2 * ↑2)) (fun ρ => finProdFinEquiv (ρ.2, 1)) (Transfer.Prog.plot_push
    ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J) ‹Plot x›))) hb, eqn]
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := instHFiniteHFin n
   let q3 := hsum a + hsum b
   let q4 := Scale.res G (hsum b)
   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
   let q8 := Tropic.Step.two q7
   let q9 := Scale.R.val (Scale.res G q3)
   let q10 := Scale.R.val (Scale.res G (hsum a))
   let q11 := Tropic.Op.sub q7 q9 (q10 + Scale.R.val q4)
   let q12 := Tropic.Step.one q7
   let q13 := q3 - q9
   let q14 : (Tropic.Basis q7) := { base := 23, env := Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => hsum b - Scale.R.val q4) (Tropic.fork q7 1 (fun h => q12) fun h => q11)) (Tropic.fork q7 3 (fun h => q10)
                                      (Tropic.fork q7 4 (fun h => Scale.R.val q4) fun h => q10 + Scale.R.val q4))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => q9) (Tropic.fork q7 7 (fun h => hsum a) fun h => hsum b)) (Tropic.fork q7 9
     (fun h => q3) (Tropic.fork q7 10 (fun h => q13) fun h => hsum a - q10))) }
   have q15 := Tropic.spot_intro q7 q14 5 (q10 + Scale.R.val q4) 23 rfl rfl
   have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q14 2 q11 23 rfl rfl) _ _ q15 _ _ (Tropic.spot_intro q7 q14 6 q9 23 rfl rfl) (Tropic.Op.subRow q7 q9 (q10 + Scale.R.val q4))
   have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q14 7 (hsum a) 23 rfl rfl) _ _ (Tropic.spot_intro q7 q14 8 (hsum b) 23 rfl rfl) _ _ (Tropic.spot_intro q7 q14 9 q3 23 rfl rfl) rfl
   have q18 := Tropic.Lin.rzPlus _ _ _ q16 _ (Tropic.Lin.rzNeg _ _ _ q17)
   have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 _ q10 _ (@Tropic.spot_intro q7 _ 3 q10 23 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 4 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 5 _ 23 rfl rfl) rfl) _ q18
   have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q14 10 q13 23 rfl rfl) _ _ (Tropic.spot_intro q7 q14 6 q9 23 rfl rfl) _ _ (Tropic.spot_intro q7 q14 9 q3 23 rfl rfl) (Tropic.Op.subRow q7 q3 q9)
   have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q14 _ (@Tropic.Lin.radd q7 q14 _ _ (@Tropic.spot_intro q7 q14 11 _ 23 rfl rfl) q10 _ (@Tropic.spot_intro q7 q14 3 q10 23 rfl rfl) _ _ (Tropic.spot_intro q7 q14 7
     (hsum a) 23 rfl rfl) (@Tropic.Op.subRow q7 _ q10))) _ (@Tropic.Lin.rzNeg q7 q14 _ (@Tropic.Lin.radd q7 q14 _ _ (@Tropic.spot_intro q7 q14 0 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q7 q14 4 _ 23 rfl rfl) _ _ (Tropic.spot_intro q7 q14 8
     (hsum b) 23 rfl rfl) (@Tropic.Op.subRow q7 _ _)))
   have q22 := Tropic.Lin.rzPlus _ _ _ q19 _ (Tropic.Lin.rzPlus _ _ _ q20 _ q21)
   have q25 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q12 (hsum b - Scale.R.val q4)) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) hb')
   have q26 := Tropic.spot_intro q7 q14 11 (hsum a - q10) 23 rfl rfl
   have q28 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q17) _ (@Tropic.Lin.rzNeg q7 q14 _ (@Tropic.Lin.radd q7 q14 _ _ q26 q10 _ (@Tropic.spot_intro q7 q14 3 q10 23 rfl rfl) _ _ (Tropic.spot_intro q7 q14 7 (hsum a) 23 rfl rfl)
     (@Tropic.Op.subRow q7 _ q10)))
   have q48 := fun (q24 : ¬Tropic.Cmp q7 (Scale.v G) q3 q12) => have q34 := (fun (q29 : Tropic.Cmp q7 q8 q3 q10) => have q30 := (Tropic.Step.cmp_link _ _ _ _ q29 (Tropic.Step.cmp_z _ _ _ _ q24) :); have q31 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q7 q14 3 q10 23 rfl rfl) _ _ (Tropic.spot_intro q7 q14 1 q12 23 rfl rfl) (@Scale.R.mod G (Scale.res G (hsum a))) q30 (Tropic.Mag.rootMark q7 (Scale.v G)) :); have q32 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q7 q14 9 q3 23 rfl rfl) _ _ (Tropic.spot_intro q7 q14 3 q10 23 rfl rfl) q29 (Tropic.Step.cmp_z _ _ _ _ q24) (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q33 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q7 q14 1 q12 23 rfl rfl) _ _ (Tropic.spot_intro q7 q14 9 q3 23 rfl rfl) q24 (Tropic.Step.cmp_z _ _ _ _ q25) _ (Tropic.Mag.plus _ _ _ _ q31 _ q32) (@Tropic.checked q7 q14 _ 23 rfl rfl) :);
     (Tropic.Mag.finish _ _ q33 :) :); have q35 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q14 3 q10 23 rfl rfl) q34 :); have q36 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q3 _ q28) (Tropic.Pack.spot
     (Nat.pow 23 3)) q35 :); have q39 := (fun (q37 : Tropic.Cmp q7 q8 q3 (hsum b)) => have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q14 1 q12 23 rfl rfl) _ _ (Tropic.spot_intro q7 q14 9 q3 23 rfl rfl) q24
     (Tropic.Step.cmp_z _ _ _ _ q25) _ (@Tropic.Mag.plus q7 q14 _ _ (@Tropic.Mag.weak q7 q14 _ _ _ _ (Tropic.spot_intro q7 q14 8 (hsum b) 23 rfl rfl) q12 _ (Tropic.spot_intro q7 q14 1 q12 23 rfl rfl) hb'
     (@Tropic.Step.cmp_link q7 q8 q3 _ q37 (Tropic.Step.cmp_z _ _ _ _ q24)) (Tropic.Mag.rootMark q7 (Scale.v G))) _ (@Tropic.Mag.weak q7 q14 _ q8 q3 _ (Tropic.spot_intro q7 q14 9 q3 23 rfl rfl) _ _ (Tropic.spot_intro q7 q14 8
     (hsum b) 23 rfl rfl) q37 (Tropic.Step.cmp_z _ _ _ _ q24) (Tropic.Mag.twoMark q7 (Scale.v G)))) (@Tropic.checked q7 q14 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q38 :) :); have q40 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q7 q14 8 (hsum b) 23 rfl rfl) q39 :); have q43 := (fun (q27 : ¬Tropic.Cmp q7 q8 q3 (hsum a - q10)) => have q41 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 8)) q40 (Tropic.Pack.spot (Nat.pow 23 11))
     (Tropic.Lin.ofSmall _ _ false _ false _ _ q26 q27) :); (Tropic.Lin.finish q7 q14 false q3 false (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.spot_intro q7 q14 9 q3 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))))) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot
     (Nat.pow 23 11)))) (Tropic.Lin.plus _ _ _ _ _ q36 _ q41) 0 (@Tropic.checked q7 q14 _ 23 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q24) :) :); have q44 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q43)
     (Tropic.Step.cmp_z _ _ _ _ q24) :); have q45 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ q26 _ _ (Tropic.spot_intro q7 q14 1 q12 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) ha')) q44 :);
     have q46 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q14 9 q3 23 rfl rfl) _ _ q26 (Classical.byContradiction q43) (Tropic.Step.cmp_z _ _ _ _ q24) (Tropic.Mag.twoMark q7 (Scale.v G)) :);
     have q47 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q14 1 q12 23 rfl rfl) _ _ (Tropic.spot_intro q7 q14 9 q3 23 rfl rfl) q24 (Tropic.Step.cmp_z _ _ _ _ q25) _ (Tropic.Mag.plus _ _ _ _ q45 _ q46)
     (@Tropic.checked q7 q14 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q47 :)
   have q49 := Tropic.Op.impApp _ _ (@Scale.res_approx G q3) (Classical.byContradiction q48)
   have q50 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q12 q13) (@Iff.refl _) q49
   let q56 := Scale.R.val (Scale.res G (hsum a) + q4)
   have q70 := Tropic.spot_intro q7 q14 0 (hsum b - Scale.R.val q4) 23 rfl rfl
   have q76 := fun (q1 : ¬Scale.res G q3 = Scale.res G (hsum a) + q4) => have q53 := (fun (q51 : Tropic.Good q7 false false q11) => q1 (@Iff.mpr _ _ (@RTrop.eq G _ _) (@Iff.mpr _ _ (@Tropic.Op.eqSub q7 q9 _) q51)) :); have q57 := (fun
     (q55 : q9 = q56) => q1 (@Iff.mpr _ _ (@RTrop.eq G _ _) q55) :); have q58 := (Tropic.Op.impApp _ _ (@Scale.R.gap G _ _) (Iff.mpr (@Iff.refl _) q57) :); have q60 := (fun (q54 : ¬Tropic.Cmp q7 (Scale.v G) q12 q11) => @Iff.mp _ (¬¬Grow
     (Scale.v G) 1 (q9 - q56)) (@Iff.refl _) q58 (@Iff.mpr _ _ (@Iff.refl _) q54) :); have q61 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q14 1 q12 23 rfl rfl) _ _ (Tropic.spot_intro q7 q14 2 q11 23 rfl rfl)
     (Classical.byContradiction q60) (Tropic.Step.cmp_z _ _ _ _ q25) (Tropic.Mag.rootMark q7 (Scale.v G)) :); have q64 := (fun (q23 : Tropic.Cmp q7 q8 q11 q13) => have q62 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q7 q14 2 q11 23 rfl rfl) _ _ (Tropic.spot_intro q7 q14 10 q13 23 rfl rfl) q23 q53 (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q14 10 q13 23 rfl rfl) _ _
     (Tropic.spot_intro q7 q14 1 q12 23 rfl rfl) q50 (Tropic.Step.cmp_link _ _ _ _ q23 q53) _ (Tropic.Mag.plus _ _ _ _ q61 _ q62) (@Tropic.checked q7 q14 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q63 :) :);
     have q65 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q14 10 q13 23 rfl rfl) q64 :); have q66 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q11 _ q22) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 10))) q65 :); have q69 := (fun (q67 : Tropic.Cmp q7 q8 q11 (hsum a - q10)) => have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _ q26 _ _ (Tropic.spot_intro q7 q14 1 q12 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
     (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) ha')) (Tropic.Step.cmp_link _ _ _ _ q67 q53) _ (@Tropic.Mag.plus q7 q14 _ _ q61 _ (@Tropic.Mag.weak q7 q14 _ q8 q11 _ (Tropic.spot_intro q7 q14 2 q11 23 rfl rfl) _ _ q26 q67 q53
     (Tropic.Mag.twoMark q7 (Scale.v G)))) (@Tropic.checked q7 q14 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q68 :) :); have q73 := (fun (q5 : ¬Tropic.Cmp q7 q8 q11 (hsum b - Scale.R.val q4)) => have q71 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q26 q69) (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q70 q5) :); (Tropic.Lin.finish q7 q14 false q11 false (Tropic.Pack.spot
     (Nat.pow 23 2)) (@Tropic.spot_intro q7 _ 2 q11 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 4)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11))
     (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 8)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Lin.plus _ _ _ _ _ q66 _ q71) 0
     (@Tropic.checked q7 q14 _ 23 rfl rfl) q53 :) :); have q74 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q73) q53 :); have q75 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 23 rfl rfl) _ _
     (@Tropic.spot_intro _ _ 1 _ 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) hb')) q74 _ (@Tropic.Mag.plus q7 q14 _ _ q61 _ (@Tropic.Mag.weak q7 q14 _ q8 q11 _
     (Tropic.spot_intro q7 q14 2 q11 23 rfl rfl) _ _ q70 (Classical.byContradiction q73) q53 (Tropic.Mag.twoMark q7 (Scale.v G)))) (@Tropic.checked q7 q14 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q75 :)
   exact Classical.byContradiction q76)

/-- Uniform measure across shapes for a pair transition.
Row-side gains `i`, column-side gains `n-1-i`. -/
lemma urn [G.Small (HFin n)] [G.Small (HFin (n+1))]
    (f : HFin (n+1) → G.R) (fn : ∀ i, 0 ≤ f i)
    (g : HFin n → G.R) (u v : G.R) (un : 0 ≤ u)
    (step : ∀ i, u * (G.res (hval i) * f (high i) +
      (G.res n - 1 - G.res (hval i)) * f (low i)) ≤ v * g i)
    (lf : Legal f) (lg : Legal g) :
    u * ((G.res n - 2) * Scale.sum f) ≤ v * Scale.sum g := by
  have mn : G.Mod n := by simpa using G.small_mod (HFin n)
  have mh {m : ℕˢ} (hm : G.Mod m) (i : HFin m) : G.Mod (hval i) := by
    have h : (hval i : ℝˢ) < m := by (suffices q0 : ∀ {m : ℕ} (i : Fin m), LT.lt (α := ℝ) (Nat.cast i.val) (Nat.cast m) from (by
                                         set_option backward.isDefEq.respectTransparency false in
                                         have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 m q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q2
                                           (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q21 := (fun (q6 : Reidx q1) (q7 : (i : ShelfModel.Sample) → Fin (q2 (q6.run i)))
                                           (q8 : Rep q6.stage i q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :);
                                           have q10 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin m) _ i _ q7 q9 q8 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 m i) _ q10 :);
                                           have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q7 i).val) (@Transfer.Prog.models_empty q6.stage) q11 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _
                                           (@hnatCast._proof_1 ℝ Real.instNatCast (hval i)) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (hval i)) _ (fun i => Nat.cast (q7 i).val)
                                           (@Transfer.Prog.models_empty q6.stage) q13 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast m) _ q9 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                           (fixed ℝ) _ (hnatCast m) _ (fun i => Nat.cast (q2 (q6.run i))) q14 q15 :); have q17 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q16 :); have q19 := (fun (q18 : ShelfModel.Sample) =>
                                           @q0 (q2 (q6.run q18)) (q7 q18) :); (Transfer.doneBase q6.stage _ (Transfer.finish _ _ q17 q19) :) :); (Transfer.discharge _ _ (HFin m) _ _ q5 q21 :) :);
                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q22 :)
                                         exact Transfer.doneClose _ _ q24); clear m hm i; intro m i); exact_mod_cast i.isLt
    (set_option backward.isDefEq.respectTransparency false in
     let q2 : (Hy ℝ) := hnatCast (hval i)
     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
     let q6 := Tropic.Step.one q5
     have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
     let q10 := Tropic.Op.sub q5 (hnatCast m) q2
     let q11 : (Tropic.Basis q5) := { base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast m) fun h => q10) }
     have q12 := Tropic.spot_intro q5 q11 2 (hnatCast m) 7 rfl rfl
     have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q11 3 q10 7 rfl rfl) _ _ (Tropic.spot_intro q5 q11 1 q2 7 rfl rfl) _ _ q12 (Tropic.Op.subRow q5 (hnatCast m) q2)
     have q14 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rzNeg _ _ _ q13)
     have q17 := fun (q15 : ¬Tropic.Good q5 true false q10) => Iff.mp (Tropic.Op.ltNot q5 q2 (hnatCast m)) h (@Iff.mpr _ _ (@Tropic.Op.leSub q5 _ q2) (@Tropic.Step.sign_cover q5 q10 q15))
     have q18 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q5 q11 3 q10 7 rfl rfl) (Classical.byContradiction q17)
     have q28 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
     have q30 := fun (q1 : ¬Scale.Mod G q2) => have q22 := (fun (q20 : Tropic.Good q5 true true q2) => have q21 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (hval i)) q20 :); (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1 q21 :) :);
       have q24 := (fun (q9 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q2 (hnatCast m)) => have q19 := (Tropic.Lin.plus q5 q11 true q2 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q12 q9)
       (Tropic.Pack.spot (Nat.pow 7 3)) q18 :); (Tropic.Lin.finish q5 q11 true q2 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.spot (Nat.pow 7 3))))
       (Tropic.Lin.plus _ _ _ _ _ q14 _ q19) 0 (@Tropic.checked q5 q11 _ 7 rfl rfl) q22 :) :); have q25 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q24) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :);
       have q26 := (Tropic.Mag.weak _ _ _ _ _ _ q12 _ _ (Tropic.spot_intro q5 q11 0 q6 7 rfl rfl) hm q25 (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q27 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q11 1 q2 7 rfl rfl) _ _ q12
       (Classical.byContradiction q24) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q29 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q11 0 q6 7 rfl rfl) _ _
       (Tropic.spot_intro q5 q11 1 q2 7 rfl rfl) q1 q8 _ (Tropic.Mag.plus _ _ _ _ q26 _ q27) q28 :); (Tropic.Mag.finish _ _ q29 :)
     exact Classical.byContradiction q30)
  let x (i : HFin (n+1)) := G.res (hval i)
  have lx : Legal x := Scale.legal_res_of_mod (by exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℝ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ)
    (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto
    (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (n + 1)) J) ‹Plot x›)))) (
                                                          mh (by push_cast; (set_option backward.isDefEq.respectTransparency false in
                                                                             let q2 : (Hy ℝ) := hnatCast n + 1
                                                                             have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                             let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                             let q6 := Tropic.Step.one q5
                                                                             have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                                                             let q10 := Tropic.Step.two q5
                                                                             have q11 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => hnatCast n) }) 2
                                                                               (hnatCast n) 7 rfl rfl
                                                                             have q12 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => hnatCast n) }) 0 q6 7 rfl rfl
                                                                             have q13 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => hnatCast n) }) 1 q2 7 rfl rfl
                                                                             have q14 := Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ q13 (@Eq.refl (Obj.El (fixed ℝ)) q2)
                                                                             have q15 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzNeg _ _ _ q14)
                                                                             have q25 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => hnatCast n) }) (Tropic.Pack.plus
                                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                               (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                               (Nat.pow 7 1)))))) 7 rfl rfl
                                                                             have q27 := fun (q1 : ¬Scale.Mod G q2) => have q18 := (fun (q16 : Tropic.Cmp q5 q10 q2 q6) => Tropic.Mag.finish _ _
                                                                               (@Tropic.Mag.forceOut q5 _ _ _ q6 _ q12 q2 _ q13 q1 q8 _ (@Tropic.Mag.weak q5 _ _ q10 q2 _ q13 q6 _ q12 q16 (@Tropic.Step.cmp_z q5 _ q2 q6 q1)
                                                                               (@Tropic.Mag.twoMark q5 _)) (@Tropic.checked q5 _ _ 7 rfl rfl)) :); have q21 := (fun (q9 : ¬Tropic.Cmp q5 q10 q2 (hnatCast n)) =>
                                                                               have q19 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q12 q18) (Tropic.Pack.spot (Nat.pow 7 2))
                                                                               (Tropic.Lin.ofSmall _ _ false _ false _ _ q11 q9) :); (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) _
                                                                               (Tropic.Lin.plus _ _ _ _ _ q15 _ q19) 0 (@Tropic.checked q5 _ _ 7 rfl rfl) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :) :);
                                                                               have q22 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q21) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :);
                                                                               have q23 := (Tropic.Mag.weak _ _ _ _ _ _ q11 _ _ q12 mn q22 (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q24 := (Tropic.Mag.plus _ _ _ _ q23 _
                                                                               (@Tropic.Mag.weak q5 _ _ q10 q2 _ q13 _ _ q11 (Classical.byContradiction q21) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) (@Tropic.Mag.twoMark q5 _)) :);
                                                                               have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _ q13 q1 q8 _ q24 q25 :); (Tropic.Mag.finish _ _ q26 :)
                                                                             exact Classical.byContradiction q27)))
  let p i := (x i - 1) * f i
  let q i := (G.res n - 1 - x i) * f i
  have lp : Legal p := by unfold p; exact fun I => plot_fun fun J r x_1 a => Plot.app (Plot.app (Scale.legal_mul J) (Plot.app (Plot.app (Scale.legal_sub J) (Plot.app (lx J) ‹Plot x_1›)) (legal_auto 1 J))) (Plot.app (lf J) ‹Plot x_1›)
  have lq : Legal q := by unfold q; exact fun I => plot_fun fun J r x_1 a => Plot.app (Plot.app (Scale.legal_mul J) (Plot.app (Plot.app (Scale.legal_sub J) (legal_auto (Scale.res G ↑n - 1) J)) (Plot.app (lx J) ‹Plot x_1›))) (Plot.app
    (lf J) ‹Plot x_1›)
  have p₀ : p (first n) ≤ 0 := by
    unfold p x
    rw [show hval (first n) = 0 by (suffices qqq0 : ∀ {x22 : ℕ}, @Eq ℕ (@Fin.val (@HAdd.hAdd ℕ ℕ ℕ _ x22 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) (@OfNat.ofNat (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ x22 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)))
                                      (nat_lit 0) (@Fin.instOfNat (@HAdd.hAdd ℕ ℕ ℕ _ x22 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) (first._proof_1 ⟨PUnit.unit, x22⟩) (nat_lit 0)))) (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) from (by
                                       set_option backward.isDefEq.respectTransparency false in
                                       let qq4 := n + 1
                                       have qq15 := @Nat.instNeZeroSucc 0
                                       have qq19 := fun (qq9 : ShelfModel.Stage) => have qq17 := (fun (qq10 : ShelfModel.Sample → ℕ) (qq11 : Rep qq9 n qq10) => have qq12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ qq10
                                         (@Transfer.Prog.models_empty qq9) qq11 :); have qq13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq4 _ (fun i => qq10 i + 1) (@Transfer.Prog.models_empty qq9)
                                         (@Transfer.Prog.rep_read qq9 _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat n 1) _ (@Transfer.Prog.models_push qq9 _ _ _ _ _ _ _ qq12 (@Transfer.tr_std qq9 ℕ _))) :);
                                         have qq14 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq13 :); have qq16 := (@Transfer.Prog.fits qq9 ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin (ρ.2 + 1)) (fun ρ => 0)
                                         (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) (HFin qq4) (fun i => ⟨PUnit.unit, qq10 i⟩) qq12 qq14 :); (Transfer.doneBase qq9 _ qq16 :) :);
                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq9 Type ℕ) qq17 :)
                                       have qq29 := fun (qq1 : ShelfModel.Stage) => have qq27 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : Rep qq1 n qq2) => have qq5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ qq2
                                         (@Transfer.Prog.models_empty qq1) qq3 :); have qq6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) qq5 (@Transfer.tr_std qq1 ℕ 1) :);
                                         have qq7 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat n 1) _ qq6 :); have qq8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq4 _ (fun i => qq2 i + 1)
                                         (@Transfer.Prog.models_empty qq1) qq7 :); have qq20 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ qq19) _ qq5 :); have qq21 := (@Transfer.Prog.models_push qq1 ((_ : PUnit.{1}) × ℕ)
                                         (fun ρ => Fin ρ.2) (HFin qq4) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty qq4) (first n) (fun i => ⟨PUnit.unit, qq2 i + 1⟩) (fun i => 0) qq8 qq20 :);
                                         have qq22 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 qq4 (first n)) _ qq21 :); have qq23 := (Transfer.tr_eq _ _ (hval (first n)) _ _ _ qq22 (@Transfer.tr_std qq1 ℕ 0) :); have qq25 := (fun
                                         (qq24 : ShelfModel.Sample) => @qqq0 (qq2 qq24) :); (Transfer.doneBase qq1 _ (Transfer.finish _ _ qq23 qq25) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq27 :)
                                       exact Transfer.doneClose _ _ qq29); rename_i qqc1 qqc0; clear n urn qqc1 qqc0 f fn g step lf lg mn x lx p q lp lq; intro n); rfl]
    simpa using fn (first n)

  have q₀ : q (last n) ≤ 0 := by
    unfold q x
    rw [show hval (last n) = n by (suffices qqq0 : ∀ {n : ℕ}, (Fin.last n).val = n from (by
                                      set_option backward.isDefEq.respectTransparency false in
                                      let qq4 := n + 1
                                      have qq18 := fun (qq9 : ShelfModel.Stage) => have qq16 := (fun (qq10 : ShelfModel.Sample → ℕ) (qq11 : Rep qq9 n qq10) => have qq12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ qq10
                                        (@Transfer.Prog.models_empty qq9) qq11 :); have qq13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq4 _ (fun i => qq10 i + 1) (@Transfer.Prog.models_empty qq9)
                                        (@Transfer.Prog.rep_read qq9 _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat n 1) _ (@Transfer.Prog.models_push qq9 _ _ _ _ _ _ _ qq12 (@Transfer.tr_std qq9 ℕ _))) :);
                                        have qq14 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq13 :); have qq15 := (@Transfer.Prog.fits qq9 ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin (ρ.2 + 1)) (fun ρ => Fin.last ρ.2)
                                        (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) (HFin qq4) (fun i => ⟨PUnit.unit, qq10 i⟩) qq12 qq14 :); (Transfer.doneBase qq9 _ qq15 :) :);
                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq9 Type ℕ) qq16 :)
                                      have qq28 := fun (qq1 : ShelfModel.Stage) => have qq26 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : Rep qq1 n qq2) => have qq5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ qq2
                                        (@Transfer.Prog.models_empty qq1) qq3 :); have qq6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) qq5 (@Transfer.tr_std qq1 ℕ 1) :);
                                        have qq7 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat n 1) _ qq6 :); have qq8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq4 _ (fun i => qq2 i + 1)
                                        (@Transfer.Prog.models_empty qq1) qq7 :); have qq19 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ qq18) _ qq5 :); have qq20 := (@Transfer.Prog.models_push qq1 ((_ : PUnit.{1}) × ℕ)
                                        (fun ρ => Fin ρ.2) (HFin qq4) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty qq4) (last n) (fun i => ⟨PUnit.unit, qq2 i + 1⟩) (fun i => Fin.last (qq2 i)) qq8 qq19 :);
                                        have qq21 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 qq4 (last n)) _ qq20 :); have qq22 := (Transfer.tr_eq _ _ (hval (last n)) _ _ _ qq21 qq3 :); have qq24 := (fun
                                        (qq23 : ShelfModel.Sample) => @qqq0 (qq2 qq23) :); (Transfer.doneBase qq1 _ (Transfer.finish _ _ qq22 qq24) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq26 :)
                                      exact Transfer.doneClose _ _ qq28); rename_i qqc1 qqc0; clear n urn qqc1 qqc0 f fn g step lf lg mn x lx p q lp lq p₀; intro n); rfl]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith only) (fn _)
  have eqn : (G.res n - 2) * Scale.sum f = Scale.sum p + Scale.sum q := by
    rw [← Scale.sum_mul _ lf,←Scale.sum_add lp lq]
    congr 1
    funext i
    unfold p q
    ring
  rw [eqn, sum_first (lf := by exact fun I => lp I) p, sum_last (lf := by exact fun I => lq I) q]
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_of_nonpos_left p₀)
    (add_le_of_nonpos_left q₀)) un).trans ?_
  rw [←Scale.sum_add,←Scale.sum_mul,←Scale.sum_mul _ lg]
  · refine Scale.sum_mono (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Scale.legal_mul J) (legal_auto u J)) (Plot.app (Plot.app (Scale.legal_add J) (Plot.app (lp J) (Transfer.Prog.plot_read
      ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => Fin (ρ.1.2 + 1)) (fun ρ => Fin.succ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
      (fixed ℕ) Transfer.Prog.empty n) J) ‹Plot x›)))) (Plot.app (lq J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => Fin (ρ.1.2 + 1)) (fun ρ => Fin.castSucc ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ)
      (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J) ‹Plot x›))))) (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Scale.legal_mul J) (legal_auto v J)) (Plot.app
      (lg J) ‹Plot x›)) (fun i => ?_)
    have h : x (high i) - 1 = G.res (hval i) := by
      unfold x
      rw [high_val]
      push_cast
      (set_option backward.isDefEq.respectTransparency false in
       let qq2 : (Hy ℝ) := hnatCast (hval i) + 1
       let qq3 := Scale.res G qq2 - 1
       let qq4 : (Hy ℝ) := hnatCast (hval i)
       have qq5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
       let qq6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq5 }
       let qq7 := Tropic.Step.one qq6
       let qq8 := Scale.R.val (Scale.res G qq2)
       let qq9 := qq2 - qq8
       let qq10 := Scale.R.val (Scale.res G qq4)
       let qq11 := @Tropic.Op.sub qq6 (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ qq8 (@Scale.R.val G 1)) qq10
       let qq12 := qq4 - qq10
       let qq13 := @Tropic.Basis.mk qq6 (nat_lit 19) (@Tropic.fork qq6 (nat_lit 3) (Tropic.fork qq6 1 (Tropic.fork qq6 0 (fun h => qq4) fun h => qq7) (Tropic.fork qq6 2 (fun h => qq2) fun h => qq9)) (@Tropic.fork qq6 (nat_lit 5)
         (@Tropic.fork qq6 (nat_lit 4) (fun h => qq11) (fun (h : ℕ) => @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ qq8 (@Scale.R.val G 1))) (Tropic.fork qq6 6 (fun h => qq8) (Tropic.fork qq6 7 (fun h => qq10)
         fun h => qq12))))
       have qq14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq6 qq13 0 qq4 19 rfl rfl) _ _ (Tropic.spot_intro qq6 qq13 1 qq7 19 rfl rfl) _ _ (Tropic.spot_intro qq6 qq13 2 qq2 19 rfl rfl) (@Eq.refl (Hy ℝ) qq2)
       have qq15 := Tropic.Lin.ofZero _ _ true qq7 _ (Tropic.Lin.rzNeg _ _ _ qq14)
       have qq16 := Tropic.Lin.ofGood _ _ true qq7 false _ _ (Tropic.spot_intro qq6 qq13 0 qq4 19 rfl rfl) (trop_hnatCast (hval i))
       let qq22 := Tropic.Step.two qq6
       have qq23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq6 qq13 3 qq9 19 rfl rfl) _ _ (Tropic.spot_intro qq6 qq13 6 qq8 19 rfl rfl) _ _ (Tropic.spot_intro qq6 qq13 2 qq2 19 rfl rfl) (Tropic.Op.subRow qq6 qq2 qq8)
       have qq24 := Tropic.Lin.rzPlus _ _ _ qq23 _ (@Tropic.Lin.rzNeg qq6 qq13 _ (@Tropic.Lin.radd qq6 qq13 qq12 _ (@Tropic.spot_intro qq6 qq13 8 qq12 19 rfl rfl) qq10 _ (@Tropic.spot_intro qq6 qq13 7 qq10 19 rfl rfl) qq4 _
         (Tropic.spot_intro qq6 qq13 0 qq4 19 rfl rfl) (@Tropic.Op.subRow qq6 qq4 qq10)))
       have qq25 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq14) _ qq24
       have qq26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus qq6 qq13 _ (@Tropic.Lin.radd qq6 qq13 _ _ (@Tropic.spot_intro qq6 qq13 5 _ 19 rfl rfl) qq7 _ (Tropic.spot_intro qq6 qq13 1 qq7 19 rfl rfl) qq8 _
         (@Tropic.spot_intro qq6 qq13 6 qq8 19 rfl rfl) (@Tropic.Op.subRow qq6 qq8 qq7)) _ (@Tropic.Lin.radd qq6 qq13 qq11 _ (Tropic.spot_intro qq6 qq13 4 qq11 19 rfl rfl) qq10 _ (@Tropic.spot_intro qq6 qq13 7 qq10 19 rfl rfl) _ _
         (@Tropic.spot_intro qq6 qq13 5 _ 19 rfl rfl) (@Tropic.Op.subRow qq6 _ qq10))) _ qq25
       have qq29 := Tropic.Op.impApp _ _ (@Scale.res_approx G qq4) (mh mn i)
       have qq30 := @Iff.mp _ (¬Tropic.Cmp qq6 (Scale.v G) qq7 qq12) (@Iff.refl _) qq29
       let qq36 := Scale.R.val qq3
       have qq75 := fun (qq1 : ¬qq3 = Scale.res G qq4) => have qq33 := (fun (qq31 : Tropic.Good qq6 false false qq11) => qq1 (@Iff.mpr _ _ (@RTrop.eq G qq3 _) (@Iff.mpr _ _ (@Tropic.Op.eqSub qq6 _ qq10) qq31)) :); have qq37 := (fun
         (qq35 : qq36 = qq10) => qq1 (@Iff.mpr _ _ (@RTrop.eq G qq3 _) qq35) :); have qq38 := (Tropic.Op.impApp _ _ (@Scale.R.gap G qq3 (Scale.res G qq4)) (Iff.mpr (@Iff.refl _) qq37) :); have qq40 := (fun (qq34 : ¬Tropic.Cmp qq6
         (Scale.v G) qq7 qq11) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 (qq36 - qq10)) (@Iff.refl _) qq38 (@Iff.mpr _ _ (@Iff.refl _) qq34) :); have qq41 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq13 1 qq7 19 rfl rfl) _ _
         (Tropic.spot_intro qq6 qq13 4 qq11 19 rfl rfl) (Classical.byContradiction qq40) (Tropic.Step.cmp_z _ _ _ _ qq30) (Tropic.Mag.rootMark qq6 (Scale.v G)) :); have qq44 := (fun (qq28 : Tropic.Cmp qq6 qq22 qq11 qq12) =>
         have qq42 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq13 4 qq11 19 rfl rfl) _ _ (Tropic.spot_intro qq6 qq13 8 qq12 19 rfl rfl) qq28 qq33 (Tropic.Mag.twoMark qq6 (Scale.v G)) :);
         have qq43 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq13 8 qq12 19 rfl rfl) _ _ (Tropic.spot_intro qq6 qq13 1 qq7 19 rfl rfl) qq30 (Tropic.Step.cmp_link _ _ _ _ qq28 qq33) _ (Tropic.Mag.plus _ _ _ _ qq41 _ qq42)
         (@Tropic.checked qq6 qq13 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ qq43 :) :); have qq45 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq6 qq13 8 qq12 19 rfl rfl) qq44 :); have qq49 := (fun
         (qq21 : ¬Tropic.Cmp qq6 qq22 qq11 qq9) => have qq27 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro qq6 qq13 3 qq9 19 rfl rfl) qq21 :); have qq46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 19 3))) qq27 (Tropic.Pack.spot (Nat.pow 19 8)) qq45 :); have qq47 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false qq11 _ qq26) _ qq46 :); (Tropic.Lin.finish qq6 qq13 false qq11 false (Tropic.Pack.spot
         (Nat.pow 19 4)) (Tropic.spot_intro qq6 qq13 4 qq11 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 1)))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Pack.plus
         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot
         (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.spot (Nat.pow 19 8)))) qq47 0
         (@Tropic.checked qq6 qq13 _ 19 rfl rfl) qq33 :) :); have qq50 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq49) qq33 :); have qq52 := (fun (qq20 : ¬Tropic.Cmp qq6 (Scale.v G) qq7 qq9) =>
         have qq51 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq13 3 qq9 19 rfl rfl) _ _ (Tropic.spot_intro qq6 qq13 1 qq7 19 rfl rfl) qq20 qq50 _ (@Tropic.Mag.plus qq6 qq13 _ _ qq41 _
         (@Tropic.Mag.weak qq6 qq13 _ qq22 qq11 _ (Tropic.spot_intro qq6 qq13 4 qq11 19 rfl rfl) qq9 _ (Tropic.spot_intro qq6 qq13 3 qq9 19 rfl rfl) (Classical.byContradiction qq49) qq33 (Tropic.Mag.twoMark qq6 (Scale.v G))))
         (@Tropic.checked qq6 qq13 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ qq51 :) :); have qq54 := (fun (qq19 : Tropic.Cmp qq6 (Scale.v G) qq2 qq7) => @Iff.mp _ (¬Tropic.Cmp qq6 (Scale.v G) qq7 qq9) (@Iff.refl _) (@Tropic.Op.impApp _ _
         (@Scale.res_approx G qq2) qq19) (Classical.byContradiction qq52) :); have qq58 := (fun (qq56 : Tropic.Cmp qq6 qq22 qq2 qq7) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut qq6 qq13 _ _ qq7 _
         (Tropic.spot_intro qq6 qq13 1 qq7 19 rfl rfl) qq2 _ (Tropic.spot_intro qq6 qq13 2 qq2 19 rfl rfl) qq54 (Tropic.Step.cmp_z _ _ _ _ qq30) _ (@Tropic.Mag.weak qq6 qq13 _ qq22 qq2 _ (Tropic.spot_intro qq6 qq13 2 qq2 19 rfl rfl) qq7 _
         (Tropic.spot_intro qq6 qq13 1 qq7 19 rfl rfl) qq56 (@Tropic.Step.cmp_z qq6 _ qq2 qq7 qq54) (Tropic.Mag.twoMark qq6 (Scale.v G))) (@Tropic.checked qq6 qq13 _ 19 rfl rfl)) :); have qq59 := (Tropic.Lin.ofSmall _ _ true _ true _ _
         (Tropic.spot_intro qq6 qq13 1 qq7 19 rfl rfl) qq58 :); have qq69 := (fun (qq18 : ¬Tropic.Good qq6 true true qq2) => have qq64 := (fun (qq55 : ¬Tropic.Cmp qq6 qq22 qq2 qq4) => have qq60 := (Tropic.Lin.ofSmall _ _ true _ true _ _
         (Tropic.spot_intro qq6 qq13 0 qq4 19 rfl rfl) qq55 :); have qq61 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))) qq59 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) qq60 :);
         have qq62 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq6 qq13 _ qq2 _ qq14) _ qq61 :); (Tropic.Lin.finish qq6 qq13 true qq2 true (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.spot_intro qq6 qq13 2 qq2 19 rfl rfl)
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))))) qq62 0 (@Tropic.checked qq6 qq13 _ 19 rfl rfl) qq18 :) :); have qq65 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq64)
         (Tropic.Step.cmp_z _ _ _ _ qq54) :); have qq66 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq13 0 qq4 19 rfl rfl) _ _ (Tropic.spot_intro qq6 qq13 1 qq7 19 rfl rfl) (mh mn i) qq65 (Tropic.Mag.rootMark qq6 (Scale.v G)) :);
         have qq67 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq13 2 qq2 19 rfl rfl) _ _ (Tropic.spot_intro qq6 qq13 0 qq4 19 rfl rfl) (Classical.byContradiction qq64) (Tropic.Step.cmp_z _ _ _ _ qq54) (Tropic.Mag.twoMark qq6
         (Scale.v G)) :); have qq68 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq6 qq13 1 qq7 19 rfl rfl) _ _ (Tropic.spot_intro qq6 qq13 2 qq2 19 rfl rfl) qq54 (Tropic.Step.cmp_z _ _ _ _ qq30) _
         (Tropic.Mag.plus _ _ _ _ qq66 _ qq67) (@Tropic.checked qq6 qq13 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ qq68 :) :); have qq71 := (fun (qq17 : Tropic.Promo qq6 true qq7 qq2) => Tropic.Step.promo_sign _ _ _ _ qq17
         (Classical.byContradiction qq69) :); have qq72 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq6 qq13 2 qq2 19 rfl rfl) qq71 :); have qq73 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 0)) qq16
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) qq72 :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 1 _ 19 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ qq15 _ qq73) 0 (@Tropic.checked qq6 qq13 _ 19 rfl rfl)
                                                                          (Tropic.Step.pos_one qq6) :)
       exact Classical.byContradiction qq75)
    unfold p q
    rw [h]
    unfold x
    rw [low_val]
    exact step i
  exacts [fun I => plot_fun fun J r x a => Plot.app (Plot.app (Scale.legal_add J) (Plot.app (lp J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => Fin (ρ.1.2 + 1)) (fun ρ => Fin.succ ρ.2) (Transfer.Prog.plot_push
    ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J) ‹Plot x›)))) (Plot.app (lq J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ =>
    Fin (ρ.1.2 + 1)) (fun ρ => Fin.castSucc ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J) ‹Plot x›))), fun I => plot_fun
    fun J r x a => Plot.app (lp J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => Fin (ρ.1.2 + 1)) (fun ρ => Fin.succ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto
    (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J) ‹Plot x›)), fun I => plot_fun fun J r x a => Plot.app (lq J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => Fin (ρ.1.2 + 1))
    (fun ρ => Fin.castSucc ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J) ‹Plot x›))]

end OAI.NumberTheory.RankCircuits.NSA.Dense
