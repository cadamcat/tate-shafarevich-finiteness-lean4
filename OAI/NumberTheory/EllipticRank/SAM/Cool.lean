-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.SAM.Balance
public import OAI.NumberTheory.RankCircuits.NSA.MeasureOps
public import OAI.NumberTheory.RankCircuits.NSA.RSumMore

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale}

namespace Cool

namespace Std
variable {k : ℕ}
local notation "I" => Fin (k+1)
variable (p : ℝ) (l : 0 ≤ p) (u : p ≤ 1)

def mix {J : Type} (p : ℝ) (x y : FProb J) : FProb J :=
  let a := min 1 (max 0 p)
  ⟨x.toFMeasure.scale (1-a) + y.toFMeasure.scale a, by
    change max (1-a) 0 * x.mass + max a 0 * y.mass = 1
    rw [x.2,y.2]
    unfold a; grind⟩

def prev (i : I) : I := ⟨i.val - 1,by omega⟩

def flow (p : ℝ) : ℕ → I → FProb I
| 0, i => .dirac i
| n+1, i => mix p (flow p n i) (flow p n (prev i))

theorem semigroup (m n : ℕ) (i : I) :
    flow p (m+n) i = (flow p m i).bind (flow p n) := by
  induction m generalizing i with
  | zero => rw [zero_add,flow]; rfl
  | succ m ih =>
    rw [Nat.succ_add,flow,flow,ih,ih]
    rfl

include l u
theorem step (n : ℕ) (i : I) (f : I → ℝ) :
    (flow p (n+1) i).eval f =
    (1-p) * (flow p n i).eval f + p * (flow p n (prev i)).eval f := by
  rw [flow]
  change max (1-min 1 (max 0 p)) 0 * _ + max (min 1 (max 0 p)) 0 * _ = _
  grind

theorem no_weight (n : ℕ) (i j : I) (e : i.val < j.val) :
    (flow p n i).weight j = 0 := by
  induction n generalizing i with
  | zero =>
    rw [flow,FMeasure.weight]
    exact if_neg (by omega : j ≠ i)
  | succ n ih =>
    rw [FMeasure.weight,step p l u, ←FMeasure.weight,←FMeasure.weight,
      ih _ e, ih _ (by unfold prev; simp; omega)]
    ring

private theorem pen (x : ℝ) :
    (1-p) * max x 0 ^ 2 + p * max (x-1) 0 ^ 2 ≤ max (x-p) 0 ^ 2 + 1 := by
  let y := max (x-p) 0
  have major (a : ℝ) : max (x-p+a) 0 ^ 2 ≤ (y+a)^2 := by
    rcases le_total (x-p+a) 0 with h|h
    · rw [max_eq_right h]; simpa using sq_nonneg (y+a)
    rw [max_eq_left h]; exact pow_le_pow_left₀ h (add_le_add (le_max_left ..) le_rfl) 2
  have r := add_le_add
    (mul_le_mul_of_nonneg_left (major p) (sub_nonneg.mpr u))
    (mul_le_mul_of_nonneg_left (major (p-1)) l)
  rw [show x-p+p=x by ring, show x-p+(p-1)=x-1 by ring] at r
  apply r.trans
  change _ ≤ y^2+1
  nlinarith

theorem tail (n : ℕ) (i : I) :
    (flow p n i).eval (fun j => (j.val:ℝ)^2) ≤ max ((i.val:ℝ)-p*n) 0 ^ 2 + n := by
  induction n generalizing i with
  | zero =>
    rw [flow]; change (i.val:ℝ)^2 ≤ _
    simp
  | succ n ih =>
    rw [step p l u]
    apply (add_le_add (mul_le_mul_of_nonneg_left (ih _) (sub_nonneg.mpr u))
      (mul_le_mul_of_nonneg_left (ih _) l)).trans
    have e : max (((prev i).val:ℝ)-p*n) 0 = max ((i.val:ℝ)-p*n-1) 0 := by
      unfold prev; dsimp
      cases i.val with
      | zero => have : 0 ≤ p*n := by positivity
                simp; grind
      | succ _ => simp; ring_nf
    rw [e,Nat.cast_succ,mul_add p _ 1,mul_one,←sub_sub]
    linarith only [pen p l u ((i.val:ℝ)-p*n)]

end Std
end Cool

/-- Prefix lengths. -/
abbrev Stop (k : ℕˢ) := HFin (k+1)

variable {k : ℕˢ}

def finalStop (k : ℕˢ) : Stop k := Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ((delta% ρ.2) + 1)) (fun ρ => Fin.last (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty k) (Stop k) (by
                                       (set_option backward.isDefEq.respectTransparency false in
                                        have q12 := fun (q1 : ShelfModel.Stage) => have q10 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 k q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q2
                                          (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q4 (@Transfer.tr_std q1 ℕ 1) :);
                                          have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat k 1) _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (k + 1) _ (fun i => q2 i + 1)
                                          (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q7 :); have q9 := (@Transfer.Prog.fits q1 ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin (ρ.2 + 1))
                                          (fun ρ => Fin.last ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty k) (Stop k) (fun i => ⟨PUnit.unit, q2 i⟩) q4 q8 :); (Transfer.doneBase q1 _ q9 :) :);
                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q10 :)
                                        exact Transfer.doneClose _ _ q12))
def prev (i : Stop k) : Stop k := @Transfer.Prog.read (@Sigma ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => @Fin (@HAdd.hAdd ℕ ℕ ℕ _ (delta% ρ.2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)))) (fun ρ => Fin
  ((delta% (delta% ρ.1).2) + 1)) (fun ρ => Cool.Std.prev (delta% ρ.2)) (@Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => @Fin (@HAdd.hAdd ℕ ℕ ℕ _ (delta% ρ.2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (Stop k)
  (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty k) i) (Stop k) (by
                                      (set_option backward.isDefEq.respectTransparency false in
                                       have q20 := fun (q1 : ShelfModel.Stage) => have q18 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 k q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q2
                                         (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q4 (@Transfer.tr_std q1 ℕ 1) :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _
                                         (@instAddHy._proof_1 ℕ instAddNat k 1) _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (k + 1) _ (fun i => q2 i + 1) (@Transfer.Prog.models_empty q1) q6 :);
                                         have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q7 :); have q17 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → Fin (q2 (q9.run i) + 1)) (q11 : Rep q9.stage i q10) =>
                                         have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q13 := (Transfer.Prog.models_push _
                                         (fun ρ => Fin (ρ.2 + 1)) (Stop k) _ i _ q10 q12 q11 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (k + 1) _ (fun i => q2 (q9.run i) + 1) (@Transfer.Prog.models_empty q9.stage)
                                         (@Transfer.Prog.rep_read _ _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat k 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q12 (@Transfer.tr_std _ ℕ _))) :); have q15 := (Transfer.Prog.rep_readType _
                                         (fun ρ => Fin ρ.2) _ _ q14 :); have q16 := (@Transfer.Prog.fits q9.stage ((ρ : (_ : PUnit.{1}) × ℕ) × Fin (ρ.2 + 1)) (fun ρ => Fin (ρ.1.2 + 1)) (fun ρ => Cool.Std.prev ρ.2) (Transfer.Prog.push
                                         ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin (ρ.2 + 1)) (Stop k) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty k) i) (Stop k) (fun i => ⟨⟨PUnit.unit, q2
                                         (q9.run i)⟩, q10 i⟩) q13 q15 :); (Transfer.doneBase q9.stage _ q16 :) :); (Transfer.discharge _ _ (Stop k) _ _ q8 q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q18 :)
                                       exact Transfer.doneClose _ _ q20))
@[simp] theorem val_finalStop : hval (finalStop k) = k := by (suffices q0 : ∀ {k : ℕ}, (Fin.last k).val = k from (by
                                                                 set_option backward.isDefEq.respectTransparency false in
                                                                 let q4 := k + 1
                                                                 have q18 := fun (q9 : ShelfModel.Stage) => have q16 := (fun (q10 : ShelfModel.Sample → ℕ) (q11 : Rep q9 k q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                   (fixed ℕ) _ k _ q10 (@Transfer.Prog.models_empty q9) q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q10 i + 1)
                                                                   (@Transfer.Prog.models_empty q9) (@Transfer.Prog.rep_read q9 _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat k 1) _ (@Transfer.Prog.models_push q9 _ _ _ _ _ _ _ q12
                                                                   (@Transfer.tr_std q9 ℕ _))) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q13 :); have q15 := (@Transfer.Prog.fits q9 ((_ : PUnit.{1}) × ℕ) (fun ρ =>
                                                                   Fin (ρ.2 + 1)) (fun ρ => Fin.last ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty k) (Stop k) (fun i => ⟨PUnit.unit, q10 i⟩) q12 q14 :);
                                                                   (Transfer.doneBase q9 _ q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9 Type ℕ) q16 :)
                                                                 have q27 := fun (q1 : ShelfModel.Stage) => have q25 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 k q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                   (fixed ℕ) _ k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q5 (@Transfer.tr_std q1 ℕ 1) :);
                                                                   have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat k 1) _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i =>
                                                                   q2 i + 1) (@Transfer.Prog.models_empty q1) q7 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q18) _ q5 :);
                                                                   have q20 := (@Transfer.Prog.models_push q1 ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (HFin q4) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q4)
                                                                   (finalStop k) (fun i => ⟨PUnit.unit, q2 i + 1⟩) (fun i => Fin.last (q2 i)) q8 q19 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q4
                                                                   (finalStop k)) _ q20 :); have q22 := (Transfer.tr_eq _ _ (hval (finalStop k)) _ _ _ q21 q3 :); have q24 := (Transfer.finish _ _ q22 (fun (q23 : ShelfModel.Sample) => @q0
                                                                   (q2 q23)) :); (Transfer.doneBase q1 _ q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q25 :)
                                                                 exact Transfer.doneClose _ _ q27); clear k val_finalStop; intro k); rfl
theorem stop_le (i : Stop k) : hval i ≤ k := by (suffices q0 : ∀ {k : ℕ} (i : Fin (k + 1)), i.val ≤ k from (by
                                                    set_option backward.isDefEq.respectTransparency false in
                                                    let q7 := k + 1
                                                    have q28 := fun (q1 : ShelfModel.Stage) => have q26 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 k q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q2
                                                      (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q4 (@Transfer.tr_std q1 ℕ 1) :);
                                                      have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat k 1) _ q5 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ (fun i => q2 i + 1)
                                                      (@Transfer.Prog.models_empty q1) q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q8 :); have q25 := (fun (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → Fin (q2
                                                      (q10.run i) + 1)) (q12 : Rep q10.stage i q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q2 (q10.run i)) (@Transfer.Prog.models_empty q10.stage)
                                                      (Rep.reidx q3 q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q13 (@Transfer.tr_std q10.stage ℕ 1) :);
                                                      have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat k 1) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ (fun i => q2
                                                      (q10.run i) + 1) (@Transfer.Prog.models_empty q10.stage) q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin q7) _ i _ q11 q16 q12 :);
                                                      have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q7 i) _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q11 i).val)
                                                      (@Transfer.Prog.models_empty q10.stage) q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q2 (q10.run i)) q19 (Rep.reidx q3 q10) :);
                                                      have q21 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q20 :); have q23 := (fun (q22 : ShelfModel.Sample) => @q0 (q2 (q10.run q22)) (q11 q22) :);
                                                      (Transfer.doneBase q10.stage _ (Transfer.finish _ _ q21 q23) :) :); (Transfer.discharge _ _ (Stop k) _ _ q9 q25 :) :);
                                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q26 :)
                                                    exact Transfer.doneClose _ _ q28); clear k stop_le i; intro k i); omega
@[simp] theorem val_prev (i : Stop k) : hval (prev i) = hval i - 1 := by (suffices q0 : ∀ {k : ℕ} (i : Fin (k + 1)), (Cool.Std.prev i).val = i.val - 1 from (by
                                                                             set_option backward.isDefEq.respectTransparency false in
                                                                             let q7 := k + 1
                                                                             have q33 := fun (q17 : ShelfModel.Stage) => have q31 := (fun (q18 : ShelfModel.Sample → ℕ) (q19 : Rep q17 k q18) => have q20 := (Transfer.Prog.models_push _
                                                                               (fun ρ => ℕ) (fixed ℕ) _ q7 _ (fun i => q18 i + 1) (@Transfer.Prog.models_empty q17) (@Transfer.Prog.rep_read q17 _ _ _ _ _
                                                                               (@instAddHy._proof_1 ℕ instAddNat k 1) _ (@Transfer.Prog.models_push q17 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q17 (PUnit.{1}) _ _ _ k _ q18
                                                                               (@Transfer.Prog.models_empty q17) q19) (@Transfer.tr_std q17 ℕ _))) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q20 :); have q30 := (fun
                                                                               (q22 : Reidx q17) (q23 : (i : ShelfModel.Sample) → Fin (q18 (q22.run i) + 1)) (q24 : Rep q22.stage i q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                               ℕ) (fixed ℕ) _ k _ (fun i => q18 (q22.run i)) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx q19 q22) :); have q26 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                               Fin (ρ.2 + 1)) (Stop k) _ i _ q23 q25 q24 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ (fun i => q18 (q22.run i) + 1)
                                                                               (@Transfer.Prog.models_empty q22.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat k 1) _
                                                                               (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q25 (@Transfer.tr_std _ ℕ _))) :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q27 :);
                                                                               have q29 := (@Transfer.Prog.fits q22.stage ((ρ : (_ : PUnit.{1}) × ℕ) × Fin (ρ.2 + 1)) (fun ρ => Fin (ρ.1.2 + 1)) (fun ρ => Cool.Std.prev ρ.2)
                                                                               (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin (ρ.2 + 1)) (Stop k) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty k) i)
                                                                               (Stop k) (fun i => ⟨⟨PUnit.unit, q18 (q22.run i)⟩, q23 i⟩) q26 q28 :); (Transfer.doneBase q22.stage _ q29 :) :); (Transfer.discharge _ _
                                                                               (Stop k) _ _ q21 q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17 Type ℕ) q31 :)
                                                                             have q49 := fun (q1 : ShelfModel.Stage) => have q47 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 k q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                               (fixed ℕ) _ k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q4
                                                                               (@Transfer.tr_std q1 ℕ 1) :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat k 1) _ q5 :);
                                                                               have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ (fun i => q2 i + 1) (@Transfer.Prog.models_empty q1) q6 :);
                                                                               have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q8 :); have q46 := (fun (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → Fin (q2
                                                                               (q10.run i) + 1)) (q12 : Rep q10.stage i q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q2 (q10.run i))
                                                                               (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q3 q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q13
                                                                               (@Transfer.tr_std q10.stage ℕ 1) :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat k 1) _ q14 :);
                                                                               have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ (fun i => q2 (q10.run i) + 1) (@Transfer.Prog.models_empty q10.stage) q15 :);
                                                                               have q34 := (Transfer.Prog.models_push _ (fun ρ => Fin (ρ.2 + 1)) (Stop k) _ i _ q11 q13 q12 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                               (Transfer.doneClose _ _ q33) _ q34 :); have q36 := (@Transfer.Prog.models_push q10.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (HFin q7)
                                                                               (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q7) (prev i) (fun i => ⟨PUnit.unit, q2 (q10.run i) + 1⟩) (fun i => Cool.Std.prev
                                                                               (q11 i)) q16 q35 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q7 (prev i)) _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                               Fin ρ.2) (HFin q7) _ i _ q11 q16 q12 :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q7 i) _ q38 :); have q40 := (Transfer.Prog.models_push _
                                                                               (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q11 i).val) (@Transfer.Prog.models_empty q10.stage) q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                               (fixed ℕ) _ 1 _ (fun i => 1) q40 (@Transfer.tr_std q10.stage ℕ 1) :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat
                                                                               (hval i) 1) _ q41 :); have q44 := (fun (q43 : ShelfModel.Sample) => @q0 (q2 (q10.run q43)) (q11 q43) :); have q45 := (Transfer.finish _ _ (Transfer.tr_eq _ _
                                                                               (hval (prev i)) _ _ _ q37 q42) q44 :); (Transfer.doneBase q10.stage _ q45 :) :); (Transfer.discharge _ _ (Stop k) _ _ q9 q46 :) :);
                                                                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q47 :)
                                                                             exact Transfer.doneClose _ _ q49); clear k val_prev i; intro k i); rfl

theorem mod_fin (G : Scale) (n : ℕˢ) [G.Small (HFin n)] : G.Mod n :=
  hcard_hFin n ▸ G.small_mod (HFin n)

instance [G.Small (HFin k)] : G.Small (Stop k) :=
  Scale.small_hFin (by push_cast; (set_option backward.isDefEq.respectTransparency false in
                                   rename_i qi1
                                   let q2 : (Hy ℝ) := hnatCast k + 1
                                   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                   let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                   let q6 := Tropic.Step.one q5
                                   have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                   let q10 := Tropic.Step.two q5
                                   have q11 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => hnatCast k) }) 2 (hnatCast k) 7 rfl rfl
                                   have q12 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => hnatCast k) }) 0 q6 7 rfl rfl
                                   have q13 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => hnatCast k) }) 1 q2 7 rfl rfl
                                   have q14 := Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ q13 (@Eq.refl (Obj.El (fixed ℝ)) q2)
                                   have q15 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzNeg _ _ _ q14)
                                   have q25 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => hnatCast k) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                     (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))
                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                   have q27 := fun (q1 : ¬Scale.Mod G q2) => have q18 := (fun (q16 : Tropic.Cmp q5 q10 q2 q6) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q5 _ _ _ q6 _ q12 q2 _ q13 q1 q8 _
                                     (@Tropic.Mag.weak q5 _ _ q10 q2 _ q13 q6 _ q12 q16 (@Tropic.Step.cmp_z q5 _ q2 q6 q1) (@Tropic.Mag.twoMark q5 _)) (@Tropic.checked q5 _ _ 7 rfl rfl)) :); have q21 := (fun (q9 : ¬Tropic.Cmp q5 q10 q2
                                     (hnatCast k)) => have q19 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q12 q18) (Tropic.Pack.spot (Nat.pow 7 2))
                                     (Tropic.Lin.ofSmall _ _ false _ false _ _ q11 q9) :); (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q15 _ q19) 0
                                     (@Tropic.checked q5 _ _ 7 rfl rfl) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :) :); have q22 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q21) (Tropic.Step.cmp_z q5
                                     (Scale.v G) q2 q6 q1) :); have q23 := (Tropic.Mag.weak _ _ _ _ _ _ q11 _ _ q12 (@mod_fin _ _ qi1) q22 (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q24 := (Tropic.Mag.plus _ _ _ _ q23 _
                                     (@Tropic.Mag.weak q5 _ _ q10 q2 _ q13 _ _ q11 (Classical.byContradiction q21) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) (@Tropic.Mag.twoMark q5 _)) :);
                                     have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _ q13 q1 q8 _ q24 q25 :); (Tropic.Mag.finish _ _ q26 :)
                                   exact Classical.byContradiction q27))

/-- From i, do n steps, each time decrement with probability p (assuming
p in [0,1]), staying at zero if reached. -/
def cool (p : ℝˢ) (n : ℕˢ) (i : Stop k) : HDist (Stop k) :=
  @Transfer.Prog.read (@Sigma ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℝ) × ℕ) (fun (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℝ) × ℕ) => @Fin (@HAdd.hAdd ℕ ℕ ℕ _ (delta% (delta% (delta% ρ.1).1).2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)))) (fun ρ =>
    FProb (Fin ((delta% (delta% (delta% (delta% ρ.1).1).1).2) + 1))) (fun ρ => Cool.Std.flow (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2)) (@Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℝ) × ℕ) (fun
    (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℝ) × ℕ) => @Fin (@HAdd.hAdd ℕ ℕ ℕ _ (delta% (delta% (delta% ρ.1).1).2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (Stop k) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℝ) (fun ρ => ℕ) (fixed ℕ)
    (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty k) p) n) i) (HDist (Stop k)) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q32 := fun (q1 : ShelfModel.Stage) => have q30 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 p q2) => have q28 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q26 := (fun (q6 : ShelfModel.Sample → ℕ)
         (q7 : Rep q1 k q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q6 (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q8
         (@Transfer.tr_std q1 ℕ 1) :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat k 1) _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (k + 1) _ (fun i => q6 i + 1)
         (@Transfer.Prog.models_empty q1) q10 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q11 :); have q25 := (fun (q13 : Reidx q1) (q14 : (i : ShelfModel.Sample) → Fin (q6 (q13.run i) + 1))
         (q15 : Rep q13.stage i q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q6 (q13.run i)) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q7 q13) :); have q17 := (Transfer.Prog.models_push _
         (fun ρ => ℝ) (fixed ℝ) _ p _ (fun i => q2 (q13.run i)) q16 (Rep.reidx q3 q13) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q13.run i)) q17 (Rep.reidx q5 q13) :);
         have q19 := (Transfer.Prog.models_push _ (fun ρ => Fin (ρ.1.1.2 + 1)) (Stop k) _ i _ q14 q18 q15 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (k + 1) _ (fun i => q6 (q13.run i) + 1)
         (@Transfer.Prog.models_empty q13.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat k 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q16 (@Transfer.tr_std _ ℕ _))) :);
         have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Stop k) _ (fun i => Fin (q6 (q13.run i) + 1))
         (@Transfer.Prog.models_empty q13.stage) q21 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => FProb ρ.2) _ _ q22 :); have q24 := (@Transfer.Prog.fits q13.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℝ) × ℕ) × Fin
         (ρ.1.1.2 + 1)) (fun ρ => FProb (Fin (ρ.1.1.1.2 + 1))) (fun ρ => Cool.Std.flow ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℝ) × ℕ) (fun ρ => Fin (ρ.1.1.2 + 1)) (Stop k) (Transfer.Prog.push
         ((_ : (_ : PUnit.{1}) × ℕ) × ℝ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty k) p) n) i) (HDist (Stop k)) (fun i =>
         ⟨⟨⟨⟨PUnit.unit, q6 (q13.run i)⟩, q2 (q13.run i)⟩, q4 (q13.run i)⟩, q14 i⟩) q19 q23 :); (Transfer.doneBase q13.stage _ q24 :) :); (Transfer.discharge _ _ (Stop k) _ _ q12 q25 :) :); (Transfer.dischargeFixed _ _ _ _ _
         (@Transfer.tr_std q1 Type ℕ) q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q30 :)
       exact Transfer.doneClose _ _ q32))

theorem cool_support {p : ℝˢ} (l : 0 ≤ p) (u : p ≤ 1) (n : ℕˢ) (i j : Stop k) :
    j ∈ HMeasure.supp (HDist.measure (cool p n i)) → hval j ≤ hval i := by
  (suffices q0 : ∀ {p : ℝ}, 0 ≤ p → p ≤ 1 → ∀ {k : ℕ} (n : ℕ) (i j : Fin (k + 1)), j ∈ FMeasure.supp (Cool.Std.flow p n i).toFMeasure → j.val ≤ i.val from (by
      set_option backward.isDefEq.respectTransparency false in
      let q21 := k + 1
      let q39 := cool p n i
      have q40 := @HMeasure.supp._proof_1 (Stop k) (HDist.measure q39)
      have q69 := fun (q41 : ShelfModel.Stage) => have q67 := (fun (q42 : ShelfModel.Sample → ℝ) (q43 : Rep q41 p q42) => have q65 := (fun (q44 : ShelfModel.Sample → ℕ) (q45 : Rep q41 n q44) => have q63 := (fun (q46 : ShelfModel.Sample → ℕ)
        (q47 : Rep q41 k q46) => have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q21 _ (fun i => q46 i + 1) (@Transfer.Prog.models_empty q41) (@Transfer.Prog.rep_read q41 _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat k 1) _
        (@Transfer.Prog.models_push q41 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q41 (PUnit.{1}) _ _ _ k _ q46 (@Transfer.Prog.models_empty q41) q47) (@Transfer.tr_std q41 ℕ _))) :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Fin ρ.2) _ _ q48 :); have q62 := (fun (q50 : Reidx q41) (q51 : (i : ShelfModel.Sample) → Fin (q46 (q50.run i) + 1)) (q52 : Rep q50.stage i q51) => have q53 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q46
        (q50.run i)) (@Transfer.Prog.models_empty q50.stage) (Rep.reidx q47 q50) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ p _ (fun i => q42 (q50.run i)) q53 (Rep.reidx q43 q50) :);
        have q55 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q44 (q50.run i)) q54 (Rep.reidx q45 q50) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Fin (ρ.1.1.2 + 1)) (Stop k) _ i _ q51 q55 q52 :);
        have q57 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q21 _ (fun i => q46 (q50.run i) + 1) (@Transfer.Prog.models_empty q50.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat k 1) _
        (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q53 (@Transfer.tr_std _ ℕ _))) :); have q58 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ (Stop k) _ (fun i => Fin (q46 (q50.run i) + 1)) (@Transfer.Prog.models_empty q50.stage) q58 :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ => FProb ρ.2) _ _ q59 :);
        have q61 := (@Transfer.Prog.fits q50.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℝ) × ℕ) × Fin (ρ.1.1.2 + 1)) (fun ρ => FProb (Fin (ρ.1.1.1.2 + 1))) (fun ρ => Cool.Std.flow ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℝ) × ℕ) (fun ρ => Fin (ρ.1.1.2 + 1)) (Stop k) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℝ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℝ) (fixed ℝ)
        (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty k) p) n) i) (HDist (Stop k)) (fun i => ⟨⟨⟨⟨PUnit.unit, q46 (q50.run i)⟩, q42 (q50.run i)⟩, q44 (q50.run i)⟩, q51 i⟩) q56 q60 :);
        (Transfer.doneBase q50.stage _ q61 :) :); (Transfer.discharge _ _ (Stop k) _ _ q49 q62 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q41 Type ℕ) q63 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q41 Type ℕ) q65 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q41 Type ℝ) q67 :)
      let q76 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Stop k)
      have q104 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q102 := (fun
        (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 p q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ p _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q5 :); have q101 := (fun
        (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), 0 ≤ q2 (q7.run i)) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ p _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :);
        have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) q9 (@Transfer.tr_std q7.stage ℝ 1) :); have q11 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q10 :); have q100 := (fun
        (q12 : Reidx q7.stage) (q13 : ∀ (i : ShelfModel.Sample), q2 (q7.run (q12.run i)) ≤ 1) => have q98 := (fun (q14 : ShelfModel.Sample → ℕ) (q15 : Rep q12.stage k q14) => have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ k _ q14 (@Transfer.Prog.models_empty q12.stage) q15 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q18 (@Transfer.tr_std q12.stage ℕ 1) :);
        have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat k 1) _ q19 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q21 _ (fun i => q14 i + 1)
        (@Transfer.Prog.models_empty q12.stage) q20 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q22 :); have q96 := (fun (q16 : ShelfModel.Sample → ℕ) (q17 : Rep q12.stage n q16) => have q95 := (fun
        (q24 : Reidx q12.stage) (q25 : (i : ShelfModel.Sample) → Fin (q14 (q24.run i) + 1)) (q26 : Rep q24.stage i q25) => have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q14 (q24.run i))
        (@Transfer.Prog.models_empty q24.stage) (Rep.reidx q15 q24) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q27 (@Transfer.tr_std q24.stage ℕ 1) :);
        have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat k 1) _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q21 _ (fun i => q14 (q24.run i) + 1)
        (@Transfer.Prog.models_empty q24.stage) q29 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q30 :); have q94 := (fun (q32 : Reidx q24.stage) (q33 : (i : ShelfModel.Sample) → Fin (q14 (q24.run (q32.run i)) + 1))
        (q34 : Rep q32.stage j q33) => have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat k 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ k _ _
        (@Transfer.Prog.models_empty q32.stage) (@Rep.reidx _ _ _ k _ (Rep.reidx q15 q24) q32)) (@Transfer.tr_std _ ℕ _)) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q21 _ (fun i => q14 (q24.run (q32.run i)) + 1)
        (@Transfer.Prog.models_empty q32.stage) q35 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Stop k) _ (fun i => Fin
        (q14 (q24.run (q32.run i)) + 1)) (@Transfer.Prog.models_empty q32.stage) q37 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q14 (q24.run (q32.run i))) (@Transfer.Prog.models_empty q32.stage)
        (Rep.reidx (Rep.reidx q15 q24) q32) :); have q71 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q12) q24) q32 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ p _ (fun i => q2 (q7.run (q12.run (q24.run
        (q32.run i))))) q70 q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q16 (q24.run (q32.run i))) q72 (Rep.reidx (Rep.reidx q17 q24) q32) :); have q74 := (Transfer.Prog.models_push _ (fun ρ =>
        Fin (ρ.1.1.2 + 1)) (Stop k) _ i _ (fun i => q25 (q32.run i)) q73 (Rep.reidx q26 q32) :); have q75 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q69) _ q74 :); have q77 := (@Transfer.Prog.models_push q32.stage
        ((_ : PUnit.{1}) × Type) (fun ρ => FProb ρ.2) (HDist (Stop k)) q76 q39 (fun i => ⟨PUnit.unit, Fin (q14 (q24.run (q32.run i)) + 1)⟩) (fun i => Cool.Std.flow (q2 (q7.run (q12.run (q24.run (q32.run i))))) (q16 (q24.run (q32.run i)))
        (q25 (q32.run i))) q38 q75 :); have q78 := (Transfer.Prog.rep_read _ _ _ _ _ (@HDist.measure._proof_1 (Stop k) q39) _ q77 :); have q79 := (@Transfer.Prog.models_push q32.stage ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2)
        (HMeasure (Stop k)) q76 (HDist.measure q39) (fun i => ⟨PUnit.unit, Fin (q14 (q24.run (q32.run i)) + 1)⟩) (fun i => (Cool.Std.flow (q2 (q7.run (q12.run (q24.run (q32.run i))))) (q16 (q24.run (q32.run i))) (q25
        (q32.run i))).toFMeasure) q38 q78 :); have q80 := (@Transfer.Prog.models_push q32.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset (Stop k)) q76 (HMeasure.supp (HDist.measure q39)) (fun i => ⟨PUnit.unit, Fin (q14
        (q24.run (q32.run i)) + 1)⟩) (fun i => FMeasure.supp (Cool.Std.flow (q2 (q7.run (q12.run (q24.run (q32.run i))))) (q16 (q24.run (q32.run i))) (q25 (q32.run i))).toFMeasure) q38 (Transfer.Prog.rep_read _ _ _ _ _ q40 _ q79) :);
        have q81 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) (Stop k) _ j _ q33 q80 q34 :); have q82 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2)
        (HFin q21) _ j _ q33 q36 q34 :); have q84 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q21 j) _ q83 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval j) _ (fun i => (q33 i).val)
        (@Transfer.Prog.models_empty q32.stage) q84 :); have q86 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q21 i) _ (@Transfer.Prog.models_push _ _ _ _ _ i _ _ q36 (Rep.reidx q26 q32)) :); have q87 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q25 (q32.run i)).val) q85 q86 :); have q88 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q87 :); have q92 := (fun (q89 : ShelfModel.Sample) => let q90 := (q24.run
        (q32.run q89) :); (@q0 _ (q8 (q12.run q90)) (q13 q90) (q14 q90) (q16 q90) (q25 (q32.run q89)) (q33 q89) :) :); have q93 := (Transfer.finish _ _ (Transfer.tr_arrow _ _ _ _ q82 q88) q92 :); (Transfer.doneBase q32.stage _ q93 :) :);
        (Transfer.discharge _ _ (Stop k) _ _ q31 q94 :) :); (Transfer.discharge _ _ (Stop k) _ _ q23 q95 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12.stage Type ℕ) q96 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q12.stage Type ℕ) q98 :) :); (Transfer.dischargeProof _ _ _ u _ q11 q100 :) :); (Transfer.dischargeProof _ _ _ l _ q6 q101 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q102 :)
      exact Transfer.doneClose _ _ q104); clear k cool_support p l u n i j; intro p l u k n i j)
  rw [FMeasure.mem_supp_iff]
  intro h; exact not_lt.mp fun e => h (Cool.Std.no_weight p l u n i j e)

variable [Testable (Stop k)]

theorem cool_zero (p) (i : Stop k) (f : Stop k → G.R) (hf : Legal f) :
    rexpect (cool p 0 i) f = f i := by
  rw [show cool p 0 i = HDist.dirac i by (suffices q0 : ∀ {k : ℕ} (p : ℝ) (i : Fin (k + 1)), Cool.Std.flow p 0 i = FProb.dirac i from (by
                                             set_option backward.isDefEq.respectTransparency false in
                                             let q9 := k + 1
                                             have q43 := fun (q15 : ShelfModel.Stage) => have q41 := (fun (q16 : ShelfModel.Sample → ℝ) (q17 : Rep q15 p q16) => have q39 := (fun (q18 : ShelfModel.Sample → ℕ) (q19 : @Rep q15 (fixed ℕ)
                                               (fun i => ℕ) 0 q18) => have q37 := (fun (q20 : ShelfModel.Sample → ℕ) (q21 : Rep q15 k q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ (fun i => q20 i + 1)
                                               (@Transfer.Prog.models_empty q15) (@Transfer.Prog.rep_read q15 _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat k 1) _ (@Transfer.Prog.models_push q15 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q15
                                               (PUnit.{1}) _ _ _ k _ q20 (@Transfer.Prog.models_empty q15) q21) (@Transfer.tr_std q15 ℕ _))) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q22 :); have q36 := (fun
                                               (q24 : Reidx q15) (q25 : (i : ShelfModel.Sample) → Fin (q20 (q24.run i) + 1)) (q26 : Rep q24.stage i q25) => have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q20
                                               (q24.run i)) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx q21 q24) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ p _ (fun i => q16 (q24.run i)) q27
                                               (Rep.reidx q17 q24) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => q18 (q24.run i)) q28 (Rep.reidx q19 q24) :); have q30 := (Transfer.Prog.models_push _
                                               (fun ρ => Fin (ρ.1.1.2 + 1)) (Stop k) _ i _ q25 q29 q26 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ (fun i => q20 (q24.run i) + 1)
                                               (@Transfer.Prog.models_empty q24.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat k 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q27
                                               (@Transfer.tr_std _ ℕ _))) :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
                                               (Stop k) _ (fun i => Fin (q20 (q24.run i) + 1)) (@Transfer.Prog.models_empty q24.stage) q32 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => FProb ρ.2) _ _ q33 :);
                                               have q35 := (@Transfer.Prog.fits q24.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℝ) × ℕ) × Fin (ρ.1.1.2 + 1)) (fun ρ => FProb (Fin (ρ.1.1.1.2 + 1))) (fun ρ => Cool.Std.flow ρ.1.1.2 ρ.1.2 ρ.2)
                                               (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℝ) × ℕ) (fun ρ => Fin (ρ.1.1.2 + 1)) (Stop k) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℝ) (fun ρ => ℕ) (fixed ℕ)
                                               (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty k) p) 0) i) (HDist (Stop k)) (fun i =>
                                               ⟨⟨⟨⟨PUnit.unit, q20 (q24.run i)⟩, q16 (q24.run i)⟩, q18 (q24.run i)⟩, q25 i⟩) q30 q34 :); (Transfer.doneBase q24.stage _ q35 :) :); (Transfer.discharge _ _ (Stop k) _ _ q23 q36 :) :);
                                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15 Type ℕ) q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15 Type ℕ) q39 :) :);
                                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15 Type ℝ) q41 :)
                                             have q64 := fun (q1 : ShelfModel.Stage) => have q62 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 k q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q2
                                               (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q6 (@Transfer.tr_std q1 ℕ 1) :);
                                               have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat k 1) _ q7 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ (fun i => q2 i + 1)
                                               (@Transfer.Prog.models_empty q1) q8 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q10 :); have q60 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 p q4) =>
                                               have q59 := (fun (q12 : Reidx q1) (q13 : (i : ShelfModel.Sample) → Fin (q2 (q12.run i) + 1)) (q14 : Rep q12.stage i q13) => have q44 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _
                                               (fun i => q2 (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q3 q12) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ p _ (fun i => q4 (q12.run i)) q44
                                               (Rep.reidx q5 q12) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) q45 (@Transfer.tr_std q12.stage ℕ 0) :); have q47 := (Transfer.Prog.models_push _
                                               (fun ρ => Fin (ρ.1.1.2 + 1)) (Stop k) _ i _ q13 q46 q14 :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q43) _ q47 :); have q49 := (Transfer.Prog.models_push _
                                               (fun ρ => ℕ) (fixed ℕ) _ q9 _ (fun i => q2 (q12.run i) + 1) (@Transfer.Prog.models_empty q12.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat k 1) _
                                               (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q44 (@Transfer.tr_std _ ℕ _))) :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q49 :); have q51 := (Transfer.Prog.models_push _
                                               (fun ρ => Type) (GermKit.U.standard Type) _ (Stop k) _ (fun i => Fin (q2 (q12.run i) + 1)) (@Transfer.Prog.models_empty q12.stage) q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ =>
                                               ρ.2) (Stop k) _ i _ q13 q51 q14 :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (@HDist.dirac._proof_1 (Stop k) i) _ q52 :); have q54 := (Transfer.tr_eq _ _ (cool p 0 i)
                                               (HDist.dirac i) _ _ q48 q53 :); have q57 := (fun (q55 : ShelfModel.Sample) => @q0 (q2 (q12.run q55)) (q4 (q12.run q55)) (q13 q55) :); (Transfer.doneBase q12.stage _
                                               (Transfer.finish _ _ q54 q57) :) :); (Transfer.discharge _ _ (Stop k) _ _ q11 q59 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q60 :) :);
                                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q62 :)
                                             exact Transfer.doneClose _ _ q64); rename_i qc0; clear k qc0 cool_zero p i f hf; intro k p i); rw [Cool.Std.flow]]
  exact rexpect_dirac i hf

theorem cool_add (p) (m n) (i : Stop k) (f : Stop k → G.R) (hf : Legal f) :
    rexpect (cool p (m+n) i) f =
    rexpect (cool p m i) fun j => rexpect (cool p n j) f := by
  rw [←rexpect_bind _ (by exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℝ) × ℕ) × Fin (ρ.1.1.2 + 1)) (fun ρ => FProb (Fin (ρ.1.1.1.2 + 1))) (fun ρ => Cool.Std.flow ρ.1.1.2 ρ.1.2 ρ.2)
                            (Transfer.Prog.plot_push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℝ) × ℕ) (fun ρ => Fin (ρ.1.1.2 + 1)) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℝ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
    ((_ : PUnit.{1}) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty k) p) n) J) ‹Plot x›)) hf]
  congr 1; (suffices q0 : ∀ {k : ℕ} (p : ℝ) (m n : ℕ) (i : Fin (k + 1)), Cool.Std.flow p (m + n) i = FProb.bind (Cool.Std.flow p m i) fun x => Cool.Std.flow p n x from (by
               set_option backward.isDefEq.respectTransparency false in
               let q13 := k + 1
               let q39 := Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty k) p
               let q40 := HDist (Stop k)
               have q49 := fun (q19 : ShelfModel.Stage) => have q47 := (fun (q20 : ShelfModel.Sample → ℝ) (q21 : Rep q19 p q20) => have q45 := (fun (q22 : ShelfModel.Sample → ℕ) (q23 : Rep q19 (m + n) q22) => have q43 := (fun
                 (q24 : ShelfModel.Sample → ℕ) (q25 : Rep q19 k q24) => have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ (fun i => q24 i + 1) (@Transfer.Prog.models_empty q19) (@Transfer.Prog.rep_read q19 _ _ _ _ _
                 (@instAddHy._proof_1 ℕ instAddNat k 1) _ (@Transfer.Prog.models_push q19 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q19 (PUnit.{1}) _ _ _ k _ q24 (@Transfer.Prog.models_empty q19) q25) (@Transfer.tr_std q19 ℕ _))) :);
                 have q27 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q26 :); have q42 := (fun (q28 : Reidx q19) (q29 : (i : ShelfModel.Sample) → Fin (q24 (q28.run i) + 1)) (q30 : Rep q28.stage i q29) =>
                 have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q24 (q28.run i)) (@Transfer.Prog.models_empty q28.stage) (Rep.reidx q25 q28) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                 (fixed ℝ) _ p _ (fun i => q20 (q28.run i)) q31 (Rep.reidx q21 q28) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (m + n) _ (fun i => q22 (q28.run i)) q32 (Rep.reidx q23 q28) :);
                 have q34 := (Transfer.Prog.models_push _ (fun ρ => Fin (ρ.1.1.2 + 1)) (Stop k) _ i _ q29 q33 q30 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ (fun i => q24 (q28.run i) + 1)
                 (@Transfer.Prog.models_empty q28.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat k 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q31 (@Transfer.tr_std _ ℕ _))) :);
                 have q36 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Stop k) _ (fun i => Fin (q24 (q28.run i) + 1))
                 (@Transfer.Prog.models_empty q28.stage) q36 :); have q38 := (Transfer.Prog.rep_readType _ (fun ρ => FProb ρ.2) _ _ q37 :); have q41 := (@Transfer.Prog.fits q28.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℝ) × ℕ) × Fin
                 (ρ.1.1.2 + 1)) (fun ρ => FProb (Fin (ρ.1.1.1.2 + 1))) (fun ρ => Cool.Std.flow ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℝ) × ℕ) (fun ρ => Fin (ρ.1.1.2 + 1)) (Stop k) (Transfer.Prog.push
                 ((_ : (_ : PUnit.{1}) × ℕ) × ℝ) (fun ρ => ℕ) (fixed ℕ) q39 (m + n)) i) q40 (fun i => ⟨⟨⟨⟨PUnit.unit, q24 (q28.run i)⟩, q20 (q28.run i)⟩, q22 (q28.run i)⟩, q29 i⟩) q34 q38 :); (Transfer.doneBase q28.stage _ q41 :) :);
                 (Transfer.discharge _ _ (Stop k) _ _ q27 q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19 Type ℕ) q43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19 Type ℕ) q45 :) :);
                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19 Type ℝ) q47 :)
               have q58 := @HDist.bind._proof_1 (Stop k) (Stop k) (cool p m i) (cool p n)
               have q91 := fun (q63 : ShelfModel.Stage) => have q89 := (fun (q64 : ShelfModel.Sample → ℝ) (q65 : Rep q63 p q64) => have q87 := (fun (q66 : ShelfModel.Sample → ℕ) (q67 : Rep q63 m q66) => have q85 := (fun
                 (q68 : ShelfModel.Sample → ℕ) (q69 : Rep q63 k q68) => have q70 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ (fun i => q68 i + 1) (@Transfer.Prog.models_empty q63) (@Transfer.Prog.rep_read q63 _ _ _ _ _
                 (@instAddHy._proof_1 ℕ instAddNat k 1) _ (@Transfer.Prog.models_push q63 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q63 (PUnit.{1}) _ _ _ k _ q68 (@Transfer.Prog.models_empty q63) q69) (@Transfer.tr_std q63 ℕ _))) :);
                 have q71 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q70 :); have q84 := (fun (q72 : Reidx q63) (q73 : (i : ShelfModel.Sample) → Fin (q68 (q72.run i) + 1)) (q74 : Rep q72.stage i q73) =>
                 have q75 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q68 (q72.run i)) (@Transfer.Prog.models_empty q72.stage) (Rep.reidx q69 q72) :); have q76 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                 (fixed ℝ) _ p _ (fun i => q64 (q72.run i)) q75 (Rep.reidx q65 q72) :); have q77 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q66 (q72.run i)) q76 (Rep.reidx q67 q72) :);
                 have q78 := (Transfer.Prog.models_push _ (fun ρ => Fin (ρ.1.1.2 + 1)) (Stop k) _ i _ q73 q77 q74 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ (fun i => q68 (q72.run i) + 1)
                 (@Transfer.Prog.models_empty q72.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat k 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q75 (@Transfer.tr_std _ ℕ _))) :);
                 have q80 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q79 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Stop k) _ (fun i => Fin (q68 (q72.run i) + 1))
                 (@Transfer.Prog.models_empty q72.stage) q80 :); have q82 := (Transfer.Prog.rep_readType _ (fun ρ => FProb ρ.2) _ _ q81 :); have q83 := (@Transfer.Prog.fits q72.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℝ) × ℕ) × Fin
                 (ρ.1.1.2 + 1)) (fun ρ => FProb (Fin (ρ.1.1.1.2 + 1))) (fun ρ => Cool.Std.flow ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℝ) × ℕ) (fun ρ => Fin (ρ.1.1.2 + 1)) (Stop k) (Transfer.Prog.push
                 ((_ : (_ : PUnit.{1}) × ℕ) × ℝ) (fun ρ => ℕ) (fixed ℕ) q39 m) i) q40 (fun i => ⟨⟨⟨⟨PUnit.unit, q68 (q72.run i)⟩, q64 (q72.run i)⟩, q66 (q72.run i)⟩, q73 i⟩) q78 q82 :); (Transfer.doneBase q72.stage _ q83 :) :);
                 (Transfer.discharge _ _ (Stop k) _ _ q71 q84 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q63 Type ℕ) q85 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q63 Type ℕ) q87 :) :);
                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q63 Type ℝ) q89 :)
               have q151 := fun (q1 : ShelfModel.Stage) => have q149 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 k q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                 have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q10 (@Transfer.tr_std q1 ℕ 1) :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat k 1) _ q11 :);
                 have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ (fun i => q2 i + 1) (@Transfer.Prog.models_empty q1) q12 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q14 :); have q147 := (fun
                 (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 p q4) => have q145 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 m q6) => have q143 := (fun (q8 : ShelfModel.Sample → ℕ) (q9 : Rep q1 n q8) => have q142 := (fun (q16 : Reidx q1)
                 (q17 : (i : ShelfModel.Sample) → Fin (q2 (q16.run i) + 1)) (q18 : Rep q16.stage i q17) => have q50 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q2 (q16.run i))
                 (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q3 q16) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ p _ (fun i => q4 (q16.run i)) q50 (Rep.reidx q5 q16) :);
                 have q52 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q6 (q16.run i)) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q7 q16) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                 (fixed ℕ) _ n _ (fun i => q8 (q16.run i)) q52 (Rep.reidx q9 q16) :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat m n) _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                 (fixed ℕ) _ (m + n) _ (fun i => q6 (q16.run i) + q8 (q16.run i)) q51 q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Fin (ρ.1.1.2 + 1)) (Stop k) _ i _ q17 q55 q18 :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _
                 (Transfer.doneClose _ _ q49) _ q56 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ (fun i => q2 (q16.run i) + 1) (@Transfer.Prog.models_empty q16.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _
                 (@instAddHy._proof_1 ℕ instAddNat k 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q50 (@Transfer.tr_std _ ℕ _))) :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q59 :);
                 have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Stop k) _ (fun i => Fin (q2 (q16.run i) + 1)) (@Transfer.Prog.models_empty q16.stage) q60 :); have q62 := (Transfer.Prog.models_push _
                 (fun ρ => Type) (GermKit.U.standard Type) _ (Stop k) _ (fun i => Fin (q2 (q16.run i) + 1)) q61 q60 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q6 (q16.run i)) q51
                 (Rep.reidx q7 q16) :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Fin (ρ.1.1.2 + 1)) (Stop k) _ i _ q17 q92 q18 :); have q94 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q91) _ q93 :);
                 have q95 := (@Transfer.Prog.models_push q16.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => FProb ρ.1.2) q40 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Stop k)) (Stop k)) (cool p m i) (fun i => ⟨⟨PUnit.unit, Fin (q2 (q16.run i) + 1)⟩, Fin (q2 (q16.run i) + 1)⟩) (fun i =>
                 Cool.Std.flow (q4 (q16.run i)) (q6 (q16.run i)) (q17 i)) q62 q94 :); have q134 := (fun (q96 : Obj.El (Stop k)) (q97 : Reidx q16.stage) (q98 : (i : ShelfModel.Sample) → Fin (q2 (q16.run (q97.run i)) + 1))
                 (q99 : Rep q97.stage q96 q98) => have q128 := (fun (q100 : ShelfModel.Stage) => have q126 := (fun (q101 : ShelfModel.Sample → ℝ) (q102 : Rep q100 p q101) => have q124 := (fun (q103 : ShelfModel.Sample → ℕ)
                 (q104 : Rep q100 n q103) => have q122 := (fun (q105 : ShelfModel.Sample → ℕ) (q106 : Rep q100 k q105) => have q107 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ (fun i => q105 i + 1)
                 (@Transfer.Prog.models_empty q100) (@Transfer.Prog.rep_read q100 _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat k 1) _ (@Transfer.Prog.models_push q100 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q100 (PUnit.{1}) _ _ _ k _ q105
                 (@Transfer.Prog.models_empty q100) q106) (@Transfer.tr_std q100 ℕ _))) :); have q108 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q107 :); have q121 := (fun (q109 : Reidx q100)
                 (q110 : (i : ShelfModel.Sample) → Fin (q105 (q109.run i) + 1)) (q111 : Rep q109.stage q96 q110) => have q112 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q105 (q109.run i))
                 (@Transfer.Prog.models_empty q109.stage) (Rep.reidx q106 q109) :); have q113 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ p _ (fun i => q101 (q109.run i)) q112 (Rep.reidx q102 q109) :);
                 have q114 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q103 (q109.run i)) q113 (Rep.reidx q104 q109) :); have q115 := (Transfer.Prog.models_push _ (fun ρ => Fin (ρ.1.1.2 + 1))
                 (Stop k) _ q96 _ q110 q114 q111 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ (fun i => q105 (q109.run i) + 1) (@Transfer.Prog.models_empty q109.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _
                 (@instAddHy._proof_1 ℕ instAddNat k 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q112 (@Transfer.tr_std _ ℕ _))) :); have q117 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q116 :);
                 have q118 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Stop k) _ (fun i => Fin (q105 (q109.run i) + 1)) (@Transfer.Prog.models_empty q109.stage) q117 :);
                 have q119 := (Transfer.Prog.rep_readType _ (fun ρ => FProb ρ.2) _ _ q118 :); have q120 := (@Transfer.Prog.fits q109.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℝ) × ℕ) × Fin (ρ.1.1.2 + 1)) (fun ρ => FProb (Fin
                 (ρ.1.1.1.2 + 1))) (fun ρ => Cool.Std.flow ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℝ) × ℕ) (fun ρ => Fin (ρ.1.1.2 + 1)) (Stop k) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℝ) (fun ρ =>
                 ℕ) (fixed ℕ) q39 n) q96) q40 (fun i => ⟨⟨⟨⟨PUnit.unit, q105 (q109.run i)⟩, q101 (q109.run i)⟩, q103 (q109.run i)⟩, q110 i⟩) q115 q119 :); (Transfer.doneBase q109.stage _ q120 :) :); (Transfer.discharge _ _
                 (Stop k) _ _ q108 q121 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q100 Type ℕ) q122 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q100 Type ℕ) q124 :) :); (Transfer.dischargeFixed _ _ _ _ _
                 (@Transfer.tr_std q100 Type ℝ) q126 :) :); have q129 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q2 (q16.run (q97.run i))) (@Transfer.Prog.models_empty q97.stage) (Rep.reidx
                 (Rep.reidx q3 q16) q97) :); have q130 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ p _ (fun i => q4 (q16.run (q97.run i))) q129 (Rep.reidx (Rep.reidx q5 q16) q97) :); have q131 := (Transfer.Prog.models_push _
                 (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q8 (q16.run (q97.run i))) q130 (Rep.reidx (Rep.reidx q9 q16) q97) :); have q132 := (Transfer.Prog.models_push _ (fun ρ => Fin (ρ.1.1.2 + 1)) (Stop k) _ q96 _ q98 q131 q99 :);
                 (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q128) _ q132 :) :); have q135 := (opack_rep (Stop k) q40 (cool p n) _ _ (fun i x => Cool.Std.flow (q4 (q16.run i)) (q8 (q16.run i)) x) q60
                 (@Transfer.Prog.rep_readType _ _ _ _ _ q61) q134 :); have q136 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → FProb ρ.1.2) (Arr (Stop k) q40) _ (opack (cool p n)) _ (fun i x => Cool.Std.flow (q4 (q16.run i)) (q8
                 (q16.run i)) x) q95 q135 :); have q137 := (Transfer.tr_eq _ _ (cool p (m + n) i) (HDist.bind (cool p m i) (cool p n)) _ _ q57 (Transfer.Prog.rep_read _ _ _ _ _ q58 _ q136) :); have q140 := (fun (q138 : ShelfModel.Sample) =>
                 @q0 (q2 (q16.run q138)) (q4 (q16.run q138)) (q6 (q16.run q138)) (q8 (q16.run q138)) (q17 q138) :); (Transfer.doneBase q16.stage _ (Transfer.finish _ _ q137 q140) :) :); (Transfer.discharge _ _ (Stop k) _ _ q15 q142 :) :);
                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q143 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q145 :) :); (Transfer.dischargeFixed _ _ _ _ _
                 (@Transfer.tr_std q1 Type ℝ) q147 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q149 :)
               exact Transfer.doneClose _ _ q151); rename_i qc0; clear k qc0 cool_add p m n i f hf; intro k p m n i)
  exact Cool.Std.semigroup ..

set_option maxHeartbeats 4000000 in
theorem cool_one {p} (l : 0 ≤ p) (u : p ≤ 1) (i : Stop k) (f : Stop k → G.R)
    (hf : Legal f) :
    rexpect (cool p 1 i) f = (1-G.res p) * f i + G.res p * f (prev i) := by
  obtain ⟨a,ha⟩ := hf.approxRes
  have t := reval_approx (HDist.measure (cool p 1 i)) (by exact fun I => legal_ieval_const a I) ha
  have e : hexpect (cool p 1 i) (fun j => a j) =
      (1-p) * a i + p * a (prev i) := by
    (suffices q0 : ∀ {p : ℝ}, 0 ≤ p → p ≤ 1 → ∀ {k : ℕ} (i : Fin (k + 1)) (a : Fin (k + 1) → ℝ), ((Cool.Std.flow p 1 i).eval fun j => a j) = (1 - p) * a i + p * a (Cool.Std.prev i) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := fixed ℝ
        let q20 := k + 1
        let q37 := cool p 1 i
        let q38 := HDist.measure q37
        let q39 := HFinset.pred (HMeasure.supp q38)
        let q40 := opackOn q39 fun j => ieval a j
        have q73 := fun (q45 : ShelfModel.Stage) => have q71 := (fun (q46 : ShelfModel.Sample → ℝ) (q47 : Rep q45 p q46) => have q69 := (fun (q48 : ShelfModel.Sample → ℕ) (q49 : @Rep q45 (fixed ℕ) (fun i => ℕ) 1 q48) => have q67 := (fun
          (q50 : ShelfModel.Sample → ℕ) (q51 : Rep q45 k q50) => have q52 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q20 _ (fun i => q50 i + 1) (@Transfer.Prog.models_empty q45) (@Transfer.Prog.rep_read q45 _ _ _ _ _
          (@instAddHy._proof_1 ℕ instAddNat k 1) _ (@Transfer.Prog.models_push q45 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q45 (PUnit.{1}) _ _ _ k _ q50 (@Transfer.Prog.models_empty q45) q51) (@Transfer.tr_std q45 ℕ _))) :);
          have q53 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q52 :); have q66 := (fun (q54 : Reidx q45) (q55 : (i : ShelfModel.Sample) → Fin (q50 (q54.run i) + 1)) (q56 : Rep q54.stage i q55) =>
          have q57 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q50 (q54.run i)) (@Transfer.Prog.models_empty q54.stage) (Rep.reidx q51 q54) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ p _
          (fun i => q46 (q54.run i)) q57 (Rep.reidx q47 q54) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => q48 (q54.run i)) q58 (Rep.reidx q49 q54) :); have q60 := (Transfer.Prog.models_push _ (fun ρ =>
          Fin (ρ.1.1.2 + 1)) (Stop k) _ i _ q55 q59 q56 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q20 _ (fun i => q50 (q54.run i) + 1) (@Transfer.Prog.models_empty q54.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _
          (@instAddHy._proof_1 ℕ instAddNat k 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q57 (@Transfer.tr_std _ ℕ _))) :); have q62 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q61 :);
          have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Stop k) _ (fun i => Fin (q50 (q54.run i) + 1)) (@Transfer.Prog.models_empty q54.stage) q62 :); have q64 := (Transfer.Prog.rep_readType _
          (fun ρ => FProb ρ.2) _ _ q63 :); have q65 := (@Transfer.Prog.fits q54.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℝ) × ℕ) × Fin (ρ.1.1.2 + 1)) (fun ρ => FProb (Fin (ρ.1.1.1.2 + 1))) (fun ρ => Cool.Std.flow ρ.1.1.2 ρ.1.2 ρ.2)
          (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℝ) × ℕ) (fun ρ => Fin (ρ.1.1.2 + 1)) (Stop k) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℝ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ =>
          ℝ) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty k) p) 1) i) (HDist (Stop k)) (fun i => ⟨⟨⟨⟨PUnit.unit, q50 (q54.run i)⟩, q46 (q54.run i)⟩, q48 (q54.run i)⟩, q55 i⟩) q60 q64 :);
          (Transfer.doneBase q54.stage _ q65 :) :); (Transfer.discharge _ _ (Stop k) _ _ q53 q66 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q45 Type ℕ) q67 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q45 Type ℕ) q69 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q45 Type ℝ) q71 :)
        let q99 := 1 - p
        let q100 := ieval a (prev i)
        have q101 := @instAddHy._proof_1 ℝ Real.instAdd (q99 * ieval a i) (p * q100)
        have q102 := @instMulHy._proof_1 ℝ Real.instMul q99 (ieval a i)
        have q124 := fun (q108 : ShelfModel.Stage) => have q122 := (fun (q109 : ShelfModel.Sample → ℕ) (q110 : Rep q108 k q109) => have q111 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q20 _ (fun i => q109 i + 1)
          (@Transfer.Prog.models_empty q108) (@Transfer.Prog.rep_read q108 _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat k 1) _ (@Transfer.Prog.models_push q108 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q108 (PUnit.{1}) _ _ _ k _ q109
          (@Transfer.Prog.models_empty q108) q110) (@Transfer.tr_std q108 ℕ _))) :); have q112 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q111 :); have q121 := (fun (q113 : Reidx q108) (q114 : (i : ShelfModel.Sample) → Fin
          (q109 (q113.run i) + 1)) (q115 : Rep q113.stage i q114) => have q116 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q109 (q113.run i)) (@Transfer.Prog.models_empty q113.stage) (Rep.reidx q110 q113) :);
          have q117 := (Transfer.Prog.models_push _ (fun ρ => Fin (ρ.2 + 1)) (Stop k) _ i _ q114 q116 q115 :); have q118 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q20 _ (fun i => q109 (q113.run i) + 1)
          (@Transfer.Prog.models_empty q113.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat k 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q116 (@Transfer.tr_std _ ℕ _))) :);
          have q119 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q118 :); have q120 := (@Transfer.Prog.fits q113.stage ((ρ : (_ : PUnit.{1}) × ℕ) × Fin (ρ.2 + 1)) (fun ρ => Fin (ρ.1.2 + 1)) (fun ρ => Cool.Std.prev ρ.2)
          (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin (ρ.2 + 1)) (Stop k) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty k) i) (Stop k) (fun i => ⟨⟨PUnit.unit, q109 (q113.run i)⟩, q114 i⟩) q117 q119 :);
          (Transfer.doneBase q113.stage _ q120 :) :); (Transfer.discharge _ _ (Stop k) _ _ q112 q121 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q108 Type ℕ) q122 :)
        have q148 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q146 := (fun (q2 : ShelfModel.Sample → ℝ)
          (q3 : Rep q1 p q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ p _ q2 q5 q3 :); have q7 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q6 :); have q145 := (fun (q8 : Reidx q1)
          (q9 : ∀ (i : ShelfModel.Sample), 0 ≤ q2 (q8.run i)) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ p _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :);
          have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 1 _ (fun i => 1) q10 (@Transfer.tr_std q8.stage ℝ 1) :); have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q11 :); have q144 := (fun
          (q13 : Reidx q8.stage) (q14 : ∀ (i : ShelfModel.Sample), q2 (q8.run (q13.run i)) ≤ 1) => have q142 := (fun (q15 : ShelfModel.Sample → ℕ) (q16 : Rep q13.stage k q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ k _ q15 (@Transfer.Prog.models_empty q13.stage) q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q17 (@Transfer.tr_std q13.stage ℕ 1) :);
          have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat k 1) _ q18 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q20 _ (fun i => q15 i + 1)
          (@Transfer.Prog.models_empty q13.stage) q19 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q21 :); have q141 := (fun (q23 : Reidx q13.stage) (q24 : (i : ShelfModel.Sample) → Fin (q15 (q23.run i) + 1))
          (q25 : Rep q23.stage i q24) => have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q15 (q23.run i)) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx q16 q23) :);
          have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q26 (@Transfer.tr_std q23.stage ℕ 1) :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat k 1) _ q27 :);
          have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q20 _ (fun i => q15 (q23.run i) + 1) (@Transfer.Prog.models_empty q23.stage) q28 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q29 :);
          have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Stop k) _ (fun i => Fin (q15 (q23.run i) + 1)) (@Transfer.Prog.models_empty q23.stage) q30 :); have q32 := (Transfer.Prog.models_push _
          (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => ℝ) q31 (@Transfer.tr_std q23.stage Type ℝ) :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q32 :); have q139 := (fun (q34 : Reidx q23.stage)
          (q35 : (i : ShelfModel.Sample) → Fin (q15 (q23.run (q34.run i)) + 1) → ℝ) (q36 : Rep q34.stage a q35) => have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat k 1) _
          (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ k _ _ (@Transfer.Prog.models_empty q34.stage) (@Rep.reidx _ _ _ k _ (Rep.reidx q16 q23) q34)) (@Transfer.tr_std _ ℕ _)) :);
          have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q20 _ (fun i => q15 (q23.run (q34.run i)) + 1) (@Transfer.Prog.models_empty q34.stage) q41 :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Fin ρ.2) _ _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Stop k) _ (fun i => Fin (q15 (q23.run (q34.run i)) + 1)) (@Transfer.Prog.models_empty q34.stage) q43 :);
          have q74 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q15 (q23.run (q34.run i))) (@Transfer.Prog.models_empty q34.stage) (Rep.reidx (Rep.reidx q16 q23) q34) :); have q75 := (Rep.reidx (Rep.reidx
          (Rep.reidx (Rep.reidx q3 q8) q13) q23) q34 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ p _ (fun i => q2 (q8.run (q13.run (q23.run (q34.run i))))) q74 q75 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ 1 _ (fun i => 1) q76 (@Transfer.tr_std q34.stage ℕ 1) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Fin (ρ.1.1.2 + 1)) (Stop k) _ i _ (fun i => q24 (q34.run i)) q77 (Rep.reidx q25 q34) :);
          have q79 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q73) _ q78 :); have q80 := (@Transfer.Prog.models_push q34.stage ((_ : PUnit.{1}) × Type) (fun ρ => FProb ρ.2) (HDist (Stop k))
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Stop k)) q37 (fun i => ⟨PUnit.unit, Fin (q15 (q23.run (q34.run i)) + 1)⟩) (fun i => Cool.Std.flow (q2 (q8.run (q13.run (q23.run
          (q34.run i))))) 1 (q24 (q34.run i))) q44 q79 :); have q81 := (Transfer.Prog.rep_read _ _ _ _ _ (@HDist.measure._proof_1 (Stop k) q37) _ q80 :); have q82 := (@Transfer.Prog.models_push q34.stage ((_ : PUnit.{1}) × Type) (fun ρ =>
          FMeasure ρ.2) (HMeasure (Stop k)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Stop k)) q38 (fun i => ⟨PUnit.unit, Fin (q15 (q23.run (q34.run i)) + 1)⟩) (fun i => (Cool.Std.flow (q2
          (q8.run (q13.run (q23.run (q34.run i))))) 1 (q24 (q34.run i))).toFMeasure) q44 q81 :); have q95 := (fun (q83 : Obj.El (Stop k)) (q84 : Reidx q34.stage) (q85 : (i : ShelfModel.Sample) → Fin (q15 (q23.run (q34.run
          (q84.run i))) + 1)) (q86 : Rep q84.stage q83 q85) => have q87 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat k 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ _ _ k _ _ (@Transfer.Prog.models_empty q84.stage) (@Rep.reidx _ _ _ k _ (Rep.reidx (Rep.reidx q16 q23) q34) q84)) (@Transfer.tr_std _ ℕ _)) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q20 _
          (fun i => q15 (q23.run (q34.run (q84.run i))) + 1) (@Transfer.Prog.models_empty q84.stage) q87 :); have q89 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q88 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ (Stop k) _ (fun i => Fin (q15 (q23.run (q34.run (q84.run i))) + 1)) (@Transfer.Prog.models_empty q84.stage) q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ q4 _ (fun i => ℝ) q90 (@Transfer.tr_std q84.stage Type ℝ) :); have q92 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr (Stop k) q4) _ a _ (fun i => q35 (q84.run i)) q91
          (@Rep.reidx _ _ _ a q35 q36 q84) :); have q93 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Stop k) _ q83 _ q85 q92 q86 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (Stop k) q4 a q83) _ q93 :) :);
          have q96 := (opackOn_rep (Stop k) _ (fun j => ieval a j) _ _ _ q43 (@Transfer.tr_std q34.stage Type ℝ) q95 q39 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr (Stop k) q4) _ q40 _ (fun i j =>
          q35 i j) q82 q96 :); have q98 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.eval._proof_1 (Stop k) q38 q40) _ q97 :); have q103 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℝ Real.instSub 1 p) _
          (@Transfer.Prog.models_push _ _ _ q4 _ p _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q34.stage) (@Transfer.tr_std _ ℝ _)) q75) :); have q104 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q4 _ q99 _ (fun i => 1 - q2 (q8.run (q13.run (q23.run (q34.run i))))) (@Transfer.Prog.models_empty q34.stage) q103 :); have q105 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (Stop k) q4 a i) _
          (@Transfer.Prog.models_push _ _ _ _ _ i _ _ (@Transfer.Prog.models_push _ _ _ _ _ a _ q35 (@Transfer.Prog.models_push _ _ _ _ _ q4 _ _ q44 (@Transfer.tr_std q34.stage Type ℝ)) q36) (Rep.reidx q25 q34)) :);
          have q106 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (ieval a i) _ (fun i => q35 i (q24 (q34.run i))) q104 q105 :); have q107 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (q99 * ieval a i) _ (fun i => (1 - q2 (q8.run
          (q13.run (q23.run (q34.run i))))) * q35 i (q24 (q34.run i))) (@Transfer.Prog.models_empty q34.stage) (Transfer.Prog.rep_read _ _ _ _ _ q102 _ q106) :); have q125 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q124) _
          (@Transfer.Prog.models_push _ _ _ _ _ i _ _ q74 (Rep.reidx q25 q34)) :); have q126 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => ℝ) q44 (@Transfer.tr_std q34.stage Type ℝ) :);
          have q127 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr (Stop k) q4) _ a _ q35 q126 q36 :); have q128 := (@Transfer.Prog.models_push q34.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ =>
          ρ.1.1.2) (Stop k) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (Stop k) q4) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Stop k)) q4) a) (prev i) (fun i => ⟨⟨⟨PUnit.unit, Fin (q15 (q23.run (q34.run i)) + 1)⟩, ℝ⟩, q35 i⟩) (fun i => Cool.Std.prev (q24
          (q34.run i))) q127 q125 :); have q129 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (Stop k) q4 a (prev i)) _ q128 :); have q130 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ p _ (fun i => q2 (q8.run (q13.run (q23.run
          (q34.run i))))) (@Transfer.Prog.models_empty q34.stage) q75 :); have q131 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q100 _ (fun i => q35 i (Cool.Std.prev (q24 (q34.run i)))) q130 q129 :);
          have q132 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul p q100) _ q131 :); have q133 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (p * q100) _ (fun i => q2 (q8.run (q13.run (q23.run
          (q34.run i)))) * q35 i (Cool.Std.prev (q24 (q34.run i)))) q107 q132 :); have q134 := (Transfer.tr_eq _ _ (hexpect q37 fun j => ieval a j) _ _ _ q98 (Transfer.Prog.rep_read _ _ _ _ _ q101 _ q133) :); have q137 := (fun
          (q135 : ShelfModel.Sample) => @q0 _ (q9 (q13.run (q23.run (q34.run q135)))) (q14 (q23.run (q34.run q135))) (q15 (q23.run (q34.run q135))) (q24 (q34.run q135)) (q35 q135) :); (Transfer.doneBase q34.stage _
          (Transfer.finish _ _ q134 q137) :) :); (Transfer.discharge _ _ (Arr (Stop k) q4) _ _ q33 q139 :) :); (Transfer.discharge _ _ (Stop k) _ _ q22 q141 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q13.stage Type ℕ) q142 :) :); (Transfer.dischargeProof _ _ _ u _ q12 q144 :) :); (Transfer.dischargeProof _ _ _ l _ q7 q145 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q146 :)
        exact Transfer.doneClose _ _ q148); rename_i qc0; clear k qc0 cool_one p l u i f hf a ha t; intro p l u k i a)
    simpa only [Cool.Std.flow,FProb.dirac,FMeasure.eval_dirac] using Cool.Std.step p l u 0 i a
  unfold hexpect at e; rw [e] at t
  unfold rexpect
  have val j : f j = G.res (a j) := by (set_option backward.isDefEq.respectTransparency false in
                                        let q2 := ieval a j
                                        let q3 := Scale.res G q2
                                        have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                        let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                        let q7 := Tropic.Step.one q6
                                        let q8 := q2 - Scale.R.val (f j)
                                        have q9 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q8) (@Iff.refl _) (ha j)
                                        let q11 := Tropic.Step.two q6
                                        let q14 := Scale.R.val q3
                                        let q15 := Tropic.Op.sub q6 (Scale.R.val (f j)) q14
                                        let q16 : (Tropic.Basis q6) := { base := 13, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q2 - q14) (Tropic.fork q6 1 (fun h => q7) fun h => q15)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h =>
                                          q2) fun h => Scale.R.val (f j)) (Tropic.fork q6 5 (fun h => q8) fun h => q14)) }
                                        have q17 := Tropic.spot_intro q6 q16 4 (Scale.R.val (f j)) 13 rfl rfl
                                        have q30 := Tropic.checked q6 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                          (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot
                                          (Nat.pow 13 3)))))) 13 rfl rfl
                                        have q32 := fun (q4 : ¬Tropic.Cmp q6 (Scale.v G) q2 q7) => have q21 := (fun (q12 : Tropic.Cmp q6 q11 q2 (Scale.R.val (f j))) => have q13 := (Tropic.Step.cmp_link _ _ _ _ q12
                                          (Tropic.Step.cmp_z _ _ _ _ q4) :); have q18 := (Tropic.Mag.weak _ _ _ _ _ _ q17 _ _ (Tropic.spot_intro q6 q16 1 q7 13 rfl rfl) (@Scale.R.mod G (f j)) q13 (Tropic.Mag.rootMark q6 (Scale.v G)) :);
                                          have q19 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q16 3 q2 13 rfl rfl) _ _ q17 q12 (Tropic.Step.cmp_z _ _ _ _ q4) (Tropic.Mag.twoMark q6 (Scale.v G)) :);
                                          have q20 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 1 q7 13 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 3 q2 13 rfl rfl) q4 (Tropic.Step.cmp_z _ _ _ _ q9) _
                                          (Tropic.Mag.plus _ _ _ _ q18 _ q19) (@Tropic.checked q6 q16 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q20 :) :); have q26 := (fun (q10 : ¬Tropic.Cmp q6 q11 q2 q8) =>
                                          have q22 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q16 5 q8 13 rfl rfl) q10 :); have q23 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))
                                          (Tropic.Lin.ofSmall _ _ false _ true _ _ q17 q21) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q22 :); have q24 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 _ _ q2 _
                                          (@Tropic.Lin.radd q6 _ q8 _ (@Tropic.spot_intro q6 _ 5 q8 13 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 4 _ 13 rfl rfl) q2 _ (@Tropic.spot_intro q6 _ 3 q2 13 rfl rfl)
                                          (@Tropic.Op.subRow q6 q2 _))) _ q23 :); (Tropic.Lin.finish q6 q16 false q2 true (Tropic.Pack.spot (Nat.pow 13 3)) (@Tropic.spot_intro q6 _ 3 q2 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                          (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) q24 0 (@Tropic.checked q6 q16 _ 13 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q4) :) :); have q27 := (Tropic.Step.cmp_link _ _ _ _
                                          (Classical.byContradiction q26) (Tropic.Step.cmp_z _ _ _ _ q4) :); have q28 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q6 q16 1 q7 13 rfl rfl) _ _
                                          (Tropic.spot_intro q6 q16 3 q2 13 rfl rfl) q4 (Tropic.Step.cmp_z _ _ _ _ q9) :); have q29 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q16 3 q2 13 rfl rfl) _ _
                                          (Tropic.spot_intro q6 q16 5 q8 13 rfl rfl) (Classical.byContradiction q26) (Tropic.Step.cmp_z _ _ _ _ q4) (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q31 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                          (Tropic.spot_intro q6 q16 5 q8 13 rfl rfl) _ _ (Tropic.spot_intro q6 q16 1 q7 13 rfl rfl) q9 q27 _ (Tropic.Mag.plus _ _ _ _ q28 _ q29) q30 :); (Tropic.Mag.finish _ _ q31 :)
                                        have q33 := Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q32)
                                        have q34 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 (q2 - q14)) (@Iff.refl _) q33
                                        have q36 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q16 2 q15 13 rfl rfl) _ _ (Tropic.spot_intro q6 q16 6 q14 13 rfl rfl) _ _ q17 (Tropic.Op.subRow q6 (Scale.R.val (f j)) q14)
                                        have q37 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q16 5 q8 13 rfl rfl) _ _ q17 _ _ (Tropic.spot_intro q6 q16 3 q2 13 rfl rfl) (Tropic.Op.subRow q6 q2 (Scale.R.val (f j)))
                                        have q38 := Tropic.Lin.rzPlus _ _ _ q37 _ (@Tropic.Lin.rzNeg q6 q16 _ (@Tropic.Lin.radd q6 q16 _ _ (@Tropic.spot_intro q6 q16 0 _ 13 rfl rfl) q14 _ (Tropic.spot_intro q6 q16 6 q14 13 rfl rfl) q2 _
                                          (Tropic.spot_intro q6 q16 3 q2 13 rfl rfl) (@Tropic.Op.subRow q6 q2 q14)))
                                        have q39 := Tropic.Lin.ofZero _ _ false q15 _ (Tropic.Lin.rzPlus _ _ _ q36 _ q38)
                                        have q62 := fun (q1 : ¬f j = q3) => have q43 := (fun (q41 : Tropic.Good q6 false false q15) => have q42 := (Iff.mpr (@RTrop.eq G (f j) q3) (@Iff.mpr _ _ (@Tropic.Op.eqSub q6 _ q14) q41) :);
                                          (q1 q42 :) :); have q46 := (fun (q45 : Scale.R.val (f j) = q14) => q1 (Iff.mpr (@RTrop.eq G (f j) q3) q45) :); have q47 := (Iff.mpr (Iff.refl (¬Scale.R.val (f j) = q14)) q46 :);
                                          have q48 := (Tropic.Op.impApp _ _ (@Scale.R.gap G (f j) q3) q47 :); have q50 := (fun (q44 : ¬Tropic.Cmp q6 (Scale.v G) q7 q15) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 (Scale.R.val (f j) - q14))
                                          (@Iff.refl _) q48 (@Iff.mpr _ _ (@Iff.refl _) q44) :); have q51 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q16 1 q7 13 rfl rfl) _ _ (Tropic.spot_intro q6 q16 2 q15 13 rfl rfl)
                                          (Classical.byContradiction q50) (Tropic.Step.cmp_z _ _ _ _ q9) (Tropic.Mag.rootMark q6 (Scale.v G)) :); have q54 := (fun (q40 : Tropic.Cmp q6 q11 q15 q8) => have q52 := (Tropic.Mag.weak _ _ _ _ _ _
                                          (Tropic.spot_intro q6 q16 2 q15 13 rfl rfl) _ _ (Tropic.spot_intro q6 q16 5 q8 13 rfl rfl) q40 q43 (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q53 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                          (Tropic.spot_intro q6 q16 5 q8 13 rfl rfl) _ _ (Tropic.spot_intro q6 q16 1 q7 13 rfl rfl) q9 (Tropic.Step.cmp_link _ _ _ _ q40 q43) _ (Tropic.Mag.plus _ _ _ _ q51 _ q52)
                                          (@Tropic.checked q6 q16 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q53 :) :); have q55 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q16 5 q8 13 rfl rfl) q54 :); have q59 := (fun
                                          (q35 : ¬Tropic.Cmp q6 q11 q15 (q2 - q14)) => have q56 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (@Tropic.spot_intro q6 q16 0 _ 13 rfl rfl) q35 :); have q57 := (Tropic.Lin.plus _ _ _ _
                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q55 (Tropic.Pack.spot (Nat.pow 13 0)) q56 :); (Tropic.Lin.finish q6 q16 false q15 false (Tropic.Pack.spot (Nat.pow 13 2))
                                          (Tropic.spot_intro q6 q16 2 q15 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 6)))
                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap
                                          (Tropic.Pack.spot (Nat.pow 13 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                          (Nat.pow 13 3))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Lin.plus _ _ _ _ _ q39 _ q57) 0
                                          (@Tropic.checked q6 q16 _ 13 rfl rfl) q43 :) :); have q60 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q59) q43 :); have q61 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                          (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 13 rfl rfl) q34 q60 _ (@Tropic.Mag.plus q6 q16 _ _ q51 _ (@Tropic.Mag.weak q6 q16 _ q11 q15 _
                                          (Tropic.spot_intro q6 q16 2 q15 13 rfl rfl) _ _ (@Tropic.spot_intro q6 q16 0 _ 13 rfl rfl) (Classical.byContradiction q59) q43 (Tropic.Mag.twoMark q6 (Scale.v G))))
                                          (@Tropic.checked q6 q16 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q61 :)
                                        exact Classical.byContradiction q62)
  rw [val i,val (prev i),show 1-G.res p = G.res (1-p) by (set_option backward.isDefEq.respectTransparency false in
                                                          let q2 := 1 - Scale.res G p
                                                          let q3 := 1 - p
                                                          let q4 := Scale.res G q3
                                                          have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                          let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                          let q7 := Tropic.Step.one q6
                                                          let q8 := Scale.R.val q4
                                                          let q9 := q3 - q8
                                                          let q10 := @Tropic.Op.sub q6 (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (@Scale.R.val G 1) (Scale.R.val (Scale.res G p))) q8
                                                          let q11 := p - Scale.R.val (Scale.res G p)
                                                          let q12 := Tropic.Op.sub q6 p q7
                                                          let q13 := @Tropic.Basis.mk q6 19 (@Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q3) fun h => p) (Tropic.fork q6 2 (fun h => q7) (Tropic.fork q6 3 (fun h => q9)
                                                            fun h => q10))) (@Tropic.fork q6 6 (@Tropic.fork q6 5 (fun (h : ℕ) => @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (@Scale.R.val G 1) (Scale.R.val
                                                            (Scale.res G p))) (fun h => Scale.R.val (Scale.res G p))) (Tropic.fork q6 7 (fun h => q8) (Tropic.fork q6 8 (fun h => q11) fun h => q12))))
                                                          have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q13 0 q3 19 rfl rfl) _ _ (Tropic.spot_intro q6 q13 1 p 19 rfl rfl) _ _ (Tropic.spot_intro q6 q13 2 q7 19 rfl rfl)
                                                            (Tropic.Op.subRow q6 q7 p)
                                                          have q15 := Tropic.Lin.ofZero _ _ true q3 _ (Tropic.Lin.rzNeg _ _ _ q14)
                                                          let q17 := Tropic.Step.two q6
                                                          have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ (@Tropic.Lin.rzNeg q6 q13 _ (@Tropic.Lin.radd q6 q13 q9 _ (Tropic.spot_intro q6 q13 3 q9 19 rfl rfl) q8 _
                                                            (@Tropic.spot_intro q6 q13 7 q8 19 rfl rfl) q3 _ (Tropic.spot_intro q6 q13 0 q3 19 rfl rfl) (@Tropic.Op.subRow q6 q3 q8)))
                                                          have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q13 _ (@Tropic.Lin.radd q6 q13 q11 _ (@Tropic.spot_intro q6 q13 8 q11 19 rfl rfl) _ _
                                                            (@Tropic.spot_intro q6 q13 6 _ 19 rfl rfl) p _ (Tropic.spot_intro q6 q13 1 p 19 rfl rfl) (@Tropic.Op.subRow q6 p _))) _ q21
                                                          have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q6 q13 _ (@Tropic.Lin.radd q6 q13 _ _ (@Tropic.spot_intro q6 q13 5 _ 19 rfl rfl) _ _
                                                            (@Tropic.spot_intro q6 q13 6 _ 19 rfl rfl) q7 _ (Tropic.spot_intro q6 q13 2 q7 19 rfl rfl) (@Tropic.Op.subRow q6 q7 _)) _ (@Tropic.Lin.radd q6 q13 q10 _
                                                            (Tropic.spot_intro q6 q13 4 q10 19 rfl rfl) q8 _ (@Tropic.spot_intro q6 q13 7 q8 19 rfl rfl) _ _ (@Tropic.spot_intro q6 q13 5 _ 19 rfl rfl) (@Tropic.Op.subRow q6 _ q8))) _ q22
                                                          have q28 := fun (q26 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q26)
                                                          have q33 := Tropic.Lin.ofZero _ _ true q3 _ (@Tropic.Lin.rzPlus q6 q13 _ (@Tropic.Lin.radd q6 q13 q12 _ (@Tropic.spot_intro q6 q13 9 q12 19 rfl rfl) q7 _
                                                            (Tropic.spot_intro q6 q13 2 q7 19 rfl rfl) p _ (Tropic.spot_intro q6 q13 1 p 19 rfl rfl) (@Tropic.Op.subRow q6 p q7)) _ q14)
                                                          have q34 := @Iff.mp (p ≤ 1) (Tropic.Good q6 true true q12) (Tropic.Op.leSub q6 p q7) u
                                                          have q35 := Tropic.Lin.ofGood _ _ _ q3 _ _ _ (Tropic.spot_intro q6 q13 9 q12 19 rfl rfl) q34
                                                          have q36 := Tropic.Lin.plus _ _ _ _ _ q33 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) q35
                                                          have q38 := fun (q32 : ¬Tropic.Good q6 true false q3) => Tropic.Lin.finish q6 q13 true q3 false (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.spot_intro q6 q13 0 q3 19 rfl rfl)
                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))
                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))) q36 0 (@Tropic.checked q6 q13 _ 19 rfl rfl) q32
                                                          have q40 := fun (q31 : Tropic.Promo q6 false p q3) => Tropic.Step.promo_sign _ _ _ _ q31 (Classical.byContradiction q38)
                                                          have q41 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q13 0 q3 19 rfl rfl) q40
                                                          have q51 := fun (q25 : ¬Tropic.Cmp q6 (Scale.v G) p q7) => have q46 := (fun (q44 : Tropic.Good q6 true true p) => Tropic.Step.cmp_z _ _ _ _ q25 (Tropic.Step.sign_zero q6 p l q44) :);
                                                            have q48 := (fun (q29 : ¬Tropic.Cmp q6 q17 p q7) => have q30 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q13 2 q7 19 rfl rfl) q29 :);
                                                            have q42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) q30 (Tropic.Pack.spot (Nat.pow 19 0)) q41 :); have q43 := (Tropic.Lin.plus _ _ _ _ _
                                                            (@Tropic.Lin.ofZero q6 q13 _ p _ (Tropic.Lin.rzNeg _ _ _ q14)) _ q42 :); (Tropic.Lin.finish q6 q13 true p true (Tropic.Pack.spot (Nat.pow 19 1))
                                                            (Tropic.spot_intro q6 q13 1 p 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot
                                                            (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.spot
                                                            (Nat.pow 19 0)))) q43 0 (@Tropic.checked q6 q13 _ 19 rfl rfl) q46 :) :); have q49 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q13 1 p 19 rfl rfl) _ _
                                                            (Tropic.spot_intro q6 q13 2 q7 19 rfl rfl) (Classical.byContradiction q48) (Tropic.Step.cmp_z _ _ _ _ q25) (Tropic.Mag.twoMark q6 (Scale.v G)) :);
                                                            have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q13 2 q7 19 rfl rfl) _ _ (Tropic.spot_intro q6 q13 1 p 19 rfl rfl) q25 q28 _ q49
                                                            (@Tropic.checked q6 q13 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q50 :)
                                                          have q52 := Tropic.Op.impApp _ _ (@Scale.res_approx G p) (Classical.byContradiction q51)
                                                          have q53 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q11) (@Iff.refl _) q52
                                                          have q82 := Tropic.Lin.ofGood _ _ true q3 false _ _ (Tropic.spot_intro q6 q13 1 p 19 rfl rfl) l
                                                          have q87 := Tropic.checked q6 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot
                                                            (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.spot (Nat.pow 19 1))))
                                                            (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) 1))) 19 rfl rfl
                                                          have q89 := fun (q1 : ¬q2 = q4) => have q56 := (fun (q54 : Tropic.Good q6 false false q10) => q1 (@Iff.mpr _ _ (@RTrop.eq G q2 q4) (@Iff.mpr _ _ (@Tropic.Op.eqSub q6 _ q8) q54)) :);
                                                            have q59 := (fun (q58 : Scale.R.val q2 = q8) => q1 (@Iff.mpr _ _ (@RTrop.eq G q2 q4) q58) :); have q60 := (Tropic.Op.impApp _ _ (@Scale.R.gap G q2 q4) (Iff.mpr
                                                            (@Iff.refl _) q59) :); have q62 := (fun (q57 : ¬Tropic.Cmp q6 (Scale.v G) q7 q10) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 (Scale.R.val q2 - q8)) (@Iff.refl _) q60 (@Iff.mpr _ _
                                                            (@Iff.refl _) q57) :); have q63 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q13 2 q7 19 rfl rfl) _ _ (Tropic.spot_intro q6 q13 4 q10 19 rfl rfl)
                                                            (Classical.byContradiction q62) q28 (Tropic.Mag.rootMark q6 (Scale.v G)) :); have q66 := (fun (q24 : Tropic.Cmp q6 q17 q10 q11) => have q64 := (Tropic.Mag.weak _ _ _ _ _ _
                                                            (Tropic.spot_intro q6 q13 4 q10 19 rfl rfl) _ _ (Tropic.spot_intro q6 q13 8 q11 19 rfl rfl) q24 q56 (Tropic.Mag.twoMark q6 (Scale.v G)) :);
                                                            have q65 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q13 8 q11 19 rfl rfl) _ _ (Tropic.spot_intro q6 q13 2 q7 19 rfl rfl) q53 (Tropic.Step.cmp_link _ _ _ _ q24 q56) _
                                                            (Tropic.Mag.plus _ _ _ _ q63 _ q64) (@Tropic.checked q6 q13 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q65 :) :); have q67 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                            (Tropic.spot_intro q6 q13 8 q11 19 rfl rfl) q66 :); have q72 := (fun (q20 : ¬Tropic.Cmp q6 q17 q10 q9) => have q68 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                            (Tropic.spot_intro q6 q13 3 q9 19 rfl rfl) q20 :); have q69 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 8)) q67 (Tropic.Pack.spot (Nat.pow 19 3)) q68 :);
                                                            have q70 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q10 _ q23) _ q69 :); (Tropic.Lin.finish q6 q13 false q10 false (Tropic.Pack.spot (Nat.pow 19 4))
                                                            (Tropic.spot_intro q6 q13 4 q10 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5))
                                                            (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot
                                                            (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8))
                                                            (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                            (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                            (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot
                                                            (Nat.pow 19 3)))) q70 0 (@Tropic.checked q6 q13 _ 19 rfl rfl) q56 :) :); have q73 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q72) q56 :); have q75 := (fun
                                                            (q19 : ¬Tropic.Cmp q6 (Scale.v G) q7 q9) => have q74 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q13 3 q9 19 rfl rfl) _ _
                                                            (Tropic.spot_intro q6 q13 2 q7 19 rfl rfl) q19 q73 _ (@Tropic.Mag.plus q6 q13 _ _ q63 _ (@Tropic.Mag.weak q6 q13 _ q17 q10 _ (Tropic.spot_intro q6 q13 4 q10 19 rfl rfl) q9 _
                                                            (Tropic.spot_intro q6 q13 3 q9 19 rfl rfl) (Classical.byContradiction q72) q56 (Tropic.Mag.twoMark q6 (Scale.v G)))) (@Tropic.checked q6 q13 _ 19 rfl rfl) :);
                                                            (Tropic.Mag.finish _ _ q74 :) :); have q77 := (fun (q18 : Tropic.Cmp q6 (Scale.v G) q3 q7) => @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q9) (@Iff.refl _) (@Tropic.Op.impApp _ _
                                                            (@Scale.res_approx G q3) q18) (Classical.byContradiction q75) :); have q80 := (fun (q16 : Tropic.Cmp q6 q17 q3 q7) => have q78 := (Tropic.Mag.weak _ _ _ _ _ _
                                                            (Tropic.spot_intro q6 q13 0 q3 19 rfl rfl) _ _ (Tropic.spot_intro q6 q13 2 q7 19 rfl rfl) q16 (Tropic.Step.cmp_z _ _ _ _ q77) (Tropic.Mag.twoMark q6 (Scale.v G)) :);
                                                            have q79 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q13 2 q7 19 rfl rfl) _ _ (Tropic.spot_intro q6 q13 0 q3 19 rfl rfl) q77 q28 _ q78
                                                            (@Tropic.checked q6 q13 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q79 :) :); have q81 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q13 2 q7 19 rfl rfl) q80 :);
                                                            have q83 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) q81 (Tropic.Pack.spot (Nat.pow 19 1)) q82 :); have q86 := (fun
                                                            (q84 : Tropic.Good q6 true true q3) => have q85 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q38) q84 :); (Tropic.Step.cmp_z _ _ _ _ q77 q85 :) :);
                                                            (Tropic.Lin.finish q6 q13 true q3 true (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.spot_intro q6 q13 0 q3 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                               (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Lin.plus _ _ _ _ _ q15 _ q83) 0 q87 q86 :)
                                                          exact Classical.byContradiction q89),
    ←Scale.res_mul, ←Scale.res_mul,←Scale.res_add]
  all_goals (first
             | (set_option backward.isDefEq.respectTransparency false in
                have q2 := @instModMassMeasure (Stop k) G (cool p 1 i)
                let q3 := reval (HDist.measure (cool p 1 i)) f
                let q4 := (1 - p) * ieval a i + p * ieval a (prev i)
                let q5 := Scale.res G q4
                have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                let q9 := Tropic.Step.one q8
                let q11 := Tropic.Step.two q8
                let q12 := Scale.R.val q3
                let q13 := q4 - q12
                have q15 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v G) q9 (ieval a (prev i) - Scale.R.val (f (prev i)))) (@Iff.refl _) (ha (prev i))
                let q17 := Scale.R.val q5
                let q18 := q4 - q17
                let q19 := Tropic.Op.sub q8 q12 q17
                let q20 : (Tropic.Basis q8) := { base := 13, env := Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q18) (Tropic.fork q8 1 (fun h => q9) fun h => q19)) (Tropic.fork q8 4 (Tropic.fork q8 3 (fun h => q4) fun h => q12)
                  (Tropic.fork q8 5 (fun h => q13) fun h => q17)) }
                have q32 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v G) q9 q13) (@Iff.refl _) t
                have q35 := Tropic.checked q8 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                  (Nat.pow 13 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))))) 13 rfl rfl
                have q37 := fun (q6 : ¬Tropic.Cmp q8 (Scale.v G) q4 q9) => have q24 := (fun (q14 : Tropic.Cmp q8 q11 q4 q12) => have q16 := (Tropic.Step.cmp_link _ _ _ _ q14 (Tropic.Step.cmp_z _ _ _ _ q6) :);
                  have q21 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q20 4 q12 13 rfl rfl) _ _ (Tropic.spot_intro q8 q20 1 q9 13 rfl rfl) (@Scale.R.mod G q3) q16 (Tropic.Mag.rootMark q8 (Scale.v G)) :);
                  have q22 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q20 3 q4 13 rfl rfl) _ _ (Tropic.spot_intro q8 q20 4 q12 13 rfl rfl) q14 (Tropic.Step.cmp_z _ _ _ _ q6) (Tropic.Mag.twoMark q8 (Scale.v G)) :);
                  have q23 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 1 q9 13 rfl rfl) _ _ (@Tropic.spot_intro q8 _ 3 q4 13 rfl rfl) q6 (Tropic.Step.cmp_z _ _ _ _ q15) _ (Tropic.Mag.plus _ _ _ _ q21 _ q22)
                  (@Tropic.checked q8 q20 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q23 :) :); have q25 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q8 q20 4 q12 13 rfl rfl) q24 :); have q30 := (fun
                  (q10 : ¬Tropic.Cmp q8 q11 q4 q13) => have q26 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q8 q20 5 q13 13 rfl rfl) q10 :); have q27 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                  (Nat.pow 13 4))) q25 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q26 :); have q28 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 _ _ q4 _ (@Tropic.Lin.radd q8 _ q13 _
                  (@Tropic.spot_intro q8 _ 5 q13 13 rfl rfl) q12 _ (@Tropic.spot_intro q8 _ 4 q12 13 rfl rfl) q4 _ (@Tropic.spot_intro q8 _ 3 q4 13 rfl rfl) (@Tropic.Op.subRow q8 q4 q12))) _ q27 :); (Tropic.Lin.finish q8 q20 false q4 true
                  (Tropic.Pack.spot (Nat.pow 13 3)) (@Tropic.spot_intro q8 _ 3 q4 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap
                  (Tropic.Pack.spot (Nat.pow 13 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) q28 0 (@Tropic.checked q8 q20 _ 13 rfl rfl)
                  (Tropic.Step.cmp_z _ _ _ _ q6) :) :); have q31 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30) (Tropic.Step.cmp_z _ _ _ _ q6) :); have q33 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _
                  (Tropic.spot_intro q8 q20 1 q9 13 rfl rfl) _ _ (Tropic.spot_intro q8 q20 3 q4 13 rfl rfl) q6 (Tropic.Step.cmp_z _ _ _ _ q15) :); have q34 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q20 3 q4 13 rfl rfl) _ _
                  (Tropic.spot_intro q8 q20 5 q13 13 rfl rfl) (Classical.byContradiction q30) (Tropic.Step.cmp_z _ _ _ _ q6) (Tropic.Mag.twoMark q8 (Scale.v G)) :); have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _
                  (Tropic.spot_intro q8 q20 5 q13 13 rfl rfl) _ _ (Tropic.spot_intro q8 q20 1 q9 13 rfl rfl) q32 q31 _ (Tropic.Mag.plus _ _ _ _ q33 _ q34) q35 :); (Tropic.Mag.finish _ _ q36 :)
                have q38 := Tropic.Op.impApp _ _ (@Scale.res_approx G q4) (Classical.byContradiction q37)
                have q39 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v G) q9 q18) (@Iff.refl _) q38
                have q41 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q20 2 q19 13 rfl rfl) _ _ (Tropic.spot_intro q8 q20 6 q17 13 rfl rfl) _ _ (Tropic.spot_intro q8 q20 4 q12 13 rfl rfl) (Tropic.Op.subRow q8 q12 q17)
                have q42 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q20 5 q13 13 rfl rfl) _ _ (Tropic.spot_intro q8 q20 4 q12 13 rfl rfl) _ _ (Tropic.spot_intro q8 q20 3 q4 13 rfl rfl) (Tropic.Op.subRow q8 q4 q12)
                have q43 := Tropic.Lin.rzPlus _ _ _ q42 _ (@Tropic.Lin.rzNeg q8 q20 _ (@Tropic.Lin.radd q8 q20 q18 _ (@Tropic.spot_intro q8 q20 0 q18 13 rfl rfl) q17 _ (Tropic.spot_intro q8 q20 6 q17 13 rfl rfl) q4 _
                  (Tropic.spot_intro q8 q20 3 q4 13 rfl rfl) (@Tropic.Op.subRow q8 q4 q17)))
                have q44 := Tropic.Lin.ofZero _ _ false q19 _ (Tropic.Lin.rzPlus _ _ _ q41 _ q43)
                have q66 := fun (q1 : ¬q3 = q5) => have q48 := (fun (q46 : Tropic.Good q8 false false q19) => q1 (@Iff.mpr _ _ (@RTrop.eq G q3 q5) (@Iff.mpr _ _ (@Tropic.Op.eqSub q8 q12 q17) q46)) :); have q51 := (fun (q50 : q12 = q17) =>
                  q1 (@Iff.mpr _ _ (@RTrop.eq G q3 q5) q50) :); have q52 := (Tropic.Op.impApp _ _ (@Scale.R.gap G q3 q5) (Iff.mpr (@Iff.refl _) q51) :); have q54 := (fun (q49 : ¬Tropic.Cmp q8 (Scale.v G) q9 q19) => @Iff.mp _ (¬¬Grow
                  (Scale.v G) 1 (q12 - q17)) (@Iff.refl _) q52 (@Iff.mpr _ _ (@Iff.refl _) q49) :); have q55 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q20 1 q9 13 rfl rfl) _ _ (Tropic.spot_intro q8 q20 2 q19 13 rfl rfl)
                  (Classical.byContradiction q54) (Tropic.Step.cmp_z _ _ _ _ q15) (Tropic.Mag.rootMark q8 (Scale.v G)) :); have q58 := (fun (q45 : Tropic.Cmp q8 q11 q19 q13) => have q56 := (Tropic.Mag.weak _ _ _ _ _ _
                  (Tropic.spot_intro q8 q20 2 q19 13 rfl rfl) _ _ (Tropic.spot_intro q8 q20 5 q13 13 rfl rfl) q45 q48 (Tropic.Mag.twoMark q8 (Scale.v G)) :); have q57 := (Tropic.Mag.forceOut _ _ _ _ _ _
                  (Tropic.spot_intro q8 q20 5 q13 13 rfl rfl) _ _ (Tropic.spot_intro q8 q20 1 q9 13 rfl rfl) q32 (Tropic.Step.cmp_link _ _ _ _ q45 q48) _ (Tropic.Mag.plus _ _ _ _ q55 _ q56) (@Tropic.checked q8 q20 _ 13 rfl rfl) :);
                  (Tropic.Mag.finish _ _ q57 :) :); have q59 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q8 q20 5 q13 13 rfl rfl) q58 :); have q63 := (fun (q40 : ¬Tropic.Cmp q8 q11 q19 q18) =>
                  have q60 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q20 0 q18 13 rfl rfl) q40 :); have q61 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q59 (Tropic.Pack.spot
                  (Nat.pow 13 0)) q60 :); (Tropic.Lin.finish q8 q20 false q19 false (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q8 q20 2 q19 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                  (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5))
                  (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 6)))
                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Lin.plus _ _ _ _ _ q44 _ q61) 0
                  (@Tropic.checked q8 q20 _ 13 rfl rfl) q48 :) :); have q64 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q63) q48 :); have q65 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) _ _
                  (@Tropic.spot_intro _ _ 1 _ 13 rfl rfl) q39 q64 _ (@Tropic.Mag.plus q8 q20 _ _ q55 _ (@Tropic.Mag.weak q8 q20 _ q11 q19 _ (Tropic.spot_intro q8 q20 2 q19 13 rfl rfl) q18 _ (Tropic.spot_intro q8 q20 0 q18 13 rfl rfl)
                  (Classical.byContradiction q63) q48 (Tropic.Mag.twoMark q8 (Scale.v G)))) (@Tropic.checked q8 q20 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q65 :)
                exact Classical.byContradiction q66)
             | (set_option backward.isDefEq.respectTransparency false in
                let q2 := 1 - p
                let q3 := ieval a i
                let q4 := q2 * q3
                have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                let q7 := Tropic.Step.one q6
                have q8 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 (ieval a (prev i) - Scale.R.val (f (prev i)))) (@Iff.refl _) (ha (prev i))
                let q9 := Tropic.Op.sub q6 p q7
                let q10 : (Tropic.Basis q6) := { base := 15, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q4) (Tropic.fork q6 2 (fun h => q2) fun h => q3)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h =>
                  q3 - Scale.R.val (f i)) fun h => q9) (Tropic.fork q6 6 (fun h => Scale.R.val (f i)) fun h => p)) }
                have q11 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q10 0 q7 15 rfl rfl)
                have q12 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q11)
                have q13 := Tropic.spot_intro q6 q10 4 (q3 - Scale.R.val (f i)) 15 rfl rfl
                have q14 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 (q3 - Scale.R.val (f i))) (@Iff.refl _) (ha i)
                let q16 := Tropic.Step.two q6
                have q17 := Tropic.Lin.ofZero _ _ false q3 _ (@Tropic.Lin.rzNeg q6 q10 _ (@Tropic.Lin.radd q6 q10 _ _ q13 _ _ (@Tropic.spot_intro q6 q10 6 _ 15 rfl rfl) q3 _ (Tropic.spot_intro q6 q10 3 q3 15 rfl rfl)
                  (@Tropic.Op.subRow q6 q3 _)))
                have q18 := Tropic.spot_intro q6 q10 6 (Scale.R.val (f i)) 15 rfl rfl
                have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q10 _ (@Tropic.Lin.radd q6 q10 q2 _ (Tropic.spot_intro q6 q10 2 q2 15 rfl rfl) p _ (@Tropic.spot_intro q6 q10 7 p 15 rfl rfl) q7 _
                  (Tropic.spot_intro q6 q10 0 q7 15 rfl rfl) (@Tropic.Op.subRow q6 q7 p))) _ (@Tropic.Lin.rzNeg q6 q10 _ (@Tropic.Lin.radd q6 q10 q9 _ (Tropic.spot_intro q6 q10 5 q9 15 rfl rfl) q7 _
                  (Tropic.spot_intro q6 q10 0 q7 15 rfl rfl) p _ (@Tropic.spot_intro q6 q10 7 p 15 rfl rfl) (@Tropic.Op.subRow q6 p q7)))
                have q38 := Tropic.Lin.ofGood _ _ true q9 false _ _ (Tropic.spot_intro q6 q10 7 p 15 rfl rfl) l
                have q60 := Tropic.checked q6 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                  (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))
                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                  (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap
                  (Tropic.Pack.spot (Nat.pow 15 5)))))))) 15 rfl rfl
                have q62 := fun (q1 : ¬Scale.Mod G q4) => have q22 := (fun (q20 : Tropic.Good q6 false false q3) => Tropic.Step.cmp_z q6 (Scale.v G) q4 q7 q1 (Tropic.Step.prod_right q6 q2 q3 q4 rfl q20) :); have q32 := (fun
                  (q30 : Tropic.Good q6 false false q2) => Tropic.Step.cmp_z q6 (Scale.v G) q4 q7 q1 (Tropic.Step.prod_left q6 q2 q3 q4 rfl q30) :); have q34 := (fun (q26 : ¬Tropic.Cmp q6 q16 q2 q9) =>
                  have q28 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q10 5 q9 15 rfl rfl) q26 :); have q29 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q2 _ q27) (Tropic.Pack.spot
                  (Nat.pow 15 5)) q28 :); (Tropic.Lin.finish q6 q10 false q2 true (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.spot_intro q6 q10 2 q2 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                  (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))))) (Tropic.Pack.spot (Nat.pow 15 5))) q29 0 (@Tropic.checked q6 q10 _ 15 rfl rfl) q32 :) :);
                  have q35 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q10 2 q2 15 rfl rfl) _ _ (Tropic.spot_intro q6 q10 5 q9 15 rfl rfl) (Classical.byContradiction q34) q32 (Tropic.Mag.twoMark q6 (Scale.v G)) :);
                  have q44 := (fun (q41 : Tropic.Good q6 true false q9) => have q42 := (Tropic.Step.sign_zero _ _ q41 (@Iff.mp _ _ (@Tropic.Op.leSub q6 p q7) u) :); (Tropic.Step.cmp_link _ _ _ _
                  (Classical.byContradiction q34) q32 q42 :) :); have q46 := (fun (q36 : ¬Tropic.Cmp q6 q16 q9 q7) => have q37 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q10 0 q7 15 rfl rfl) q36 :);
                  have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q37 (Tropic.Pack.spot (Nat.pow 15 7)) q38 :); have q40 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q10 _ q9 _
                  (@Tropic.Lin.radd q6 q10 q9 _ (Tropic.spot_intro q6 q10 5 q9 15 rfl rfl) q7 _ (Tropic.spot_intro q6 q10 0 q7 15 rfl rfl) p _ (@Tropic.spot_intro q6 q10 7 p 15 rfl rfl) (@Tropic.Op.subRow q6 p q7))) _ q39 :);
                  (Tropic.Lin.finish q6 q10 true q9 false (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.spot_intro q6 q10 5 q9 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot
                  (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.spot (Nat.pow 15 7)))) q40 0
                  (@Tropic.checked q6 q10 _ 15 rfl rfl) q44 :) :); have q47 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) q32 :); have q48 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q10 5 q9 15 rfl rfl) _ _
                  (Tropic.spot_intro q6 q10 0 q7 15 rfl rfl) (Classical.byContradiction q46) q47 (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q52 := (fun (q19 : Tropic.Cmp q6 q16 q3 (Scale.R.val (f i))) =>
                  have q23 := (Tropic.Mag.weak _ _ _ _ _ _ q18 _ _ (Tropic.spot_intro q6 q10 0 q7 15 rfl rfl) (@Scale.R.mod G (f i)) (Tropic.Step.cmp_link _ _ _ _ q19 q22) (Tropic.Mag.rootMark q6 (Scale.v G)) :);
                  have q24 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q10 _ _ (@Tropic.Mag.ofMul q6 q10 q2 _ (@Tropic.spot_intro q6 q10 2 q2 15 rfl rfl) q3 _ (Tropic.spot_intro q6 q10 3 q3 15 rfl rfl) q4 _
                  (Tropic.spot_intro q6 q10 1 q4 15 rfl rfl) rfl (@Tropic.Step.cmp_z q6 _ q4 q7 q1))) _ q23 :); have q25 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q10 3 q3 15 rfl rfl) _ _ q18 q19 q22 (Tropic.Mag.twoMark q6
                  (Scale.v G)) :); have q49 := (Tropic.Mag.plus _ _ _ _ q25 _ (Tropic.Mag.plus _ _ _ _ q35 _ q48) :); have q50 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q12 _ q24) _ q49 :);
                  have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q10 0 q7 15 rfl rfl) _ _ (Tropic.spot_intro q6 q10 1 q4 15 rfl rfl) q1 (Tropic.Step.cmp_z _ _ _ _ q8) _ q50 (@Tropic.checked q6 q10 _ 15 rfl rfl) :);
                  (Tropic.Mag.finish _ _ q51 :) :); have q55 := (fun (q15 : ¬Tropic.Cmp q6 q16 q3 (q3 - Scale.R.val (f i))) => have q53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 6))
                  (Tropic.Lin.ofSmall _ _ false _ false _ _ q18 q52) (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q13 q15) :); (Tropic.Lin.finish q6 q10 false q3 false (Tropic.Pack.spot (Nat.pow 15 3))
                  (Tropic.spot_intro q6 q10 3 q3 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                  (Nat.pow 15 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Lin.plus _ _ _ _ _ q17 _ q53) 0 (@Tropic.checked q6 q10 _ 15 rfl rfl) q22 :) :);
                  have q56 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q55) q22 :); have q57 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ q13 _ _ (Tropic.spot_intro q6 q10 0 q7 15 rfl rfl) q14 q56 :);
                  have q58 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q10 _ _ (@Tropic.Mag.ofMul q6 q10 q2 _ (@Tropic.spot_intro q6 q10 2 q2 15 rfl rfl) q3 _ (@Tropic.spot_intro q6 q10 3 q3 15 rfl rfl) q4 _
                  (@Tropic.spot_intro q6 q10 1 q4 15 rfl rfl) rfl (@Tropic.Step.cmp_z q6 _ q4 q7 q1))) _ q57 :); have q59 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q12 _ q58) _ (@Tropic.Mag.plus q6 q10 _ _
                  (@Tropic.Mag.weak q6 q10 _ q16 q3 _ (Tropic.spot_intro q6 q10 3 q3 15 rfl rfl) _ _ q13 (Classical.byContradiction q55) q22 (Tropic.Mag.twoMark q6 (Scale.v G))) _ (Tropic.Mag.plus _ _ _ _ q35 _ q48)) :);
                  have q61 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q10 0 q7 15 rfl rfl) _ _ (Tropic.spot_intro q6 q10 1 q4 15 rfl rfl) q1 (Tropic.Step.cmp_z _ _ _ _ q8) _ q59 q60 :); (Tropic.Mag.finish _ _ q61 :)
                exact Classical.byContradiction q62)
             | (set_option backward.isDefEq.respectTransparency false in
                let q2 := ieval a (prev i)
                let q3 := p * q2
                have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                let q6 := Tropic.Step.one q5
                have q7 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 (q2 - Scale.R.val (f (prev i)))) (@Iff.refl _) (ha (prev i))
                let q8 : (Tropic.Basis q5) := { base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q3) fun h => p)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q2) fun h => q2 - Scale.R.val (f
                  (prev i))) (Tropic.fork q5 5 (fun h => Scale.R.val (f (prev i))) fun h => Tropic.Op.sub q5 p q6)) }
                have q9 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q8 0 q6 13 rfl rfl)
                have q10 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q9)
                have q12 := Tropic.spot_intro q5 q8 4 (q2 - Scale.R.val (f (prev i))) 13 rfl rfl
                let q14 := Tropic.Step.two q5
                have q15 := Tropic.Lin.ofZero _ _ false q2 _ (@Tropic.Lin.rzNeg q5 q8 _ (@Tropic.Lin.radd q5 q8 _ _ q12 _ _ (@Tropic.spot_intro q5 q8 5 _ 13 rfl rfl) q2 _ (Tropic.spot_intro q5 q8 3 q2 13 rfl rfl)
                  (@Tropic.Op.subRow q5 q2 _)))
                have q16 := Tropic.spot_intro q5 q8 5 (Scale.R.val (f (prev i))) 13 rfl rfl
                have q24 := Tropic.spot_intro q5 q8 6 (Tropic.Op.sub q5 p q6) 13 rfl rfl
                have q25 := @Iff.mp (p ≤ 1) (Tropic.Good q5 true true (Tropic.Op.sub q5 p q6)) (Tropic.Op.leSub q5 p q6) u
                have q47 := Tropic.checked q5 q8 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                  (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))) (Tropic.Pack.plus
                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                  (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))))))) 13 rfl rfl
                have q49 := fun (q1 : ¬Scale.Mod G q3) => have q11 := (Tropic.Mag.plus _ _ _ _ q10 _ (@Tropic.Mag.ofUnit q5 q8 _ _ (@Tropic.Mag.ofMul q5 q8 p _ (@Tropic.spot_intro q5 q8 2 p 13 rfl rfl) q2 _
                  (@Tropic.spot_intro q5 q8 3 q2 13 rfl rfl) q3 _ (@Tropic.spot_intro q5 q8 1 q3 13 rfl rfl) rfl (@Tropic.Step.cmp_z q5 _ q3 q6 q1))) :); have q20 := (fun (q18 : Tropic.Good q5 false false q2) => Tropic.Step.cmp_z q5
                  (Scale.v G) q3 q6 q1 (Tropic.Step.prod_right q5 p q2 q3 rfl q18) :); have q30 := (fun (q28 : Tropic.Good q5 true true p) => have q29 := (Tropic.Step.prod_left q5 p q2 q3 rfl (Tropic.Step.sign_zero q5 p l q28) :);
                  (Tropic.Step.cmp_z q5 (Scale.v G) q3 q6 q1 q29 :) :); have q32 := (fun (q22 : ¬Tropic.Cmp q5 q14 p q6) => have q23 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q8 0 q6 13 rfl rfl) q22 :);
                  have q26 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) q23 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Lin.ofGood _ _ _ p _ _ _ q24 q25) :);
                  have q27 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q8 _ p _ (@Tropic.Lin.radd q5 q8 _ _ (@Tropic.spot_intro q5 q8 6 _ 13 rfl rfl) q6 _ (Tropic.spot_intro q5 q8 0 q6 13 rfl rfl) p _
                  (Tropic.spot_intro q5 q8 2 p 13 rfl rfl) (@Tropic.Op.subRow q5 p q6))) _ q26 :); (Tropic.Lin.finish q5 q8 true p true (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q5 q8 2 p 13 rfl rfl) (Tropic.Pack.plus
                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                  (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))))) q27 0 (@Tropic.checked q5 q8 _ 13 rfl rfl) q30 :) :); have q35 := (fun (q33 : Tropic.Good q5 false false p) => Tropic.Step.cmp_z q5
                  (Scale.v G) q3 q6 q1 (Tropic.Step.prod_left q5 p q2 q3 rfl q33) :); have q36 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q8 2 p 13 rfl rfl) _ _ (Tropic.spot_intro q5 q8 0 q6 13 rfl rfl)
                  (Classical.byContradiction q32) q35 (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q40 := (fun (q17 : Tropic.Cmp q5 q14 q2 (Scale.R.val (f (prev i)))) => have q21 := (Tropic.Mag.weak _ _ _ _ _ _ q16 _ _
                  (Tropic.spot_intro q5 q8 0 q6 13 rfl rfl) (@Scale.R.mod G (f (prev i))) (Tropic.Step.cmp_link _ _ _ _ q17 q20) (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q37 := (Tropic.Mag.weak _ _ _ _ _ _
                  (Tropic.spot_intro q5 q8 3 q2 13 rfl rfl) _ _ q16 q17 q20 (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q38 := (Tropic.Mag.plus _ _ _ _ q21 _ (Tropic.Mag.plus _ _ _ _ q36 _ q37) :);
                  have q39 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q8 0 q6 13 rfl rfl) _ _ (Tropic.spot_intro q5 q8 1 q3 13 rfl rfl) q1 (Tropic.Step.cmp_z _ _ _ _ q7) _ (Tropic.Mag.plus _ _ _ _ q11 _ q38)
                  (@Tropic.checked q5 q8 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q39 :) :); have q43 := (fun (q13 : ¬Tropic.Cmp q5 q14 q2 (q2 - Scale.R.val (f (prev i)))) => have q41 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                  (Nat.pow 13 5)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q16 q40) (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q12 q13) :); (Tropic.Lin.finish q5 q8 false q2 false (Tropic.Pack.spot
                  (Nat.pow 13 3)) (Tropic.spot_intro q5 q8 3 q2 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap
                  (Tropic.Pack.spot (Nat.pow 13 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Lin.plus _ _ _ _ _ q15 _ q41) 0 (@Tropic.checked q5 q8 _ 13 rfl rfl) q20 :) :);
                  have q44 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q43) q20 :); have q45 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ q12 _ _ (Tropic.spot_intro q5 q8 0 q6 13 rfl rfl) q7 q44 :);
                  have q46 := (Tropic.Mag.plus _ _ _ _ q45 _ (@Tropic.Mag.plus q5 q8 _ _ q36 _ (@Tropic.Mag.weak q5 q8 _ q14 q2 _ (Tropic.spot_intro q5 q8 3 q2 13 rfl rfl) _ _ q12 (Classical.byContradiction q43) q20 (Tropic.Mag.twoMark q5
                  (Scale.v G)))) :); have q48 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q8 0 q6 13 rfl rfl) _ _ (Tropic.spot_intro q5 q8 1 q3 13 rfl rfl) q1 (Tropic.Step.cmp_z _ _ _ _ q7) _
                  (Tropic.Mag.plus _ _ _ _ q11 _ q46) q47 :); (Tropic.Mag.finish _ _ q48 :)
                exact Classical.byContradiction q49)
             | (set_option backward.isDefEq.respectTransparency false in
                have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                let q4 := Tropic.Step.one q3
                have q5 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v G) q4 (ieval a (prev i) - Scale.R.val (f (prev i)))) (@Iff.refl _) (ha (prev i))
                have q7 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => q4) (Tropic.fork q3 1 (fun h => p) fun h => Tropic.Op.sub q3 p q4) }) 0 q4 7 rfl rfl
                have q8 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => q4) (Tropic.fork q3 1 (fun h => p) fun h => Tropic.Op.sub q3 p q4) }) 2 (Tropic.Op.sub q3 p q4) 7 rfl rfl
                have q9 := @Iff.mp (p ≤ 1) (Tropic.Good q3 true true (Tropic.Op.sub q3 p q4)) (Tropic.Op.leSub q3 p q4) u
                have q17 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => q4) (Tropic.fork q3 1 (fun h => p) fun h => Tropic.Op.sub q3 p q4) }) 1 p 7 rfl rfl
                have q19 := Tropic.checked q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => q4) (Tropic.fork q3 1 (fun h => p) fun h => Tropic.Op.sub q3 p q4) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1))
                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
                have q21 := fun (q1 : ¬Scale.Mod G p) => have q14 := (fun (q12 : Tropic.Good q3 true true p) => Tropic.Step.cmp_z q3 (Scale.v G) p q4 q1 (Tropic.Step.sign_zero q3 p l q12) :); have q16 := (fun (q6 : ¬Tropic.Cmp q3
                  (Tropic.Step.two q3) p q4) => have q10 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q7 q6) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))
                  (Tropic.Lin.ofGood _ _ _ p _ _ _ q8 q9) :); have q11 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q3 _ _ p _ (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 2 _ 7 rfl rfl) q4 _
                  (@Tropic.spot_intro q3 _ 0 q4 7 rfl rfl) p _ (@Tropic.spot_intro q3 _ 1 p 7 rfl rfl) (@Tropic.Op.subRow q3 p q4))) _ q10 :); (Tropic.Lin.finish q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => q4) (Tropic.fork q3 1
                  (fun h => p) fun h => Tropic.Op.sub q3 p q4) }) true p true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q3 _ 1 p 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2))
                  (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) q11 0
                  (@Tropic.checked q3 _ _ 7 rfl rfl) q14 :) :); have q18 := (Tropic.Mag.weak _ _ _ _ _ _ q17 _ _ q7 (Classical.byContradiction q16) (Tropic.Step.cmp_z q3 (Scale.v G) p q4 q1) (Tropic.Mag.twoMark q3 (Scale.v G)) :);
                  have q20 := (Tropic.Mag.forceOut _ _ _ _ _ _ q7 _ _ q17 q1 (Tropic.Step.cmp_z _ _ _ _ q5) _ q18 q19 :); (Tropic.Mag.finish _ _ q20 :)
                exact Classical.byContradiction q21)
             | (set_option backward.isDefEq.respectTransparency false in
                let q2 := ieval a (prev i)
                have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                let q5 := Tropic.Step.one q4
                have q6 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q5 (q2 - Scale.R.val (f (prev i)))) (@Iff.refl _) (ha (prev i))
                let q8 := Tropic.Step.two q4
                have q9 := Tropic.Op.subRow q4 q2 (Scale.R.val (f (prev i)))
                have q10 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q2 - Scale.R.val (f (prev i))) fun h => Scale.R.val (f (prev i))) }) 2
                  (q2 - Scale.R.val (f (prev i))) 7 rfl rfl
                have q11 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q2 - Scale.R.val (f (prev i))) fun h => Scale.R.val (f (prev i))) }) 3
                  (Scale.R.val (f (prev i))) 7 rfl rfl
                have q12 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q2 - Scale.R.val (f (prev i))) fun h => Scale.R.val (f
                  (prev i))) }) 1 q2 7 rfl rfl
                have q13 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q10 _ _ q11 _ _ q12 q9)
                have q23 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q2 - Scale.R.val (f (prev i))) fun h => Scale.R.val (f
                  (prev i))) }) 0 q5 7 rfl rfl
                have q26 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q2 - Scale.R.val (f (prev i))) fun h => Scale.R.val (f (prev i))) })
                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap
                  (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                have q28 := fun (q1 : ¬Scale.Mod G q2) => have q17 := (fun (q14 : Tropic.Cmp q4 q8 q2 (Scale.R.val (f (prev i)))) => have q15 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 _ _ _ _ _ q11 q5 _
                  (@Tropic.spot_intro q4 _ 0 q5 7 rfl rfl) (@Scale.R.mod G _) (@Tropic.Step.cmp_link q4 q8 q2 _ q14 (@Tropic.Step.cmp_z q4 _ q2 q5 q1)) (@Tropic.Mag.rootMark q4 _)) _ (@Tropic.Mag.weak q4 _ _ q8 q2 _ q12 _ _ q11 q14
                  (@Tropic.Step.cmp_z q4 _ q2 q5 q1) (@Tropic.Mag.twoMark q4 _)) :); have q16 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 q5 7 rfl rfl) _ _ q12 q1 (Tropic.Step.cmp_z _ _ _ _ q6) _ q15
                  (@Tropic.checked q4 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q16 :) :); have q21 := (fun (q7 : ¬Tropic.Cmp q4 q8 q2 (q2 - Scale.R.val (f (prev i)))) => have q18 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 3))
                  (Tropic.Lin.ofSmall _ _ false _ false _ _ q11 q17) (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q10 q7) :); have q19 := (Tropic.Lin.plus _ _ _ _ _
                  (Tropic.Lin.ofZero _ _ false q2 _ q13) _ q18 :); (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro q4 _ 1 q2 7 rfl rfl) _ q19 0 (@Tropic.checked q4 _ _ 7 rfl rfl) (Tropic.Step.cmp_z q4 (Scale.v G) q2 q5 q1) :) :);
                  have q22 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q21) (Tropic.Step.cmp_z q4 (Scale.v G) q2 q5 q1) :); have q24 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ q10 _ _ q23 q6 q22 :);
                  have q25 := (Tropic.Mag.plus _ _ _ _ q24 _ (@Tropic.Mag.weak q4 _ _ q8 q2 _ q12 _ _ q10 (Classical.byContradiction q21) (Tropic.Step.cmp_z q4 (Scale.v G) q2 q5 q1) (@Tropic.Mag.twoMark q4 _)) :);
                  have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _ q23 _ _ q12 q1 (Tropic.Step.cmp_z _ _ _ _ q6) _ q25 q26 :); (Tropic.Mag.finish _ _ q27 :)
                exact Classical.byContradiction q28)
             | (set_option backward.isDefEq.respectTransparency false in
                let q2 := 1 - p
                have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                let q5 := Tropic.Step.one q4
                have q6 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q5 (ieval a (prev i) - Scale.R.val (f (prev i)))) (@Iff.refl _) (ha (prev i))
                let q8 := Tropic.Step.two q4
                let q9 := Tropic.Op.sub q4 p q5
                let q10 : (Tropic.Basis q4) := { base := 9, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q9) fun h => p) }
                have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q10 1 q2 9 rfl rfl) _ _ (Tropic.spot_intro q4 q10 3 p 9 rfl rfl) _ _ (Tropic.spot_intro q4 q10 0 q5 9 rfl rfl) (Tropic.Op.subRow q4 q5 p)
                have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q10 2 q9 9 rfl rfl) _ _ (Tropic.spot_intro q4 q10 0 q5 9 rfl rfl) _ _ (Tropic.spot_intro q4 q10 3 p 9 rfl rfl) (Tropic.Op.subRow q4 p q5)
                have q13 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q11) _ (Tropic.Lin.rzNeg _ _ _ q12)
                have q25 := Tropic.Lin.ofGood _ _ true q9 false _ _ (Tropic.spot_intro q4 q10 3 p 9 rfl rfl) l
                have q28 := Tropic.checked q4 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                  (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))) (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9 2)) 1))) 9 rfl rfl
                have q33 := Tropic.checked q4 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2))
                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))))) 9 rfl rfl
                have q35 := fun (q1 : ¬Scale.Mod G q2) => have q17 := (fun (q7 : ¬Tropic.Cmp q4 q8 q2 q9) => have q14 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q10 2 q9 9 rfl rfl) q7 :);
                  have q15 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q2 _ q13) (Tropic.Pack.spot (Nat.pow 9 2)) q14 :); (Tropic.Lin.finish q4 q10 false q2 true (Tropic.Pack.spot (Nat.pow 9 1))
                  (@Tropic.spot_intro q4 _ 1 q2 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap
                  (Tropic.Pack.spot (Nat.pow 9 0))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))))))
                  (Tropic.Pack.spot (Nat.pow 9 2))) q15 0 (@Tropic.checked q4 q10 _ 9 rfl rfl) (Tropic.Step.cmp_z q4 (Scale.v G) q2 q5 q1) :) :); have q18 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q10 1 q2 9 rfl rfl) _ _
                  (Tropic.spot_intro q4 q10 2 q9 9 rfl rfl) (Classical.byContradiction q17) (Tropic.Step.cmp_z q4 (Scale.v G) q2 q5 q1) (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q23 := (fun (q20 : Tropic.Good q4 true false q9) =>
                  have q21 := (Tropic.Step.sign_zero _ _ q20 (@Iff.mp _ _ (@Tropic.Op.leSub q4 p q5) u) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q17) (Tropic.Step.cmp_z q4 (Scale.v G) q2 q5 q1) q21 :) :);
                  have q30 := (fun (q19 : ¬Tropic.Cmp q4 q8 q9 q5) => have q24 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q10 0 q5 9 rfl rfl) q19 :); have q26 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                  (Tropic.Pack.spot (Nat.pow 9 0))) q24 (Tropic.Pack.spot (Nat.pow 9 3)) q25 :); have q27 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q10 _ q9 _ q12) _ q26 :); (Tropic.Lin.finish q4 q10 true q9 false
                  (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.spot_intro q4 q10 2 q9 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 0))) (Tropic.Pack.swap
                  (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))) (Tropic.Pack.spot (Nat.pow 9 3)))) q27 0 q28 q23 :) :); have q31 := (Tropic.Step.cmp_link _ _ _ _
                  (Classical.byContradiction q17) (Tropic.Step.cmp_z q4 (Scale.v G) q2 q5 q1) :); have q32 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q10 2 q9 9 rfl rfl) _ _ (Tropic.spot_intro q4 q10 0 q5 9 rfl rfl)
                  (Classical.byContradiction q30) q31 (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q10 0 q5 9 rfl rfl) _ _ (Tropic.spot_intro q4 q10 1 q2 9 rfl rfl) q1
                  (Tropic.Step.cmp_z _ _ _ _ q6) _ (Tropic.Mag.plus _ _ _ _ q18 _ q32) q33 :); (Tropic.Mag.finish _ _ q34 :)
                exact Classical.byContradiction q35)
             | (set_option backward.isDefEq.respectTransparency false in
                let q2 := ieval a i
                have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                let q5 := Tropic.Step.one q4
                have q6 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q5 (ieval a (prev i) - Scale.R.val (f (prev i)))) (@Iff.refl _) (ha (prev i))
                have q7 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q5 (q2 - Scale.R.val (f i))) (@Iff.refl _) (ha i)
                let q9 := Tropic.Step.two q4
                have q10 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q2 - Scale.R.val (f i)) fun h => Scale.R.val (f i)) }) 2 (q2 - Scale.R.val
                  (f i)) 7 rfl rfl
                have q11 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q2 - Scale.R.val (f i)) fun h => Scale.R.val (f i)) }) 3 (Scale.R.val
                  (f i)) 7 rfl rfl
                have q12 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q2 - Scale.R.val (f i)) fun h => Scale.R.val (f i)) }) 1 q2 7 rfl rfl
                have q13 := Tropic.Lin.radd _ _ _ _ q10 _ _ q11 _ _ q12 (Tropic.Op.subRow q4 q2 (Scale.R.val (f i)))
                have q14 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzNeg _ _ _ q13)
                have q23 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q2 - Scale.R.val (f i)) fun h => Scale.R.val (f i)) }) 0 q5 7 rfl rfl
                have q26 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => q2 - Scale.R.val (f i)) fun h => Scale.R.val (f i)) }) (Tropic.Pack.plus
                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                  (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                have q28 := fun (q1 : ¬Scale.Mod G q2) => have q18 := (fun (q15 : Tropic.Cmp q4 q9 q2 (Scale.R.val (f i))) => have q16 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 _ _ _ _ _ q11 q5 _
                  (@Tropic.spot_intro q4 _ 0 q5 7 rfl rfl) (@Scale.R.mod G _) (@Tropic.Step.cmp_link q4 q9 q2 _ q15 (@Tropic.Step.cmp_z q4 _ q2 q5 q1)) (@Tropic.Mag.rootMark q4 _)) _ (@Tropic.Mag.weak q4 _ _ q9 q2 _ q12 _ _ q11 q15
                  (@Tropic.Step.cmp_z q4 _ q2 q5 q1) (@Tropic.Mag.twoMark q4 _)) :); have q17 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 q5 7 rfl rfl) _ _ q12 q1 (Tropic.Step.cmp_z _ _ _ _ q6) _ q16
                  (@Tropic.checked q4 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q17 :) :); have q21 := (fun (q8 : ¬Tropic.Cmp q4 q9 q2 (q2 - Scale.R.val (f i))) => have q19 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 3))
                  (Tropic.Lin.ofSmall _ _ false _ false _ _ q11 q18) (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q10 q8) :); (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro q4 _ 1 q2 7 rfl rfl) _
                  (Tropic.Lin.plus _ _ _ _ _ q14 _ q19) 0 (@Tropic.checked q4 _ _ 7 rfl rfl) (Tropic.Step.cmp_z q4 (Scale.v G) q2 q5 q1) :) :); have q22 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q21) (Tropic.Step.cmp_z q4
                  (Scale.v G) q2 q5 q1) :); have q24 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ q10 _ _ q23 q7 q22 :); have q25 := (Tropic.Mag.plus _ _ _ _ q24 _ (@Tropic.Mag.weak q4 _ _ q9 q2 _ q12 _ _ q10 (Classical.byContradiction q21)
                  (Tropic.Step.cmp_z q4 (Scale.v G) q2 q5 q1) (@Tropic.Mag.twoMark q4 _)) :); have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _ q23 _ _ q12 q1 (Tropic.Step.cmp_z _ _ _ _ q6) _ q25 q26 :); (Tropic.Mag.finish _ _ q27 :)
                exact Classical.byContradiction q28))

variable [G.Small (HFin k)]

omit [Testable (Stop k)]
theorem stop_mod (i : Stop k) : G.Mod (hval i) := by
  have w : (hval i:ℝˢ) ≤ k := hnatCast_le.mpr (stop_le i)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 : (Hy ℝ) := hnatCast (hval i)
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Tropic.Step.one q5
   have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
   let q10 := Tropic.Op.sub q5 q2 (hnatCast k)
   let q11 : (Tropic.Basis q5) := { base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast k) fun h => q10) }
   have q12 := Tropic.spot_intro q5 q11 2 (hnatCast k) 7 rfl rfl
   have q13 := @Iff.mp _ (Tropic.Good q5 true true q10) (Tropic.Op.leSub q5 q2 (hnatCast k)) w
   have q14 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q5 q11 3 q10 7 rfl rfl) q13
   have q25 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
   have q27 := fun (q1 : ¬Scale.Mod G q2) => have q19 := (fun (q17 : Tropic.Good q5 true true q2) => have q18 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (hval i)) q17 :); (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1 q18 :) :);
     have q21 := (fun (q9 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q2 (hnatCast k)) => have q15 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q12 q9) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 7 3))) q14 :); have q16 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q2 _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) q2 _
     (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (@Tropic.Op.subRow q5 q2 _))) _ q15 :); (Tropic.Lin.finish q5 q11 true q2 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 7 3))))) q16 0 (@Tropic.checked q5 q11 _ 7 rfl rfl) q19 :) :); have q22 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q21) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :);
     have q23 := (Tropic.Mag.weak _ _ _ _ _ _ q12 _ _ (Tropic.spot_intro q5 q11 0 q6 7 rfl rfl) (@mod_fin _ _ qi1) q22 (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q24 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q5 q11 1 q2 7 rfl rfl) _ _ q12 (Classical.byContradiction q21) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q5 q11 0 q6 7 rfl rfl) _ _ (Tropic.spot_intro q5 q11 1 q2 7 rfl rfl) q1 q8 _ (Tropic.Mag.plus _ _ _ _ q23 _ q24) q25 :); (Tropic.Mag.finish _ _ q26 :)
   exact Classical.byContradiction q27)

def index (G : Scale) (i : Stop k) : G.R := G.res (hval i)

theorem legal_index : Legal (index (k:=k) G) :=
  G.legal_res_of_mod (by exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℝ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J)
    (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
    (fixed ℕ) Transfer.Prog.empty (k + 1)) J) ‹Plot x›)))) stop_mod

set_option maxHeartbeats 4000000 in
/-- From k ≤ pm, mean index after m steps is at most square-root scale. -/
theorem cool_end {p} (l : 0 ≤ p) (u : p ≤ 1) (m : ℕˢ)
    (mod : G.Mod m) (fits : (k : ℝˢ) ≤ p*m) {b : G.R} (nn : 0 ≤ b) (sq : G.res m ≤ b^2) :
    rexpect (cool p m (finalStop k)) (index G) ≤ b := by
  let D := cool p m (finalStop k)
  let a := rexpect D (index G)
  apply le_of_sq_le_sq _ nn
  apply le_trans _ sq
  have e : 2*a*a-a^2 ≤ rexpect D fun i => index G i ^ 2 := by
    nth_rw 2 [show a = rexpect D (index G) from rfl]
    (suffices q0 : ∀ (i : Obj.El (Stop k)), 2 * a * index G i - a ^ 2 ≤ index G i ^ 2 from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        have q4 := fun (q1 : Probe) (q2 : Obj.El q1.obj → Obj.El (Stop k)) (q3 : Plot q2) => Plot.app (@legal_index _ _ qi1 q1) q3
        have q5 := @legal_fun (Obj.El (Stop k)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (Stop k)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => index G i) q4
        have q6 := @Scale.Small.testable _ _ (@instSmallStopOfHFin _ _ qi1)
        have q7 := @HMeasure.slim_of_testable _ (HDist.measure D) q6
        have q8 := @instModMassMeasure (Stop k) G D
        have q9 := @Sums.self (Scale.R G) Scale.instFieldR (Obj.El (Stop k)) (rexpect D) (instSummatorRElReval (HDist.measure D)) (fun i => index G i) q5
        have q10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        have q11 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q7) (a ^ 2) rfl
        have q16 := fun (q12 : Probe) (q13 : Obj.El q12.obj → Obj.El (Stop k)) (q14 : Plot q13) => Plot.app (@Scale.legal_pow G 2 q12) (Plot.app (@legal_index _ _ qi1 q12) q14)
        have q17 := @legal_fun (Obj.El (Stop k)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (Stop k)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i =>
          index G i ^ 2) q16
        have q18 := @Sums.self (Scale.R G) Scale.instFieldR (Obj.El (Stop k)) (rexpect D) (instSummatorRElReval (HDist.measure D)) (fun i => index G i ^ 2) q17
        have q19 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q7 q8 _ (@instSupportSupp (Stop k) (HDist.measure D))
        have q20 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe (rexpect D) false) _ _ _ _ (Sums.sub _ (Sums.mul_left _ (2 * a) q9) q11) q18 True.intro q0)); intro i; linarith only [sq_nonneg (index G i - a)]
  apply le_trans (show a^2 ≤ _ from (le_of_eq (by ring)).trans e)
  unfold rexpect index
  simp only [←Scale.res_pow (stop_mod _)]
  have val i : G.Mod ((hval (i:Stop k) : ℝˢ)^2) := by (set_option backward.isDefEq.respectTransparency false in
                                                       rename_i qi1
                                                       have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                       let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                       let q5 := Tropic.Step.one q4
                                                       have q9 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => hnatCast (hval i) ^ 2) fun h => hnatCast (hval i)) }) 0 q5 11 rfl rfl
                                                       have q10 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q9)
                                                       have q11 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => hnatCast (hval i) ^ 2) fun h => hnatCast (hval i)) }) 2 (hnatCast
                                                         (hval i)) 11 rfl rfl
                                                       have q12 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => hnatCast (hval i) ^ 2) fun h => hnatCast (hval i)) }) 1 (hnatCast
                                                         (hval i) ^ 2) 11 rfl rfl
                                                       have q13 := @Eq.refl (Obj.El (fixed ℝ)) (hnatCast (hval i) ^ 2)
                                                       have q16 := Tropic.Mag.ofUnit q4 ({ base := 11, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => hnatCast (hval i) ^ 2) fun h => hnatCast (hval i)) }) (Scale.v G)
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q10
                                                       have q18 := Tropic.checked q4 ({ base := 11, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => hnatCast (hval i) ^ 2) fun h => hnatCast (hval i)) }) (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))
                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 2)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.times (Tropic.Pack.plus
                                                         (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) 2)))) 11 rfl rfl
                                                       have q20 := fun (q1 : ¬Scale.Mod G (hnatCast (hval i) ^ 2)) => have q7 := (fun (q2 : Tropic.Good q4 false false (hnatCast (hval i))) => Tropic.Step.cmp_z q4 (Scale.v G) (hnatCast
                                                         (hval i) ^ 2) q5 q1 (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q4 _ _ 1 rfl) q2) :); have q8 := (Tropic.Step.cmp_link q4 (Scale.v G) (hnatCast (hval i)) q5 (@stop_mod _ _ qi1 i) q7 :);
                                                         have q14 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.ofPow _ _ _ _ q11 _ _ q12 _ q13 q7) :); have q15 := (Tropic.Mag.times _ _ _ _ (@Tropic.Mag.weak q4 _ _ _ _ _ q11 q5 _ q9
                                                         (@stop_mod _ _ qi1 i) q7 (@Tropic.Mag.rootMark q4 _)) 2 :); have q17 := (Tropic.Mag.plus q4 ({ base := 11, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => hnatCast
                                                         (hval i) ^ 2) fun h => hnatCast (hval i)) }) (Scale.v G) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 2)) 2) (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 11 1)))) q14 (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) 2) q15 :);
                                                         have q19 := (Tropic.Mag.forceOut _ _ _ _ _ _ q9 _ _ q12 q1 q8 _ (Tropic.Mag.plus _ _ _ _ q16 _ q17) q18 :); (Tropic.Mag.finish _ _ q19 :)
                                                       exact Classical.byContradiction q20)
  rw [reval_res _ (by exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.2 ^ 2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J)
    (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℝ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ)
    (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (k + 1)) J) ‹Plot x›)))))) val]
  rw [Scale.res_le_iff (heval_mod _ (by exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.2 ^ 2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J)
    (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℝ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ)
    (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (k + 1)) J) ‹Plot x›)))))) (fun i _ => val i)) mod]
  apply AlmostLE.of_le

  unfold D; (suffices q0 : ∀ {p : ℝ}, 0 ≤ p → p ≤ 1 → ∀ {k : ℕ} (m : ℕ), Nat.cast k ≤ p * Nat.cast m → ((Cool.Std.flow p m (Fin.last k)).eval fun i => Nat.cast i.val ^ 2) ≤ Nat.cast m from (by
                set_option backward.isDefEq.respectTransparency false in
                let q4 := fixed ℝ
                have q22 := @instMulHy._proof_1 ℝ Real.instMul p (hnatCast m)
                let q32 := finalStop k
                let q33 := HDist.measure (cool p m q32)
                let q34 := HFinset.pred (HMeasure.supp q33)
                let q35 := k + 1
                let q36 : (Obj.El (Arr (Stop k) q4)) := opackOn q34 fun i => hnatCast (hval i) ^ 2
                let q63 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℝ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℝ) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty k) p) m
                have q72 := fun (q43 : ShelfModel.Stage) => have q70 := (fun (q44 : ShelfModel.Sample → ℝ) (q45 : Rep q43 p q44) => have q68 := (fun (q46 : ShelfModel.Sample → ℕ) (q47 : Rep q43 m q46) => have q66 := (fun
                  (q48 : ShelfModel.Sample → ℕ) (q49 : Rep q43 k q48) => have q50 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q35 _ (fun i => q48 i + 1) (@Transfer.Prog.models_empty q43) (@Transfer.Prog.rep_read q43 _ _ _ _ _
                  (@instAddHy._proof_1 ℕ instAddNat k 1) _ (@Transfer.Prog.models_push q43 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q43 (PUnit.{1}) _ _ _ k _ q48 (@Transfer.Prog.models_empty q43) q49) (@Transfer.tr_std q43 ℕ _))) :);
                  have q51 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q50 :); have q65 := (fun (q52 : Reidx q43) (q53 : (i : ShelfModel.Sample) → Fin (q48 (q52.run i) + 1)) (q54 : Rep q52.stage q32 q53) =>
                  have q55 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q48 (q52.run i)) (@Transfer.Prog.models_empty q52.stage) (Rep.reidx q49 q52) :); have q56 := (Transfer.Prog.models_push _ (fun ρ =>
                  ℝ) q4 _ p _ (fun i => q44 (q52.run i)) q55 (Rep.reidx q45 q52) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q46 (q52.run i)) q56 (Rep.reidx q47 q52) :);
                  have q58 := (Transfer.Prog.models_push _ (fun ρ => Fin (ρ.1.1.2 + 1)) (Stop k) _ q32 _ q53 q57 q54 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q35 _ (fun i => q48 (q52.run i) + 1)
                  (@Transfer.Prog.models_empty q52.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat k 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q55 (@Transfer.tr_std _ ℕ _))) :);
                  have q60 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Stop k) _ (fun i => Fin (q48 (q52.run i) + 1))
                  (@Transfer.Prog.models_empty q52.stage) q60 :); have q62 := (Transfer.Prog.rep_readType _ (fun ρ => FProb ρ.2) _ _ q61 :); have q64 := (@Transfer.Prog.fits q52.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℝ) × ℕ) × Fin
                  (ρ.1.1.2 + 1)) (fun ρ => FProb (Fin (ρ.1.1.1.2 + 1))) (fun ρ => Cool.Std.flow ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℝ) × ℕ) (fun ρ => Fin (ρ.1.1.2 + 1)) (Stop k) q63 q32) (HDist (Stop k))
                  (fun i => ⟨⟨⟨⟨PUnit.unit, q48 (q52.run i)⟩, q44 (q52.run i)⟩, q46 (q52.run i)⟩, q53 i⟩) q58 q62 :); (Transfer.doneBase q52.stage _ q64 :) :); (Transfer.discharge _ _ (Stop k) _ _ q51 q65 :) :);
                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q43 Type ℕ) q66 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q43 Type ℕ) q68 :) :);
                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q43 Type ℝ) q70 :)
                have q82 := fun (q73 : ShelfModel.Stage) => have q80 := (fun (q74 : ShelfModel.Sample → ℕ) (q75 : Rep q73 k q74) => have q76 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q74
                  (@Transfer.Prog.models_empty q73) q75 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q35 _ (fun i => q74 i + 1) (@Transfer.Prog.models_empty q73) (@Transfer.Prog.rep_read q73 _ _ _ _ _
                  (@instAddHy._proof_1 ℕ instAddNat k 1) _ (@Transfer.Prog.models_push q73 _ _ _ _ _ _ _ q76 (@Transfer.tr_std q73 ℕ _))) :); have q78 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q77 :);
                  have q79 := (@Transfer.Prog.fits q73 ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin (ρ.2 + 1)) (fun ρ => Fin.last ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty k) (Stop k) (fun i =>
                  ⟨PUnit.unit, q74 i⟩) q76 q78 :); (Transfer.doneBase q73 _ q79 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q73 Type ℕ) q80 :)
                let q88 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Stop k)
                have q126 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q124 := (fun
                  (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 p q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ p _ q2 q5 q3 :); have q7 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q6 :); have q123 := (fun
                  (q8 : Reidx q1) (q9 : ∀ (i : ShelfModel.Sample), 0 ≤ q2 (q8.run i)) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ p _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :);
                  have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 1 _ (fun i => 1) q10 (@Transfer.tr_std q8.stage ℝ 1) :); have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q11 :); have q122 := (fun
                  (q13 : Reidx q8.stage) (q14 : ∀ (i : ShelfModel.Sample), q2 (q8.run (q13.run i)) ≤ 1) => have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ p _ (fun i => q2 (q8.run (q13.run i)))
                  (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q8) q13) :); have q120 := (fun (q15 : ShelfModel.Sample → ℕ) (q16 : Rep q13.stage k q15) => have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                  (fixed ℕ) _ k _ q15 (@Transfer.Prog.models_empty q13.stage) q16 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast k) _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ =>
                  ℝ) q4 _ (hnatCast k) _ (fun i => Nat.cast (q15 i)) (@Transfer.Prog.models_empty q13.stage) q20 :); have q118 := (fun (q17 : ShelfModel.Sample → ℕ) (q18 : Rep q13.stage m q17) => have q24 := (Transfer.Prog.models_push _
                  (fun ρ => ℕ) (fixed ℕ) _ m _ q17 (@Transfer.Prog.models_empty q13.stage) q18 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast m) _ q24 :); have q26 := (Transfer.Prog.models_push _
                  (fun ρ => ℝ) q4 _ (hnatCast m) _ (fun i => Nat.cast (q17 i)) q23 q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (p * hnatCast m) _ (fun i => q2 (q8.run (q13.run i)) * Nat.cast (q17 i)) q21
                  (Transfer.Prog.rep_read _ _ _ _ _ q22 _ q26) :); have q28 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q27 :); have q117 := (fun (q29 : Reidx q13.stage) (q30 : ∀ (i : ShelfModel.Sample), Nat.cast (q15
                  (q29.run i)) ≤ q2 (q8.run (q13.run (q29.run i))) * Nat.cast (q17 (q29.run i))) => let q31 := (q29.stage :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q15 (q29.run i))
                  (@Transfer.Prog.models_empty q31) (Rep.reidx q16 q29) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q37 (@Transfer.tr_std q31 ℕ 1) :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _
                  (@instAddHy._proof_1 ℕ instAddNat k 1) _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q35 _ (fun i => q15 (q29.run i) + 1) (@Transfer.Prog.models_empty q31) q39 :);
                  have q41 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Stop k) _ (fun i => Fin (q15 (q29.run i) + 1))
                  (@Transfer.Prog.models_empty q31) q41 :); have q83 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q82) _ q37 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ p _ (fun i => q2 (q8.run (q13.run
                  (q29.run i)))) q37 (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q13) q29) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q17 (q29.run i)) q84 (Rep.reidx q18 q29) :);
                  have q86 := (@Transfer.Prog.models_push q31 ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℝ) × ℕ) (fun ρ => Fin (ρ.1.1.2 + 1)) (Stop k) q63 q32 (fun i => ⟨⟨⟨PUnit.unit, q15 (q29.run i)⟩, q2 (q8.run (q13.run (q29.run i)))⟩, q17
                  (q29.run i)⟩) (fun i => Fin.last (q15 (q29.run i))) q85 q83 :); have q87 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q72) _ q86 :); have q89 := (@Transfer.Prog.models_push q31 ((_ : PUnit.{1}) × Type)
                  (fun ρ => FProb ρ.2) (HDist (Stop k)) q88 (cool p m q32) (fun i => ⟨PUnit.unit, Fin (q15 (q29.run i) + 1)⟩) (fun i => Cool.Std.flow (q2 (q8.run (q13.run (q29.run i)))) (q17 (q29.run i)) (Fin.last (q15
                  (q29.run i)))) q42 q87 :); have q90 := (Transfer.Prog.rep_read _ _ _ _ _ (@HDist.measure._proof_1 (Stop k) (cool p m q32)) _ q89 :); have q91 := (@Transfer.Prog.models_push q31 ((_ : PUnit.{1}) × Type) (fun ρ =>
                  FMeasure ρ.2) (HMeasure (Stop k)) q88 q33 (fun i => ⟨PUnit.unit, Fin (q15 (q29.run i) + 1)⟩) (fun i => (Cool.Std.flow (q2 (q8.run (q13.run (q29.run i)))) (q17 (q29.run i)) (Fin.last (q15
                  (q29.run i)))).toFMeasure) q42 q90 :); have q104 := (fun (q92 : Obj.El (Stop k)) (q93 : Reidx q31) (q94 : (i : ShelfModel.Sample) → Fin (q15 (q29.run (q93.run i)) + 1)) (q95 : Rep q93.stage q92 q94) =>
                  have q96 := (@instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 2 (hnatCast (hval q92)) :); have q97 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat k 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _
                  (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ k _ _ (@Transfer.Prog.models_empty q93.stage) (@Rep.reidx q31 _ _ k _ (Rep.reidx q16 q29) q93)) (@Transfer.tr_std _ ℕ _)) :); have q98 := (Transfer.Prog.models_push _
                  (fun ρ => ℕ) (fixed ℕ) _ q35 _ (fun i => q15 (q29.run (q93.run i)) + 1) (@Transfer.Prog.models_empty q93.stage) q97 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin q35) _ q92 _ q94 q98 q95 :);
                  have q100 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q35 q92) _ q99 :); have q101 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval q92) _ (fun i => (q94 i).val)
                  (@Transfer.Prog.models_empty q93.stage) q100 :); have q102 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hval q92)) _ q101 :); have q103 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _
                  (hnatCast (hval q92)) _ (fun i => Nat.cast (q94 i).val) (@Transfer.Prog.models_empty q93.stage) q102 :); (Transfer.Prog.rep_read _ _ _ _ _ q96 _ q103 :) :); have q105 := (opackOn_rep (Stop k) _ (fun i => hnatCast
                  (hval i) ^ 2) _ _ (fun i i_1 => Nat.cast i_1.val ^ 2) q41 (@Transfer.tr_std q31 Type ℝ) q104 q34 :); have q106 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr (Stop k) q4) _ q36 _ (fun i i_1 =>
                  Nat.cast i_1.val ^ 2) q91 q105 :); have q107 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.eval._proof_1 (Stop k) q33 q36) _ q106 :); have q108 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (heval q33 fun i =>
                  hnatCast (hval i) ^ 2) _ (fun i => (Cool.Std.flow (q2 (q8.run (q13.run (q29.run i)))) (q17 (q29.run i)) (Fin.last (q15 (q29.run i)))).eval fun i_1 => Nat.cast i_1.val ^ 2) (@Transfer.Prog.models_empty q31) q107 :);
                  have q109 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q17 (q29.run i)) (@Transfer.Prog.models_empty q31) (Rep.reidx q18 q29) :); have q110 := (Transfer.Prog.rep_read _ _ _ _ _
                  (@hnatCast._proof_1 ℝ Real.instNatCast m) _ q109 :); have q111 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hnatCast m) _ (fun i => Nat.cast (q17 (q29.run i))) q108 q110 :); have q112 := (Transfer.Prog.tr_readProp _
                  (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q111 :); have q115 := (fun (q113 : ShelfModel.Sample) => q0 (q9 (q13.run (q29.run q113))) (q14 (q29.run q113)) _ (q30 q113) :); (Transfer.doneBase q31 _ (Transfer.finish _ _ q112 q115) :) :);
                  (Transfer.dischargeProof _ _ _ fits _ q28 q117 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13.stage Type ℕ) q118 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13.stage Type ℕ) q120 :) :);
                  (Transfer.dischargeProof _ _ _ u _ q12 q122 :) :); (Transfer.dischargeProof _ _ _ l _ q7 q123 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q124 :)
                exact Transfer.doneClose _ _ q126); rename_i qc0; clear k qc0 cool_end p l u m mod fits sq D a e val; intro p l u k m fits)
  apply (Cool.Std.tail p l u m (Fin.last k)).trans
  simp [max_eq_right (sub_nonpos.mpr fits)]

end OAI.NumberTheory.EllipticRank.SAM
