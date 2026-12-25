-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Low.Shoot

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

open Obj Cable
namespace Shoot

variable {r : Reel} {q : Cold r.C} (s : Shoot q) {a b : r.sig.Wire}

set_option maxHeartbeats 4000000 in
def prev {n : ℕˢ} (i : HFin n) : HFin n :=
  (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin (delta% ρ.2)) (fun ρ => Fin (delta% (delta% ρ.1).2)) (fun ρ => ⟨if (delta% ρ.2).val = 0 then (delta% (delta% ρ.1).2) - 1 else (delta% ρ.2).val - 1, ((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       have qq1 := @ite_le_sup ℕ Nat.instLattice.toSemilatticeSup (hpb0.fst.snd - 1) (hpb0.snd.val - 1) (hpb0.snd.val = 0) (instDecidableEqNat hpb0.snd.val 0)
       have qq2 := Nat.zero_lt_of_lt (@Fin.isLt hpb0.fst.snd hpb0.snd)
       have qq3 := lt_of_le_of_lt (Nat.sub_le hpb0.snd.val 1) (@Fin.isLt hpb0.fst.snd hpb0.snd)
       exact lt_of_le_of_lt qq1 (max_lt
         (Nat.sub_lt qq2 Nat.one_pos) qq3)))) : ∀ (ρ : (ρ : (_ : PUnit.{1}) × ℕ) × Fin (delta% ρ.2)), @LT.lt ℕ Nat.instPreorder.toLT (if (delta% ρ.2).val = 0 then (delta% (delta% ρ.1).2) - 1 else (delta% ρ.2).val - 1) (delta% (delta% ρ.1).2)) ρ⟩) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin (delta% ρ.2)) (HFin n) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) i) (HFin n) (by
      (set_option backward.isDefEq.respectTransparency false in
       have qq12 := @lt_of_le_of_lt ℕ Nat.instPreorder
       have qq13 := @ite_le_sup ℕ Nat.instLattice.toSemilatticeSup
       have qq14 := @max_lt ℕ Nat.instLinearOrder
       have qq19 := fun (qq1 : ShelfModel.Stage) => have qq17 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : Rep qq1 n qq2) => have qq4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :);
         have qq5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq4 :); have qq16 := (fun (qq6 : Reidx qq1) (qq7 : (i : ShelfModel.Sample) → Fin (qq2 (qq6.run i))) (qq8 : Rep qq6.stage i qq7) =>
         have qq9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => qq2 (qq6.run i)) (@Transfer.Prog.models_empty qq6.stage) (Rep.reidx qq3 qq6) :); have qq10 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2)
         (HFin n) _ i _ qq7 qq9 qq8 :); have qq11 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq9 :); have qq15 := (@Transfer.Prog.fits qq6.stage ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => Fin ρ.1.2) (fun ρ =>
         ⟨if ρ.2.val = 0 then ρ.1.2 - 1 else ρ.2.val - 1, qq12 (qq13 (ρ.1.2 - 1) (ρ.2.val - 1) (ρ.2.val = 0)) (qq14 (Nat.sub_lt (Nat.zero_lt_of_lt ρ.2.isLt) Nat.one_pos) (qq12 (Nat.sub_le ρ.2.val 1) ρ.2.isLt))⟩) (Transfer.Prog.push
         ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (HFin n) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) i) (HFin n) (fun i => ⟨⟨PUnit.unit, qq2 (qq6.run i)⟩, qq7 i⟩) qq10 qq11 :);
         (Transfer.doneBase qq6.stage _ qq15 :) :); (Transfer.discharge _ _ (HFin n) _ _ qq5 qq16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq17 :)
       exact Transfer.doneClose _ _ qq19)))

def tick {n : ℕˢ} (i : HFin n) : ℝˢ := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin (delta% ρ.2)) (fun ρ => ℝ) (fun ρ => Nat.cast (delta% ρ.2).val) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin (delta% ρ.2)) (HFin n)
  (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) i) (fixed ℝ) (by
                                           (set_option backward.isDefEq.respectTransparency false in
                                            have qq15 := fun (qq1 : ShelfModel.Stage) => have qq13 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : Rep qq1 n qq2) => have qq4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ qq2
                                              (@Transfer.Prog.models_empty qq1) qq3 :); have qq5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq4 :); have qq12 := (fun (qq6 : Reidx qq1) (qq7 : (i : ShelfModel.Sample) → Fin (qq2
                                              (qq6.run i))) (qq8 : Rep qq6.stage i qq7) => have qq9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => qq2 (qq6.run i)) (@Transfer.Prog.models_empty qq6.stage)
                                              (Rep.reidx qq3 qq6) :); have qq10 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ i _ qq7 qq9 qq8 :); have qq11 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast ρ.2.val) _
                                              (fixed ℝ) _ qq10 (@Transfer.tr_std qq6.stage Type ℝ) :); (Transfer.doneBase qq6.stage _ qq11 :) :); (Transfer.discharge _ _ (HFin n) _ _ qq5 qq12 :) :);
                                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq13 :)
                                            exact Transfer.doneClose _ _ qq15))

section
variable {n : ℕˢ}

theorem bounds (i : HFin n) : 0 ≤ tick i ∧ tick i ≤ n := by
  (suffices q0 : ∀ {x3 : ℕ}, ∀ (x4 : Fin x3), @And (@LE.le ℝ _ 0 (Nat.cast x4.val)) (@LE.le ℝ _ (Nat.cast x4.val) (Nat.cast x3)) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q24 := fun (q10 : ShelfModel.Stage) => have q22 := (fun (q11 : ShelfModel.Sample → ℕ) (q12 : Rep q10 n q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q11 (@Transfer.Prog.models_empty q10) q12 :);
        have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q13 :); have q21 := (fun (q15 : Reidx q10) (q16 : (i : ShelfModel.Sample) → Fin (q11 (q15.run i))) (q17 : Rep q15.stage i q16) =>
        have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q11 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q12 q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2)
        (HFin n) _ i _ q16 q18 q17 :); have q20 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast ρ.2.val) _ (fixed ℝ) _ q19 (@Transfer.tr_std q15.stage Type ℝ) :); (Transfer.doneBase q15.stage _ q20 :) :); (Transfer.discharge _ _
        (HFin n) _ _ q14 q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 Type ℕ) q22 :)
      have q40 := fun (q1 : ShelfModel.Stage) => have q38 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q37 := (fun (q6 : Reidx q1) (q7 : (i : ShelfModel.Sample) → Fin (q2 (q6.run i))) (q8 : Rep q6.stage i q7) => have q9 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q6.stage) (@Transfer.tr_std q6.stage ℝ 0) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q6.run i))
        (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ i _ q7 q25 q8 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q24) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (tick i) _ (fun i => Nat.cast (q7 i).val) q9 q27 :); have q29 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (tick i) _ (fun i => Nat.cast (q7 i).val) (@Transfer.Prog.models_empty q6.stage) q27 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q25 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast n) _ (fun i => Nat.cast (q2 (q6.run i))) q30 q31 :); have q33 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q32 :); have q35 := (fun (q34 : ShelfModel.Sample) => @q0 (q2 (q6.run q34)) (q7 q34) :); have q36 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q29 q33) q35 :); (Transfer.doneBase q6.stage _ q36 :) :);
        (Transfer.discharge _ _ (HFin n) _ _ q5 q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q38 :)
      exact Transfer.doneClose _ _ q40); clear n bounds i; intro n i)
  exact ⟨by positivity, by exact_mod_cast i.isLt.le⟩

theorem tick_prev {i : HFin n} (h : tick i ≠ 0) : tick (prev i) + 1 = tick i := by
  (suffices q0 : ∀ {x4 : ℕ}, ∀ {x5 : Fin x4}, (@Not (@Eq ℝ (Nat.cast x5.val) 0)) → @Eq ℝ (@HAdd.hAdd ℝ ℝ ℝ _ (@Nat.cast ℝ _ (@Fin.val x4 (⟨if x5.val = 0 then x4 - 1 else x5.val - 1, prev._proof_1 ⟨⟨PUnit.unit, x4⟩, x5⟩⟩))) 1)
     (Nat.cast x5.val) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q5 := fun (ρ : (_ : PUnit.{1}) × ℕ) => Fin ρ.2
      have q21 := fun (q9 : ShelfModel.Stage) => have q19 := (fun (q10 : ShelfModel.Sample → ℕ) (q11 : Rep q9 n q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q10 (@Transfer.Prog.models_empty q9) q11 :);
        have q17 := (fun (q13 : Reidx q9) (q14 : (i : ShelfModel.Sample) → Fin (q10 (q13.run i))) (q15 : Rep q13.stage i q14) => have q16 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast ρ.2.val) _ (fixed ℝ) _
        (@Transfer.Prog.models_push _ _ q5 _ _ i _ q14 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ n _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q9 _ _ n q10 q11 q13)) q15) (@Transfer.tr_std q13.stage Type ℝ) :);
        (Transfer.doneBase q13.stage _ q16 :) :); (Transfer.discharge _ _ (HFin n) _ _ (Transfer.Prog.rep_readType _ q5 _ _ q12) q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9 Type ℕ) q19 :)
      have q28 := @instAddHy._proof_1 ℝ Real.instAdd (tick (prev i)) 1
      have q41 := fun (q29 : ShelfModel.Stage) => have q39 := (fun (q30 : ShelfModel.Sample → ℕ) (q31 : Rep q29 n q30) => have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q30 (@Transfer.Prog.models_empty q29) q31 :);
        have q37 := (fun (q33 : Reidx q29) (q34 : (i : ShelfModel.Sample) → Fin (q30 (q33.run i))) (q35 : Rep q33.stage (prev i) q34) => have q36 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast ρ.2.val) _ (fixed ℝ) _
        (@Transfer.Prog.models_push _ _ q5 _ _ _ _ q34 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ n _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q29 _ _ n q30 q31 q33)) q35) (@Transfer.tr_std q33.stage Type ℝ) :);
        (Transfer.doneBase q33.stage _ q36 :) :); (Transfer.discharge _ _ (HFin n) _ _ (Transfer.Prog.rep_readType _ q5 _ _ q32) q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q29 Type ℕ) q39 :)
      have q57 := fun (q43 : ShelfModel.Stage) => have q55 := (fun (q44 : ShelfModel.Sample → ℕ) (q45 : Rep q43 n q44) => have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q44 (@Transfer.Prog.models_empty q43) q45 :);
        have q53 := (fun (q47 : Reidx q43) (q48 : (i : ShelfModel.Sample) → Fin (q44 (q47.run i))) (q49 : Rep q47.stage i q48) => have q50 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q44 (q47.run i))
        (@Transfer.Prog.models_empty q47.stage) (Rep.reidx q45 q47) :); have q51 := (Transfer.Prog.models_push _ q5 (HFin n) _ i _ q48 q50 q49 :); have q52 := (@Transfer.Prog.fits q47.stage (Sigma q5) (fun ρ => Fin ρ.1.2) (fun ρ =>
        ⟨if ρ.2.val = 0 then ρ.1.2 - 1 else ρ.2.val - 1, prev._proof_1 ρ⟩) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) q5 (HFin n) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) i) (HFin n) (fun i =>
        ⟨⟨PUnit.unit, (fun i => q44 (q47.run i)) i⟩, q48 i⟩) q51 (Transfer.Prog.rep_readType _ q5 _ _ q50) :); (Transfer.doneBase q47.stage _ q52 :) :); (Transfer.discharge _ _ (HFin n) _ _
        (Transfer.Prog.rep_readType _ q5 _ _ q46) q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q43 Type ℕ) q55 :)
      have q72 := fun (q1 : ShelfModel.Stage) => have q70 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q68 := (fun (q6 : Reidx q1) (q7 : (i : ShelfModel.Sample) → Fin (q2 (q6.run i))) (q8 : Rep q6.stage i q7) => have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q6.run i))
        (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :); have q23 := (Transfer.Prog.models_push _ q5 (HFin n) _ i _ q7 q22 q8 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q21) _ q23 :);
        have q25 := (Transfer.tr_eq _ _ (tick i) _ _ _ q24 (@Transfer.tr_std q6.stage ℝ 0) :); have q66 := (fun (q26 : Reidx q6.stage) (q27 : ∀ (x19 : ShelfModel.Sample), @Not (@Eq ℝ (Nat.cast (q7 (q26.run x19)).val) 0)) =>
        have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q6.run (q26.run i))) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx (Rep.reidx q3 q6) q26) :); have q58 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q57) _ (@Transfer.Prog.models_push _ _ q5 _ _ i _ _ q42 (@Rep.reidx _ _ _ i q7 q8 q26)) :); have q59 := (Transfer.Prog.models_push _ q5 (HFin n) _ (prev i) _ (fun i => ⟨if (q7 (q26.run i)).val = 0 then q2
        (q6.run (q26.run i)) - 1 else (q7 (q26.run i)).val - 1, prev._proof_1 ⟨⟨PUnit.unit, q2 (q6.run (q26.run i))⟩, q7 (q26.run i)⟩⟩) q42 q58 :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q41) _ q59 :);
        have q61 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (tick (prev i)) _ (fun (i : ShelfModel.Sample) => Nat.cast (Fin.val (n := q2 (q6.run (q26.run i))) (⟨if Fin.val (n := q2 (q6.run (q26.run i))) (q7
        (q26.run i)) = OfNat.ofNat (nat_lit 0) then q2 (q6.run (q26.run i)) - OfNat.ofNat (nat_lit 1) else Fin.val (n := q2 (q6.run (q26.run i))) (q7 (q26.run i)) - OfNat.ofNat (nat_lit 1), prev._proof_1 (Sigma.mk (β := q5) (Sigma.mk
        (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q2 (q6.run (q26.run i)))) (q7 (q26.run i)))⟩ : Fin (q2 (q6.run (q26.run i)))))) (@Transfer.Prog.models_empty q26.stage) q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ 1 _ (fun i => 1) q61 (@Transfer.tr_std q26.stage ℝ 1) :); have q63 := (Transfer.tr_eq _ _ _ (tick i) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q28 _ q62) (@Transfer.Prog.rep_read _ _ _ _ _ _ (Transfer.doneClose _ _ q21) _
        (@Transfer.Prog.models_push _ _ q5 _ _ i _ _ q42 (@Rep.reidx _ _ _ i q7 q8 q26))) :); have q65 := (Transfer.finish _ _ q63 (fun (q64 : ShelfModel.Sample) => q0 (q27 q64)) :); (Transfer.doneBase q26.stage _ q65 :) :);
        (Transfer.dischargeProof _ _ _ h _ (Transfer.tr_not _ _ q25) q66 :) :); (Transfer.discharge _ _ (HFin n) _ _ (Transfer.Prog.rep_readType _ q5 _ _ q4) q68 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q70 :)
      exact Transfer.doneClose _ _ q72); clear n tick_prev i h; intro n i h)
  replace h : i.val ≠ 0 := by exact_mod_cast h
  simp [h,Nat.cast_sub (show 1 ≤ i.val by omega)]

set_option maxHeartbeats 4000000 in
theorem prev_bij : Function.Bijective (@prev n) := by
  suffices (∀ i j : HFin n, prev i = prev j → i = j) ∧ (∀ j : HFin n, ∃ i, prev i = j) from
    ⟨fun _ _ => this.1 _ _, this.2⟩
  (suffices q0 : ∀ {n : ℕ}, (∀ (i j : Fin n), Eq (α := Fin n) (⟨if i.val = OfNat.ofNat (nat_lit 0) then n - OfNat.ofNat (nat_lit 1) else i.val - OfNat.ofNat (nat_lit 1), prev._proof_1 (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) =>
     Fin ρ.2) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit n) i)⟩ : Fin n) (⟨if j.val = OfNat.ofNat (nat_lit 0) then n - OfNat.ofNat (nat_lit 1) else j.val - OfNat.ofNat (nat_lit 1), prev._proof_1 (Sigma.mk (β := fun
     (ρ : (_ : PUnit.{1}) × ℕ) => Fin ρ.2) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit n) j)⟩ : Fin n) → i = j) ∧ ∀ (j : Fin n), ∃ (i : Fin n), ⟨if i.val = OfNat.ofNat (nat_lit 0) then n - OfNat.ofNat
     (nat_lit 1) else i.val - OfNat.ofNat (nat_lit 1), prev._proof_1 (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => Fin ρ.2) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit n) i)⟩ = j from (by
      set_option backward.isDefEq.respectTransparency false in
      let q5 := fun (ρ : (_ : PUnit.{1}) × ℕ) => Fin ρ.2
      let q22 : ((ρ : Sigma q5) → Fin ρ.1.2) := fun ρ => ⟨if ρ.2.val = 0 then ρ.1.2 - 1 else ρ.2.val - 1, prev._proof_1 ρ⟩
      have q88 := fun (q1 : ShelfModel.Stage) => have q86 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q52 := (fun (q6 : NSA.Obj.El (HFin n)) (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → Fin (q2 (q7.run i))) (q9 : Rep q7.stage q6 q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2
        (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q30 := (fun (q15 : ShelfModel.Stage) => have q28 := (fun (q16 : ShelfModel.Sample → ℕ) (q17 : Rep q15 n q16) => have q18 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ n _ q16 (@Transfer.Prog.models_empty q15) q17 :); have q26 := (fun (q19 : Reidx q15) (q20 : (i : ShelfModel.Sample) → Fin (q16 (q19.run i))) (q21 : Rep q19.stage q6 q20) =>
        have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q16 (q19.run i)) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx q17 q19) :); have q24 := (Transfer.Prog.models_push _ q5
        (HFin n) _ q6 _ q20 q23 q21 :); have q25 := (@Transfer.Prog.fits q19.stage (Sigma q5) (fun ρ => Fin ρ.1.2) q22 (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) q5 (HFin n) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
        (fixed ℕ) Transfer.Prog.empty n) q6) (HFin n) (fun i => ⟨⟨PUnit.unit, (fun i => q16 (q19.run i)) i⟩, q20 i⟩) q24 (Transfer.Prog.rep_readType _ q5 _ _ q23) :); (Transfer.doneBase q19.stage _ q25 :) :); (Transfer.discharge _ _
        (HFin n) _ _ (Transfer.Prog.rep_readType _ q5 _ _ q18) q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15 Type ℕ) q28 :) :); have q50 := (fun (q11 : NSA.Obj.El (HFin n)) (q12 : Reidx q7.stage)
        (q13 : (i : ShelfModel.Sample) → Fin (q2 (q7.run (q12.run i)))) (q14 : Rep q12.stage q11 q13) => have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q30) _ (@Transfer.Prog.models_push _ _ q5 _ _ q6 _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ n _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ n _ (Rep.reidx q3 q7) q12)) (@Rep.reidx _ _ _ q6 q8 q9 q12)) :); have q46 := (fun (q32 : ShelfModel.Stage) => have q44 := (fun
        (q33 : ShelfModel.Sample → ℕ) (q34 : Rep q32 n q33) => have q35 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q33 (@Transfer.Prog.models_empty q32) q34 :); have q42 := (fun (q36 : Reidx q32)
        (q37 : (i : ShelfModel.Sample) → Fin (q33 (q36.run i))) (q38 : Rep q36.stage q11 q37) => have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q33 (q36.run i)) (@Transfer.Prog.models_empty q36.stage)
        (Rep.reidx q34 q36) :); have q40 := (Transfer.Prog.models_push _ q5 (HFin n) _ q11 _ q37 q39 q38 :); have q41 := (@Transfer.Prog.fits q36.stage (Sigma q5) (fun ρ => Fin ρ.1.2) q22 (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) q5
        (HFin n) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) q11) (HFin n) (fun i => ⟨⟨PUnit.unit, (fun i => q33 (q36.run i)) i⟩, q37 i⟩) q40 (Transfer.Prog.rep_readType _ q5 _ _ q39) :);
        (Transfer.doneBase q36.stage _ q41 :) :); (Transfer.discharge _ _ (HFin n) _ _ (Transfer.Prog.rep_readType _ q5 _ _ q35) q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q32 Type ℕ) q44 :) :);
        have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q46) _ (@Transfer.Prog.models_push _ _ q5 _ _ q11 _ q13 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ n _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx _ _ _ n _ (Rep.reidx q3 q7) q12)) q14) :); have q48 := (Transfer.tr_eq _ _ (prev q6) (prev q11) _ _ q31 q47 :); have q49 := (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx q9 q12) q14 :); (Transfer.tr_arrow _ _ _ _ q48 q49 :) :);
        (Transfer.tr_all (HFin n) _ (fun j => prev q6 = prev j → q6 = j) (fun (i : ShelfModel.Sample) (j : Fin (q2 (q7.run i))) => Eq (α := Fin (q2 (q7.run i))) (⟨if (q8 i).val = OfNat.ofNat (nat_lit 0) then q2 (q7.run i) - OfNat.ofNat
        (nat_lit 1) else (q8 i).val - OfNat.ofNat (nat_lit 1), prev._proof_1 (Sigma.mk (β := q5) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q2 (q7.run i))) (q8 i))⟩ : Fin (q2 (q7.run i))) (⟨if j.val = OfNat.ofNat
        (nat_lit 0) then q2 (q7.run i) - OfNat.ofNat (nat_lit 1) else j.val - OfNat.ofNat (nat_lit 1), prev._proof_1 (Sigma.mk (β := q5) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q2 (q7.run i))) j)⟩ : Fin (q2
        (q7.run i))) → q8 i = j) (Transfer.Prog.rep_readType _ q5 _ _ q10) q50 :) :); have q53 := (Transfer.tr_all (HFin n) _ (fun i => ∀ (j : NSA.Obj.El (HFin n)), prev i = prev j → i = j) (fun (i : ShelfModel.Sample) (i_1 : Fin (q2 i)) =>
        ∀ (j : Fin (q2 i)), Eq (α := Fin (q2 i)) (⟨if i_1.val = OfNat.ofNat (nat_lit 0) then q2 i - OfNat.ofNat (nat_lit 1) else i_1.val - OfNat.ofNat (nat_lit 1), prev._proof_1 (Sigma.mk (β := q5) (Sigma.mk (β := fun (ρ : PUnit.{1}) =>
        ℕ) PUnit.unit (q2 i)) i_1)⟩ : Fin (q2 i)) (⟨if j.val = OfNat.ofNat (nat_lit 0) then q2 i - OfNat.ofNat (nat_lit 1) else j.val - OfNat.ofNat (nat_lit 1), prev._proof_1 (Sigma.mk (β := q5) (Sigma.mk (β := fun (ρ : PUnit.{1}) =>
        ℕ) PUnit.unit (q2 i)) j)⟩ : Fin (q2 i)) → i_1 = j) (Transfer.Prog.rep_readType _ q5 _ _ q4) q52 :); have q82 := (fun (q54 : NSA.Obj.El (HFin n)) (q55 : Reidx q1) (q56 : (i : ShelfModel.Sample) → Fin (q2 (q55.run i)))
        (q57 : Rep q55.stage q54 q56) => have q58 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q55.run i)) (@Transfer.Prog.models_empty q55.stage) (Rep.reidx q3 q55) :); have q80 := (fun (q59 : NSA.Obj.El
        (HFin n)) (q60 : Reidx q55.stage) (q61 : (i : ShelfModel.Sample) → Fin (q2 (q55.run (q60.run i)))) (q62 : Rep q60.stage q59 q61) => have q77 := (fun (q63 : ShelfModel.Stage) => have q75 := (fun (q64 : ShelfModel.Sample → ℕ)
        (q65 : Rep q63 n q64) => have q66 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q64 (@Transfer.Prog.models_empty q63) q65 :); have q73 := (fun (q67 : Reidx q63) (q68 : (i : ShelfModel.Sample) → Fin (q64 (q67.run i)))
        (q69 : Rep q67.stage q59 q68) => have q70 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q64 (q67.run i)) (@Transfer.Prog.models_empty q67.stage) (Rep.reidx q65 q67) :);
        have q71 := (Transfer.Prog.models_push _ q5 (HFin n) _ q59 _ q68 q70 q69 :); have q72 := (@Transfer.Prog.fits q67.stage (Sigma q5) (fun ρ => Fin ρ.1.2) q22 (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) q5 (HFin n)
        (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) q59) (HFin n) (fun i => ⟨⟨PUnit.unit, (fun i => q64 (q67.run i)) i⟩, q68 i⟩) q71 (Transfer.Prog.rep_readType _ q5 _ _ q70) :);
        (Transfer.doneBase q67.stage _ q72 :) :); (Transfer.discharge _ _ (HFin n) _ _ (Transfer.Prog.rep_readType _ q5 _ _ q66) q73 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q63 Type ℕ) q75 :) :);
        have q78 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q77) _ (@Transfer.Prog.models_push _ _ q5 _ _ q59 _ q61 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ n _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx _ _ _ n _ (Rep.reidx q3 q55) q60)) q62) :); (Transfer.tr_eq _ _ (prev q59) _ _ _ q78 (Rep.reidx q57 q60) :) :); (Transfer.tr_ex (HFin n) _ (fun i => prev i = q54) (fun i i_1 => ⟨if i_1.val = 0 then q2
        (q55.run i) - 1 else i_1.val - 1, prev._proof_1 ⟨⟨PUnit.unit, q2 (q55.run i)⟩, i_1⟩⟩ = q56 i) (Transfer.Prog.rep_readType _ q5 _ _ q58) q80 :) :); have q83 := (Transfer.tr_all (HFin n) _ (fun j => ∃ i, prev i = j) (fun i j =>
        ∃ i_1, ⟨if i_1.val = 0 then q2 i - 1 else i_1.val - 1, prev._proof_1 ⟨⟨PUnit.unit, q2 i⟩, i_1⟩⟩ = j) (Transfer.Prog.rep_readType _ q5 _ _ q4) q82 :); have q85 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q53 q83) (fun
        (q84 : ShelfModel.Sample) => @q0 (q2 q84)) :); (Transfer.doneBase q1 _ q85 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q86 :)
      exact Transfer.doneClose _ _ q88); clear n prev_bij; intro n)
  constructor
  · simp only [Fin.ext_iff]; intros; split_ifs at * <;> omega
  · intro j
    refine ⟨⟨if j.val + 1 = n then 0 else j.val + 1,by split <;> omega⟩,?_⟩
    rw [Fin.ext_iff]
    simp only; by_cases e : j.val + 1 = n
    · simp [e]; omega
    · simp [e]

theorem tick_zero (h : 0 < n) : ∃ i : HFin n, ∀ j, tick j = 0 ↔ i = j := by
  (suffices q0 : ∀ {x3 : ℕ}, (@LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) x3) → @Exists (Fin x3) (fun (i : Fin x3) => ∀ (j : Fin x3), @Iff (@Eq ℝ (Nat.cast j.val) 0) (i = j)) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q48 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :); have q46 := (fun (q2 : ShelfModel.Sample → ℕ)
        (q3 : Rep q1 n q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q5 :); have q45 := (fun (q7 : Reidx q1)
        (q8 : ∀ (i : ShelfModel.Sample), 0 < q2 (q7.run i)) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :);
        have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q9 :); have q41 := (fun (q11 : NSA.Obj.El (HFin n)) (q12 : Reidx q7.stage) (q13 : (i : ShelfModel.Sample) → Fin (q2 (q7.run (q12.run i))))
        (q14 : Rep q12.stage q11 q13) => have q39 := (fun (q15 : NSA.Obj.El (HFin n)) (q16 : Reidx q12.stage) (q17 : (i : ShelfModel.Sample) → Fin (q2 (q7.run (q12.run (q16.run i))))) (q18 : Rep q16.stage q15 q17) => have q33 := (fun
        (q19 : ShelfModel.Stage) => have q31 := (fun (q20 : ShelfModel.Sample → ℕ) (q21 : Rep q19 n q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q20 (@Transfer.Prog.models_empty q19) q21 :);
        have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q22 :); have q30 := (fun (q24 : Reidx q19) (q25 : (i : ShelfModel.Sample) → Fin (q20 (q24.run i))) (q26 : Rep q24.stage q15 q25) =>
        have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q20 (q24.run i)) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx q21 q24) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2)
        (HFin n) _ q15 _ q25 q27 q26 :); have q29 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast ρ.2.val) _ (fixed ℝ) _ q28 (@Transfer.tr_std q24.stage Type ℝ) :); (Transfer.doneBase q24.stage _ q29 :) :); (Transfer.discharge _ _
        (HFin n) _ _ q23 q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19 Type ℕ) q31 :) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q7.run (q12.run (q16.run i))))
        (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q12) q16) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ q15 _ q17 q34 q18 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q33) _ q35 :); have q37 := (Transfer.tr_eq _ _ (tick q15) _ _ _ q36 (@Transfer.tr_std q16.stage ℝ 0) :); (Transfer.tr_iff _ _ _ _ q37 (@Transfer.tr_eq _ _ _ q11 q15 _ q17
        (@Rep.reidx _ _ _ q11 q13 q14 q16) q18) :) :); (Transfer.tr_all (HFin n) _ (fun j => tick j = 0 ↔ q11 = j) (fun (i : ShelfModel.Sample) => fun (j : Fin (q2 (q7.run (q12.run i)))) => @Iff (@Eq ℝ (Nat.cast j.val) 0) (q13 i = j))
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ n _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ n _ (Rep.reidx q3 q7) q12))) q39 :) :); have q42 := (Transfer.tr_ex (HFin n) _ (fun i =>
        ∀ (j : NSA.Obj.El (HFin n)), tick j = 0 ↔ i = j) (fun (i : ShelfModel.Sample) => fun (x16 : Fin (q2 (q7.run i))) => ∀ (j : Fin (q2 (q7.run i))), @Iff (@Eq ℝ (Nat.cast j.val) 0) (x16 = j)) q10 q41 :);
        have q44 := (Transfer.finish _ _ q42 (fun (q43 : ShelfModel.Sample) => q0 (q8 q43)) :); (Transfer.doneBase q7.stage _ q44 :) :); (Transfer.dischargeProof _ _ _ h _ q6 q45 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q46 :)
      exact Transfer.doneClose _ _ q48); clear n tick_zero h; intro n h)
  exact ⟨⟨0,h⟩,fun j => by simp [Fin.ext_iff,eq_comm]⟩

theorem legal_prev : Legal (@prev n) := (show IsInternal _ from by (set_option backward.isDefEq.respectTransparency false in
                                                                    let q10 := Arr (HFin n) (HFin n)
                                                                    have q55 := fun (q1 : ShelfModel.Stage) => have q53 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                      (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q6 := (Transfer.Prog.models_push _
                                                                      (fun ρ => Type) (GermKit.U.standard Type) _ (HFin n) _ (fun i => Fin (q2 i)) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                      Type) (GermKit.U.standard Type) _ (HFin n) _ (fun i => Fin (q2 i)) q6 q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q47 := (fun
                                                                      (q9 : NSA.Obj.El q10) (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → Fin (q2 (q11.run i)) → Fin (q2 (q11.run i))) (q13 : Rep q11.stage q9 q12) =>
                                                                      have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q3 q11) :);
                                                                      have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q14 :); have q45 := (fun (q16 : NSA.Obj.El (HFin n)) (q17 : Reidx q11.stage)
                                                                      (q18 : (i : ShelfModel.Sample) → Fin (q2 (q11.run (q17.run i)))) (q19 : Rep q17.stage q16 q18) => have q35 := (fun (q20 : ShelfModel.Stage) => have q33 := (fun
                                                                      (q21 : ShelfModel.Sample → ℕ) (q22 : Rep q20 n q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q21 (@Transfer.Prog.models_empty q20) q22 :);
                                                                      have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q23 :); have q32 := (fun (q25 : Reidx q20) (q26 : (i : ShelfModel.Sample) → Fin (q21 (q25.run i)))
                                                                      (q27 : Rep q25.stage q16 q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q21 (q25.run i)) (@Transfer.Prog.models_empty q25.stage)
                                                                      (Rep.reidx q22 q25) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ q16 _ q26 q28 q27 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                      Fin ρ.2) _ _ q28 :); have q31 := (@Transfer.Prog.fits q25.stage ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => Fin ρ.1.2) (fun ρ =>
                                                                      ⟨if ρ.2.val = 0 then ρ.1.2 - 1 else ρ.2.val - 1, prev._proof_1 ρ⟩) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (HFin n)
                                                                      (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) q16) (HFin n) (fun i => ⟨⟨PUnit.unit, (fun i => q21 (q25.run i)) i⟩, q26 i⟩) q29 q30 :);
                                                                      (Transfer.doneBase q25.stage _ q31 :) :); (Transfer.discharge _ _ (HFin n) _ _ q24 q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20 Type ℕ) q33 :) :);
                                                                      have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q11.run (q17.run i))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx
                                                                      (Rep.reidx q3 q11) q17) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ q16 _ q18 q36 q19 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                      (Transfer.doneClose _ _ q35) _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin n) _ (fun i => Fin (q2 (q11.run
                                                                      (q17.run i)))) (@Transfer.Prog.models_empty q17.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q36) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                      (GermKit.U.standard Type) _ (HFin n) _ (fun i => Fin (q2 (q11.run (q17.run i)))) q39 (@Transfer.Prog.rep_readType _ _ _ _ _ q36) :);
                                                                      have q41 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q10 _ q9 _ (fun i => q12 (q17.run i)) q40 (Rep.reidx q13 q17) :); have q42 := (Transfer.Prog.models_push _
                                                                      (fun ρ => ρ.1.1.2) (HFin n) _ q16 _ q18 q41 q19 :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (HFin n) (HFin n) q9 q16) _ q42 :); (Transfer.tr_eq _ _
                                                                      (prev q16) (ieval q9 q16) _ _ q38 q43 :) :); (Transfer.tr_all (HFin n) _ (fun i => prev i = ieval q9 i) (fun i i_1 => ⟨if i_1.val = 0 then q2
                                                                      (q11.run i) - 1 else i_1.val - 1, prev._proof_1 ⟨⟨PUnit.unit, q2 (q11.run i)⟩, i_1⟩⟩ = q12 i i_1) q15 q45 :) :); have q48 := (Transfer.tr_ex q10 _ (fun g =>
                                                                      ∀ (i : NSA.Obj.El (HFin n)), prev i = ieval g i) (fun i g => ∀ (i_1 : Fin (q2 i)), ⟨if i_1.val = 0 then q2 i - 1 else i_1.val - 1, prev._proof_1
                                                                      ⟨⟨PUnit.unit, q2 i⟩, i_1⟩⟩ = g i_1) q8 q47 :); have q51 := (fun (q49 : ShelfModel.Sample) => @AutoInt.solve (Fin (q2 q49)) (Fin (q2 q49)) (fun i =>
                                                                      ⟨if i.val = 0 then q2 q49 - 1 else i.val - 1, prev._proof_1 ⟨⟨PUnit.unit, q2 q49⟩, i⟩⟩) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q48 q51) :) :);
                                                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q53 :)
                                                                    exact AutoInt.of_spec (Transfer.doneClose _ _ q55))).legal
theorem legal_tick : Legal (@tick n) := (show IsInternal _ from by (set_option backward.isDefEq.respectTransparency false in
                                                                    have q53 := fun (q1 : ShelfModel.Stage) => have q51 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                      (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q6 := (Transfer.Prog.models_push _
                                                                      (fun ρ => Type) (GermKit.U.standard Type) _ (HFin n) _ (fun i => Fin (q2 i)) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                      Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q6 (@Transfer.tr_std q1 Type ℝ) :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :);
                                                                      have q45 := (fun (q9 : NSA.Obj.El (Arr (HFin n) (fixed ℝ))) (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → Fin (q2 (q10.run i)) → ℝ) (q12 : Rep q10.stage q9 q11) =>
                                                                      have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q10.run i)) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q3 q10) :);
                                                                      have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q13 :); have q43 := (fun (q15 : NSA.Obj.El (HFin n)) (q16 : Reidx q10.stage)
                                                                      (q17 : (i : ShelfModel.Sample) → Fin (q2 (q10.run (q16.run i)))) (q18 : Rep q16.stage q15 q17) => have q33 := (fun (q19 : ShelfModel.Stage) => have q31 := (fun
                                                                      (q20 : ShelfModel.Sample → ℕ) (q21 : Rep q19 n q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q20 (@Transfer.Prog.models_empty q19) q21 :);
                                                                      have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q22 :); have q30 := (fun (q24 : Reidx q19) (q25 : (i : ShelfModel.Sample) → Fin (q20 (q24.run i)))
                                                                      (q26 : Rep q24.stage q15 q25) => have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q20 (q24.run i)) (@Transfer.Prog.models_empty q24.stage)
                                                                      (Rep.reidx q21 q24) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ q15 _ q25 q27 q26 :); have q29 := (Transfer.Prog.fits _ (fun ρ => ℝ)
                                                                      (fun ρ => Nat.cast ρ.2.val) _ (fixed ℝ) _ q28 (@Transfer.tr_std q24.stage Type ℝ) :); (Transfer.doneBase q24.stage _ q29 :) :); (Transfer.discharge _ _
                                                                      (HFin n) _ _ q23 q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19 Type ℕ) q31 :) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                      (fixed ℕ) _ n _ (fun i => q2 (q10.run (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q3 q10) q16) :);
                                                                      have q35 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ q15 _ q17 q34 q18 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                      (Transfer.doneClose _ _ q33) _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin n) _ (fun i => Fin (q2 (q10.run
                                                                      (q16.run i)))) (@Transfer.Prog.models_empty q16.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q34) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                      (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q37 (@Transfer.tr_std q16.stage Type ℝ) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr
                                                                      (HFin n) (fixed ℝ)) _ q9 _ (fun i => q11 (q16.run i)) q38 (Rep.reidx q12 q16) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2)
                                                                      (HFin n) _ q15 _ q17 q39 q18 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (HFin n) (fixed ℝ) q9 q15) _ q40 :); (Transfer.tr_eq _ _ (tick q15)
                                                                      (ieval q9 q15) _ _ q36 q41 :) :); (Transfer.tr_all (HFin n) _ (fun i => tick i = ieval q9 i) (fun i i_1 => Nat.cast i_1.val = q11 i i_1) q14 q43 :) :);
                                                                      have q46 := (@Transfer.tr_ex q1 (Arr (HFin n) (fixed ℝ)) (fun i => Fin (q2 i) → ℝ) (fun g => ∀ (i : NSA.Obj.El (HFin n)), tick i = ieval g i) (fun i g => ∀ (i_1 : Fin
                                                                      (q2 i)), Nat.cast i_1.val = g i_1) q8 q45 :); have q49 := (fun (q47 : ShelfModel.Sample) => @AutoInt.solve (Fin (q2 q47)) ℝ (fun i => Nat.cast i.val) :);
                                                                      (Transfer.doneBase q1 _ (Transfer.finish _ _ q46 q49) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q51 :)
                                                                    exact AutoInt.of_spec (Transfer.doneClose _ _ q53))).legal
end

def budget (j : s.J) := s.start + 16 + 64 * tick j

theorem old {i j : s.J} (h : tick i ≤ tick j) : s.budget i ≤ s.budget j := by
  unfold budget
  linarith

theorem pos_budget (j) : 0 ≤ s.budget j := by
  unfold budget; linarith [s.nonneg,(bounds j).1]

theorem legal_budget : Legal s.budget := by unfold budget; exact fun I => plot_fun fun J r_1 x a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ)
  (fun ρ => ℝ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty (s.start + 16)) J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push
  ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty 64) J) (Plot.app (legal_tick J) ‹Plot x›))))

theorem budget_ok (j) : s.budget j ≼ q.A := by
  have : 1 ≼ (s.n : ℝˢ) := by (set_option backward.isDefEq.respectTransparency false in
                               have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                               have qq3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                               have qq4 := @Iff.mp _ (¬Tropic.Cmp { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq3 } (Scale.v r.L) (hnatCast s.n)
                                 (Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq3 })) (@Iff.refl _) (@long r q s)
                               have qq5 := Tropic.spot_intro ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq3 })
                                 ({ base := 5, env := Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq3 } 0 (fun h => hnatCast s.n) fun h =>
                                      Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq3 } }) 0 (hnatCast s.n) 5 rfl rfl
                               have qq6 := Tropic.spot_intro ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq3 })
                                 ({ base := 5, env := Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq3 } 0 (fun h => hnatCast s.n) fun h =>
                                      Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq3 } }) 1
                                 (Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq3 }) 5 rfl rfl
                               have qq9 := Tropic.checked ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq3 })
                                 ({ base := 5, env := Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq3 } 0 (fun h => hnatCast s.n) fun h =>
                                      Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq3 } }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                 (Nat.pow 5 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 1))))) 5 rfl rfl
                               have qq11 := fun (qq1 : @Not (@Grow (Hy ℝ) _ _ 2 1 (hnatCast s.n))) => have qq7 := (Tropic.Step.cmp_z ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq3 })
                                 (Tropic.Step.two { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq3 }) (Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq3 })
                                 (hnatCast s.n) qq1 :); have qq8 := (Tropic.Mag.strong _ _ (Tropic.Step.two { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq3 }) _ _ _ qq6 _ _ qq5 qq4 qq7 :);
                                 have qq10 := (Tropic.Mag.forceOut _ _ _ (Tropic.Step.two { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq3 }) _ _ qq5 _ _ qq6 qq1 (Tropic.Step.cmp_z _ _ _ _ qq4) _ qq8 qq9 :);
                                 (Tropic.Mag.finish _ _ qq10 :)
                               exact Classical.byContradiction qq11)
  unfold budget; (set_option backward.isDefEq.respectTransparency false in
                  have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                  have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 14)
                  have qq4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 62)
                  let qq5 := s.start + 16 + 64 * tick j
                  have qq7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                  let qq8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq7 }
                  let qq9 := Tropic.Step.one qq8
                  have qq11 := fun (qq6 : Tropic.Good qq8 false false qq9) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true qq6)
                  let qq12 := Tropic.Step.two qq8
                  let qq13 : (Hy ℝ) := hnatCast s.n
                  have qq14 := Tropic.Step.cmp_link qq8 qq12 qq13 q.A (@short r q s) (Tropic.Step.cmp_link _ qq12 qq9 qq13 this qq11)
                  let qq16 := Tropic.Op.sub qq8 (tick j) qq13
                  let qq17 : (Tropic.Basis qq8) := { base := 427, env := Tropic.fork qq8 4 (Tropic.fork qq8 1 (Tropic.fork qq8 0 (fun h => q.A) fun h => qq5) (Tropic.fork qq8 2 (fun h => qq13) (Tropic.fork qq8 3 (fun h => qq16) fun h =>
                                                       16))) (Tropic.fork qq8 6 (Tropic.fork qq8 5 (fun h => qq9) fun h => s.start) (Tropic.fork qq8 7 (fun h => s.start + 16) (Tropic.fork qq8 8 (fun h => 64 * tick j) fun h => tick j))) }
                  have qq18 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro qq8 qq17 4 16 427 rfl rfl) _ _ (Tropic.spot_intro qq8 qq17 5 qq9 427 rfl rfl) _ _ (Tropic.Op.castRow qq8 16)
                  have qq19 := Tropic.spot_intro qq8 qq17 7 (s.start + 16) 427 rfl rfl
                  have qq20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq8 qq17 6 s.start 427 rfl rfl) _ _ (Tropic.spot_intro qq8 qq17 4 16 427 rfl rfl) _ _ qq19 rfl
                  have qq21 := Tropic.Lin.rzPlus _ _ _ qq18 _ (Tropic.Lin.rzNeg _ _ _ qq20)
                  have qq22 := Tropic.spot_intro qq8 qq17 8 (64 * tick j) 427 rfl rfl
                  have qq23 := Tropic.spot_intro qq8 qq17 9 (tick j) 427 rfl rfl
                  have qq24 := Tropic.Op.scaleMul qq8 64 (tick j) (64 * tick j) 1 64 rfl (Tropic.Op.castRow qq8 64)
                  have qq25 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg qq8 qq17 _ (@Tropic.Lin.radd qq8 qq17 qq16 _ (@Tropic.spot_intro qq8 qq17 3 qq16 427 rfl rfl) qq13 _ (@Tropic.spot_intro qq8 qq17 2 qq13 427 rfl rfl) _ _ qq23
                    (@Tropic.Op.subRow qq8 _ qq13))) 64
                  have qq26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq8 qq17 _ (@Tropic.Lin.radd qq8 qq17 _ _ qq19 _ _ qq22 qq5 _ (@Tropic.spot_intro qq8 qq17 1 qq5 427 rfl rfl) rfl)) _ qq25
                  have qq27 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rscale _ _ _ _ qq22 _ _ qq23 _ _ qq24) _ qq26
                  have qq28 := Tropic.Lin.ofZero _ _ false qq5 _ (Tropic.Lin.rzPlus _ _ _ qq21 _ qq27)
                  have qq30 := Tropic.Mag.weak _ _ _ qq12 _ _ (Tropic.spot_intro qq8 qq17 2 qq13 427 rfl rfl) _ _ (Tropic.spot_intro qq8 qq17 0 q.A 427 rfl rfl) (@short r q s) (Tropic.Step.cmp_link _ qq12 qq9 qq13 this qq11)
                    (Tropic.Mag.rootMark qq8 qq12)
                  have qq56 := Tropic.Lin.ofGood _ _ true qq16 false _ _ qq23 (And.left (@bounds s.n j))
                  have qq69 := Tropic.checked qq8 qq17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 427 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 427 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                    (Nat.pow 427 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 427 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 427 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 427 1)))) (Tropic.Pack.plus
                    (Tropic.Pack.spot (Nat.pow 427 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 427 3))))))) 427 rfl rfl
                  have qq71 := fun (qq1 : ¬Grow 2 qq5 q.A) => have qq33 := (fun (qq29 : Tropic.Cmp qq8 qq12 qq5 qq9) => have qq31 := (Tropic.Mag.plus _ _ _ _ qq30 _ (@Tropic.Mag.plus qq8 qq17 qq12 _
                    (@Tropic.Mag.weak qq8 qq17 qq12 qq12 qq9 _ (Tropic.spot_intro qq8 qq17 5 qq9 427 rfl rfl) qq13 _ (Tropic.spot_intro qq8 qq17 2 qq13 427 rfl rfl) this qq11 (Tropic.Mag.rootMark qq8 qq12)) _
                    (@Tropic.Mag.weak qq8 qq17 qq12 qq12 qq5 _ (Tropic.spot_intro qq8 qq17 1 qq5 427 rfl rfl) qq9 _ (Tropic.spot_intro qq8 qq17 5 qq9 427 rfl rfl) qq29 (@Tropic.Step.cmp_z qq8 qq12 qq5 _ qq1)
                    (Tropic.Mag.rootMark qq8 qq12))) :); have qq32 := (Tropic.Mag.forceOut _ _ _ qq12 _ _ (Tropic.spot_intro qq8 qq17 0 q.A 427 rfl rfl) _ _ (Tropic.spot_intro qq8 qq17 1 qq5 427 rfl rfl) qq1 qq14 _ qq31
                    (@Tropic.checked qq8 qq17 _ 427 rfl rfl) :); (Tropic.Mag.finish _ _ qq32 :) :); have qq34 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq8 qq17 5 qq9 427 rfl rfl) qq33 :);
                    have qq35 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 427 5)) qq34 16 :); have qq41 := (fun (qq36 : Tropic.Cmp qq8 qq12 qq5 s.start) => have qq37 := (Tropic.Step.cmp_link _ _ _ _ qq36
                    (Tropic.Step.cmp_z qq8 qq12 qq5 q.A qq1) :); have qq38 := (Tropic.Mag.weak _ _ _ qq12 _ _ (Tropic.spot_intro qq8 qq17 6 s.start 427 rfl rfl) _ _ (Tropic.spot_intro qq8 qq17 0 q.A 427 rfl rfl) (@start_ok r q s) qq37
                    (Tropic.Mag.rootMark qq8 qq12) :); have qq39 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq8 qq17 1 qq5 427 rfl rfl) _ _ (Tropic.spot_intro qq8 qq17 6 s.start 427 rfl rfl) qq36
                    (Tropic.Step.cmp_z qq8 qq12 qq5 q.A qq1) (Tropic.Mag.rootMark qq8 qq12) :); have qq40 := (Tropic.Mag.forceOut _ _ _ qq12 _ _ (Tropic.spot_intro qq8 qq17 0 q.A 427 rfl rfl) _ _
                    (Tropic.spot_intro qq8 qq17 1 qq5 427 rfl rfl) qq1 qq14 _ (Tropic.Mag.plus _ _ _ _ qq38 _ qq39) (@Tropic.checked qq8 qq17 _ 427 rfl rfl) :); (Tropic.Mag.finish _ _ qq40 :) :);
                    have qq42 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq8 qq17 6 s.start 427 rfl rfl) qq41 :); have qq45 := (fun (qq43 : Tropic.Cmp qq8 qq12 qq5 qq13) => Tropic.Mag.finish _ _
                    (@Tropic.Mag.forceOut qq8 qq17 qq12 qq12 _ _ (Tropic.spot_intro qq8 qq17 0 q.A 427 rfl rfl) qq5 _ (Tropic.spot_intro qq8 qq17 1 qq5 427 rfl rfl) qq1 qq14 _ (@Tropic.Mag.plus qq8 qq17 qq12 _ qq30 _
                    (@Tropic.Mag.weak qq8 qq17 qq12 qq12 qq5 _ (Tropic.spot_intro qq8 qq17 1 qq5 427 rfl rfl) qq13 _ (Tropic.spot_intro qq8 qq17 2 qq13 427 rfl rfl) qq43 (Tropic.Step.cmp_z qq8 qq12 qq5 q.A qq1)
                    (Tropic.Mag.rootMark qq8 qq12))) (@Tropic.checked qq8 qq17 _ 427 rfl rfl)) :); have qq46 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq8 qq17 2 qq13 427 rfl rfl) qq45 :);
                    have qq47 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 427 2)) qq46 64 :); have qq53 := (fun (qq15 : ¬Tropic.Cmp qq8 qq12 qq5 qq16) => have qq48 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                    (Tropic.spot_intro qq8 qq17 3 qq16 427 rfl rfl) qq15 :); have qq49 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 427 3)) qq48 64 :); have qq50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                    (Nat.pow 427 6)) qq42 _ (Tropic.Lin.plus _ _ _ _ _ qq47 _ qq49) :); have qq51 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ qq28 _ qq35) _ qq50 :); (Tropic.Lin.finish qq8 qq17 false qq5 false (Tropic.Pack.spot
                    (Nat.pow 427 1)) (@Tropic.spot_intro qq8 _ 1 qq5 427 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 427 4)) 1)
                    (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 427 5)) 16))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 427 6)) (Tropic.Pack.spot (Nat.pow 427 4))) (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 427 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 427 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 427 9)) 64)))
                    (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 427 7)) (Tropic.Pack.spot (Nat.pow 427 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 427 1))))) (Tropic.Pack.times
                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 427 3)) (Tropic.Pack.spot (Nat.pow 427 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 427 9))))) 64)))) (Tropic.Pack.times
                    (Tropic.Pack.spot (Nat.pow 427 5)) 16)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 427 6)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 427 2)) 64) (Tropic.Pack.times (Tropic.Pack.spot
                    (Nat.pow 427 3)) 64)))) qq51 0 (@Tropic.checked qq8 qq17 _ 427 rfl rfl) (Tropic.Step.cmp_z qq8 qq12 qq5 q.A qq1) :) :); have qq54 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq8 qq17 1 qq5 427 rfl rfl) _ _
                    (Tropic.spot_intro qq8 qq17 3 qq16 427 rfl rfl) (Classical.byContradiction qq53) (Tropic.Step.cmp_z qq8 qq12 qq5 q.A qq1) (Tropic.Mag.rootMark qq8 qq12) :); have qq63 := (fun (qq60 : Tropic.Good qq8 true false qq16) =>
                    have qq61 := (Tropic.Step.sign_zero _ _ qq60 (@Iff.mp _ _ (@Tropic.Op.leSub qq8 _ qq13) (@And.right _ _ (@bounds s.n j))) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq53)
                    (Tropic.Step.cmp_z qq8 qq12 qq5 q.A qq1) qq61 :) :); have qq65 := (fun (qq55 : ¬Tropic.Cmp qq8 qq12 qq16 qq13) => have qq57 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                    (Tropic.spot_intro qq8 qq17 2 qq13 427 rfl rfl) qq55 :); have qq58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 427 9)) qq56 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 427 2))) qq57 :);
                    have qq59 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq8 qq17 _ qq16 _ (@Tropic.Lin.radd qq8 qq17 qq16 _ (Tropic.spot_intro qq8 qq17 3 qq16 427 rfl rfl) qq13 _
                    (Tropic.spot_intro qq8 qq17 2 qq13 427 rfl rfl) _ _ qq23 (@Tropic.Op.subRow qq8 _ qq13))) _ qq58 :); (Tropic.Lin.finish qq8 qq17 true qq16 false (Tropic.Pack.spot (Nat.pow 427 3))
                    (Tropic.spot_intro qq8 qq17 3 qq16 427 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 427 3)) (Tropic.Pack.spot (Nat.pow 427 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                    (Nat.pow 427 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 427 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 427 2))))) qq59 0 (@Tropic.checked qq8 qq17 _ 427 rfl rfl) qq63 :) :);
                    have qq66 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq53) (Tropic.Step.cmp_z qq8 qq12 qq5 q.A qq1) :); have qq67 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq8 qq17 3 qq16 427 rfl rfl) _ _
                    (Tropic.spot_intro qq8 qq17 2 qq13 427 rfl rfl) (Classical.byContradiction qq65) qq66 (Tropic.Mag.rootMark qq8 qq12) :); have qq68 := (Tropic.Mag.plus _ _ _ _ qq30 _ (Tropic.Mag.plus _ _ _ _ qq54 _ qq67) :);
                    have qq70 := (Tropic.Mag.forceOut _ _ _ qq12 _ _ (Tropic.spot_intro qq8 qq17 0 q.A 427 rfl rfl) _ _ (Tropic.spot_intro qq8 qq17 1 qq5 427 rfl rfl) qq1 qq14 _ qq68 qq69 :); (Tropic.Mag.finish _ _ qq70 :)
                  exact Classical.byContradiction qq71)

theorem edge_fast {U : r.C.Zone r.tape.wire} (hU : Quick q.toCompiler s.start U)
    {P : Probe} {A : P → r.sig.Wire} (hA : Legal A) :
    q.Fast (fun _ => s.start + 4 + 4) (fun p => edge (A p) U) :=
  (q.toCompiler.fast_pi (hg := by (set_option backward.isDefEq.respectTransparency false in
                        have qq31 := fun (qq1 : ShelfModel.Stage) => have qq29 := (fun (qq2 : ShelfModel.Sample → Type 3) (qq3 : Rep qq1 P.obj qq2) => have qq4 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                          (Type 3)) _ P.obj _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq5 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ qq2 qq4 qq3 :);
                          have qq6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq5 :); have qq23 := (fun (qq7 : NSA.Obj.El (Arr P.obj P.obj)) (qq8 : Reidx qq1) (qq9 : (i : ShelfModel.Sample) → qq2 (qq8.run i) → qq2
                          (qq8.run i)) (qq10 : Rep qq8.stage qq7 qq9) => have qq21 := (fun (qq11 : NSA.Obj.El P.obj) (qq12 : Reidx qq8.stage) (qq13 : (i : ShelfModel.Sample) → qq2 (qq8.run (qq12.run i))) (qq14 : Rep qq12.stage qq11 qq13) =>
                          have qq15 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => qq2 (qq8.run (qq12.run i))) (@Transfer.Prog.models_empty qq12.stage) (Rep.reidx
                          (Rep.reidx qq3 qq8) qq12) :); have qq16 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => qq2 (qq8.run (qq12.run i))) qq15 (Rep.reidx (Rep.reidx qq3 qq8) qq12) :);
                          have qq17 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr P.obj P.obj) _ qq7 _ (fun i => qq9 (qq12.run i)) qq16 (Rep.reidx qq10 qq12) :); have qq18 := (Transfer.Prog.models_push _ (fun ρ =>
                          ρ.1.1.2) P.obj _ qq11 _ qq13 qq17 qq14 :); have qq19 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 P.obj P.obj qq7 qq11) _ qq18 :); (Transfer.tr_eq _ _ _ (ieval qq7 qq11) _ _ qq14 qq19 :) :);
                          (Transfer.tr_all _ _ (fun i => i = ieval qq7 i) (fun i i_1 => i_1 = qq9 i i_1) (Rep.reidx qq3 qq8) qq21 :) :); have qq24 := (@Transfer.tr_ex qq1 (Arr P.obj P.obj) (fun i => qq2 i → qq2 i) (fun g =>
                          ∀ (i : NSA.Obj.El P.obj), i = ieval g i) (fun i g => ∀ (i_1 : qq2 i), i_1 = g i_1) qq6 qq23 :); have qq27 := (fun (qq25 : ShelfModel.Sample) => @AutoInt.solve (qq2 qq25) (qq2 qq25) (fun i => i) :);
                          (Transfer.doneBase qq1 _ (Transfer.finish _ _ qq24 qq27) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 4) (Type 3)) qq29 :)
                        exact AutoInt.of_spec (Transfer.doneClose _ _ qq31))) (hD := by exact fun I => plot_fun fun J r_1 x a => Plot.app (legal_J J) (Plot.app (hA J) ‹Plot x›)) (hA := by exact fun I => plot_fun fun J r_1 x a => plot_fun fun J_1 r_2 x_1 a => legal_auto r.tape.wire J_1) (fun p => p)
    (fun p (_ : Cable.J (A p)) => r.tape.wire) (fun _ _ => U) (fun _ => s.nonneg)
    (fun _ _ _ _ => hU.fast)).image (ha := by exact fun I => plot_fun fun J r_1 x a => Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_pi J) (Plot.app (legal_J J) (Plot.app (hA J) ‹Plot x›))) (plot_proof fun i => r.K.arity)) (plot_fun fun J_1 r_2 x_1 a => legal_auto r.tape.wire J_1)) (hb := by exact fun I => plot_fun fun J r_1 x a => Plot.app (legal_core J) (Plot.app (hA J) ‹Plot x›)) (hf := by exact fun I => plot_fun fun J r_1 x a => Plot.app (legal_plug J) (Plot.app (hA J) ‹Plot x›))
                                   (hg := by (set_option backward.isDefEq.respectTransparency false in
                                    have qq31 := fun (qq1 : ShelfModel.Stage) => have qq29 := (fun (qq2 : ShelfModel.Sample → Type 3) (qq3 : Rep qq1 P.obj qq2) => have qq4 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
                                      (GermKit.U.standard (Type 3)) _ P.obj _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq5 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ qq2 qq4 qq3 :);
                                      have qq6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq5 :); have qq23 := (fun (qq7 : NSA.Obj.El (Arr P.obj P.obj)) (qq8 : Reidx qq1) (qq9 : (i : ShelfModel.Sample) → qq2
                                      (qq8.run i) → qq2 (qq8.run i)) (qq10 : Rep qq8.stage qq7 qq9) => have qq21 := (fun (qq11 : NSA.Obj.El P.obj) (qq12 : Reidx qq8.stage) (qq13 : (i : ShelfModel.Sample) → qq2 (qq8.run (qq12.run i)))
                                      (qq14 : Rep qq12.stage qq11 qq13) => have qq15 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => qq2 (qq8.run (qq12.run i)))
                                      (@Transfer.Prog.models_empty qq12.stage) (Rep.reidx (Rep.reidx qq3 qq8) qq12) :); have qq16 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => qq2
                                      (qq8.run (qq12.run i))) qq15 (Rep.reidx (Rep.reidx qq3 qq8) qq12) :); have qq17 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr P.obj P.obj) _ qq7 _ (fun i => qq9 (qq12.run i)) qq16
                                      (Rep.reidx qq10 qq12) :); have qq18 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) P.obj _ qq11 _ qq13 qq17 qq14 :); have qq19 := (Transfer.Prog.rep_read _ _ _ _ _
                                      (@ieval._proof_1 P.obj P.obj qq7 qq11) _ qq18 :); (Transfer.tr_eq _ _ _ (ieval qq7 qq11) _ _ qq14 qq19 :) :); (Transfer.tr_all _ _ (fun i => i = ieval qq7 i) (fun i i_1 => i_1 = qq9 i i_1)
                                      (Rep.reidx qq3 qq8) qq21 :) :); have qq24 := (@Transfer.tr_ex qq1 (Arr P.obj P.obj) (fun i => qq2 i → qq2 i) (fun g => ∀ (i : NSA.Obj.El P.obj), i = ieval g i) (fun i g =>
                                      ∀ (i_1 : qq2 i), i_1 = g i_1) qq6 qq23 :); have qq27 := (fun (qq25 : ShelfModel.Sample) => @AutoInt.solve (qq2 qq25) (qq2 qq25) (fun i => i) :); (Transfer.doneBase qq1 _
                                      (Transfer.finish _ _ qq24 qq27) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 4) (Type 3)) qq29 :)
                                    exact AutoInt.of_spec (Transfer.doneClose _ _ qq31))) (fun p => p) _ (fun p => core (A p)) (fun p => plug (A p))

theorem wall {P : Probe} {A : P → r.sig.Wire} (hA : Legal A) :
    Rush q.toCompiler s.budget (fun p => (⊥ : Film s.hall (A p))) ∧
    Rush q.toCompiler s.budget (fun p => (⊤ : Film s.hall (A p))) := by
  have easy (j) : s.start + 4 + 4 ≤ s.budget j := by
    unfold budget; linarith [(bounds j).1]
  exact ⟨fun _ g hg _ _ => ((s.edge_fast s.den hA).pull g hg).relax (fun _ => easy _),
    fun _ g hg _ _ => ((s.edge_fast s.num hA).pull g hg).relax (fun _ => easy _)⟩

open Classical in
theorem lag_sum {f g : s.hall.J → r.G.R} (hf : Legal f) (hg : Legal g)
    (law : ∀ j, g j = if tick j = 0 then 0 else f (prev j)) :
    ∃ k, Scale.sum g + f k = Scale.sum f := by
  obtain ⟨i,e⟩ := tick_zero s.npos
  refine ⟨prev i,?_⟩
  have l : Legal (fun j => if i = j then f (prev i) else 0) := by exact fun I => plot_fun fun J r_1 x a => plot_ite (Plot.app (Plot.app (Plot.app (legal_internal_eq J) (legal_auto (HFin s.n) J)) (legal_auto i J)) ‹Plot x›) (legal_auto (f
                                                                    (prev i)) J) (legal_auto 0 J)
  rw [← Scale.sum_spike i (f (prev i)), ← Scale.sum_add hg l]
  refine Scale.sum_bij prev (by exact fun I => legal_prev I) prev_bij hf (fun j => ?_)
  rw [law]
  by_cases h : tick j = 0
  · rw [if_pos h,if_pos ((e j).mp h), (e j).mp h,zero_add]
  · rw [if_neg h,if_neg ((e j).not.mp h),add_zero]

end Shoot
