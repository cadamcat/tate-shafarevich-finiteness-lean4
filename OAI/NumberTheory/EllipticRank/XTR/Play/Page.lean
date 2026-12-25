-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Play.Fits

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096

abbrev cap := QN 503600000

/-- Integer coefficient (|·| ≤ cap) or special variance instruction. -/
abbrev Cell := HFin (cap+cap+1+1)

def variance : Cell := @Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => @Fin (@HAdd.hAdd ℕ ℕ ℕ _ (@HAdd.hAdd ℕ ℕ ℕ _ ((delta% ρ.2) + (delta% ρ.2)) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) 1)) (fun ρ => Fin.last
  ((delta% ρ.2) + (delta% ρ.2) + 1)) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 503600000)) Cell (by
                           (set_option backward.isDefEq.respectTransparency false in
                            let q5 := cap + cap + 1
                            have q18 := fun (q1 : ShelfModel.Stage) => have q16 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (QN 503600000) q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 503600000) _ q2
                              (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat cap cap) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q2 (@Transfer.Prog.models_push q1
                              (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3) q3) :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (cap + cap) _ (fun i => q2 i + q2 i)
                              (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q7 (@Transfer.tr_std q1 ℕ 1) :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _
                              (@instAddHy._proof_1 ℕ instAddNat (cap + cap) 1) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q5 _ (fun i => q2 i + q2 i + 1) (@Transfer.Prog.models_empty q1) q9 :);
                              have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q10 (@Transfer.tr_std q1 ℕ 1) :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _
                              (@instAddHy._proof_1 ℕ instAddNat q5 1) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q5 + 1) _ (fun i => q2 i + q2 i + 1 + 1) (@Transfer.Prog.models_empty q1) q12 :);
                              have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q13 :); have q15 := (@Transfer.Prog.fits q1 ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin (ρ.2 + ρ.2 + 1 + 1)) (fun ρ => Fin.last (ρ.2 + ρ.2 + 1))
                              (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 503600000)) Cell (fun i => ⟨PUnit.unit, q2 i⟩) q4 q14 :); (Transfer.doneBase q1 _ q15 :) :);
                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q16 :)
                            exact Transfer.doneClose _ _ q18))
def val (c : Cell) : ℤˢ := @Transfer.Prog.read (@Sigma ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => @Fin (@HAdd.hAdd ℕ ℕ ℕ _ (@HAdd.hAdd ℕ ℕ ℕ _ ((delta% ρ.2) + (delta% ρ.2)) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))
  (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)))) (fun ρ => ℤ) (fun ρ => Nat.cast (delta% ρ.2).val - Nat.cast (delta% (delta% ρ.1).2)) (@Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => @Fin (@HAdd.hAdd ℕ ℕ ℕ _
  (@HAdd.hAdd ℕ ℕ ℕ _ ((delta% ρ.2) + (delta% ρ.2)) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) Cell (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 503600000)) c)
  (fixed ℤ) (by
                               (set_option backward.isDefEq.respectTransparency false in
                                let q4 := cap + cap + 1
                                have q23 := fun (q1 : ShelfModel.Stage) => have q21 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (QN 503600000) q2) => have q5 := (Transfer.Prog.rep_read _ _ _ _ _
                                  (@instAddHy._proof_1 ℕ instAddNat cap cap) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q2 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3) q3) :);
                                  have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (cap + cap) _ (fun i => q2 i + q2 i) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                  (fixed ℕ) _ 1 _ (fun i => 1) q6 (@Transfer.tr_std q1 ℕ 1) :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (cap + cap) 1) _ q7 :); have q9 := (Transfer.Prog.models_push _
                                  (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 i + q2 i + 1) (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q9
                                  (@Transfer.tr_std q1 ℕ 1) :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q4 1) _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q4 + 1) _
                                  (fun i => q2 i + q2 i + 1 + 1) (@Transfer.Prog.models_empty q1) q11 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q12 :); have q20 := (fun (q14 : Reidx q1)
                                  (q15 : (i : ShelfModel.Sample) → Fin (q2 (q14.run i) + q2 (q14.run i) + 1 + 1)) (q16 : Rep q14.stage c q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 503600000) _ (fun i => q2
                                  (q14.run i)) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q3 q14) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Fin (ρ.2 + ρ.2 + 1 + 1)) Cell _ c _ q15 q17 q16 :);
                                  have q19 := (Transfer.Prog.fits _ (fun ρ => ℤ) (fun ρ => Nat.cast ρ.2.val - Nat.cast ρ.1.2) _ (fixed ℤ) _ q18 (@Transfer.tr_std q14.stage Type ℤ) :); (Transfer.doneBase q14.stage _ q19 :) :);
                                  (Transfer.discharge _ _ Cell _ _ q13 q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q21 :)
                                exact Transfer.doneClose _ _ q23))

set_option maxHeartbeats 4000000 in
def entr (x : ℤˢ) : Cell :=
  (@Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℕ) × ℤ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℤ) => @Fin (@HAdd.hAdd ℕ ℕ ℕ _ (@HAdd.hAdd ℕ ℕ ℕ _ ((delta% (delta% ρ.1).2) + (delta% (delta% ρ.1).2)) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))
     (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (fun ρ => ⟨min (Int.toNat ((delta% ρ.2) + Nat.cast (delta% (delta% ρ.1).2))) ((delta% (delta% ρ.1).2) + (delta% (delta% ρ.1).2)), ((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       have q1 := Nat.min_le_right (Int.toNat (hpb0.snd + Nat.cast hpb0.fst.snd)) (hpb0.fst.snd + hpb0.fst.snd)
       exact Nat.lt_succ_of_le (Nat.le_succ_of_le q1)))) : ∀ (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℤ), @LT.lt ℕ _ (min (Int.toNat ((delta% ρ.2) + Nat.cast (delta% (delta% ρ.1).2))) ((delta% (delta% ρ.1).2) + (delta% (delta% ρ.1).2))) (@Nat.succ (@HAdd.hAdd ℕ ℕ ℕ _ ((delta% (delta% ρ.1).2) + (delta% (delta% ρ.1).2)) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)))) ρ⟩) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 503600000)) x) Cell (by
      (set_option backward.isDefEq.respectTransparency false in
       let q6 := cap + cap + 1
       have q23 := fun (q1 : ShelfModel.Stage) => have q21 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (QN 503600000) q2) => have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat cap cap) _
         (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q2 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3) q3) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (cap + cap) _
         (fun i => q2 i + q2 i) (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q8 (@Transfer.tr_std q1 ℕ 1) :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _
         (@instAddHy._proof_1 ℕ instAddNat (cap + cap) 1) _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q6 _ (fun i => q2 i + q2 i + 1) (@Transfer.Prog.models_empty q1) q10 :);
         have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q11 (@Transfer.tr_std q1 ℕ 1) :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q6 1) _ q12 :);
         have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q6 + 1) _ (fun i => q2 i + q2 i + 1 + 1) (@Transfer.Prog.models_empty q1) q13 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q14 :);
         have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 503600000) _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q19 := (fun (q4 : ShelfModel.Sample → ℤ) (q5 : Rep q1 x q4) =>
         have q17 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ x _ q4 q16 q5 :); have q18 := (@Transfer.Prog.fits q1 ((_ : (_ : PUnit.{1}) × ℕ) × ℤ) (fun ρ => Fin (ρ.1.2 + ρ.1.2 + 1 + 1)) (fun ρ => ⟨min (Int.toNat
         (ρ.2 + Nat.cast ρ.1.2)) (ρ.1.2 + ρ.1.2), Nat.lt_succ_of_le (Nat.le_succ_of_le (Nat.min_le_right (Int.toNat (ρ.2 + Nat.cast ρ.1.2)) (ρ.1.2 + ρ.1.2)))⟩) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℤ) (fixed ℤ)
         (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 503600000)) x) Cell (fun i => ⟨⟨PUnit.unit, q2 i⟩, q4 i⟩) q17 q15 :); (Transfer.doneBase q1 _ q18 :) :); (Transfer.dischargeFixed _ _ _ _ _
         (@Transfer.tr_std q1 Type ℤ) q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q21 :)
       exact Transfer.doneClose _ _ q23)))

theorem val_le (c) : |val c| ≤ (cap : ℤˢ) + 1 := by (suffices q0 : ∀ (capture : ℕ), ∀ (x3 : @Fin (@HAdd.hAdd ℕ ℕ ℕ _ (@HAdd.hAdd ℕ ℕ ℕ _ (capture + capture) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) (@OfNat.ofNat ℕ
                                                       (nat_lit 1) One.toOfNat1))), @LE.le ℤ _ (@abs ℤ instDistribLatticeOfLinearOrder.toLattice _ (Nat.cast x3.val - Nat.cast capture)) (@HAdd.hAdd ℤ ℤ ℤ _ (Nat.cast capture) (@OfNat.ofNat ℤ
                                                       (nat_lit 1) One.toOfNat1)) from (by
                                                        set_option backward.isDefEq.respectTransparency false in
                                                        let q4 := cap + cap
                                                        let q5 := q4 + 1
                                                        let q13 := q5 + 1
                                                        have q19 := @internal_abs ℤ Int.instLinearOrder Int.instAddGroup (val c)
                                                        have q27 := fun (q20 : ShelfModel.Stage) => have q25 := (fun (q21 : ShelfModel.Sample → ℤ) (q22 : Rep q20 (val c) q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => ℤ)
                                                          (fixed ℤ) _ (val c) _ q21 (@Transfer.Prog.models_empty q20) q22 :); have q24 := (Transfer.Prog.fits _ (fun ρ => ℤ) (fun ρ => |ρ.2|) _ (fixed ℤ) _ q23
                                                          (@Transfer.tr_std q20 Type ℤ) :); (Transfer.doneBase q20 _ q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20 Type ℤ) q25 :)
                                                        let q42 := fun (ρ : (_ : PUnit.{1}) × ℕ) => Fin (ρ.2 + ρ.2 + OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1))
                                                        have q49 := fun (q28 : ShelfModel.Stage) => have q47 := (fun (q29 : ShelfModel.Sample → ℕ) (q30 : Rep q28 (QN 503600000) q29) => have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                          (fixed ℕ) _ q4 _ (fun i => q29 i + q29 i) (@Transfer.Prog.models_empty q28) (@Transfer.Prog.rep_read q28 _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat cap cap) _
                                                          (@Transfer.Prog.models_push q28 _ _ _ _ _ _ q29 (@Transfer.Prog.models_push q28 (PUnit.{1}) _ _ _ _ _ q29 (@Transfer.Prog.models_empty q28) q30) q30)) :);
                                                          have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q31 (@Transfer.tr_std q28 ℕ 1) :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _
                                                          (@instAddHy._proof_1 ℕ instAddNat q4 1) _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q5 _ (fun i => q29 i + q29 i + 1)
                                                          (@Transfer.Prog.models_empty q28) q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q34 (@Transfer.tr_std q28 ℕ 1) :);
                                                          have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q5 1) _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ (fun i =>
                                                          q29 i + q29 i + 1 + 1) (@Transfer.Prog.models_empty q28) q36 :); have q38 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q37 :); have q46 := (fun (q39 : Reidx q28)
                                                          (q40 : (i : ShelfModel.Sample) → Fin (q29 (q39.run i) + q29 (q39.run i) + 1 + 1)) (q41 : Rep q39.stage c q40) => have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                                          (QN 503600000) _ (fun i => q29 (q39.run i)) (@Transfer.Prog.models_empty q39.stage) (Rep.reidx q30 q39) :); have q44 := (Transfer.Prog.models_push _ q42 Cell _ c _ q40 q43 q41 :);
                                                          have q45 := (Transfer.Prog.fits _ (fun ρ => ℤ) (fun ρ => Nat.cast ρ.2.val - Nat.cast ρ.1.2) _ (fixed ℤ) _ q44 (@Transfer.tr_std q39.stage Type ℤ) :);
                                                          (Transfer.doneBase q39.stage _ q45 :) :); (Transfer.discharge _ _ Cell _ _ q38 q46 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28 Type ℕ) q47 :)
                                                        have q54 := @instAddHy._proof_1 ℤ Int.instAdd (hnatCast cap) 1
                                                        have q67 := fun (q1 : ShelfModel.Stage) => have q65 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (QN 503600000) q2) => have q6 := (Transfer.Prog.rep_read _ _ _ _ _
                                                          (@instAddHy._proof_1 ℕ instAddNat cap cap) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q2 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2
                                                          (@Transfer.Prog.models_empty q1) q3) q3) :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 i + q2 i) (@Transfer.Prog.models_empty q1) q6 :);
                                                          have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q7 (@Transfer.tr_std q1 ℕ 1) :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _
                                                          (@instAddHy._proof_1 ℕ instAddNat q4 1) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q5 _ (fun i => q2 i + q2 i + 1)
                                                          (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q10 (@Transfer.tr_std q1 ℕ 1) :);
                                                          have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q5 1) _ q11 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q13 _ (fun i =>
                                                          q2 i + q2 i + 1 + 1) (@Transfer.Prog.models_empty q1) q12 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q14 :); have q64 := (fun (q16 : Reidx q1)
                                                          (q17 : (i : ShelfModel.Sample) → Fin (q2 (q16.run i) + q2 (q16.run i) + 1 + 1)) (q18 : Rep q16.stage c q17) => have q50 := (Transfer.Prog.rep_read _ _ _ _ _
                                                          (Transfer.doneClose _ _ q49) _ (@Transfer.Prog.models_push _ _ q42 _ _ c _ q17 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q16.stage)
                                                          (@Rep.reidx q1 _ _ _ q2 q3 q16)) q18) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (val c) _ (fun i => Nat.cast (q17 i).val - Nat.cast (q2 (q16.run i)))
                                                          (@Transfer.Prog.models_empty q16.stage) q50 :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q27) _ q51 :); have q53 := (Transfer.Prog.models_push _
                                                          (fun ρ => ℤ) (fixed ℤ) _ (|val c|) _ (fun i => |Nat.cast (q17 i).val - Nat.cast (q2 (q16.run i))|) (@Transfer.Prog.models_empty q16.stage)
                                                          (Transfer.rep_rewrite _ _ _ q19 _ _ q52) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cap _ (fun i => q2 (q16.run i)) (@Transfer.Prog.models_empty q16.stage)
                                                          (Rep.reidx q3 q16) :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt cap) _ q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℤ)
                                                          (fixed ℤ) _ (hnatCast cap) _ (fun i => Nat.cast (q2 (q16.run i))) (@Transfer.Prog.models_empty q16.stage) q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ℤ)
                                                          (fixed ℤ) _ 1 _ (fun i => 1) q57 (@Transfer.tr_std q16.stage ℤ 1) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hnatCast cap + 1) _ (fun i => Nat.cast (q2
                                                          (q16.run i)) + 1) q53 (Transfer.Prog.rep_read _ _ _ _ _ q54 _ q58) :); have q60 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q59 :); have q62 := (fun
                                                          (q61 : ShelfModel.Sample) => q0 (q2 (q16.run q61)) (q17 q61) :); (Transfer.doneBase q16.stage _ (Transfer.finish _ _ q60 q62) :) :); (Transfer.discharge _ _ Cell _ _ q15 q64 :) :);
                                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q65 :)
                                                        exact Transfer.doneClose _ _ q67); clear c; intro capture c); rw [abs_le]; (try dsimp only); omega
theorem val_entr {x} (h : |x| ≤ (cap : ℤˢ)) : val (entr x) = x := by
  (suffices q0 : ∀ {x3 : ℤ}, ∀ (capture : ℕ), (@LE.le ℤ _ (@abs ℤ instDistribLatticeOfLinearOrder.toLattice _ x3) (Nat.cast capture)) → @Eq ℤ (@HSub.hSub ℤ ℤ ℤ _ (@Nat.cast ℤ _ (@Fin.val (@HAdd.hAdd ℕ ℕ ℕ _ (@HAdd.hAdd ℕ ℕ ℕ _
     (capture + capture) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) (⟨min (Int.toNat (x3 + Nat.cast capture)) (capture + capture), entr._proof_1 ⟨⟨PUnit.unit, capture⟩, x3⟩⟩)))
     (Nat.cast capture)) x3 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q6 := QN 503600000
      have q7 := @internal_abs ℤ Int.instLinearOrder Int.instAddGroup x
      have q15 := fun (q8 : ShelfModel.Stage) => have q13 := (fun (q9 : ShelfModel.Sample → ℤ) (q10 : Rep q8 x q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ x _ q9 (@Transfer.Prog.models_empty q8) q10 :);
        have q12 := (Transfer.Prog.fits _ (fun ρ => ℤ) (fun ρ => |ρ.2|) _ (fixed ℤ) _ q11 (@Transfer.tr_std q8 Type ℤ) :); (Transfer.doneBase q8 _ q12 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8 Type ℤ) q13 :)
      let q28 := cap + cap
      let q29 := q28 + 1
      let q37 := q29 + 1
      let q43 := fun (ρ : (_ : PUnit.{1}) × ℕ) => Fin (ρ.2 + ρ.2 + OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1))
      have q50 := fun (q25 : ShelfModel.Stage) => have q48 := (fun (q26 : ShelfModel.Sample → ℕ) (q27 : Rep q25 q6 q26) => have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat cap cap) _
        (@Transfer.Prog.models_push q25 _ _ _ _ _ _ q26 (@Transfer.Prog.models_push q25 (PUnit.{1}) _ _ _ _ _ q26 (@Transfer.Prog.models_empty q25) q27) q27) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q28 _
        (fun i => q26 i + q26 i) (@Transfer.Prog.models_empty q25) q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q31 (@Transfer.tr_std q25 ℕ 1) :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instAddHy._proof_1 ℕ instAddNat q28 1) _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q29 _ (fun i => q26 i + q26 i + 1) (@Transfer.Prog.models_empty q25) q33 :);
        have q35 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q34 (@Transfer.tr_std q25 ℕ 1) :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q29 1) _ q35 :);
        have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q37 _ (fun i => q26 i + q26 i + 1 + 1) (@Transfer.Prog.models_empty q25) q36 :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q38 :);
        have q47 := (fun (q40 : Reidx q25) (q41 : (i : ShelfModel.Sample) → Fin (q26 (q40.run i) + q26 (q40.run i) + 1 + 1)) (q42 : Rep q40.stage (entr x) q41) => have q44 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q6 _
        (fun i => q26 (q40.run i)) (@Transfer.Prog.models_empty q40.stage) (Rep.reidx q27 q40) :); have q45 := (Transfer.Prog.models_push _ q43 Cell _ (entr x) _ q41 q44 q42 :); have q46 := (Transfer.Prog.fits _ (fun ρ => ℤ) (fun ρ =>
        Nat.cast ρ.2.val - Nat.cast ρ.1.2) _ (fixed ℤ) _ q45 (@Transfer.tr_std q40.stage Type ℤ) :); (Transfer.doneBase q40.stage _ q46 :) :); (Transfer.discharge _ _ Cell _ _ q39 q47 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25 Type ℕ) q48 :)
      have q72 := fun (q52 : ShelfModel.Stage) => have q70 := (fun (q53 : ShelfModel.Sample → ℕ) (q54 : Rep q52 q6 q53) => have q57 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q28 _ (fun i => q53 i + q53 i)
        (@Transfer.Prog.models_empty q52) (@Transfer.Prog.rep_read q52 _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat cap cap) _ (@Transfer.Prog.models_push q52 _ _ _ _ _ _ q53 (@Transfer.Prog.models_push q52 (PUnit.{1}) _ _ _ _ _ q53
        (@Transfer.Prog.models_empty q52) q54) q54)) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q57 (@Transfer.tr_std q52 ℕ 1) :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instAddHy._proof_1 ℕ instAddNat q28 1) _ q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q29 _ (fun i => q53 i + q53 i + 1) (@Transfer.Prog.models_empty q52) q59 :);
        have q61 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q60 (@Transfer.tr_std q52 ℕ 1) :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q29 1) _ q61 :);
        have q63 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q37 _ (fun i => q53 i + q53 i + 1 + 1) (@Transfer.Prog.models_empty q52) q62 :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q63 :);
        have q65 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q6 _ q53 (@Transfer.Prog.models_empty q52) q54 :); have q68 := (fun (q55 : ShelfModel.Sample → ℤ) (q56 : Rep q52 x q55) => have q66 := (Transfer.Prog.models_push _
        (fun ρ => ℤ) (fixed ℤ) _ x _ q55 q65 q56 :); have q67 := (@Transfer.Prog.fits q52 ((_ : (_ : PUnit.{1}) × ℕ) × ℤ) (fun ρ => Fin (ρ.1.2 + ρ.1.2 + 1 + 1)) (fun ρ => ⟨min (Int.toNat (ρ.2 + Nat.cast ρ.1.2))
        (ρ.1.2 + ρ.1.2), entr._proof_1 ρ⟩) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q6) x) Cell (fun i =>
        ⟨⟨PUnit.unit, q53 i⟩, q55 i⟩) q66 q64 :); (Transfer.doneBase q52 _ q67 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q52 Type ℤ) q68 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q52 Type ℕ) q70 :)
      have q84 := fun (q1 : ShelfModel.Stage) => have q82 := (fun (q2 : ShelfModel.Sample → ℤ) (q3 : Rep q1 x q2) => have q16 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q15) _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (|x|) _ (fun i => |q2 i|) (@Transfer.Prog.models_empty q1)
        (Transfer.rep_rewrite _ _ _ q7 _ _ q17) :); have q80 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 q6 q4) => have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cap _ q4 (@Transfer.Prog.models_empty q1) q5 :);
        have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt cap) _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hnatCast cap) _ (fun i => Nat.cast (q4 i)) q18 q20 :);
        have q22 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q21 :); have q79 := (fun (q23 : Reidx q1) (q24 : ∀ (i : ShelfModel.Sample), |q2 (q23.run i)| ≤ Nat.cast (q4 (q23.run i))) =>
        have q51 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q6 _ (fun i => q4 (q23.run i)) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx q5 q23) :); have q73 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q72) _ (@Transfer.Prog.models_push _ _ _ _ _ x _ _ q51 (@Rep.reidx q1 _ _ x q2 q3 q23)) :); have q74 := (Transfer.Prog.models_push _ q43 Cell _ (entr x) _ (fun i => ⟨min (Int.toNat (q2 (q23.run i) + Nat.cast
        (q4 (q23.run i)))) (q4 (q23.run i) + q4 (q23.run i)), entr._proof_1 ⟨⟨PUnit.unit, q4 (q23.run i)⟩, q2 (q23.run i)⟩⟩) q51 q73 :); have q75 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q50) _ q74 :);
        have q76 := (Transfer.tr_eq _ _ (val (entr x)) _ _ _ q75 (Rep.reidx q3 q23) :); have q78 := (Transfer.finish _ _ q76 (fun (q77 : ShelfModel.Sample) => q0 _ (q24 q77)) :); (Transfer.doneBase q23.stage _ q78 :) :);
        (Transfer.dischargeProof _ _ _ h _ q22 q79 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q80 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q82 :)
      exact Transfer.doneClose _ _ q84); clear x h; intro x capture h); rw [abs_le] at h; dsimp; omega
@[simp] theorem entr_ne (x) : entr x ≠ variance := by
  (suffices q0 : ∀ (capture : ℕ), ∀ (x3 : ℤ), @Not (@Eq (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (@HAdd.hAdd ℕ ℕ ℕ _ (capture + capture) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (⟨min (Int.toNat
     (x3 + Nat.cast capture)) (capture + capture), entr._proof_1 ⟨⟨PUnit.unit, capture⟩, x3⟩⟩) (Fin.last (capture + capture + 1))) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q11 := cap + cap + 1
      have q28 := fun (q6 : ShelfModel.Stage) => have q26 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q6 (QN 503600000) q7) => have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat cap cap) _
        (@Transfer.Prog.models_push q6 _ _ _ _ _ _ q7 (@Transfer.Prog.models_push q6 (PUnit.{1}) _ _ _ _ _ q7 (@Transfer.Prog.models_empty q6) q8) q8) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (cap + cap) _
        (fun i => q7 i + q7 i) (@Transfer.Prog.models_empty q6) q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q13 (@Transfer.tr_std q6 ℕ 1) :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instAddHy._proof_1 ℕ instAddNat (cap + cap) 1) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q11 _ (fun i => q7 i + q7 i + 1) (@Transfer.Prog.models_empty q6) q15 :);
        have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q16 (@Transfer.tr_std q6 ℕ 1) :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q11 1) _ q17 :);
        have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q11 + 1) _ (fun i => q7 i + q7 i + 1 + 1) (@Transfer.Prog.models_empty q6) q18 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q19 :);
        have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 503600000) _ q7 (@Transfer.Prog.models_empty q6) q8 :); have q24 := (fun (q9 : ShelfModel.Sample → ℤ) (q10 : Rep q6 x q9) =>
        have q22 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ x _ q9 q21 q10 :); have q23 := (@Transfer.Prog.fits q6 ((_ : (_ : PUnit.{1}) × ℕ) × ℤ) (fun ρ => Fin (ρ.1.2 + ρ.1.2 + 1 + 1)) (fun ρ => ⟨min (Int.toNat
        (ρ.2 + Nat.cast ρ.1.2)) (ρ.1.2 + ρ.1.2), entr._proof_1 ρ⟩) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 503600000)) x) Cell (fun i =>
        ⟨⟨PUnit.unit, q7 i⟩, q9 i⟩) q22 q20 :); (Transfer.doneBase q6 _ q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 Type ℤ) q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 Type ℕ) q26 :)
      have q45 := fun (q30 : ShelfModel.Stage) => have q43 := (fun (q31 : ShelfModel.Sample → ℕ) (q32 : Rep q30 (QN 503600000) q31) => have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 503600000) _ q31
        (@Transfer.Prog.models_empty q30) q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (cap + cap) _ (fun i => q31 i + q31 i) (@Transfer.Prog.models_empty q30) (@Transfer.Prog.rep_read q30 _ _ _ _ _
        (@instAddHy._proof_1 ℕ instAddNat cap cap) _ (@Transfer.Prog.models_push q30 _ _ _ _ _ _ q31 (@Transfer.Prog.models_push q30 (PUnit.{1}) _ _ _ _ _ q31 (@Transfer.Prog.models_empty q30) q32) q32)) :);
        have q35 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q34 (@Transfer.tr_std q30 ℕ 1) :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (cap + cap) 1) _ q35 :);
        have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q11 _ (fun i => q31 i + q31 i + 1) (@Transfer.Prog.models_empty q30) q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q37
        (@Transfer.tr_std q30 ℕ 1) :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q11 1) _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q11 + 1) _ (fun i =>
        q31 i + q31 i + 1 + 1) (@Transfer.Prog.models_empty q30) q39 :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q40 :); have q42 := (@Transfer.Prog.fits q30 ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin (ρ.2 + ρ.2 + 1 + 1))
        (fun ρ => Fin.last (ρ.2 + ρ.2 + 1)) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 503600000)) Cell (fun i => ⟨PUnit.unit, q31 i⟩) q33 q41 :); (Transfer.doneBase q30 _ q42 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q30 Type ℕ) q43 :)
      have q56 := fun (q1 : ShelfModel.Stage) => have q54 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (QN 503600000) q2) => have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 503600000) _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q45) _ q46 :); have q52 := (fun (q4 : ShelfModel.Sample → ℤ) (q5 : Rep q1 x q4) =>
        have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q28) _ (@Transfer.Prog.models_push q1 _ _ _ _ x _ q4 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3) q5) :);
        have q48 := (Transfer.tr_not _ _ (Transfer.tr_eq _ _ (entr x) variance _ _ q29 q47) :); have q50 := (fun (q49 : ShelfModel.Sample) => q0 (q2 q49) (q4 q49) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q48 q50) :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q52 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q54 :)
      exact Transfer.doneClose _ _ q56); clear x; intro capture x); simp only [Fin.last, Fin.mk.injEq]; omega

/-- Instructions (one for each index). -/
abbrev Page := Bank ⟶ᵢ Cell
abbrev EndPos := HFin (N+1)
/-- Which bank, program and prefix end position. -/
abbrev Row := Bit ×ᵢ Page ×ᵢ EndPos

abbrev Weights := Bank ⟶ᵢ fixed ℤ
def Valid (v : Weights) : Prop := ∀ i, |v i| ≤ (cap : ℤˢ)

set_option maxHeartbeats 4000000 in
/-- Program of coefficients (intended Valid). -/
def linear (v : Weights) : Page := (@Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × (Fin (delta% (delta% ρ.1).2) → ℤ)) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × (Fin (delta% (delta% ρ.1).2) → ℤ)) => (Fin
  (delta% (delta% (delta% ρ.1).1).2)) → @Fin (@HAdd.hAdd ℕ ℕ ℕ _ (@HAdd.hAdd ℕ ℕ ℕ _ ((delta% (delta% ρ.1).2) + (delta% (delta% ρ.1).2)) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (fun ρ i => ⟨min
  (Int.toNat ((delta% ρ.2) i + Nat.cast (delta% (delta% ρ.1).2))) ((delta% (delta% ρ.1).2) + (delta% (delta% ρ.1).2)), ((fun hpb0 hpb1 => (by
                                       (set_option backward.isDefEq.respectTransparency false in
                                        have q1 := Nat.min_le_right (Int.toNat (hpb0.snd hpb1 + Nat.cast hpb0.fst.snd)) (hpb0.fst.snd + hpb0.fst.snd)
                                        exact Nat.lt_succ_of_le (Nat.le_succ_of_le q1)))) : ∀ (ρ : (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × (Fin (delta% (delta% ρ.1).2) → ℤ)), ∀ (i : Fin (delta% (delta% (delta% ρ.1).1).2)), @LT.lt ℕ _ (min (Int.toNat ((delta% ρ.2) i + Nat.cast (delta% (delta% ρ.1).2))) ((delta% (delta% ρ.1).2) + (delta% (delta% ρ.1).2))) (@Nat.succ (@HAdd.hAdd ℕ ℕ ℕ _ ((delta% (delta% ρ.1).2) + (delta% (delta% ρ.1).2)) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)))) ρ i⟩) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin (delta% (delta% ρ.1).2) → ℤ) Weights (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 506000000)) (QN 503600000)) v) Page (by
                                       (set_option backward.isDefEq.respectTransparency false in
                                        let q18 := cap + cap + 1
                                        have q36 := fun (q1 : ShelfModel.Stage) => have q34 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (QN 503600000) q2) => have q32 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1
                                          (QN 506000000) q4) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                          Fin ρ.2) _ _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bank _ (fun i => Fin (q4 i)) (@Transfer.Prog.models_empty q1) q7 :);
                                          have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i => ℤ) q8 (@Transfer.tr_std q1 Type ℤ) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                          ρ.1.2 → ρ.2) _ _ q9 :); have q31 := (fun (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → Fin (q4 (q11.run i)) → ℤ) (q13 : Rep q11.stage v q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ =>
                                          ℕ) (fixed ℕ) _ (QN 506000000) _ (fun i => q4 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q5 q11) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                          (QN 503600000) _ (fun i => q2 (q11.run i)) q14 (Rep.reidx q3 q11) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.2 → ℤ) Weights _ v _ q12 q15 q13 :);
                                          have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bank _ (fun i => Fin (q4 (q11.run i))) (@Transfer.Prog.models_empty q11.stage)
                                          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q5 q11))) :);
                                          have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat cap cap) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                          (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q3 q11)) (Rep.reidx q3 q11)) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (cap + cap) _ (fun i => q2 (q11.run i) + q2
                                          (q11.run i)) (@Transfer.Prog.models_empty q11.stage) q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q20 (@Transfer.tr_std q11.stage ℕ 1) :);
                                          have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (cap + cap) 1) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q18 _ (fun i => q2
                                          (q11.run i) + q2 (q11.run i) + 1) (@Transfer.Prog.models_empty q11.stage) q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q23
                                          (@Transfer.tr_std q11.stage ℕ 1) :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q18 1) _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                          (fixed ℕ) _ (q18 + 1) _ (fun i => q2 (q11.run i) + q2 (q11.run i) + 1 + 1) (@Transfer.Prog.models_empty q11.stage) q25 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q26 :);
                                          have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Cell _ (fun i => Fin (q2 (q11.run i) + q2 (q11.run i) + 1 + 1)) q17 q27 :);
                                          have q29 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q28 :); have q30 := (@Transfer.Prog.fits q11.stage ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × (Fin ρ.1.2 → ℤ)) (fun ρ =>
                                          Fin ρ.1.1.2 → Fin (ρ.1.2 + ρ.1.2 + 1 + 1)) (fun ρ i => ⟨min (Int.toNat (ρ.2 i + Nat.cast ρ.1.2)) (ρ.1.2 + ρ.1.2), Nat.lt_succ_of_le (Nat.le_succ_of_le (Nat.min_le_right (Int.toNat
                                          (ρ.2 i + Nat.cast ρ.1.2)) (ρ.1.2 + ρ.1.2)))⟩) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin ρ.1.2 → ℤ) Weights (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ)
                                          (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 506000000)) (QN 503600000)) v) Page (fun i => ⟨⟨⟨PUnit.unit, q4 (q11.run i)⟩, q2 (q11.run i)⟩, q12 i⟩) q16 q29 :);
                                          (Transfer.doneBase q11.stage _ q30 :) :); (Transfer.discharge _ _ Weights _ _ q10 q31 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q32 :) :);
                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q34 :)
                                        exact Transfer.doneClose _ _ q36)))

@[simp] theorem linear_apply (v i) : linear v i = entr (v i) := by (suffices q0 : ∀ (capture : ℕ), ∀ (x4 : ℕ), ∀ (x5 : Fin x4 → ℤ), ∀ (x6 : Fin x4), @Eq (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (@HAdd.hAdd ℕ ℕ ℕ _ (capture + capture) (@OfNat.ofNat ℕ
                                                                      (nat_lit 1) One.toOfNat1)) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) ((fun i => ⟨min (Int.toNat (x5 i + Nat.cast capture)) (capture + capture), linear._proof_1
                                                                      ⟨⟨⟨PUnit.unit, x4⟩, capture⟩, x5⟩ i⟩) x6) (⟨min (Int.toNat (x5 x6 + Nat.cast capture)) (capture + capture), entr._proof_1 ⟨⟨PUnit.unit, capture⟩, x5 x6⟩⟩) from (by
                                                                       set_option backward.isDefEq.respectTransparency false in
                                                                       let q4 := QN 503600000
                                                                       let q7 := GermKit.U.standard Type
                                                                       let q12 := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2 → ρ.2
                                                                       let q22 := cap + cap
                                                                       let q23 := q22 + 1
                                                                       let q29 := fun (i : ShelfModel.Sample) => OfNat.ofNat (nat_lit 1)
                                                                       let q35 := q23 + 1
                                                                       have q72 := fun (q39 : ShelfModel.Stage) => have q70 := (fun (q40 : ShelfModel.Sample → ℕ) (q41 : Rep q39 q4 q40) => have q68 := (fun (q42 : ShelfModel.Sample → ℕ)
                                                                         (q43 : Rep q39 (QN 506000000) q42) => have q44 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q42 (@Transfer.Prog.models_empty q39) q43 :);
                                                                         have q45 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ Bank _ (fun i => Fin (q42 i))
                                                                         (@Transfer.Prog.models_empty q39) q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (fixed ℤ) _ (fun i => ℤ) q46 (@Transfer.tr_std q39 Type ℤ) :);
                                                                         have q66 : (∀ (q48 : Reidx q39) (q49 : (i : ShelfModel.Sample) → Fin (q42 (q48.run i)) → ℤ), Rep q48.stage v q49 → Transfer.Need q48.stage ShelfModel.Stage.first
                                                                           (Transfer.Prog.Fits ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × (Fin ρ.fst.snd → ℤ)) (fun ρ => Fin ρ.fst.fst.snd → Fin (ρ.fst.snd + ρ.fst.snd + 1 + 1)) (fun ρ i => ⟨min
                                                                           (Int.toNat (ρ.snd i + Nat.cast ρ.fst.snd)) (ρ.fst.snd + ρ.fst.snd), linear._proof_1 ρ i⟩) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ =>
                                                                           Fin ρ.fst.snd → ℤ) Weights (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty
                                                                           (QN 506000000)) q4) v) Page)) := (fun (q48 : Reidx q39) (q49 : (i : ShelfModel.Sample) → Fin (q42 (q48.run i)) → ℤ) (q50 : Rep q48.stage v q49) =>
                                                                         have q51 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 506000000) _ (fun i => q42 (q48.run i)) (@Transfer.Prog.models_empty q48.stage)
                                                                         (Rep.reidx q43 q48) :); let q52 := (fun i => q40 (q48.run i) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q52 q51 (Rep.reidx q41 q48) :);
                                                                         have q54 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.2 → ℤ) Weights _ v _ q49 q53 q50 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ Bank _
                                                                         (fun i => Fin ((fun i => q42 (q48.run i)) i)) (@Transfer.Prog.models_empty q48.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                                                         (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q48.stage) (Rep.reidx q43 q48))) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q22 _
                                                                         (fun i => (fun i => q40 (q48.run i)) i + (fun i => q40 (q48.run i)) i) (@Transfer.Prog.models_empty q48.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _
                                                                         (@instAddHy._proof_1 ℕ instAddNat cap cap) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ q52 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ q52
                                                                         (@Transfer.Prog.models_empty q48.stage) (Rep.reidx q41 q48)) (Rep.reidx q41 q48))) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ q29 q56
                                                                         (@Transfer.tr_std q48.stage ℕ 1) :); have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q22 1) _ q57 :);
                                                                         have q59 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q23 _ (fun i => (fun i => q40 (q48.run i)) i + (fun i => q40 (q48.run i)) i + 1)
                                                                         (@Transfer.Prog.models_empty q48.stage) q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ q29 q59 (@Transfer.tr_std q48.stage ℕ 1) :);
                                                                         have q61 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q23 1) _ q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                         (fixed ℕ) _ q35 _ (fun i => (fun i => q40 (q48.run i)) i + (fun i => q40 (q48.run i)) i + 1 + 1) (@Transfer.Prog.models_empty q48.stage) q61 :);
                                                                         have q63 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ Cell _ (fun i => Fin ((fun i =>
                                                                         q40 (q48.run i)) i + (fun i => q40 (q48.run i)) i + 1 + 1)) q55 q63 :); have q65 := (@Transfer.Prog.fits q48.stage
                                                                         ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × (Fin ρ.1.2 → ℤ)) (fun ρ => Fin ρ.1.1.2 → Fin (ρ.1.2 + ρ.1.2 + 1 + 1)) (fun ρ i => ⟨min (Int.toNat (ρ.2 i + Nat.cast ρ.1.2))
                                                                         (ρ.1.2 + ρ.1.2), linear._proof_1 ρ i⟩) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin ρ.1.2 → ℤ) Weights (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ)
                                                                         (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 506000000)) q4) v) Page (fun i => ⟨⟨⟨PUnit.unit, (fun i => q42
                                                                         (q48.run i)) i⟩, (fun i => q40 (q48.run i)) i⟩, q49 i⟩) q54 (Transfer.Prog.rep_readType _ q12 _ _ q64) :); (Transfer.doneBase q48.stage _ q65 :) :);
                                                                         (Transfer.discharge _ _ Weights _ _ (Transfer.Prog.rep_readType _ q12 _ _ q47) q66 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q39 Type ℕ) q68 :) :);
                                                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q39 Type ℕ) q70 :)
                                                                       have q97 := fun (q77 : ShelfModel.Stage) => have q95 := (fun (q78 : ShelfModel.Sample → ℕ) (q79 : Rep q77 q4 q78) => have q82 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                         ℕ) (fixed ℕ) _ q22 _ (fun i => q78 i + q78 i) (@Transfer.Prog.models_empty q77) (@Transfer.Prog.rep_read q77 _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat cap cap) _
                                                                         (@Transfer.Prog.models_push q77 _ _ _ _ _ _ q78 (@Transfer.Prog.models_push q77 (PUnit.{1}) _ _ _ _ _ q78 (@Transfer.Prog.models_empty q77) q79) q79)) :);
                                                                         have q83 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ q29 q82 (@Transfer.tr_std q77 ℕ 1) :); have q84 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                         (@instAddHy._proof_1 ℕ instAddNat q22 1) _ q83 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q23 _ (fun i => q78 i + q78 i + 1)
                                                                         (@Transfer.Prog.models_empty q77) q84 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ q29 q85 (@Transfer.tr_std q77 ℕ 1) :);
                                                                         have q87 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q23 1) _ q86 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                         (fixed ℕ) _ q35 _ (fun i => q78 i + q78 i + 1 + 1) (@Transfer.Prog.models_empty q77) q87 :); have q89 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q88 :);
                                                                         have q90 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q78 (@Transfer.Prog.models_empty q77) q79 :); have q93 := (fun (q80 : ShelfModel.Sample → ℤ)
                                                                         (q81 : Rep q77 (ieval v i) q80) => have q91 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (ieval v i) _ q80 q90 q81 :); have q92 := (@Transfer.Prog.fits q77
                                                                         ((_ : (_ : PUnit.{1}) × ℕ) × ℤ) (fun ρ => Fin (ρ.1.2 + ρ.1.2 + 1 + 1)) (fun ρ => ⟨min (Int.toNat (ρ.2 + Nat.cast ρ.1.2)) (ρ.1.2 + ρ.1.2), entr._proof_1 ρ⟩)
                                                                         (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q4) (ieval v i)) Cell
                                                                         (fun i => ⟨⟨PUnit.unit, q78 i⟩, q80 i⟩) q91 q89 :); (Transfer.doneBase q77 _ q92 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q77 Type ℤ) q93 :) :);
                                                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q77 Type ℕ) q95 :)
                                                                       have q116 := fun (q1 : ShelfModel.Stage) => have q114 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q112 := (fun (q5 : ShelfModel.Sample → ℕ)
                                                                         (q6 : Rep q1 (QN 506000000) q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q5 (@Transfer.Prog.models_empty q1) q6 :);
                                                                         have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ Bank _ (fun i => Fin (q5 i))
                                                                         (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (fixed ℤ) _ (fun i => ℤ) q10 (@Transfer.tr_std q1 Type ℤ) :);
                                                                         have q110 := (fun (q13 : Reidx q1) (q14 : (i : ShelfModel.Sample) → Fin (q5 (q13.run i)) → ℤ) (q15 : Rep q13.stage v q14) =>
                                                                         have q108 : (∀ (q16 : Reidx q13.stage) (q17 : (i : ShelfModel.Sample) → Fin (q5 (q13.run
                                                                           (q16.run i)))), Rep q16.stage i q17 → Transfer.Need q16.stage ShelfModel.Stage.first (ieval (linear v) i = entr (ieval v i))) := (fun (q16 : Reidx q13.stage)
                                                                         (q17 : (i : ShelfModel.Sample) → Fin (q5 (q13.run (q16.run i)))) (q18 : Rep q16.stage i q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _
                                                                         (fun i => q5 (q13.run (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q6 q13) q16) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                         Fin ρ.2) _ _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ Bank _ (fun i => Fin (q5 (q13.run (q16.run i))))
                                                                         (@Transfer.Prog.models_empty q16.stage) q20 :); let q24 := (fun i => q2 (q13.run (q16.run i)) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                         (fixed ℕ) _ cap _ q24 (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q3 q13) q16) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                         (fixed ℕ) _ cap _ q24 q25 (Rep.reidx (Rep.reidx q3 q13) q16) :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat cap cap) _ q26 :);
                                                                         have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q22 _ (fun i => q2 (q13.run (q16.run i)) + q2 (q13.run (q16.run i)))
                                                                         (@Transfer.Prog.models_empty q16.stage) q27 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ q29 q28 (@Transfer.tr_std q16.stage ℕ 1) :);
                                                                         have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q22 1) _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                         (fixed ℕ) _ q23 _ (fun i => q2 (q13.run (q16.run i)) + q2 (q13.run (q16.run i)) + 1) (@Transfer.Prog.models_empty q16.stage) q31 :);
                                                                         have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ q29 q32 (@Transfer.tr_std q16.stage ℕ 1) :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                         (@instAddHy._proof_1 ℕ instAddNat q23 1) _ q33 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q35 _ (fun i => q2 (q13.run (q16.run i)) + q2
                                                                         (q13.run (q16.run i)) + 1 + 1) (@Transfer.Prog.models_empty q16.stage) q34 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q36 :);
                                                                         have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ Cell _ (fun i => Fin (q2 (q13.run (q16.run i)) + q2 (q13.run (q16.run i)) + 1 + 1)) q21 q37 :);
                                                                         have q73 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q72) _ (@Transfer.Prog.models_push _ _ _ _ _ v _ _ (@Transfer.Prog.models_push _ _ _ _ _ q4 _ q24
                                                                         (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q6 q13) q16)) (Rep.reidx (Rep.reidx q3 q13) q16))
                                                                         (@Rep.reidx _ _ _ v q14 q15 q16)) :); have q74 := (@Transfer.Prog.models_push q16.stage ((_ : (_ : PUnit.{1}) × Type) × Type) q12 (Arr Bank Cell) (Transfer.Prog.push
                                                                         ((_ : PUnit.{1}) × Type) (fun ρ => Type) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q7 Transfer.Prog.empty Bank) Cell) (linear v) (fun i => ⟨⟨PUnit.unit, Fin (q5
                                                                         (q13.run (q16.run i)))⟩, Fin (q2 (q13.run (q16.run i)) + q2 (q13.run (q16.run i)) + 1 + 1)⟩) (fun i i_1 => ⟨min (Int.toNat (q14 (q16.run i) i_1 + Nat.cast (q2 (q13.run
                                                                         (q16.run i))))) (q2 (q13.run (q16.run i)) + q2 (q13.run (q16.run i))), linear._proof_1 ⟨⟨⟨PUnit.unit, q5 (q13.run (q16.run i))⟩, q2 (q13.run (q16.run i))⟩, q14
                                                                         (q16.run i)⟩ i_1⟩) q38 q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Bank _ i _ q17 q74 q18 :); have q76 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                         (@ieval._proof_1 Bank Cell (linear v) i) _ q75 :); have q98 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q24 (@Transfer.Prog.models_empty q16.stage)
                                                                         (Rep.reidx (Rep.reidx q3 q13) q16) :); have q99 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Bank _ i _ q17 (@Transfer.Prog.models_push _ _ q12 _ _ v _ _
                                                                         (@Transfer.Prog.models_push _ _ _ q7 _ _ _ _ q21 (@Transfer.tr_std _ Type ℤ)) (@Rep.reidx _ _ _ v q14 q15 q16)) q18 :); have q100 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                         (@ieval._proof_1 Bank (fixed ℤ) v i) _ q99 :); have q101 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (ieval v i) _ (fun i => q14 (q16.run i)
                                                                         (q17 i)) q98 q100 :); have q102 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q97) _ q101 :); have q103 := (Transfer.tr_eq _ _ (ieval (linear v) i)
                                                                         (entr (ieval v i)) _ _ q76 q102 :); have q106 := (fun (q104 : ShelfModel.Sample) => q0 (q2 (q13.run (q16.run q104))) (q5 (q13.run (q16.run q104))) (q14 (q16.run q104))
                                                                         (q17 q104) :); (Transfer.doneBase q16.stage _ (Transfer.finish _ _ q103 q106) :) :); (Transfer.discharge _ _ Bank _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
                                                                         (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q5 q6 q13))) q108 :) :); (Transfer.discharge _ _ Weights _ _
                                                                         (Transfer.Prog.rep_readType _ q12 _ _ q11) q110 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q112 :) :);
                                                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q114 :)
                                                                       exact Transfer.doneClose _ _ q116); clear v i; intro capture capture v i); rfl

/-- Program all variance. -/
def spread : Page := @Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => (Fin (delta% (delta% ρ.1).2)) → @Fin (@HAdd.hAdd ℕ ℕ ℕ _ (@HAdd.hAdd ℕ ℕ ℕ _ ((delta% ρ.2) + (delta% ρ.2)) (@OfNat.ofNat ℕ
  (nat_lit 1) One.toOfNat1)) 1)) (fun ρ x => Fin.last ((delta% ρ.2) + (delta% ρ.2) + 1)) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty
  (QN 506000000)) (QN 503600000)) Page (by
                         (set_option backward.isDefEq.respectTransparency false in
                          let q9 := cap + cap + 1
                          have q28 := fun (q1 : ShelfModel.Stage) => have q26 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (QN 503600000) q2) => have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat cap cap) _
                            (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q2 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3) q3) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                            (cap + cap) _ (fun i => q2 i + q2 i) (@Transfer.Prog.models_empty q1) q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q11 (@Transfer.tr_std q1 ℕ 1) :);
                            have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (cap + cap) 1) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ (fun i => q2 i + q2 i + 1)
                            (@Transfer.Prog.models_empty q1) q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q14 (@Transfer.tr_std q1 ℕ 1) :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _
                            (@instAddHy._proof_1 ℕ instAddNat q9 1) _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q9 + 1) _ (fun i => q2 i + q2 i + 1 + 1) (@Transfer.Prog.models_empty q1) q16 :);
                            have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q17 :); have q24 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 (QN 506000000) q4) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                            (fixed ℕ) _ N _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type)
                            (GermKit.U.standard Type) _ Bank _ (fun i => Fin (q4 i)) (@Transfer.Prog.models_empty q1) q7 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Cell _ (fun i => Fin
                            (q2 i + q2 i + 1 + 1)) q8 q18 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 506000000) _ q4
                            (@Transfer.Prog.models_empty q1) q5 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 503600000) _ q2 q21 q3 :); have q23 := (@Transfer.Prog.fits q1 ((_ : (_ : PUnit.{1}) × ℕ) × ℕ)
                            (fun ρ => Fin ρ.1.2 → Fin (ρ.2 + ρ.2 + 1 + 1)) (fun ρ x => Fin.last (ρ.2 + ρ.2 + 1)) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
                            (fixed ℕ) Transfer.Prog.empty (QN 506000000)) (QN 503600000)) Page (fun i => ⟨⟨PUnit.unit, q4 i⟩, q2 i⟩) q22 q20 :); (Transfer.doneBase q1 _ q23 :) :); (Transfer.dischargeFixed _ _ _ _ _
                            (@Transfer.tr_std q1 Type ℕ) q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q26 :)
                          exact Transfer.doneClose _ _ q28))
@[simp] theorem spread_apply (i) : spread i = variance := by (suffices q0 : ∀ (capture : ℕ), ∀ (x3 : ℕ), ∀ (x4 : Fin x3), @Eq (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (@HAdd.hAdd ℕ ℕ ℕ _ (capture + capture) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))
                                                                (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) ((fun (x : Fin x3) => Fin.last (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat
                                                                (@instHAdd Nat instAddNat) capture capture) (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) x4) (Fin.last (capture + capture + 1)) from (by
                                                                 set_option backward.isDefEq.respectTransparency false in
                                                                 let q10 := cap + cap + 1
                                                                 have q46 := fun (q21 : ShelfModel.Stage) => have q44 := (fun (q22 : ShelfModel.Sample → ℕ) (q23 : Rep q21 (QN 503600000) q22) => have q29 := (Transfer.Prog.models_push _
                                                                   (fun ρ => ℕ) (fixed ℕ) _ (cap + cap) _ (fun i => q22 i + q22 i) (@Transfer.Prog.models_empty q21) (@Transfer.Prog.rep_read q21 _ _ _ _ _
                                                                   (@instAddHy._proof_1 ℕ instAddNat cap cap) _ (@Transfer.Prog.models_push q21 _ _ _ _ _ _ q22 (@Transfer.Prog.models_push q21 (PUnit.{1}) _ _ _ _ _ q22
                                                                   (@Transfer.Prog.models_empty q21) q23) q23)) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q29 (@Transfer.tr_std q21 ℕ 1) :);
                                                                   have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (cap + cap) 1) _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                   (fixed ℕ) _ q10 _ (fun i => q22 i + q22 i + 1) (@Transfer.Prog.models_empty q21) q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i =>
                                                                   1) q32 (@Transfer.tr_std q21 ℕ 1) :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q10 1) _ q33 :);
                                                                   have q35 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q10 + 1) _ (fun i => q22 i + q22 i + 1 + 1) (@Transfer.Prog.models_empty q21) q34 :);
                                                                   have q36 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q35 :); have q42 := (fun (q24 : ShelfModel.Sample → ℕ) (q25 : Rep q21 (QN 506000000) q24) =>
                                                                   have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q24 (@Transfer.Prog.models_empty q21) q25 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                   Fin ρ.2) _ _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bank _ (fun i => Fin (q24 i))
                                                                   (@Transfer.Prog.models_empty q21) q27 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Cell _ (fun i => Fin
                                                                   (q22 i + q22 i + 1 + 1)) q28 q36 :); have q38 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                   (fixed ℕ) _ (QN 506000000) _ q24 (@Transfer.Prog.models_empty q21) q25 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 503600000) _ q22 q39 q23 :);
                                                                   have q41 := (@Transfer.Prog.fits q21 ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin ρ.1.2 → Fin (ρ.2 + ρ.2 + 1 + 1)) (fun ρ x => Fin.last (ρ.2 + ρ.2 + 1)) (Transfer.Prog.push
                                                                   ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 506000000)) (QN 503600000)) Page (fun i =>
                                                                   ⟨⟨PUnit.unit, q24 i⟩, q22 i⟩) q40 q38 :); (Transfer.doneBase q21 _ q41 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21 Type ℕ) q42 :) :);
                                                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21 Type ℕ) q44 :)
                                                                 have q66 := fun (q51 : ShelfModel.Stage) => have q64 := (fun (q52 : ShelfModel.Sample → ℕ) (q53 : Rep q51 (QN 503600000) q52) => have q54 := (Transfer.Prog.models_push _
                                                                   (fun ρ => ℕ) (fixed ℕ) _ (QN 503600000) _ q52 (@Transfer.Prog.models_empty q51) q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (cap + cap) _
                                                                   (fun i => q52 i + q52 i) (@Transfer.Prog.models_empty q51) (@Transfer.Prog.rep_read q51 _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat cap cap) _
                                                                   (@Transfer.Prog.models_push q51 _ _ _ _ _ _ q52 (@Transfer.Prog.models_push q51 (PUnit.{1}) _ _ _ _ _ q52 (@Transfer.Prog.models_empty q51) q53) q53)) :);
                                                                   have q56 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q55 (@Transfer.tr_std q51 ℕ 1) :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                   (@instAddHy._proof_1 ℕ instAddNat (cap + cap) 1) _ q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q10 _ (fun i => q52 i + q52 i + 1)
                                                                   (@Transfer.Prog.models_empty q51) q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q58 (@Transfer.tr_std q51 ℕ 1) :);
                                                                   have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q10 1) _ q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                                                   (q10 + 1) _ (fun i => q52 i + q52 i + 1 + 1) (@Transfer.Prog.models_empty q51) q60 :); have q62 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q61 :);
                                                                   have q63 := (@Transfer.Prog.fits q51 ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin (ρ.2 + ρ.2 + 1 + 1)) (fun ρ => Fin.last (ρ.2 + ρ.2 + 1)) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
                                                                   (fixed ℕ) Transfer.Prog.empty (QN 503600000)) Cell (fun i => ⟨PUnit.unit, q52 i⟩) q54 q62 :); (Transfer.doneBase q51 _ q63 :) :);
                                                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q51 Type ℕ) q64 :)
                                                                 have q79 := fun (q1 : ShelfModel.Stage) => have q77 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (QN 503600000) q2) => have q75 := (fun (q4 : ShelfModel.Sample → ℕ)
                                                                   (q5 : Rep q1 (QN 506000000) q4) => have q73 := (fun (q6 : Reidx q1) (q7 : (i : ShelfModel.Sample) → Fin (q4 (q6.run i))) (q8 : Rep q6.stage i q7) =>
                                                                   have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bank _ (fun i => Fin (q4 (q6.run i))) (@Transfer.Prog.models_empty q6.stage)
                                                                   (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q6.stage) (@Rep.reidx q1 _ _ _ q4 q5 q6))) :);
                                                                   have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat cap cap) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _
                                                                   (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q6.stage) (@Rep.reidx q1 _ _ _ q2 q3 q6)) (@Rep.reidx q1 _ _ _ q2 q3 q6)) :); have q12 := (Transfer.Prog.models_push _
                                                                   (fun ρ => ℕ) (fixed ℕ) _ (cap + cap) _ (fun i => q2 (q6.run i) + q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) q11 :); have q13 := (Transfer.Prog.models_push _
                                                                   (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q12 (@Transfer.tr_std q6.stage ℕ 1) :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat
                                                                   (cap + cap) 1) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q10 _ (fun i => q2 (q6.run i) + q2 (q6.run i) + 1)
                                                                   (@Transfer.Prog.models_empty q6.stage) q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q15 (@Transfer.tr_std q6.stage ℕ 1) :);
                                                                   have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q10 1) _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                                                   (q10 + 1) _ (fun i => q2 (q6.run i) + q2 (q6.run i) + 1 + 1) (@Transfer.Prog.models_empty q6.stage) q17 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                   Fin ρ.2) _ _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Cell _ (fun i => Fin (q2 (q6.run i) + q2
                                                                   (q6.run i) + 1 + 1)) q9 q19 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q46) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _
                                                                   (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q6.stage) (@Rep.reidx q1 _ _ _ q4 q5 q6)) (@Rep.reidx q1 _ _ _ q2 q3 q6)) :);
                                                                   have q48 := (@Transfer.Prog.models_push q6.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Bank Cell) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
                                                                   (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Bank) Cell) spread (fun i =>
                                                                   ⟨⟨PUnit.unit, Fin (q4 (q6.run i))⟩, Fin (q2 (q6.run i) + q2 (q6.run i) + 1 + 1)⟩) (fun i x => Fin.last (q2 (q6.run i) + q2 (q6.run i) + 1)) q20 q47 :);
                                                                   have q49 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Bank _ i _ q7 q48 q8 :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                   (@ieval._proof_1 Bank Cell spread i) _ q49 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 503600000) _ (fun i => q2 (q6.run i))
                                                                   (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q66) _ q67 :);
                                                                   have q69 := (Transfer.tr_eq _ _ (ieval spread i) variance _ _ q50 q68 :); have q71 := (fun (q70 : ShelfModel.Sample) => q0 (q2 (q6.run q70)) (q4 (q6.run q70)) (q7 q70) :);
                                                                   (Transfer.doneBase q6.stage _ (Transfer.finish _ _ q69 q71) :) :); (Transfer.discharge _ _ Bank _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                                                                   (PUnit.{1}) _ _ _ _ _ q4 (@Transfer.Prog.models_empty q1) q5)) q73 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q75 :) :);
                                                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q77 :)
                                                                 exact Transfer.doneClose _ _ q79); clear i; intro capture capture i); rfl

set_option maxHeartbeats 4000000 in
def endPos (n : ℕˢ) : EndPos :=
  (@Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => @Fin (@HAdd.hAdd ℕ ℕ ℕ _ (delta% (delta% ρ.1).2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (fun ρ => ⟨min (delta% ρ.2)
    (delta% (delta% ρ.1).2), ((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       exact Nat.lt_succ_of_le (Nat.min_le_right hpb0.snd hpb0.fst.snd)))) : ∀ (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ), min (delta% ρ.2) (delta% (delta% ρ.1).2) < Nat.succ (delta% (delta% ρ.1).2)) ρ⟩) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 506000000)) n) EndPos (by
      (set_option backward.isDefEq.respectTransparency false in
       have q16 := fun (q1 : ShelfModel.Stage) => have q14 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (QN 506000000) q2) => have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat N 1) _
         (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3) (@Transfer.tr_std q1 ℕ _)) :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
         (fixed ℕ) _ (N + 1) _ (fun i => q2 i + 1) (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
         (QN 506000000) _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q12 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q4 q9 q5 :);
         have q11 := (@Transfer.Prog.fits q1 ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin (ρ.1.2 + 1)) (fun ρ => ⟨min ρ.2 ρ.1.2, Nat.lt_succ_of_le (Nat.min_le_right ρ.2 ρ.1.2)⟩) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ)
         (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 506000000)) n) EndPos (fun i => ⟨⟨PUnit.unit, q2 i⟩, q4 i⟩) q10 q8 :); (Transfer.doneBase q1 _ q11 :) :); (Transfer.dischargeFixed _ _ _ _ _
         (@Transfer.tr_std q1 Type ℕ) q12 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q14 :)
       exact Transfer.doneClose _ _ q16)))

theorem fits_page : Fits Page := (.of (by (set_option backward.isDefEq.respectTransparency false in
                                           let q2 : (Hy ℝ) := hnatCast (hcard Cell)
                                           have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                           let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                           let q6 := Slack 692000000
                                           let q7 := Tropic.Step.zero q5
                                           have q9 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 q7 q6) (@And.left _ _ (@Slack_growth _))
                                             (Tropic.Step.of_zero q5 q6 true q3)
                                           let q10 := Tropic.Step.one q5
                                           have q11 := Tropic.Step.cmp_link q5 (Scale.v pound) q6 q10 (@And.right _ _ (@SlackS_cmp _)) q9
                                           let q12 := Q 503600000
                                           have q13 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q10) (Tropic.fork q5 1 (fun h => Q 509999999) fun h => Tropic.Step.cost q5 (Q 509999999)))
                                                                                 (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q6) fun h => q2) (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q12) fun h => q12)) }) 2 (Tropic.Step.cost q5
                                             (Q 509999999)) 9 rfl rfl
                                           let q14 := Tropic.Step.two q5
                                           have q15 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q14 q12) (Q 509999999)) (Scale.v pound))
                                           have q16 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q15)
                                           have q17 := @Nat.le_of_ble_eq_true (Nat.succ 503600000) 509999999 rfl
                                           have q18 := @Iff.mp _ (¬Tropic.Cmp q5 q12 (Q 509999999) q10) (@Iff.refl _) (Q_gap q17)
                                           have q19 := Tropic.Mag.weak _ _ _ q14 _ _ (@Tropic.spot_intro q5 _ 1 _ 9 rfl rfl) _ _ q13 (Tropic.Step.cost_lb q5 (Q 509999999)) (Tropic.Step.cmp_z _ _ _ _ q18) (@Tropic.Mag.leftMark q5 _ q14 q12
                                             (@Tropic.Mag.leftMark q5 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q15)))
                                           have q20 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q13 q16) _ q19
                                           have q21 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q10 9 rfl rfl))) _ q20
                                           have q22 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q10) (Tropic.fork q5 1 (fun h => Q 509999999) fun h => Tropic.Step.cost q5 (Q 509999999)))
                                                                                 (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q6) fun h => q2) (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q12) fun h => q12)) }) 0 q10 9 rfl rfl
                                           have q23 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q10) (Tropic.fork q5 1 (fun h => Q 509999999) fun h => Tropic.Step.cost q5 (Q 509999999)))
                                                                                 (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q6) fun h => q2) (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q12) fun h => q12)) }) 1 (Q 509999999) 9 rfl rfl
                                           have q24 := @Iff.mp _ (¬Tropic.Cmp q5 q14 (Q 509999999) q10) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                           have q25 := Tropic.checked q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q10) (Tropic.fork q5 1 (fun h => Q 509999999) fun h => Tropic.Step.cost q5 (Q 509999999)))
                                                                              (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q6) fun h => q2) (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q12) fun h => q12)) }) (Tropic.Pack.plus
                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.plus (Tropic.Pack.swap
                                             (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
                                           have q26 := Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _ q23 q24 q11 _ q21 q25
                                           have q27 := Tropic.Mag.joinOut _ _ _ _ q26 (@Tropic.Mag.forceOut q5 _ _ q12 q10 _ q22 _ _ q23 q18 q11 _ q21 q25)
                                           have q28 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 509999999) q6 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                                           have q29 := Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _ (@Tropic.spot_intro q5 _ 3 q6 9 rfl rfl) q28 q11 _ (@Tropic.Mag.weak q5 _ _ _ q6 _ (@Tropic.spot_intro q5 _ 3 q6 9 rfl rfl) q10 _ q22
                                             (@And.right _ _ (@SlackS_cmp _)) q9 (@Tropic.Mag.rightMark q5 _ _ _ q15)) (@Tropic.checked q5 _ _ 9 rfl rfl)
                                           have q30 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q22)) _ (@Tropic.Mag.marked q5 _ _ q12 _ (@Tropic.spot_intro q5 _ 5 _ 9 rfl rfl)
                                             (@Tropic.Mag.rightMark q5 _ q14 q12 (@Tropic.Mag.leftMark q5 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q15))))
                                           have q33 := fun (q31 : Tropic.Good q5 false false q12) => @Iff.mp (0 < q12) (¬Tropic.Good q5 true true q12) (Tropic.Op.ltNot q5 q7 q12) (@And.left _ _ (@Q_large _))
                                             (Tropic.Step.of_zero q5 q12 true q31)
                                           have q34 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q10) (Tropic.fork q5 1 (fun h => Q 509999999) fun h => Tropic.Step.cost q5 (Q 509999999)))
                                                                                 (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q6) fun h => q2) (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q12) fun h => q12)) }) 6 q12 9 rfl rfl
                                           have q35 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q10) (Tropic.fork q5 1 (fun h => Q 509999999) fun h => Tropic.Step.cost q5 (Q 509999999)))
                                                                                 (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q6) fun h => q2) (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q12) fun h => q12)) }) 5
                                             (Tropic.Step.cost q5 q12) 9 rfl rfl
                                           have q36 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q5 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q15))
                                           have q37 := Tropic.Mag.weak _ _ _ q14 _ _ q34 _ _ q35 (Tropic.Step.cost_lb q5 q12) q33 q36
                                           have q40 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q14 (Q 509999999)) (Scale.v pound))
                                           have q41 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q40)
                                           have q42 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q13 q41) _ (@Tropic.Mag.weak q5 _ _ q14 _ _ q23 _ _ q13 (Tropic.Step.cost_lb q5 (Q 509999999)) (Tropic.Step.cmp_z _ _ _ _ q18)
                                             (@Tropic.Mag.leftMark q5 _ q14 _ (Tropic.Mag.leftMark _ _ _ _ q40)))
                                           have q43 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q22)) _ q42
                                           have q44 := Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _ q23 q24 q11 _ q43 q25
                                           have q45 := Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _ (@Tropic.spot_intro q5 _ 3 q6 9 rfl rfl) q28 q11 _ (@Tropic.Mag.weak q5 _ _ _ q6 _ (@Tropic.spot_intro q5 _ 3 q6 9 rfl rfl) q10 _ q22
                                             (@And.right _ _ (@SlackS_cmp _)) q9 (@Tropic.Mag.rightMark q5 _ _ _ q40)) (@Tropic.checked q5 _ _ 9 rfl rfl)
                                           have q49 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))
                                           have q50 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q49 rfl
                                           let q51 : (Hy ℝ) := hnatCast 1
                                           have q52 := Tropic.Op.aliasEq q5 q51 q10 Cash.NSARules.nat_one
                                           have q53 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q49 rfl
                                           let q54 := @Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))
                                           have q55 := Tropic.X.NF.scale q5 q10 q51 q54 q54 0 1 0 0 rfl q52 (Tropic.X.NF.one q5) q53
                                           let q56 := cap + cap
                                           let q57 := hnatCast q56 + q51
                                           let q58 := @Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨2, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (hnatCast (QN 503600000)) (nat_lit 1)
                                             (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)))
                                           let q59 := @Cash.Proof.node (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q54 q58
                                           have q60 := Tropic.Op.aliasEq q5 (hnatCast q56) (hnatCast cap + hnatCast cap) (Cash.NSARules.nat_add cap cap)
                                           have q61 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (hnatCast cap + hnatCast cap)
                                           have q62 := @Cash.Proof.aLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (hnatCast (QN 503600000)) (nat_lit 1) (@Cash.Proof.eps
                                             (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                           have q63 := Tropic.X.NF.add q5 (hnatCast (QN 503600000)) (hnatCast (QN 503600000)) (hnatCast cap + hnatCast cap) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩)
                                             (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (hnatCast (QN 503600000)) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf
                                             (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (hnatCast (QN 503600000)) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El
                                             (fixed ℝ)) (Tropic.X.NF.setup q5)))) q58 q61 (Tropic.X.NF.atom q5 (hnatCast (QN 503600000))) (Tropic.X.NF.atom q5 (hnatCast (QN 503600000))) q62
                                           have q64 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (hnatCast (QN 503600000)) (nat_lit 1) (@Cash.Proof.eps
                                             (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)))
                                           have q65 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q64 (@Eq.refl Bool true)
                                           have q66 := Tropic.X.NF.scale q5 (hnatCast cap + hnatCast cap) (hnatCast q56) q58 q58 0 1 0 0 (@Eq.refl Bool true) q60 q63 q65
                                           have q67 := @Cash.Proof.ajs (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q58 q54
                                           have q68 := Tropic.X.NF.add q5 (hnatCast q56) q51 q57 q58 q54 q59 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q57) q66 q55 q67
                                           have q69 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q54 q58
                                           have q70 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q53 q65 q69
                                           let q71 : (Hy ℝ) := hnatCast (q56 + 1)
                                           have q72 := Tropic.X.NF.scale q5 q57 q71 q59 q59 0 1 0 0 rfl (@Tropic.Op.aliasEq q5 _ _ (@Cash.NSARules.nat_add _ _)) q68 q70
                                           let q73 := q71 + q51
                                           let q74 := @Cash.Proof.node (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨2, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                                             (Tropic.X.NF.setup q5))) q58
                                           have q75 := @Cash.Proof.aLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                           have q76 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨2, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                                             (Tropic.X.NF.setup q5))) q58
                                           have q77 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q75 q76
                                           have q78 := Tropic.X.NF.add q5 q71 q51 q73 q59 q54 q74 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q73) q72 q55 q77
                                           have q79 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q49 rfl
                                           have q80 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q79 q65 q76
                                           have q81 := Tropic.X.NF.scale q5 q73 (hnatCast (q56 + 1 + 1)) q74 q74 0 1 0 0 rfl (@Tropic.Op.aliasEq q5 _ _ (@Cash.NSARules.nat_add _ _)) q78 q80
                                           have q82 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                           have q83 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                                             (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))))
                                           have q84 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q82 q83
                                           have q85 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (hnatCast (QN 503600000)) (nat_lit 1) (@Cash.Proof.eps
                                             (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                           have q86 := @Cash.Proof.azr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                                             (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))))
                                           have q87 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q84 q85 q86
                                           have q88 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q2 (hnatCast (q56 + 1 + 1))) (Tropic.X.NF.atom q5 q2) q81 q87
                                           have q89 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 _) (@card_fin_cast _))
                                           have q90 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.z (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))
                                           have q91 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                                             (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q92 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q82 q91 q90
                                           have q93 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q92 q85 q90
                                           have q94 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q2 _ _ _ q88 q89) q93
                                           have q95 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                                             (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))))
                                           have q96 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q82 q95
                                           have q97 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                                             (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)))) q58
                                           have q98 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q96 q97
                                           have q100 := Tropic.Op.subRow q5 (hnatCast (QN 503600000)) q12
                                           have q101 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q12 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                                             (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q102 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                                             (Tropic.X.NF.setup q5) (hnatCast (QN 503600000)) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))))
                                           have q103 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q101 q102
                                           have q104 := Tropic.X.NF.sub _ _ _ _ _ _ _ q100 (Tropic.X.NF.atom q5 (hnatCast (QN 503600000))) (Tropic.X.NF.atom q5 q12) q103
                                           have q105 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ q12) (@QN_cast _))
                                           have q106 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q12 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                                             (Tropic.X.NF.setup q5)))
                                           have q107 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q106 rfl
                                           have q108 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q64 rfl
                                           have q109 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨2, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                                             (Tropic.X.NF.setup q5) q12 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨0, 2, 0⟩)
                                             (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (hnatCast (QN 503600000)) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))))
                                           have q110 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q107 q108 q109
                                           have q111 := Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q2 _ _ _ q104 q105) q110
                                           have q112 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q106 rfl
                                           have q114 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q12 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                                             (Tropic.X.NF.setup q5))) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                           have q115 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨0, 2, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                                             (Tropic.X.NF.setup q5) (hnatCast (QN 503600000)) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))))
                                           have q116 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q114 q115
                                           have q118 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (hnatCast (QN 503600000)) (nat_lit 1) (@Cash.Proof.eps
                                             (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                           have q119 := @Cash.Proof.azr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                                             (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))))
                                           have q120 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q118 q119
                                           have q121 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                                             (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q130 := fun (q1 : ¬Scale.Mod pound q2) => have q47 := (fun (q39 : Tropic.Cmp q5 q14 q2 q10) => have q46 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q44 q45)
                                             (@Tropic.Mag.forceOut q5 _ _ _ q10 _ q22 q2 _ (@Tropic.spot_intro q5 _ 4 q2 9 rfl rfl) q1 q11 _ (@Tropic.Mag.weak q5 _ _ q14 q2 _ (@Tropic.spot_intro q5 _ 4 q2 9 rfl rfl) q10 _ q22 q39
                                             (@Tropic.Step.cmp_z q5 _ q2 q10 q1) (@Tropic.Mag.leftMark q5 _ q14 _ (Tropic.Mag.leftMark _ _ _ _ q40))) (@Tropic.checked q5 _ _ 9 rfl rfl)) :); (Tropic.Mag.finish _ _ q46 :) :);
                                             have q48 := (Tropic.X.D.small _ true _ true q10 _ (Tropic.X.NF.one q5) q47 :); have q99 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q48 q50) q94 q98 :); have q125 := (fun
                                             (q38 : ¬Tropic.Cmp q5 q14 q2 q12) => have q113 := (Tropic.X.D.small q5 true q2 true q12 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El
                                             (fixed ℝ)) (Tropic.X.NF.setup q5) q12 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)))) (Tropic.X.NF.atom q5 q12) q38 :); have q117 := (Tropic.X.D.plus _ _ _ _ _ _
                                             (Tropic.X.D.scale _ _ _ _ _ _ _ _ q113 q112) q111 q116 :); have q122 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q99 q117 q120) (Tropic.X.NF.atom q5 q2) q121 :);
                                             have q123 := (Tropic.Step.sign_zero q5 q2 (@Cash.NSARules.nat_nonneg _) q122 :); (Tropic.Step.cmp_z q5 (Scale.v pound) q2 q10 q1 q123 :) :); have q126 := (Tropic.Mag.weak _ _ _ _ _ _
                                             (@Tropic.spot_intro q5 _ 4 q2 9 rfl rfl) _ _ q34 (Classical.byContradiction q125) (Tropic.Step.cmp_z q5 (Scale.v pound) q2 q10 q1) q36 :); have q127 := (Tropic.Mag.plus _ _ _ _ q30 _
                                             (Tropic.Mag.plus _ _ _ _ q37 _ q126) :); have q128 := (Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _ (@Tropic.spot_intro q5 _ 4 q2 9 rfl rfl) q1 q11 _ q127 (@Tropic.checked q5 _ _ 9 rfl
                                             (@Eq.refl Bool true)) :); have q129 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q27 q29) q128 :); (Tropic.Mag.finish _ _ q129 :)
                                           exact Classical.byContradiction q130)) : Fits Cell).arr (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                        let q2 : (Hy ℝ) := hnatCast (hcard Bank)
                                                                                                        have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                        let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                                                        let q6 := Slack 692000000
                                                                                                        let q7 := Tropic.Step.zero q5
                                                                                                        have q9 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 q7 q6)
                                                                                                          (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q5 q6 true q3)
                                                                                                        let q10 := Tropic.Step.one q5
                                                                                                        have q11 := Tropic.Step.cmp_link q5 (Scale.v pound) q6 q10 (@And.right _ _ (@SlackS_cmp _)) q9
                                                                                                        let q12 := Q 506000000
                                                                                                        let q13 := Q 509999999
                                                                                                        have q14 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2)
                                                                                                                                              (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q12) (Tropic.fork q5 3 (fun h => q12) fun h =>
                                                                                                                                              q13))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q13) fun h => q6)
                                                                                                          (Tropic.fork q5 7 (fun h => Tropic.Op.sub q5 q2 (hnatCast N)) (Tropic.fork q5 8 (fun h => hnatCast N) fun h => Tropic.Op.sub q5
                                                                                                          (hnatCast N) q12))) }) 2 (Tropic.Step.cost q5 q12) 11 rfl rfl
                                                                                                        have q15 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v pound) q12) q13)
                                                                                                        have q16 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q15)
                                                                                                        have q17 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _
                                                                                                          (@Tropic.spot_intro q5 _ 0 q10 11 rfl rfl))) _ (Tropic.Mag.marked _ _ _ _ _ q14 q16)
                                                                                                        have q20 := fun (q18 : Tropic.Good q5 false false q12) => @Iff.mp (0 < q12) (¬Tropic.Good q5 true true q12) (Tropic.Op.ltNot q5 q7 q12)
                                                                                                          (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q12 true q18)
                                                                                                        let q21 := Tropic.Step.two q5
                                                                                                        have q22 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2)
                                                                                                                                              (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q12) (Tropic.fork q5 3 (fun h => q12) fun h =>
                                                                                                                                              q13))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q13) fun h => q6)
                                                                                                          (Tropic.fork q5 7 (fun h => Tropic.Op.sub q5 q2 (hnatCast N)) (Tropic.fork q5 8 (fun h => hnatCast N) fun h => Tropic.Op.sub q5
                                                                                                          (hnatCast N) q12))) }) 3 q12 11 rfl rfl
                                                                                                        have q23 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v pound) q12) q13)
                                                                                                        have q24 := Tropic.Mag.weak _ _ _ q21 _ _ q22 _ _ q14 (Tropic.Step.cost_lb q5 q12) q20 q23
                                                                                                        have q26 := Tropic.Lin.ofZero _ _ true q2 _ (@Tropic.Lin.rzPlus q5 _ _ (@Tropic.Lin.radd q5 _ _ _
                                                                                                          (@Tropic.spot_intro q5 _ 7 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 8 _ 11 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 1 q2 11 rfl rfl)
                                                                                                          (@Tropic.Op.subRow q5 q2 _)) _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 9 _ 11 rfl rfl) q12 _ q22 _ _
                                                                                                          (@Tropic.spot_intro q5 _ 8 _ 11 rfl rfl) (@Tropic.Op.subRow q5 _ q12)))
                                                                                                        have q27 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2)
                                                                                                                                              (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q12) (Tropic.fork q5 3 (fun h => q12) fun h =>
                                                                                                                                              q13))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q13) fun h => q6)
                                                                                                          (Tropic.fork q5 7 (fun h => Tropic.Op.sub q5 q2 (hnatCast N)) (Tropic.fork q5 8 (fun h => hnatCast N) fun h => Tropic.Op.sub q5
                                                                                                          (hnatCast N) q12))) }) 7 (Tropic.Op.sub q5 q2 (hnatCast N)) 11 rfl rfl
                                                                                                        have q28 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 _) (@card_fin_cast _))
                                                                                                        have q29 := Tropic.Lin.plus _ _ _ _ _ q26 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7)))
                                                                                                          (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q27 q28)
                                                                                                        have q30 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2)
                                                                                                                                              (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q12) (Tropic.fork q5 3 (fun h => q12) fun h =>
                                                                                                                                              q13))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q13) fun h => q6)
                                                                                                          (Tropic.fork q5 7 (fun h => Tropic.Op.sub q5 q2 (hnatCast N)) (Tropic.fork q5 8 (fun h => hnatCast N) fun h => Tropic.Op.sub q5
                                                                                                          (hnatCast N) q12))) }) 9 (Tropic.Op.sub q5 (hnatCast N) q12) 11 rfl rfl
                                                                                                        have q31 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ q12) (@QN_cast _))
                                                                                                        have q41 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2)
                                                                                                                                              (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q12) (Tropic.fork q5 3 (fun h => q12) fun h =>
                                                                                                                                              q13))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q13) fun h => q6)
                                                                                                          (Tropic.fork q5 7 (fun h => Tropic.Op.sub q5 q2 (hnatCast N)) (Tropic.fork q5 8 (fun h => hnatCast N) fun h => Tropic.Op.sub q5
                                                                                                          (hnatCast N) q12))) }) 0 q10 11 rfl rfl
                                                                                                        have q42 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2)
                                                                                                                                              (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q12) (Tropic.fork q5 3 (fun h => q12) fun h =>
                                                                                                                                              q13))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q13) fun h => q6)
                                                                                                          (Tropic.fork q5 7 (fun h => Tropic.Op.sub q5 q2 (hnatCast N)) (Tropic.fork q5 8 (fun h => hnatCast N) fun h => Tropic.Op.sub q5
                                                                                                          (hnatCast N) q12))) }) 1 q2 11 rfl rfl
                                                                                                        have q43 := Tropic.checked q5 ({ base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2)
                                                                                                                                           (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q12) (Tropic.fork q5 3 (fun h => q12) fun h => q13)))
                                                                                                                                           (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q13) fun h => q6) (Tropic.fork q5 7
                                                                                                          (fun h => Tropic.Op.sub q5 q2 (hnatCast N)) (Tropic.fork q5 8 (fun h => hnatCast N) fun h => Tropic.Op.sub q5 (hnatCast N) q12))) })
                                                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))
                                                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))
                                                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))
                                                                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))))) 11 rfl rfl
                                                                                                        have q45 := @Nat.le_of_ble_eq_true (Nat.succ 506000000) 509999999 rfl
                                                                                                        have q46 := @Iff.mp _ (¬Tropic.Cmp q5 q12 q13 q10) (@Iff.refl _) (Q_gap q45)
                                                                                                        have q47 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2)
                                                                                                                                              (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q12) (Tropic.fork q5 3 (fun h => q12) fun h =>
                                                                                                                                              q13))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q13) fun h => q6)
                                                                                                          (Tropic.fork q5 7 (fun h => Tropic.Op.sub q5 q2 (hnatCast N)) (Tropic.fork q5 8 (fun h => hnatCast N) fun h => Tropic.Op.sub q5
                                                                                                          (hnatCast N) q12))) }) 4 q13 11 rfl rfl
                                                                                                        have q48 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2)
                                                                                                                                              (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q12) (Tropic.fork q5 3 (fun h => q12) fun h =>
                                                                                                                                              q13))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q13) fun h => q6)
                                                                                                          (Tropic.fork q5 7 (fun h => Tropic.Op.sub q5 q2 (hnatCast N)) (Tropic.fork q5 8 (fun h => hnatCast N) fun h => Tropic.Op.sub q5
                                                                                                          (hnatCast N) q12))) }) 5 (Tropic.Step.cost q5 q13) 11 rfl rfl
                                                                                                        have q49 := Tropic.Mag.weak _ _ _ q21 _ _ q47 _ _ q48 (Tropic.Step.cost_lb q5 q13) (Tropic.Step.cmp_z _ _ _ _ q46) q23
                                                                                                        have q50 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ q13 _ (@Tropic.spot_intro q5 _ 5 _ 11 rfl rfl)
                                                                                                          (@Tropic.Mag.rightMark q5 _ _ q13 q15)) _ q49
                                                                                                        have q51 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q41)) _ q50
                                                                                                        have q52 := Tropic.checked q5 ({ base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2)
                                                                                                                                           (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q12) (Tropic.fork q5 3 (fun h => q12) fun h => q13)))
                                                                                                                                           (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q13) fun h => q6) (Tropic.fork q5 7
                                                                                                          (fun h => Tropic.Op.sub q5 q2 (hnatCast N)) (Tropic.fork q5 8 (fun h => hnatCast N) fun h => Tropic.Op.sub q5 (hnatCast N) q12))) })
                                                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))
                                                                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))
                                                                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))))) 11 rfl rfl
                                                                                                        have q53 := Tropic.Mag.forceOut _ _ _ _ _ _ q41 _ _ q47 q46 q11 _ q51 q52
                                                                                                        have q54 := @Iff.mp _ (¬Tropic.Cmp q5 q13 q6 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                                                                                                        have q55 := Tropic.Mag.forceOut _ _ _ _ _ _ q41 _ _ (@Tropic.spot_intro q5 _ 6 q6 11 rfl rfl) q54 q11 _ (@Tropic.Mag.weak q5 _ _ _ q6 _
                                                                                                          (@Tropic.spot_intro q5 _ 6 q6 11 rfl rfl) q10 _ q41 (@And.right _ _ (@SlackS_cmp _)) q9 (@Tropic.Mag.leftMark q5 _ _ q12
                                                                                                          (Tropic.Mag.leftMark _ _ _ _ q15))) (@Tropic.checked q5 _ _ 11 rfl rfl)
                                                                                                        have q57 := fun (q1 : ¬Scale.Mod pound q2) => have q36 := (fun (q33 : Tropic.Good q5 true true q2) =>
                                                                                                          have q34 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (hcard (HFin N))) q33 :); (Tropic.Step.cmp_z q5
                                                                                                          (Scale.v pound) q2 q10 q1 q34 :) :); have q38 := (fun (q25 : ¬Tropic.Cmp q5 q21 q2 q12) => have q32 := (Tropic.Lin.plus _ _ _ _
                                                                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q22 q25) (Tropic.Pack.swap
                                                                                                          (Tropic.Pack.spot (Nat.pow 11 9))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q30 q31) :); (Tropic.Lin.finish q5
                                                                                                          ({ base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h =>
                                                                                                               Tropic.Step.cost q5 q12) (Tropic.fork q5 3 (fun h => q12) fun h => q13))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h =>
                                                                                                          Tropic.Step.cost q5 q13) fun h => q6) (Tropic.fork q5 7 (fun h => Tropic.Op.sub q5 q2 (hnatCast N)) (Tropic.fork q5 8 (fun h =>
                                                                                                          hnatCast N) fun h => Tropic.Op.sub q5 (hnatCast N) q12))) }) true q2 true (Tropic.Pack.spot (Nat.pow 11 1))
                                                                                                          (@Tropic.spot_intro q5 _ 1 q2 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                          (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))
                                                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 9)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap
                                                                                                          (Tropic.Pack.spot (Nat.pow 11 8))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                          (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))))) (Tropic.Lin.plus _ _ _ _ _ q29 _ q32) 0
                                                                                                          (@Tropic.checked q5 _ _ 11 rfl rfl) q36 :) :); have q39 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                                          (@Tropic.spot_intro q5 _ 1 q2 11 rfl rfl) _ _ q22 (Classical.byContradiction q38) (Tropic.Step.cmp_z q5
                                                                                                          (Scale.v pound) q2 q10 q1) q23 :); have q40 := (Tropic.Mag.plus _ _ _ _ q17 _ (Tropic.Mag.plus _ _ _ _ q24 _ q39) :);
                                                                                                          have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _ q41 _ _ q42 q1 q11 _ q40 q43 :); have q56 := (Tropic.Mag.joinOut _ _ _ _
                                                                                                          (Tropic.Mag.joinOut _ _ _ _ q44 q53) q55 :); (Tropic.Mag.finish _ _ q56 :)
                                                                                                        exact Classical.byContradiction q57))

theorem fits_row : Fits Row := fits_bit.prod (fits_page.prod (.of (by (set_option backward.isDefEq.respectTransparency false in
                                                                       let q2 : (Hy ℝ) := hnatCast (hcard EndPos)
                                                                       have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                       let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                       let q6 := Slack 692000000
                                                                       let q7 := Tropic.Step.zero q5
                                                                       have q9 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 q7 q6) (@And.left _ _ (@Slack_growth _))
                                                                         (Tropic.Step.of_zero q5 q6 true q3)
                                                                       let q10 := Tropic.Step.one q5
                                                                       have q11 := Tropic.Step.cmp_link q5 (Scale.v pound) q6 q10 (@And.right _ _ (@SlackS_cmp _)) q9
                                                                       let q12 := Q 506000000
                                                                       have q13 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q10) (Tropic.fork q5 1 (fun h => Q 509999999) fun h =>
                                                                                                             Tropic.Step.cost q5 (Q 509999999))) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q6) fun h => q2) (Tropic.fork q5 5 (fun h =>
                                                                         Tropic.Step.cost q5 q12) fun h => q12)) }) 2 (Tropic.Step.cost q5 (Q 509999999)) 9 rfl rfl
                                                                       let q14 := Tropic.Step.two q5
                                                                       have q15 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q14 q12) (Q 509999999)) (Scale.v pound))
                                                                       have q16 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q15)
                                                                       have q17 := @Nat.le_of_ble_eq_true (Nat.succ 506000000) 509999999 rfl
                                                                       have q18 := @Iff.mp _ (¬Tropic.Cmp q5 q12 (Q 509999999) q10) (@Iff.refl _) (Q_gap q17)
                                                                       have q19 := Tropic.Mag.weak _ _ _ q14 _ _ (@Tropic.spot_intro q5 _ 1 _ 9 rfl rfl) _ _ q13 (Tropic.Step.cost_lb q5 (Q 509999999)) (Tropic.Step.cmp_z _ _ _ _ q18)
                                                                         (@Tropic.Mag.leftMark q5 _ q14 q12 (@Tropic.Mag.leftMark q5 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q15)))
                                                                       have q20 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q13 q16) _ q19
                                                                       have q21 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q10 9 rfl rfl))) _ q20
                                                                       have q22 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q10) (Tropic.fork q5 1 (fun h => Q 509999999) fun h =>
                                                                                                             Tropic.Step.cost q5 (Q 509999999))) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q6) fun h => q2) (Tropic.fork q5 5 (fun h =>
                                                                         Tropic.Step.cost q5 q12) fun h => q12)) }) 0 q10 9 rfl rfl
                                                                       have q23 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q10) (Tropic.fork q5 1 (fun h => Q 509999999) fun h =>
                                                                                                             Tropic.Step.cost q5 (Q 509999999))) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q6) fun h => q2) (Tropic.fork q5 5 (fun h =>
                                                                         Tropic.Step.cost q5 q12) fun h => q12)) }) 1 (Q 509999999) 9 rfl rfl
                                                                       have q24 := @Iff.mp _ (¬Tropic.Cmp q5 q14 (Q 509999999) q10) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                                                       have q25 := Tropic.checked q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q10) (Tropic.fork q5 1 (fun h => Q 509999999) fun h =>
                                                                                                          Tropic.Step.cost q5 (Q 509999999))) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q6) fun h => q2) (Tropic.fork q5 5 (fun h =>
                                                                         Tropic.Step.cost q5 q12) fun h => q12)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))
                                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                         (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
                                                                       have q26 := Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _ q23 q24 q11 _ q21 q25
                                                                       have q27 := Tropic.Mag.joinOut _ _ _ _ q26 (@Tropic.Mag.forceOut q5 _ _ q12 q10 _ q22 _ _ q23 q18 q11 _ q21 q25)
                                                                       have q28 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 509999999) q6 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                                                                       have q29 := Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _ (@Tropic.spot_intro q5 _ 3 q6 9 rfl rfl) q28 q11 _ (@Tropic.Mag.weak q5 _ _ _ q6 _
                                                                         (@Tropic.spot_intro q5 _ 3 q6 9 rfl rfl) q10 _ q22 (@And.right _ _ (@SlackS_cmp _)) q9 (@Tropic.Mag.rightMark q5 _ _ _ q15)) (@Tropic.checked q5 _ _ 9 rfl rfl)
                                                                       have q30 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q22)) _ (@Tropic.Mag.marked q5 _ _ q12 _
                                                                         (@Tropic.spot_intro q5 _ 5 _ 9 rfl rfl) (@Tropic.Mag.rightMark q5 _ q14 q12 (@Tropic.Mag.leftMark q5 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q15))))
                                                                       have q33 := fun (q31 : Tropic.Good q5 false false q12) => @Iff.mp (0 < q12) (¬Tropic.Good q5 true true q12) (Tropic.Op.ltNot q5 q7 q12) (@And.left _ _ (@Q_large _))
                                                                         (Tropic.Step.of_zero q5 q12 true q31)
                                                                       have q34 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q10) (Tropic.fork q5 1 (fun h => Q 509999999) fun h =>
                                                                                                             Tropic.Step.cost q5 (Q 509999999))) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q6) fun h => q2) (Tropic.fork q5 5 (fun h =>
                                                                         Tropic.Step.cost q5 q12) fun h => q12)) }) 6 q12 9 rfl rfl
                                                                       have q35 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q10) (Tropic.fork q5 1 (fun h => Q 509999999) fun h =>
                                                                                                             Tropic.Step.cost q5 (Q 509999999))) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q6) fun h => q2) (Tropic.fork q5 5 (fun h =>
                                                                         Tropic.Step.cost q5 q12) fun h => q12)) }) 5 (Tropic.Step.cost q5 q12) 9 rfl rfl
                                                                       have q36 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q5 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q15))
                                                                       have q37 := Tropic.Mag.weak _ _ _ q14 _ _ q34 _ _ q35 (Tropic.Step.cost_lb q5 q12) q33 q36
                                                                       have q40 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q14 (Q 509999999)) (Scale.v pound))
                                                                       have q41 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q40)
                                                                       have q42 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q13 q41) _ (@Tropic.Mag.weak q5 _ _ q14 _ _ q23 _ _ q13 (Tropic.Step.cost_lb q5 (Q 509999999))
                                                                         (Tropic.Step.cmp_z _ _ _ _ q18) (@Tropic.Mag.leftMark q5 _ q14 _ (Tropic.Mag.leftMark _ _ _ _ q40)))
                                                                       have q43 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q22)) _ q42
                                                                       have q44 := Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _ q23 q24 q11 _ q43 q25
                                                                       have q45 := Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _ (@Tropic.spot_intro q5 _ 3 q6 9 rfl rfl) q28 q11 _ (@Tropic.Mag.weak q5 _ _ _ q6 _
                                                                         (@Tropic.spot_intro q5 _ 3 q6 9 rfl rfl) q10 _ q22 (@And.right _ _ (@SlackS_cmp _)) q9 (@Tropic.Mag.rightMark q5 _ _ _ q40)) (@Tropic.checked q5 _ _ 9 rfl rfl)
                                                                       have q49 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       let q50 : (Hy ℝ) := hnatCast (N + 1)
                                                                       let q51 : (Hy ℝ) := hnatCast N + hnatCast 1
                                                                       have q52 := Tropic.Op.aliasEq q5 q50 q51 (Cash.NSARules.nat_add N 1)
                                                                       let q53 : (Hy ℝ) := hnatCast (QN 506000000)
                                                                       have q54 := Tropic.Op.aliasEq q5 (hnatCast 1) q10 Cash.NSARules.nat_one
                                                                       have q55 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))
                                                                       have q56 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q55 rfl
                                                                       let q57 := @Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))
                                                                       have q58 := Tropic.X.NF.scale q5 q10 (hnatCast 1) q57 q57 0 1 0 0 rfl q54 (Tropic.X.NF.one q5) q56
                                                                       let q59 := @Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q53 (nat_lit 1)
                                                                         (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)))
                                                                       let q60 := @Cash.Proof.node (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q57 q59
                                                                       have q61 := @Cash.Proof.ajs (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q59 q57
                                                                       have q62 := Tropic.X.NF.add q5 q53 (hnatCast 1) q51 q59 q57 q60 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q51) (Tropic.X.NF.atom q5 q53) q58 q61
                                                                       have q63 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q57 q59
                                                                       have q64 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q53 (nat_lit 1)
                                                                         (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)))
                                                                       have q65 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q64 (@Eq.refl Bool true)
                                                                       have q66 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q56 q65 q63
                                                                       have q67 := Tropic.X.NF.scale q5 q51 q50 q60 q60 0 1 0 0 rfl q52 q62 q66
                                                                       have q68 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                       have q69 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre
                                                                         (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))))
                                                                       have q70 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q68 q69
                                                                       have q71 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q53 (nat_lit 1)
                                                                         (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                       have q72 := @Cash.Proof.azr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre
                                                                         (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))))
                                                                       have q73 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q70 q71 q72
                                                                       have q74 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q2 q50) (Tropic.X.NF.atom q5 q2) q67 q73
                                                                       have q75 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 q50) (@card_fin_cast _))
                                                                       have q76 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.z (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))
                                                                       have q77 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q2 (nat_lit 1)
                                                                         (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q78 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q68 q77 q76
                                                                       have q79 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q78 q71 q76
                                                                       have q80 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q2 _ _ _ q74 q75) q79
                                                                       have q81 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre
                                                                         (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))))
                                                                       have q82 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q68 q81
                                                                       have q83 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre
                                                                         (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)))) q59
                                                                       have q84 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q82 q83
                                                                       have q86 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q12 (nat_lit 1)
                                                                         (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                       have q87 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q59
                                                                       have q88 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q86 q87
                                                                       have q89 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q53 q12) (Tropic.X.NF.atom q5 q53) (Tropic.X.NF.atom q5 q12) q88
                                                                       have q90 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q53 q12) (@QN_cast _))
                                                                       have q91 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q53 (nat_lit 1)
                                                                         (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q92 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q86 q91 q76
                                                                       have q93 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q2 _ _ _ q89 q90) q92
                                                                       have q94 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q12 (nat_lit 1)
                                                                         (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q96 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre
                                                                         (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q53 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))))
                                                                       have q97 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q86 q96
                                                                       have q99 := @Cash.Proof.azr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre
                                                                         (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))))
                                                                       have q100 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q91 q99
                                                                       have q101 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q2 (nat_lit 1)
                                                                         (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                       have q110 := fun (q1 : ¬Scale.Mod pound q2) => have q47 := (fun (q39 : Tropic.Cmp q5 q14 q2 q10) => have q46 := (Tropic.Mag.joinOut _ _ _ _
                                                                         (Tropic.Mag.joinOut _ _ _ _ q44 q45) (@Tropic.Mag.forceOut q5 _ _ _ q10 _ q22 q2 _ (@Tropic.spot_intro q5 _ 4 q2 9 rfl rfl) q1 q11 _ (@Tropic.Mag.weak q5 _ _ q14 q2 _
                                                                         (@Tropic.spot_intro q5 _ 4 q2 9 rfl rfl) q10 _ q22 q39 (@Tropic.Step.cmp_z q5 _ q2 q10 q1) (@Tropic.Mag.leftMark q5 _ q14 _ (Tropic.Mag.leftMark _ _ _ _ q40)))
                                                                         (@Tropic.checked q5 _ _ 9 rfl rfl)) :); (Tropic.Mag.finish _ _ q46 :) :); have q48 := (Tropic.X.D.small _ true _ true q10 _ (Tropic.X.NF.one q5) q47 :);
                                                                         have q85 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q48 q49) q80 q84 :); have q105 := (fun (q38 : ¬Tropic.Cmp q5 q14 q2 q12) =>
                                                                         have q95 := (Tropic.X.D.small q5 true q2 true q12 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                                                                         (Tropic.X.NF.setup q5) q12 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)))) (Tropic.X.NF.atom q5 q12) q38 :);
                                                                         have q98 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q95 q94) q93 q97 :); have q102 := (Tropic.X.D.doneNeg _ _ _ _ _
                                                                         (Tropic.X.D.plus _ _ _ _ _ _ q85 q98 q100) (Tropic.X.NF.atom q5 q2) q101 :); have q103 := (Tropic.Step.sign_zero q5 q2 (Cash.NSARules.nat_nonneg (hcard (HFin
                                                                         (N + 1)))) q102 :); (Tropic.Step.cmp_z q5 (Scale.v pound) q2 q10 q1 q103 :) :); have q106 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                         (@Tropic.spot_intro q5 _ 4 q2 9 rfl rfl) _ _ q34 (Classical.byContradiction q105) (Tropic.Step.cmp_z q5 (Scale.v pound) q2 q10 q1) q36 :);
                                                                         have q107 := (Tropic.Mag.plus _ _ _ _ q30 _ (Tropic.Mag.plus _ _ _ _ q37 _ q106) :); have q108 := (Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _
                                                                         (@Tropic.spot_intro q5 _ 4 q2 9 rfl rfl) q1 q11 _ q107 (@Tropic.checked q5 _ _ 9 rfl (@Eq.refl Bool true)) :); have q109 := (Tropic.Mag.joinOut _ _ _ _
                                                                         (Tropic.Mag.joinOut _ _ _ _ q27 q29) q108 :); (Tropic.Mag.finish _ _ q109 :)
                                                                       exact Classical.byContradiction q110))))

scoped instance : HFinite Page := by (suffices q0 : ∀ (capture : ℕ), ∀ (x2 : ℕ), @Finite ((Fin capture) → @Fin (@HAdd.hAdd ℕ ℕ ℕ _ (@HAdd.hAdd ℕ ℕ ℕ _ (x2 + x2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) (@OfNat.ofNat ℕ
                                        (nat_lit 1) One.toOfNat1))) from (by
                                         set_option backward.isDefEq.respectTransparency false in
                                         let q9 := cap + cap + 1
                                         have q30 := fun (q1 : ShelfModel.Stage) => have q28 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (QN 506000000) q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q2
                                           (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                           (GermKit.U.standard Type) _ Bank _ (fun i => Fin (q2 i)) (@Transfer.Prog.models_empty q1) q7 :); have q26 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 (QN 503600000) q4) =>
                                           have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat cap cap) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q4 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q4
                                           (@Transfer.Prog.models_empty q1) q5) q5) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (cap + cap) _ (fun i => q4 i + q4 i) (@Transfer.Prog.models_empty q1) q10 :);
                                           have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q11 (@Transfer.tr_std q1 ℕ 1) :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat
                                           (cap + cap) 1) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ (fun i => q4 i + q4 i + 1) (@Transfer.Prog.models_empty q1) q13 :);
                                           have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q14 (@Transfer.tr_std q1 ℕ 1) :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _
                                           (@instAddHy._proof_1 ℕ instAddNat q9 1) _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q9 + 1) _ (fun i => q4 i + q4 i + 1 + 1)
                                           (@Transfer.Prog.models_empty q1) q16 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                           (GermKit.U.standard Type) _ Cell _ (fun i => Fin (q4 i + q4 i + 1 + 1)) q8 q18 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q19 :);
                                           have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Page _ (fun i => Fin (q2 i) → Fin (q4 i + q4 i + 1 + 1)) (@Transfer.Prog.models_empty q1) q20 :);
                                           have q22 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q21 :); have q24 := (fun (q23 : ShelfModel.Sample) => q0 (q2 q23) (q4 q23) :); have q25 := (Transfer.finish _ _ (Transfer.tr_fact
                                           (IsHFinite Page) _ q22) q24 :); (Transfer.doneBase q1 _ q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q26 :) :);
                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q28 :)
                                         exact Transfer.doneClose _ _ q30); intro capture capture); infer_instance
scoped instance : Testable Row := fits_row.test

/-- Index every token (base pages or computed pages). Some duplication permitted. -/
abbrev Name := Bit ×ᵢ Reads ×ᵢ Row
/-- Name with sign bit. -/
abbrev Tok := Name ×ᵢ Bit

def route (β : Type*) (base : Reads → β) (path : Row → β) (t : Name) : β :=
  open Classical in if ifst t = plus then base (ifst (isnd t)) else path (isnd (isnd t))

def readName (r : Reads) : Name :=
  ipair plus (ipair r (ipair live (ipair spread (endPos 0))))

def pathName (b : Bit) (q : Page) (t : ℕˢ) : Name :=
  ipair minus (ipair ∅ (ipair b (ipair q (endPos t))))

theorem legal_read : Legal readName := by unfold readName; exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ =>
                                            (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
  ρ.1.2) Bit (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Bit) (ProdObj Reads Row)) plus) J)
  (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ =>
  ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
  (GermKit.U.standard Type) Transfer.Prog.empty Reads) Row) J) a) (legal_auto (ipair live (ipair spread (endPos 0))) J))))
set_option maxRecDepth 100000 in
theorem legal_path : Legal pathName := by unfold pathName; (set_option backward.isDefEq.respectTransparency false in
                                                                     let q6 := internalSpace Dyn
                                                                     let q16 : (NSA.Obj.El Reads) := ∅
                                                                     let q19 := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2
                                                                     let q20 := GermKit.U.standard Type
                                                                     have q29 := instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
                                                                     have q57 := instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℕ)))
                                                                     let q65 := ProdObj Bit (ProdObj Reads Row)
                                                                     exact fun (q1 : Probe) => have q69 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El Bit) (q5 : Plot q4) => have q67 := (fun
                                                                       (q7 : Probe) (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : NSA.Obj.El q7.obj → NSA.Obj.El Page) (q10 : Plot q9) => have q64 := (fun (q11 : Probe) (q12 : NSA.Obj.El
                                                                       (Arr q11.obj q7.obj)) (q13 : NSA.Obj.El q11.obj → NSA.Obj.El (fixed ℕ)) (q14 : Plot q13) => have q18 := (fun (q15 : NSA.Obj.El q11.obj) => @ipair._proof_1 Bit
                                                                       (ProdObj Reads Row) minus (ipair q16 (ipair (q4 (ieval q8 (ieval q12 q15))) (ipair (q9 (ieval q12 q15)) (endPos (q13 q15))))) :); have q21 := (@legal_auto _ _ _
                                                                       (instAllLegalEl (fixed (Option (Sigma q19)))) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) q19 Bit (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
                                                                       Type) q20 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q20 Transfer.Prog.empty Bit) (ProdObj Reads Row)) minus) q11 :); have q24 := (fun (q22 : NSA.Obj.El q11.obj) =>
                                                                       @ipair._proof_1 Reads Row q16 (ipair (q4 (ieval q8 (ieval q12 q22))) (ipair (q9 (ieval q12 q22)) (endPos (q13 q22)))) :); have q25 := (@legal_auto _ _ _ (instAllLegalEl
                                                                       (fixed (Option (Sigma q19)))) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) q19 Reads (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q20
                                                                       (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q20 Transfer.Prog.empty Reads) Row) q16) q11 :); have q28 := (fun (q26 : NSA.Obj.El q11.obj) => @ipair._proof_1 Bit
                                                                       (ProdObj Page EndPos) (q4 (ieval q8 (ieval q12 q26))) (ipair (q9 (ieval q12 q26)) (endPos (q13 q26))) :); have q30 := (@legal_auto _ _ _ q29 (Transfer.Prog.push
                                                                       ((_ : PUnit.{1}) × Type) (fun ρ => Type) q20 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q20 Transfer.Prog.empty Bit) (ProdObj Page EndPos)) q11 :);
                                                                       have q31 := (Plot.app (@legal_ieval_const q11.obj q7.obj q12 q11) (plot_id q11) :); have q32 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q11) q31 :);
                                                                       have q33 := (Transfer.Prog.plot_push _ q19 q30 (Plot.app (Plot.asLegal q5 q11) q32) :); have q36 := (fun (q34 : NSA.Obj.El q11.obj) => @ipair._proof_1 Page EndPos (q9
                                                                       (ieval q12 q34)) (endPos (q13 q34)) :); have q37 := (@legal_auto _ _ _ q29 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q20
                                                                       (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q20 Transfer.Prog.empty Page) EndPos) q11 :); have q38 := (Transfer.Prog.plot_push _ q19 q37 (Plot.app
                                                                       (Plot.asLegal q10 q11) q31) :); have q56 := (fun (q39 : NSA.Obj.El q11.obj) => have q55 := (fun (q40 : ShelfModel.Stage) => have q53 := (fun
                                                                       (q41 : ShelfModel.Sample → ℕ) (q42 : Rep q40 (QN 506000000) q41) => have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat N 1) _
                                                                       (@Transfer.Prog.models_push q40 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q40 (PUnit.{1}) _ _ _ _ _ q41 (@Transfer.Prog.models_empty q40) q42)
                                                                       (@Transfer.tr_std q40 ℕ _)) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (N + 1) _ (fun i => q41 i + 1)
                                                                       (@Transfer.Prog.models_empty q40) q45 :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                       (fixed ℕ) _ (QN 506000000) _ q41 (@Transfer.Prog.models_empty q40) q42 :); have q51 := (fun (q43 : ShelfModel.Sample → ℕ) (q44 : Rep q40 (q13 q39) q43) =>
                                                                       have q49 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q13 q39) _ q43 q48 q44 :); have q50 := (@Transfer.Prog.fits q40 ((_ : (_ : PUnit.{1}) × ℕ) × ℕ)
                                                                       (fun ρ => Fin (ρ.1.2 + 1)) (fun ρ => ⟨min ρ.2 ρ.1.2, endPos._proof_1 ρ⟩) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ)
                                                                       (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 506000000)) (q13 q39)) EndPos (fun i => ⟨⟨PUnit.unit, q41 i⟩, q43 i⟩) q49 q47 :);
                                                                       (Transfer.doneBase q40 _ q50 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q40 Type ℕ) q51 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                       (@Transfer.tr_std q40 Type ℕ) q53 :) :); (Transfer.doneClose _ _ q55 :) :); have q58 := (@legal_auto _ _ _ q57 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
                                                                       (fixed ℕ) Transfer.Prog.empty (QN 506000000)) q11 :); have q59 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q56 (Transfer.Prog.plot_push _ (fun ρ => ℕ) q58 q14) :);
                                                                       have q60 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => endPos (q13 i)) q38 q59 :); have q61 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _
                                                                       (fun i => ipair (q9 (ieval q12 i)) (endPos (q13 i))) q33 (@Transfer.Prog.plot_read _ _ _ _ _ _ q36 q60) :); have q62 := (@Transfer.Prog.plot_push _ _ (fun ρ =>
                                                                       ρ.1.2) _ _ (fun i => ipair (q4 (ieval q8 (ieval q12 i))) (ipair (q9 (ieval q12 i)) (endPos (q13 i)))) q25 (@Transfer.Prog.plot_read _ _ _ _ _ _ q28 q61) :);
                                                                       have q63 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => ipair q16 (ipair (q4 (ieval q8 (ieval q12 i))) (ipair (q9 (ieval q12 i)) (endPos (q13 i))))) q21
                                                                       (@Transfer.Prog.plot_read _ _ _ _ _ _ q24 q62) :); (@Transfer.Prog.plot_read _ _ _ _ _ _ q18 q63 :) :); (@plot_fun q7 (fun i => NSA.Obj.El (fixed ℕ)) (fun i x =>
                                                                       NSA.Obj.El q65) q6 q6 (fun i => instLawElInternalSpaceDyn (fixed ℕ)) (fun i x => instLawElInternalSpaceDyn q65) (fun i t => ipair minus (ipair q16 (ipair (q4
                                                                       (ieval q8 i)) (ipair (q9 i) (endPos t))))) q64 :) :); (@plot_fun q2 (fun i => NSA.Obj.El Page) (fun i x => NSA.Obj.El (fixed ℕ) → NSA.Obj.El q65) q6 (Space.hom q6 q6)
                                                                       (fun i => instLawElInternalSpaceDyn Page) (fun i x => instLawForallHom) (fun i q t => ipair minus (ipair q16 (ipair (q4 i) (ipair q (endPos t))))) q67 :) :);
                                                                       (@plot_fun q1 (fun i => NSA.Obj.El Bit) (fun i x => NSA.Obj.El Page → NSA.Obj.El (fixed ℕ) → NSA.Obj.El q65) q6 (Space.hom q6 (Space.hom q6 q6)) (fun i =>
                                                                          instLawElInternalSpaceDyn Bit) (fun i x => instLawForallHom) (fun i b q t => ipair minus (ipair q16 (ipair b (ipair q (endPos t))))) q69 :))

theorem fits_tok : Fits Tok := (fits_bit.prod (fits_reads.prod fits_row)).prod fits_bit
scoped instance : Testable Tok := fits_tok.test

end OAI.NumberTheory.RankCircuits.XTR.Player
