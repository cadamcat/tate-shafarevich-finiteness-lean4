-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.Op.Port
import OAI.NumberTheory.RankCircuits.ScaleSeq

/-!
# Spectator sizes

The spectator is taken hyperfinite dyadic, of size super-polynomial but
sub-exponential in precision. This makes repeated provisioning of fresh dyadic
tensor factors available.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits NSA Pas Growth

def PowTwo (m : ℕˢ) : Prop := ∃ k : ℕˢ, m = 2^k

structure SmallPort (A : Obj.{0}) (n : ℕˢ) : Prop where
  dyadic : PowTwo (hcard A)
  small : ∃ k : ℕ, hcard A ≤ n^k

structure Room (S : Obj.{0}) (n : ℕˢ) : Prop where
  dyadic : PowTwo (hcard S)
  large : ∀ k : ℕ, n^k ≤ hcard S

structure Spectator where
  S : Obj.{0}
  n : ℕˢ
  [idx : HIdx S]
  [ne : Nonempty S]
  [fits : Fits S n]
  room : Room S n

attribute [instance] Spectator.idx Spectator.ne Spectator.fits

variable {S A B : Obj.{0}} {m n : ℕˢ}

lemma Spectator.large (sp : Spectator) : 1 ≺ (sp.n : ℝˢ) := sp.fits.large

lemma PowTwo.pos (h : PowTwo m) : 0 < m := by
  (suffices q0 : ∀ {m : ℕ}, (∃ k, m = Nat.cast 2 ^ k) → 0 < m from (by
      set_option backward.isDefEq.respectTransparency false in
      have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q22 := fun (q1 : ShelfModel.Stage) => have q20 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 m q2) => have q10 := (fun (q4 : Obj.El (fixed ℕ)) (q5 : Reidx q1) (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q5.stage q4 q6) =>
        have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q4) _ (@Transfer.Prog.models_push _ _ _ _ _ q4 _ q6 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _)
        (@Transfer.tr_std _ ℕ _)) q7) :); (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx q3 q5) q9 :) :); have q11 := (@Transfer.tr_ex q1 (fixed ℕ) (fun i => ℕ) (fun k => m = 2 ^ k) (fun i k => q2 i = Nat.cast 2 ^ k)
        (@Transfer.tr_std q1 Type ℕ) q10 :); have q19 := (fun (q12 : Reidx q1) (q13 : ∀ (i : ShelfModel.Sample), ∃ k, q2 (q12.run i) = Nat.cast 2 ^ k) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0)
        (@Transfer.Prog.models_empty q12.stage) (@Transfer.tr_std q12.stage ℕ 0) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q2 (q12.run i)) q14 (Rep.reidx q3 q12) :);
        have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q15 :); have q18 := (Transfer.finish _ _ q16 (fun (q17 : ShelfModel.Sample) => q0 (q13 q17)) :); (Transfer.doneBase q12.stage _ q18 :) :);
        (Transfer.dischargeProof _ _ _ h _ q11 q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q20 :)
      exact Transfer.doneClose _ _ q22); clear m pos h; intro m h)
  obtain ⟨_, rfl⟩ := h; positivity

lemma PowTwo.std {m : ℕ} (h : ∃ k : ℕ, m = 2^k) : PowTwo (std m) := by
  (suffices q0 : ∃ (k : ℕ), m = Nat.cast (nat_lit 2) ^ k from (by
      set_option backward.isDefEq.respectTransparency false in
      have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q8 := fun (q1 : Obj.El (fixed ℕ)) (q2 : Reidx ShelfModel.Stage.first) (q3 : ShelfModel.Sample → ℕ) (q4 : Rep q2.stage q1 q3) => have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q1) _
        (@Transfer.Prog.models_push _ _ _ _ _ q1 _ q3 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Transfer.tr_std _ ℕ _)) q4) :); (Transfer.tr_eq _ _ _ _ _ _ (@Transfer.tr_std q2.stage ℕ m) q6 :)
      have q9 := @Transfer.tr_ex ShelfModel.Stage.first (fixed ℕ) (fun i => ℕ) (fun k => NSA.std m = 2 ^ k) (fun i k => m = Nat.cast 2 ^ k) (@Transfer.tr_std ShelfModel.Stage.first Type ℕ) q8
      exact Transfer.finish (PowTwo (NSA.std m)) _ q9 (fun (q10 : ShelfModel.Sample) => q0)))
  exact h

lemma PowTwo.dvd (hm : PowTwo m) (hn : PowTwo n) (h : m ≤ n) : m ∣ n := by
  (suffices q0 : ∀ {x6 : ℕ}, (∃ (k : ℕ), x6 = Nat.cast (nat_lit 2) ^ k) → ∀ {x8 : ℕ}, (∃ (k : ℕ), x8 = Nat.cast (nat_lit 2) ^ k) → (x6 ≤ x8) → @Dvd.dvd ℕ (@semigroupDvd ℕ Nat.instMonoid.toSemigroup) x6 x8 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q46 := fun (q1 : ShelfModel.Stage) => have q44 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 m q2) => have q10 := (fun (q4 : Obj.El (fixed ℕ)) (q5 : Reidx q1) (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q5.stage q4 q6) =>
        have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q4) _ (@Transfer.Prog.models_push _ _ _ _ _ q4 _ q6 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _)
        (@Transfer.tr_std _ ℕ _)) q7) :); (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx q3 q5) q9 :) :); have q11 := (@Transfer.tr_ex q1 (fixed ℕ) (fun i => ℕ) (fun k => m = 2 ^ k) (fun i k => q2 i = Nat.cast 2 ^ k)
        (@Transfer.tr_std q1 Type ℕ) q10 :); have q43 := (fun (q12 : Reidx q1) (q13 : ∀ (i : ShelfModel.Sample), ∃ k, q2 (q12.run i) = Nat.cast 2 ^ k) => have q41 := (fun (q14 : ShelfModel.Sample → ℕ) (q15 : Rep q12.stage n q14) =>
        have q22 := (fun (q16 : Obj.El (fixed ℕ)) (q17 : Reidx q12.stage) (q18 : ShelfModel.Sample → ℕ) (q19 : Rep q17.stage q16 q18) => have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q16) _
        (@Transfer.Prog.models_push _ _ _ _ _ q16 _ q18 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Transfer.tr_std _ ℕ _)) q19) :); (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx q15 q17) q20 :) :);
        have q23 := (@Transfer.tr_ex q12.stage (fixed ℕ) (fun i => ℕ) (fun k => n = 2 ^ k) (fun i k => q14 i = Nat.cast 2 ^ k) (@Transfer.tr_std q12.stage Type ℕ) q22 :); have q40 := (fun (q24 : Reidx q12.stage)
        (q25 : ∀ (i : ShelfModel.Sample), ∃ k, q14 (q24.run i) = Nat.cast 2 ^ k) => have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q2 (q12.run (q24.run i))) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx
        (Rep.reidx q3 q12) q24) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q14 (q24.run i)) q26 (Rep.reidx q15 q24) :); have q28 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q27 :);
        have q39 := (fun (q29 : Reidx q24.stage) (q30 : ∀ (i : ShelfModel.Sample), q2 (q12.run (q24.run (q29.run i))) ≤ q14 (q24.run (q29.run i))) => have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q2
        (q12.run (q24.run (q29.run i)))) (@Transfer.Prog.models_empty q29.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q12) q24) q29) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q14 (q24.run
        (q29.run i))) q31 (Rep.reidx (Rep.reidx q15 q24) q29) :); have q33 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ∣ ρ.2) _ _ q32 :); have q34 := (Transfer.tr_rewrite _ _ (@internal_dvd ℕ Nat.instMonoid m n) _ q33 :);
        have q37 := (fun (q35 : ShelfModel.Sample) => q0 (q13 (q24.run (q29.run q35))) (q25 (q29.run q35)) (q30 q35) :); (Transfer.doneBase q29.stage _ (Transfer.finish _ _ q34 q37) :) :); (Transfer.dischargeProof _ _ _ h _ q28 q39 :) :);
        (Transfer.dischargeProof _ _ _ hn _ q23 q40 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12.stage Type ℕ) q41 :) :); (Transfer.dischargeProof _ _ _ hm _ q11 q43 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q44 :)
      exact Transfer.doneClose _ _ q46); clear m n dvd hm hn h; intro m hm n hn h)
  obtain ⟨_, rfl⟩ := hm; obtain ⟨_, rfl⟩ := hn
  exact pow_dvd_pow _ ((pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp h)

lemma PowTwo.mul (hm : PowTwo m) (hn : PowTwo n) : PowTwo (m * n) := by
  (suffices q0 : ∀ {m : ℕ}, (∃ (k : ℕ), m = Nat.cast (nat_lit 2) ^ k) → ∀ {n : ℕ}, (∃ (k : ℕ), n = Nat.cast (nat_lit 2) ^ k) → ∃ (k : ℕ), m * n = Nat.cast (nat_lit 2) ^ k from (by
      set_option backward.isDefEq.respectTransparency false in
      have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q45 := fun (q1 : ShelfModel.Stage) => have q43 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 m q2) => have q10 := (fun (q4 : Obj.El (fixed ℕ)) (q5 : Reidx q1) (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q5.stage q4 q6) =>
        have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q4) _ (@Transfer.Prog.models_push _ _ _ _ _ q4 _ q6 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _)
        (@Transfer.tr_std _ ℕ _)) q7) :); (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx q3 q5) q9 :) :); have q11 := (@Transfer.tr_ex q1 (fixed ℕ) (fun i => ℕ) (fun k => m = 2 ^ k) (fun i k => q2 i = Nat.cast 2 ^ k)
        (@Transfer.tr_std q1 Type ℕ) q10 :); have q42 := (fun (q12 : Reidx q1) (q13 : ∀ (i : ShelfModel.Sample), ∃ k, q2 (q12.run i) = Nat.cast 2 ^ k) => have q40 := (fun (q14 : ShelfModel.Sample → ℕ) (q15 : Rep q12.stage n q14) =>
        have q22 := (fun (q16 : Obj.El (fixed ℕ)) (q17 : Reidx q12.stage) (q18 : ShelfModel.Sample → ℕ) (q19 : Rep q17.stage q16 q18) => have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q16) _
        (@Transfer.Prog.models_push _ _ _ _ _ q16 _ q18 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Transfer.tr_std _ ℕ _)) q19) :); (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx q15 q17) q20 :) :);
        have q23 := (@Transfer.tr_ex q12.stage (fixed ℕ) (fun i => ℕ) (fun k => n = 2 ^ k) (fun i k => q14 i = Nat.cast 2 ^ k) (@Transfer.tr_std q12.stage Type ℕ) q22 :); have q39 := (fun (q24 : Reidx q12.stage)
        (q25 : ∀ (i : ShelfModel.Sample), ∃ k, q14 (q24.run i) = Nat.cast 2 ^ k) => have q34 := (fun (q26 : Obj.El (fixed ℕ)) (q27 : Reidx q24.stage) (q28 : ShelfModel.Sample → ℕ) (q29 : Rep q27.stage q26 q28) =>
        have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q2 (q12.run (q24.run (q27.run i)))) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q12) q24) q27) :);
        have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q14 (q24.run (q27.run i))) q30 (Rep.reidx (Rep.reidx q15 q24) q27) :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMulHy._proof_1 ℕ instMulNat m n) _ q31 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q26) _ (@Transfer.Prog.models_push _ _ _ _ _ q26 _ q28 (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q27.stage) (@Transfer.tr_std _ ℕ _)) q29) :); (Transfer.tr_eq _ _ _ _ _ _ q32 q33 :) :); have q35 := (@Transfer.tr_ex q24.stage (fixed ℕ) (fun i => ℕ) (fun k => m * n = 2 ^ k)
        (fun i k => q2 (q12.run (q24.run i)) * q14 (q24.run i) = Nat.cast 2 ^ k) (@Transfer.tr_std q24.stage Type ℕ) q34 :); have q37 := (fun (q36 : ShelfModel.Sample) => q0 (q13 (q24.run q36)) (q25 q36) :); (Transfer.doneBase q24.stage _
        (Transfer.finish (PowTwo (m * n)) _ q35 q37) :) :); (Transfer.dischargeProof _ _ _ hn _ q23 q39 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12.stage Type ℕ) q40 :) :);
        (Transfer.dischargeProof _ _ _ hm _ q11 q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q43 :)
      exact Transfer.doneClose _ _ q45); clear m n mul hm hn; intro m hm n hn)
  obtain ⟨a, rfl⟩ := hm; obtain ⟨b, rfl⟩ := hn
  exact ⟨a+b, (pow_add ..).symm⟩

lemma PowTwo.finite (h : PowTwo (hcard A)) : HFinite A := by
  have hh := h.pos
  (suffices q0 : ∀ {A : Type}, 0 < Nat.card A → Finite A from (by
      set_option backward.isDefEq.respectTransparency false in
      have q17 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :); have q15 := (fun
        (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _
        (hcard._proof_1 A) _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard A) _ (fun i => Nat.card (q2 i)) q4 q6 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :); have q14 := (fun
        (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), 0 < Nat.card (q2 (q9.run i))) => have q11 := (Transfer.tr_fact (IsHFinite A) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ A _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ A q2 q3 q9))) :); have q13 := (Transfer.finish _ _ q11 (fun (q12 : ShelfModel.Sample) => q0 (q10 q12)) :); (Transfer.doneBase q9.stage _ q13 :) :);
        (Transfer.dischargeProof _ _ _ hh _ q8 q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q15 :)
      exact Transfer.doneClose _ _ q17); clear A finite h hh; intro A hh)
  exact (Nat.card_pos_iff.mp hh).2

lemma PowTwo.nonempty (h : PowTwo (hcard A)) : Nonempty A := by
  have hh := h.pos
  (suffices q0 : ∀ {A : Type}, 0 < Nat.card A → Nonempty A from (by
      set_option backward.isDefEq.respectTransparency false in
      have q16 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :); have q14 := (fun
        (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _
        (hcard._proof_1 A) _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard A) _ (fun i => Nat.card (q2 i)) q4 q6 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :); have q13 := (fun
        (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), 0 < Nat.card (q2 (q9.run i))) => have q12 := (Transfer.finish _ _ (Transfer.tr_nonempty _ _ (Rep.reidx q3 q9)) (fun (q11 : ShelfModel.Sample) => q0 (q10 q11)) :);
        (Transfer.doneBase q9.stage _ q12 :) :); (Transfer.dischargeProof _ _ _ hh _ q8 q13 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q14 :)
      exact Transfer.doneClose _ _ q16); clear A nonempty h hh; intro A hh)
  exact (Nat.card_pos_iff.mp hh).1

lemma PowTwo.hfin_ne (h : PowTwo m) : Nonempty (HFin m) :=
  PowTwo.nonempty (by simpa)

lemma SmallPort.prod (ha : SmallPort A n) (hb : SmallPort B n) :
    SmallPort (A ×ᵢ B) n := by
  have he : hcard (A ×ᵢ B) = hcard A * hcard B := by (suffices q0 : ∀ {A B : Type}, Nat.card (A × B) = Nat.card A * Nat.card B from (by
                                                         set_option backward.isDefEq.respectTransparency false in
                                                         have q11 := @instMulHy._proof_1 ℕ instMulNat (hcard A) (hcard B)
                                                         have q25 := fun (q1 : ShelfModel.Stage) => have q23 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                           (GermKit.U.standard Type) _ A _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 A) _ q6 :);
                                                           have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard A) _ (fun i => Nat.card (q2 i)) (@Transfer.Prog.models_empty q1) q12 :); have q21 := (fun
                                                           (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 B q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ B _ q4 q6 q5 :);
                                                           have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (ProdObj A B) _
                                                           (fun i => q2 i × q4 i) (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (ProdObj A B)) _ q9 :);
                                                           have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ B _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _
                                                           (hcard._proof_1 B) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard B) _ (fun i => Nat.card (q4 i)) q13 q15 :); have q17 := (Transfer.tr_eq _ _
                                                           (hcard (ProdObj A B)) _ _ _ q10 (Transfer.Prog.rep_read _ _ _ _ _ q11 _ q16) :); have q19 := (fun (q18 : ShelfModel.Sample) => @q0 (q2 q18) (q4 q18) :); (Transfer.doneBase q1 _
                                                           (Transfer.finish _ _ q17 q19) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q21 :) :);
                                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q23 :)
                                                         exact Transfer.doneClose _ _ q25); clear A B prod ha hb; intro A B); exact Nat.card_prod ..
  constructor <;> rw [he]
  · exact ha.dyadic.mul hb.dyadic
  obtain ⟨k,hk⟩ := ha.small
  obtain ⟨l,hl⟩ := hb.small
  refine ⟨k+l, ?_⟩
  (suffices q0 : ∀ {A : Type} {n : ℕ}, Nat.card A ≤ n ^ k → ∀ {B : Type}, Nat.card B ≤ n ^ l → Nat.card A * Nat.card B ≤ n ^ (k + l) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q26 := @instMulHy._proof_1 ℕ instMulNat (hcard A) (hcard B)
      have q32 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow (k + l) n
      have q47 := fun (q1 : ShelfModel.Stage) => have q45 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 A) _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard A) _ (fun i => Nat.card (q2 i))
        (@Transfer.Prog.models_empty q1) q7 :); have q43 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q4 (@Transfer.Prog.models_empty q1) q5 :);
        have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (@instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow k n) _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n ^ k) _ (fun i => q4 i ^ k) q8 q10 :);
        have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q11 :); have q42 := (fun (q13 : Reidx q1) (q14 : ∀ (i : ShelfModel.Sample), Nat.card (q2 (q13.run i)) ≤ q4 (q13.run i) ^ k) =>
        have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q13.run i)) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q5 q13) :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow l n) _ q20 :); have q40 := (fun (q15 : ShelfModel.Sample → Type) (q16 : Rep q13.stage B q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ B _ q15 (@Transfer.Prog.models_empty q13.stage) q16 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 B) _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
        (hcard B) _ (fun i => Nat.card (q15 i)) (@Transfer.Prog.models_empty q13.stage) q18 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n ^ l) _ (fun i => q4 (q13.run i) ^ l) q19 q21 :);
        have q23 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q22 :); have q39 := (fun (q24 : Reidx q13.stage) (q25 : ∀ (i : ShelfModel.Sample), Nat.card (q15 (q24.run i)) ≤ q4 (q13.run (q24.run i)) ^ l) =>
        have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q13.run (q24.run i))) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx q3 q13) q24) :);
        have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 A) _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard A) _ (fun i => Nat.card (q2 (q13.run (q24.run i))))
        (@Transfer.Prog.models_empty q24.stage) q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard B) _ (fun i => Nat.card (q15 (q24.run i))) q29 (@Transfer.Prog.rep_read _ _ _ _ _ _ (hcard._proof_1 B) _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ B _ _ (@Transfer.Prog.models_empty q24.stage) (@Rep.reidx _ _ _ B q15 q16 q24))) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard A * hcard B) _ (fun i =>
        Nat.card (q2 (q13.run (q24.run i))) * Nat.card (q15 (q24.run i))) (@Transfer.Prog.models_empty q24.stage) (Transfer.Prog.rep_read _ _ _ _ _ q26 _ q30) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _
        (fun i => q4 (q13.run (q24.run i))) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx q5 q13) q24) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n ^ (k + l)) _ (fun i => q4 (q13.run
        (q24.run i)) ^ (k + l)) q31 (Transfer.Prog.rep_read _ _ _ _ _ q32 _ q33) :); have q35 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q34 :); have q37 := (fun (q36 : ShelfModel.Sample) => q0 (q14 (q24.run q36))
        (q25 q36) :); (Transfer.doneBase q24.stage _ (Transfer.finish _ _ q35 q37) :) :); (Transfer.dischargeProof _ _ _ hl _ q23 q39 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13.stage (Type 1) Type) q40 :) :);
        (Transfer.dischargeProof _ _ _ hk _ q12 q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q45 :)
      exact Transfer.doneClose _ _ q47); clear A B n prod ha hb he hk hl; intro A n hk B hl)
  rw [pow_add]
  exact Nat.mul_le_mul hk hl

lemma Room.dvd (hs : Room S n) (ha : SmallPort A n) : hcard A ∣ hcard S :=
  let ⟨k,hk⟩ := ha.small
  ha.dyadic.dvd hs.dyadic (hk.trans (hs.large k))

lemma Room.port (hs : Room S n) (ha : SmallPort A n) : Nonempty (HP S A) := by
  have h := hs.dvd ha
  have fa := ha.dyadic.finite
  have fs := hs.dyadic.finite
  (suffices q0 : ∀ {x9 : Type}, ∀ {x10 : Type}, (@Dvd.dvd ℕ (@semigroupDvd ℕ Nat.instMonoid.toSemigroup) (Nat.card x9) (Nat.card x10)) → Finite x9 → Finite x10 → Nonempty (Port x10 x9) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q6 := @internal_dvd ℕ Nat.instMonoid (hcard A) (hcard S)
      have q39 := fun (q1 : ShelfModel.Stage) => have q37 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 A) _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard A) _ (fun i => Nat.card (q2 i))
        (@Transfer.Prog.models_empty q1) q8 :); have q35 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 S q4) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q4
        (@Transfer.Prog.models_empty q1) q5 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 S) _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard S) _ (fun i => Nat.card (q4 i)) q9 q11 :);
        have q13 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ∣ ρ.2) _ _ q12 :); have q33 := (fun (q14 : Reidx q1) (q15 : ∀ (i : ShelfModel.Sample), Nat.card (q2 (q14.run i)) ∣ Nat.card (q4 (q14.run i))) => have q16 := (Transfer.tr_fact
        (IsHFinite A) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ A _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ A q2 q3 q14))) :); have q32 := (fun (q17 : Reidx q14.stage)
        (q18 : ∀ (i : ShelfModel.Sample), Finite (q2 (q14.run (q17.run i)))) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q4 (q14.run (q17.run i)))
        (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx q5 q14) q17) :); have q20 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q19 :); have q30 := (fun (q21 : Reidx q17.stage)
        (q22 : ∀ (i : ShelfModel.Sample), Finite (q4 (q14.run (q17.run (q21.run i))))) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q4 (q14.run (q17.run (q21.run i))))
        (@Transfer.Prog.models_empty q21.stage) (Rep.reidx (Rep.reidx (Rep.reidx q5 q14) q17) q21) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q14.run (q17.run
        (q21.run i)))) q23 (Rep.reidx (Rep.reidx (Rep.reidx q3 q14) q17) q21) :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q24 :); have q28 := (fun (q26 : ShelfModel.Sample) => q0 (q15 (q17.run (q21.run q26)))
        (q18 (q21.run q26)) (q22 q26) :); have q29 := (Transfer.finish _ _ (Transfer.tr_nonempty (HP S A) _ q25) q28 :); (Transfer.doneBase q21.stage _ q29 :) :); (Transfer.dischargeProof _ _ _ fs _ (Transfer.tr_fact
        (IsHFinite S) _ q20) q30 :) :); (Transfer.dischargeProof _ _ _ fa _ q16 q32 :) :); (Transfer.dischargeProof _ _ _ h _ (Transfer.tr_rewrite _ _ q6 _ q13) q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
        (Type 1) Type) q35 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q37 :)
      exact Transfer.doneClose _ _ q39); clear S A port hs ha h fa fs; intro A S h fa fs)
  exact Port.exists_port h

lemma Room.fresh (hs : Room S n) (ha : SmallPort A n) (hb : SmallPort B n) (x : HP S A) :
    ∃ y : HP S B, hpOrth x y := by
  have h := hs.dvd (ha.prod hb)
  have fa := ha.dyadic.pos
  have na := ha.dyadic.nonempty
  have fb := hb.dyadic.finite
  have fs := hs.dyadic.finite
  (suffices q0 : ∀ {A B S : Type}, Nat.card (A × B) ∣ Nat.card S → OfNat.ofNat (nat_lit 0) < Nat.card A → Nonempty A → Finite B → Finite S → ∀ (x : Port S A), ∃ (y : Port S B), Port.Orth x y from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      have q9 := @internal_dvd ℕ Nat.instMonoid (hcard (ProdObj A B)) (hcard S)
      have q84 := fun (q1 : ShelfModel.Stage) => have q82 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q80 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 B q5) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ B _ q5 q10 q6 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q11 :);
        have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (ProdObj A B) _ (fun i => q2 i × q5 i) (@Transfer.Prog.models_empty q1) q12 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (ProdObj A B)) _ q13 :);
        have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard (ProdObj A B)) _ (fun i => Nat.card (q2 i × q5 i)) (@Transfer.Prog.models_empty q1) q14 :); have q78 := (fun (q7 : ShelfModel.Sample → Type)
        (q8 : Rep q1 S q7) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q7 (@Transfer.Prog.models_empty q1) q8 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 S) _ q16 :);
        have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard S) _ (fun i => Nat.card (q7 i)) q15 q17 :); have q19 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ∣ ρ.2) _ _ q18 :); have q76 := (fun (q20 : Reidx q1)
        (q21 : ∀ (i : ShelfModel.Sample), Nat.card (q2 (q20.run i) × q5 (q20.run i)) ∣ Nat.card (q7 (q20.run i))) => have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q20.stage)
        (@Transfer.tr_std q20.stage ℕ 0) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q20.run i)) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx q3 q20) :);
        have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 A) _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard A) _ (fun i => Nat.card (q2 (q20.run i))) q22 q24 :);
        have q26 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q25 :); have q75 := (fun (q27 : Reidx q20.stage) (q28 : ∀ (i : ShelfModel.Sample), 0 < Nat.card (q2 (q20.run (q27.run i)))) => have q29 := (Transfer.tr_nonempty _ _
        (Rep.reidx (Rep.reidx q3 q20) q27) :); have q74 := (fun (q30 : Reidx q27.stage) (q31 : ∀ (i : ShelfModel.Sample), Nonempty (q2 (q20.run (q27.run (q30.run i))))) => have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ B _
        (fun i => q5 (q20.run (q27.run (q30.run i)))) (@Transfer.Prog.models_empty q30.stage) (Rep.reidx (Rep.reidx (Rep.reidx q6 q20) q27) q30) :); have q33 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q32 :); have q72 := (fun
        (q34 : Reidx q30.stage) (q35 : ∀ (i : ShelfModel.Sample), Finite (q5 (q20.run (q27.run (q30.run (q34.run i)))))) => have q36 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q8 q20) q27) q30) q34 :);
        have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q7 (q20.run (q27.run (q30.run (q34.run i))))) (@Transfer.Prog.models_empty q34.stage) q36 :); have q38 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        Finite ρ.2) _ _ q37 :); have q42 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q20) q27) q30) q34 :); have q70 := (fun (q39 : Reidx q34.stage) (q40 : ∀ (i : ShelfModel.Sample), Finite (q7 (q20.run (q27.run (q30.run (q34.run
        (q39.run i))))))) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q7 (q20.run (q27.run (q30.run (q34.run (q39.run i)))))) (@Transfer.Prog.models_empty q39.stage) (@Rep.reidx _ q4 _ S _ q36 q39) :);
        have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q20.run (q27.run (q30.run (q34.run (q39.run i)))))) q41 (Rep.reidx q42 q39) :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Port ρ.1.2 ρ.2) _ _ q43 :); have q69 := (fun (q45 : Reidx q39.stage) (q46 : (i : ShelfModel.Sample) → Port (q7 (q20.run (q27.run (q30.run (q34.run (q39.run (q45.run i))))))) (q2 (q20.run (q27.run (q30.run (q34.run (q39.run
        (q45.run i)))))))) (q47 : Rep q45.stage x q46) => have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q7 (q20.run (q27.run (q30.run (q34.run (q39.run (q45.run i))))))) (@Transfer.Prog.models_empty q45.stage)
        (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ q36 q39) q45) :); have q49 := (Rep.reidx (@Rep.reidx _ q4 _ B _ (@Rep.reidx _ q4 _ B _ (Rep.reidx (Rep.reidx (Rep.reidx q6 q20) q27) q30) q34) q39) q45 :);
        have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ B _ (fun i => q5 (q20.run (q27.run (q30.run (q34.run (q39.run (q45.run i))))))) q48 q49 :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Port ρ.1.2 ρ.2) _ _ q50 :); have q62 := (fun (q52 : Obj.El (HP S B)) (q53 : Reidx q45.stage) (q54 : (i : ShelfModel.Sample) → Port (q7 (q20.run (q27.run (q30.run (q34.run (q39.run (q45.run (q53.run i)))))))) (q5 (q20.run (q27.run
        (q30.run (q34.run (q39.run (q45.run (q53.run i))))))))) (q55 : Rep q53.stage q52 q54) => have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q7 (q20.run (q27.run (q30.run (q34.run (q39.run (q45.run
        (q53.run i)))))))) (@Transfer.Prog.models_empty q53.stage) (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ q36 q39) q45) q53) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2
        (q20.run (q27.run (q30.run (q34.run (q39.run (q45.run (q53.run i)))))))) q56 (@Rep.reidx _ q4 _ A _ (@Rep.reidx _ q4 _ A _ (Rep.reidx q42 q39) q45) q53) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ B _ (fun i =>
        q5 (q20.run (q27.run (q30.run (q34.run (q39.run (q45.run (q53.run i)))))))) q57 (@Rep.reidx _ q4 _ B _ q49 q53) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP S A) _ x _ (fun i => q46 (q53.run i)) q58
        (@Rep.reidx _ _ _ x q46 q47 q53) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.1.2 ρ.1.2) (HP S B) _ q52 _ q54 q59 q55 :); (Transfer.Prog.tr_readProp _ (fun ρ => Port.Orth ρ.1.2 ρ.2) _ _ q60 :) :);
        have q63 := (@Transfer.tr_ex q45.stage (HP S B) (fun i => Port (q7 (q20.run (q27.run (q30.run (q34.run (q39.run (q45.run i))))))) (q5 (q20.run (q27.run (q30.run (q34.run (q39.run (q45.run i)))))))) (fun y => hpOrth x y) (fun i y =>
        Port.Orth (q46 i) y) q51 q62 :); have q67 := (fun (q64 : ShelfModel.Sample) => let q65 := (q34.run (q39.run (q45.run q64)) :); (q0 (q21 (q27.run (q30.run q65))) (q28 (q30.run q65)) (q31 q65) (q35 (q39.run (q45.run q64))) (q40
        (q45.run q64)) (q46 q64) :) :); (Transfer.doneBase q45.stage _ (Transfer.finish _ _ q63 q67) :) :); (Transfer.discharge _ _ (HP S A) _ _ q44 q69 :) :); (Transfer.dischargeProof _ _ _ fs _ (Transfer.tr_fact
        (IsHFinite S) _ q38) q70 :) :); (Transfer.dischargeProof _ _ _ fb _ (Transfer.tr_fact (IsHFinite B) _ q33) q72 :) :); (Transfer.dischargeProof _ _ _ na _ q29 q74 :) :); (Transfer.dischargeProof _ _ _ fa _ q26 q75 :) :);
        (Transfer.dischargeProof _ _ _ h _ (Transfer.tr_rewrite _ _ q9 _ q19) q76 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q78 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
        (Type 1) Type) q80 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q82 :)
      exact Transfer.doneClose _ _ q84); clear S A B fresh hs ha hb x h fa na fb fs; intro A B S h fa na fb fs x)
  obtain ⟨a⟩ := na
  let z := Port.full (x.split a)
  rw [Nat.card_prod, Nat.card_congr (x.split a), Nat.card_prod] at h
  obtain ⟨y⟩ := Port.exists_port ((Nat.mul_dvd_mul_iff_left fa).mp h)
  have he : z.sub .fst = x := by
    refine Port.ext (fun _ => rfl) ?_
    intro s b
    exact x.put_put s a b
  exact ⟨_, he ▸ (Port.fst_orth_snd.inside z).sub_right y⟩

abbrev roomy (n : ℕˢ) : Obj.{0} := HFin (2 ^ hnceil (hsqrt n))

instance (n : ℕˢ) : Nonempty (roomy n) := PowTwo.hfin_ne ⟨_, rfl⟩


open ScaleSeq in
set_option maxHeartbeats 4000000 in
lemma roomy_spec (hn : 1 ≺ (n : ℝˢ)) : Fits (roomy n) n ∧ Room (roomy n) n := by
  let m := hnceil (hsqrt n)
  let x := (m : ℝˢ) * hlog 2
  have hs : 0 ≤ hsqrt n ∧ hsqrt n ^ 2 = n := by
    (suffices q0 : ∀ {n : ℕ}, 0 ≤ √(Nat.cast n) ∧ √(Nat.cast n) ^ 2 = Nat.cast n from (by
        set_option backward.isDefEq.respectTransparency false in
        have q11 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 2 (hsqrt (hnatCast n))
        have q18 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q16 := (fun
          (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _
          (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast n) _ (fun i => Nat.cast (q2 i)) (@Transfer.Prog.models_empty q1) q6 :);
          have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (hsqrt._proof_1 (hnatCast n)) _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hsqrt (hnatCast n)) _ (fun i => √(Nat.cast (q2 i))) q4 q8 :);
          have q10 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q9 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hsqrt (hnatCast n)) _ (fun i => √(Nat.cast (q2 i)))
          (@Transfer.Prog.models_empty q1) q8 :); have q13 := (Transfer.tr_eq _ _ _ (hnatCast n) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q11 _ q12) q6 :); have q15 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q10 q13) (fun
          (q14 : ShelfModel.Sample) => @q0 (q2 q14)) :); (Transfer.doneBase q1 _ q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q16 :)
        exact Transfer.doneClose _ _ q18); clear n roomy_spec hn m x; intro n)
    exact ⟨Real.sqrt_nonneg _, Real.sq_sqrt (by positivity)⟩
  have hm : hsqrt n ≤ m ∧ (m : ℝˢ) ≤ hsqrt n + 1 := by
    unfold m; (suffices q0 : ∀ {n : ℕ}, √(Nat.cast n) ≤ Nat.cast ⌈√(Nat.cast n)⌉₊ ∧ Nat.cast ⌈√(Nat.cast n)⌉₊ ≤ √(Nat.cast n) + 1 from (by
                  set_option backward.isDefEq.respectTransparency false in
                  let q8 := hsqrt (hnatCast n)
                  let q10 := hnceil q8
                  have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                    have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast n) _ (fun i => Nat.cast (q2 i))
                    (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (hsqrt._proof_1 (hnatCast n)) _ q6 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q8 _ (fun i => √(Nat.cast
                    (q2 i))) (@Transfer.Prog.models_empty q1) q7 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (hnceil._proof_1 q8) _ q9 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q10 _ (fun i => ⌈√(Nat.cast
                    (q2 i))⌉₊) (@Transfer.Prog.models_empty q1) q11 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q10) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
                    (hnatCast q10) _ (fun i => Nat.cast ⌈√(Nat.cast (q2 i))⌉₊) q9 q13 :); have q15 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
                    (hnatCast q10) _ (fun i => Nat.cast ⌈√(Nat.cast (q2 i))⌉₊) (@Transfer.Prog.models_empty q1) q13 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q8 1) _
                    (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ q9 (@Transfer.tr_std q1 ℝ _)) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (q8 + 1) _ (fun i => √(Nat.cast (q2 i)) + 1) q16 q17 :);
                    have q19 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q18 :); have q21 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q15 q19) (fun (q20 : ShelfModel.Sample) => @q0 (q2 q20)) :);
                    (Transfer.doneBase q1 _ q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q22 :)
                  exact Transfer.doneClose _ _ q24); clear n roomy_spec hn m x hs; intro n)
    exact ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩
  have hx : 0 < x ∧ 1 ≺ x ∧ x ≺ (n : ℝˢ) ∧ (n : ℝˢ) ≼ₐ[x] 1 := by
    unfold x; (set_option backward.isDefEq.respectTransparency false in
               let q2 : (Hy ℝ) := hnatCast m
               have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
               let q4 := hlog 2
               let q5 := q2 * q4
               let q6 : (Hy ℝ) := hnatCast n
               have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
               let q9 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
               let q10 := Tropic.Step.one q9
               have q12 := fun (q7 : Tropic.Good q9 false false q10) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q7)
               let q13 := hsqrt q6
               let q14 := q13 ^ 2
               let q15 := Tropic.Op.sub q9 q2 (q13 + 1)
               let q16 := Tropic.Op.inv q9 2
               let q17 : (Obj.El (fixed ℝ)) := 1 / 2
               let q18 := Tropic.Op.sub q9 q17 q4
               let q19 := Tropic.Step.cost q9 q5
               let q20 := Tropic.Op.sub q9 q4 q10
               let q21 := Tropic.Op.sub q9 q13 q2
               let q22 : (Tropic.Basis q9) := { base := 35, env := Tropic.fork q9 7 (Tropic.fork q9 3 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q10) fun h => q6) (Tropic.fork q9 2 (fun h => q13) fun h => q14)) (Tropic.fork q9 5
                                                  (Tropic.fork q9 4 (fun h => q15) fun h => Tropic.Op.sub q9 q14 q6) (Tropic.fork q9 6 (fun h => q16) fun h => q13 + 1))) (Tropic.fork q9 11 (Tropic.fork q9 9 (Tropic.fork q9 8 (fun h => q2)
                 fun h => q17) (Tropic.fork q9 10 (fun h => q18) fun h => q4)) (Tropic.fork q9 13 (Tropic.fork q9 12 (fun h => q19) fun h => q5) (Tropic.fork q9 14 (fun h => q20) fun h => q21))) }
               have q23 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q9 q22 0 q10 35 rfl rfl)
               let q24 := Tropic.Step.two q9
               have q25 := Tropic.Mag.ofUnit _ _ q24 _ (Tropic.Mag.negUnit _ _ _ q23)
               have q28 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.rzNeg q9 q22 _ (@Tropic.Lin.radd q9 q22 _ _ (@Tropic.spot_intro q9 q22 5 _ 35 rfl rfl) q6 _ (Tropic.spot_intro q9 q22 1 q6 35 rfl rfl) q14 _
                 (Tropic.spot_intro q9 q22 3 q14 35 rfl rfl) (@Tropic.Op.subRow q9 q14 q6)))
               have q30 := Tropic.spot_intro q9 q22 5 (Tropic.Op.sub q9 q14 q6) 35 rfl rfl
               have q31 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q9 q14 q6) (@And.right _ _ hs))
               have q35 := @Iff.mp _ (¬Tropic.Cmp q9 q24 q6 q10) (Iff.refl (¬Grow 2 q6 1)) hn
               have q36 := fun (q33 : Tropic.Good q9 true true q6) => have q34 := (Tropic.Step.sign_zero q9 q6 (trop_hnatCast n) q33 :); (Tropic.Step.cmp_z _ _ _ _ q35 q34 :)
               have q38 := fun (q27 : ¬Tropic.Cmp q9 q24 q6 q14) => have q29 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q22 3 q14 35 rfl rfl) q27 :); have q32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                 (Tropic.Pack.spot (Nat.pow 35 3))) q29 (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q30 q31) :);
                 (Tropic.Lin.finish q9 q22 true q6 true (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.spot_intro q9 q22 1 q6 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 5))
                    (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))) (Tropic.Pack.spot (Nat.pow 35 5))))
                    (Tropic.Lin.plus _ _ _ _ _ q28 _ q32) 0 (@Tropic.checked q9 q22 _ 35 rfl rfl) q36 :)
               have q40 := fun (q26 : Tropic.Good q9 false false q13) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38) (Tropic.Step.cmp_z _ _ _ _ q35) (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q9 q13 q14 1 rfl) q26)
               have q41 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q9 q22 2 q13 35 rfl rfl) _ _ (Tropic.spot_intro q9 q22 3 q14 35 rfl rfl) _ rfl q40
               have q42 := Tropic.Mag.plus _ _ _ _ q25 _ (Tropic.Mag.ofUnit _ _ q24 _ q41)
               have q43 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q22 1 q6 35 rfl rfl) _ _ (Tropic.spot_intro q9 q22 3 q14 35 rfl rfl) (Classical.byContradiction q38) (Tropic.Step.cmp_z _ _ _ _ q35) (Tropic.Mag.rootMark q9 q24)
               have q45 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q9 2)
               have q46 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q9 q22 6 q16 35 rfl rfl) _ _ (Tropic.spot_intro q9 q22 0 q10 35 rfl rfl) _ _ q45
               have q47 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q22 _ (@Tropic.Lin.radd q9 q22 q13 _ (Tropic.spot_intro q9 q22 2 q13 35 rfl rfl) q10 _ (Tropic.spot_intro q9 q22 0 q10 35 rfl rfl) _ _
                 (@Tropic.spot_intro q9 q22 7 _ 35 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q9 q22 _ (@Tropic.Lin.radd q9 q22 q15 _ (Tropic.spot_intro q9 q22 4 q15 35 rfl rfl) _ _ (@Tropic.spot_intro q9 q22 7 _ 35 rfl rfl) q2 _
                 (@Tropic.spot_intro q9 q22 8 q2 35 rfl rfl) (@Tropic.Op.subRow q9 q2 _)))
               have q48 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q46) _ q47
               have q53 := Tropic.Op.scaleMul _ _ _ q17 _ _ (Tropic.Op.divRow q9 q10 2) (Tropic.Op.oneRow q9)
               have q54 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q9 q22 9 q17 35 rfl rfl) _ _ (Tropic.spot_intro q9 q22 6 q16 35 rfl rfl) _ _ q53
               have q55 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q22 10 q18 35 rfl rfl) _ _ (Tropic.spot_intro q9 q22 11 q4 35 rfl rfl) _ _ (Tropic.spot_intro q9 q22 9 q17 35 rfl rfl) (Tropic.Op.subRow q9 q17 q4)
               have q56 := Tropic.Lin.ofZero _ _ true q16 _ (Tropic.Lin.rzPlus _ _ _ q54 _ q55)
               have q58 := @Iff.mp _ (Tropic.Good q9 true true q18) (Tropic.Op.leSub q9 q17 q4) (@And.left _ _ hlog_two)
               have q59 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q9 q22 10 q18 35 rfl rfl) q58
               have q62 := fun (q52 : ¬Tropic.Promo q9 true q16 q4) => have q57 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q22 11 q4 35 rfl rfl) q52 :); have q60 := (Tropic.Lin.plus q9 q22 true q16 (Tropic.Pack.swap
                 (Tropic.Pack.spot (Nat.pow 35 11))) q57 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10))) q59 :);
                 (Tropic.Lin.finish q9 q22 true q16 true (Tropic.Pack.spot (Nat.pow 35 6)) (Tropic.spot_intro q9 q22 6 q16 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                    (Nat.pow 35 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 6)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 10)) (Tropic.Pack.spot (Nat.pow 35 11))) (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 35 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10))))) (Tropic.Lin.plus _ _ _ _ _ q56 _ q60) 0
                    (@Tropic.checked q9 q22 _ 35 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q45) :)
               have q63 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q62)
               have q66 := fun (q64 : Tropic.Good q9 false false q16) => Tropic.Op.scalePos _ _ _ _ q45 (Tropic.Step.of_zero _ _ true q64)
               have q69 := fun (q67 : ¬Tropic.Good q9 true false q4) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q62) (Tropic.Step.sign_cover _ _ q67)
               have q70 := Tropic.Step.prod_sign q9 q2 q4 q5 rfl false false (trop_hnatCast m) (Classical.byContradiction q69)
               have q76 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q24 _ q23) 3
               have q81 := fun (q79 : Tropic.Good q9 false false q19) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q79)
               have q90 := Tropic.checked q9 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 6)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 0)) 1)))
                 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))) 2)) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))) 1))) 35 rfl rfl
               have q92 := fun (q86 : ¬Tropic.Cmp q9 q24 q10 q16) => have q87 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q22 6 q16 35 rfl rfl) q86 :); have q88 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                 (Tropic.Pack.spot (Nat.pow 35 6))) q87 2 :); have q89 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q22 _ q10 _ q46) _ q88 :);
                 (Tropic.Lin.finish q9 q22 true q10 true (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.spot_intro q9 q22 0 q10 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 6)) 2)
                    (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 0)) 1))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))) 2)) q89 0 q90 (Tropic.Step.pos_one q9) :)
               have q93 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q22 0 q10 35 rfl rfl) _ _ (Tropic.spot_intro q9 q22 6 q16 35 rfl rfl) (Classical.byContradiction q92) q12 (Tropic.Mag.rootMark q9 q24)
               have q94 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q9 q22 q24 _ (@Tropic.Mag.weak q9 q22 q24 q24 q16 _ (Tropic.spot_intro q9 q22 6 q16 35 rfl rfl) q4 _ (Tropic.spot_intro q9 q22 11 q4 35 rfl rfl) q63 q66
                 (Tropic.Mag.rootMark q9 q24)) 2) _ (Tropic.Mag.times _ _ _ _ q93 2)
               have q113 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q9 q14 q6) (@And.right _ _ hs))
               have q119 := fun (q116 : Tropic.Good q9 true true q14) => have q117 := (Tropic.Step.sign_zero _ _ (Tropic.Step.pow_even q9 q13 q14 1 rfl) q116 :);
                 (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38) (Tropic.Step.cmp_z _ _ _ _ q35) q117 :)
               have q121 := fun (q111 : ¬Tropic.Cmp q9 q24 q14 q6) => have q112 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q22 1 q6 35 rfl rfl) q111 :); have q114 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                 (Tropic.Pack.spot (Nat.pow 35 1))) q112 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q30 q113) :); have q115 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q22 _ q14 _
                 (@Tropic.Lin.radd q9 q22 _ _ q30 q6 _ (Tropic.spot_intro q9 q22 1 q6 35 rfl rfl) q14 _ (Tropic.spot_intro q9 q22 3 q14 35 rfl rfl) (@Tropic.Op.subRow q9 q14 q6))) _ q114 :);
                 (Tropic.Lin.finish q9 q22 true q14 true (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.spot_intro q9 q22 3 q14 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.Pack.spot
                    (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5))))) q115 0
                    (@Tropic.checked q9 q22 _ 35 rfl rfl) q119 :)
               have q122 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38) (Tropic.Step.cmp_z _ _ _ _ q35)
               have q123 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q22 3 q14 35 rfl rfl) _ _ (Tropic.spot_intro q9 q22 1 q6 35 rfl rfl) (Classical.byContradiction q121) q122 (Tropic.Mag.rootMark q9 q24)
               have q124 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q22 q24 _ (@Tropic.Mag.negUnit q9 q22 _ q41)) _ q123
               have q126 := Tropic.Lin.rzPlus _ _ _ q46 _ (@Tropic.Lin.rzPlus q9 q22 _ (@Tropic.Lin.radd q9 q22 q13 _ (Tropic.spot_intro q9 q22 2 q13 35 rfl rfl) q10 _ (Tropic.spot_intro q9 q22 0 q10 35 rfl rfl) _ _
                 (@Tropic.spot_intro q9 q22 7 _ 35 rfl rfl) rfl) _ (@Tropic.Lin.radd q9 q22 q15 _ (Tropic.spot_intro q9 q22 4 q15 35 rfl rfl) _ _ (@Tropic.spot_intro q9 q22 7 _ 35 rfl rfl) q2 _ (Tropic.spot_intro q9 q22 8 q2 35 rfl rfl)
                 (@Tropic.Op.subRow q9 q2 _)))
               have q131 := Tropic.checked q9 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 6)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                 (Nat.pow 35 0)) 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))) 2))) 35 rfl rfl
               have q133 := fun (q128 : ¬Tropic.Cmp q9 q24 q16 q10) => have q129 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q22 0 q10 35 rfl rfl) q128 :); have q130 := (Tropic.Lin.plus _ _ _ _ _
                 (@Tropic.Lin.ofZero q9 q22 _ q16 _ (Tropic.Lin.rzNeg _ _ _ q46)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))) q129 :);
                 (Tropic.Lin.finish q9 q22 true q16 true (Tropic.Pack.spot (Nat.pow 35 6)) (Tropic.spot_intro q9 q22 6 q16 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                    (Nat.pow 35 6)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 0)) 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0)))) q130 1 q131 (Tropic.Op.scalePos _ _ _ _ q45) :)
               have q134 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q22 6 q16 35 rfl rfl) _ _ (Tropic.spot_intro q9 q22 0 q10 35 rfl rfl) (Classical.byContradiction q133) q66 (Tropic.Mag.rootMark q9 q24)
               have q144 := @Iff.mp _ (Tropic.Good q9 true true q15) (Tropic.Op.leSub q9 q2 (q13 + 1)) (@And.right _ _ hm)
               have q145 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q9 q22 4 q15 35 rfl rfl) q144
               have q156 := @Iff.mp (q4 ≤ 1) (Tropic.Good q9 true true q20) (Tropic.Op.leSub q9 q4 q10) (@And.right _ _ hlog_two)
               have q157 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ (Tropic.spot_intro q9 q22 14 q20 35 rfl rfl) q156
               have q160 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q62)
               have q162 := fun (q154 : ¬Tropic.Cmp q9 q24 q4 q10) => have q155 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q22 0 q10 35 rfl rfl) q154 :); have q158 := (Tropic.Lin.plus q9 q22 true q4 (Tropic.Pack.swap
                 (Tropic.Pack.spot (Nat.pow 35 0))) q155 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 14))) q157 :); have q159 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q22 _ q4 _ (@Tropic.Lin.radd q9 q22 q20 _
                 (@Tropic.spot_intro q9 q22 14 q20 35 rfl rfl) q10 _ (Tropic.spot_intro q9 q22 0 q10 35 rfl rfl) q4 _ (Tropic.spot_intro q9 q22 11 q4 35 rfl rfl) (@Tropic.Op.subRow q9 q4 q10))) _ q158 :);
                 (Tropic.Lin.finish q9 q22 true q4 true (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.spot_intro q9 q22 11 q4 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 14))
                    (Tropic.Pack.spot (Nat.pow 35 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                    (Nat.pow 35 14))))) q159 0 (@Tropic.checked q9 q22 _ 35 rfl rfl) q160 :)
               have q163 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q22 11 q4 35 rfl rfl) _ _ (Tropic.spot_intro q9 q22 0 q10 35 rfl rfl) (Classical.byContradiction q162) (Tropic.Step.cmp_link _ q24 _ _ q63 q66)
                 (Tropic.Mag.rootMark q9 q24)
               have q172 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q5 _ q23) 3
               have q175 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q9 q22 12 q19 35 rfl rfl) (Tropic.Mag.rootMark q9 q5)
               have q177 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q9 q22 q5 _ (@Tropic.Mag.weak q9 q22 q5 q24 q16 _ (Tropic.spot_intro q9 q22 6 q16 35 rfl rfl) q4 _ (Tropic.spot_intro q9 q22 11 q4 35 rfl rfl) q63 q66
                 (@Tropic.Mag.twoMark q9 q5)) 2) _ (@Tropic.Mag.times q9 q22 q5 _ (@Tropic.Mag.weak q9 q22 q5 q24 q10 _ (Tropic.spot_intro q9 q22 0 q10 35 rfl rfl) q16 _ (Tropic.spot_intro q9 q22 6 q16 35 rfl rfl)
                 (Classical.byContradiction q92) q12 (@Tropic.Mag.twoMark q9 q5)) 2)
               have q187 := fun (q185 : ¬Tropic.Good q9 true false q16) => Tropic.Op.scalePos _ _ _ _ q45 (Tropic.Step.sign_cover _ _ q185)
               have q188 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q9 q22 6 q16 35 rfl rfl) (Classical.byContradiction q187)
               have q189 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 6)) q188 2
               have q196 := fun (q192 : Tropic.Good q9 true true q13) => have q193 := (Tropic.Step.sign_zero q9 q13 (@And.left _ _ (@trop_hsqrt q6)) q192 :); have q194 := (@Iff.mpr (Tropic.Good q9 false false q14)
                 (Tropic.Good q9 false false q13) (Tropic.Step.pow_zero_link q9 q13 q14 1 rfl) q193 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38) (Tropic.Step.cmp_z _ _ _ _ q35) q194 :)
               have q201 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q22 15 q21 35 rfl rfl) _ _ (Tropic.spot_intro q9 q22 8 q2 35 rfl rfl) _ _ (Tropic.spot_intro q9 q22 2 q13 35 rfl rfl) (Tropic.Op.subRow q9 q13 q2)
               have q202 := Tropic.Lin.rzPlus _ _ _ q201 _ (@Tropic.Lin.rzPlus q9 q22 _ (@Tropic.Lin.radd q9 q22 q13 _ (Tropic.spot_intro q9 q22 2 q13 35 rfl rfl) q10 _ (Tropic.spot_intro q9 q22 0 q10 35 rfl rfl) _ _
                 (@Tropic.spot_intro q9 q22 7 _ 35 rfl rfl) rfl) _ (@Tropic.Lin.radd q9 q22 q15 _ (Tropic.spot_intro q9 q22 4 q15 35 rfl rfl) _ _ (@Tropic.spot_intro q9 q22 7 _ 35 rfl rfl) q2 _ (Tropic.spot_intro q9 q22 8 q2 35 rfl rfl)
                 (@Tropic.Op.subRow q9 q2 _)))
               have q204 := @Iff.mp _ (Tropic.Good q9 true true q21) (Tropic.Op.leSub q9 q13 q2) (@And.left _ _ hm)
               have q205 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q9 q22 15 q21 35 rfl rfl) q204
               have q217 := Tropic.checked q9 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                 (Tropic.Pack.spot (Nat.pow 35 0))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 2)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                 (Nat.pow 35 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2)))) 2)
                 (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4)))) 2))))) 35 rfl rfl
               have q219 := fun (q1 : ¬(0 < q5 ∧ Much 2 1 q5 ∧ Much 2 q5 q6 ∧ Grow q5 q6 1)) => have q182 := (fun (q49 : Tropic.Cmp q9 q24 q13 q2) => have q72 := (fun (q51 : Tropic.Good q9 true true q5) =>
                 Tropic.Step.prod_nz q9 q2 q4 q5 rfl (Tropic.Step.cmp_link _ _ _ _ q49 q40) (Tropic.Step.cmp_link _ q24 _ _ q63 q66) (Tropic.Step.sign_zero _ _ q70 q51) :); have q73 := (@Iff.mpr (0 < q5) (¬Tropic.Good q9 true true q5)
                 (Tropic.Op.ltNot q9 (Tropic.Step.zero q9) q5) q72 :); have q77 := (Tropic.Mag.ofUnit _ _ q24 _ (@Tropic.Mag.negUnit q9 q22 _ (@Tropic.Mag.ofMul q9 q22 q2 _ (Tropic.spot_intro q9 q22 8 q2 35 rfl rfl) q4 _
                 (Tropic.spot_intro q9 q22 11 q4 35 rfl rfl) q5 _ (@Tropic.spot_intro q9 q22 13 q5 35 rfl rfl) rfl (@Tropic.Step.prod_nz q9 q2 q4 q5 rfl (Tropic.Step.cmp_link _ _ _ _ q49 q40) (Tropic.Step.cmp_link _ q24 _ _ q63 q66)))) :);
                 have q78 := (Tropic.Mag.plus _ _ _ _ q76 _ (Tropic.Mag.times _ _ _ _ q77 2) :); have q95 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q9 q22 q24 _ (@Tropic.Mag.weak q9 q22 q24 q24 q13 _
                 (Tropic.spot_intro q9 q22 2 q13 35 rfl rfl) q2 _ (Tropic.spot_intro q9 q22 8 q2 35 rfl rfl) q49 q40 (Tropic.Mag.rootMark q9 q24)) 2) _ q94 :); have q96 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q22 q24 _
                 (Tropic.Mag.ofUnit _ _ q24 _ q41) _ q43) _ q95 :); have q99 := (fun (q75 : Tropic.Cmp q9 q24 q19 q10) => have q82 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q22 12 q19 35 rfl rfl) _ _
                 (Tropic.spot_intro q9 q22 0 q10 35 rfl rfl) q75 q81 (Tropic.Mag.rootMark q9 q24) :); have q83 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q9 q22 12 q19 35 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q25 _ q82)
                 (@Tropic.checked q9 q22 _ 35 rfl rfl) :); have q84 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q9 q22 12 q19 35 rfl rfl) q83 :); have q85 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q84 2) _
                 (@Tropic.Mag.times q9 q22 q24 _ (@Tropic.Mag.weak q9 q22 q24 q24 q5 _ (@Tropic.spot_intro q9 q22 13 q5 35 rfl rfl) q19 _ (Tropic.spot_intro q9 q22 12 q19 35 rfl rfl) (@Tropic.Step.cost_lb q9 q5)
                 (@Tropic.Step.prod_nz q9 q2 q4 q5 rfl (Tropic.Step.cmp_link _ _ _ _ q49 q40) (Tropic.Step.cmp_link _ q24 _ _ q63 q66)) (Tropic.Mag.rootMark q9 q24)) 2) :); have q97 := (Tropic.Mag.plus _ _ _ _
                 (Tropic.Mag.plus _ _ _ _ q78 _ q85) _ q96 :); have q98 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q22 0 q10 35 rfl rfl) _ _ (Tropic.spot_intro q9 q22 1 q6 35 rfl rfl) q35 q12 _ q97
                 (@Tropic.checked q9 q22 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q98 :) :); have q105 := (fun (q74 : Tropic.Cmp q9 q24 q5 q10) => have q100 := (Tropic.Mag.plus _ _ _ _ q25 _ (@Tropic.Mag.plus q9 q22 q24 _
                 (@Tropic.Mag.weak q9 q22 q24 q24 q5 _ (@Tropic.spot_intro q9 q22 13 q5 35 rfl rfl) q10 _ (Tropic.spot_intro q9 q22 0 q10 35 rfl rfl) q74 (@Tropic.Step.prod_nz q9 q2 q4 q5 rfl (Tropic.Step.cmp_link _ _ _ _ q49 q40)
                 (Tropic.Step.cmp_link _ q24 _ _ q63 q66)) (Tropic.Mag.rootMark q9 q24)) _ (@Tropic.Mag.weak q9 q22 q24 q24 q19 _ (Tropic.spot_intro q9 q22 12 q19 35 rfl rfl) q5 _ (@Tropic.spot_intro q9 q22 13 q5 35 rfl rfl)
                 (@Tropic.Step.cost_ub q9 q5 q99) q81 (Tropic.Mag.rootMark q9 q24))) :); have q101 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q9 q22 12 q19 35 rfl rfl) _ q100 (@Tropic.checked q9 q22 _ 35 rfl rfl) :);
                 have q102 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q9 q22 12 q19 35 rfl rfl) q101 :); have q103 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q24 _ q23) _ q102 :);
                 have q104 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q22 0 q10 35 rfl rfl) _ _ (Tropic.spot_intro q9 q22 12 q19 35 rfl rfl) q99 q12 _ q103 (@Tropic.checked q9 q22 _ 35 rfl rfl) :);
                 (Tropic.Mag.finish _ _ q104 :) :); have q106 := (@Iff.mpr _ (¬Tropic.Cmp q9 q24 q5 q10) (Iff.refl (¬Grow 2 q5 1)) q105 :); have q108 := (Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q9 q22 q24 _
                 (@Tropic.Mag.ofMul q9 q22 q2 _ (Tropic.spot_intro q9 q22 8 q2 35 rfl rfl) q4 _ (Tropic.spot_intro q9 q22 11 q4 35 rfl rfl) q5 _ (Tropic.spot_intro q9 q22 13 q5 35 rfl rfl) rfl (@Tropic.Step.prod_nz q9 q2 q4 q5 rfl
                 (Tropic.Step.cmp_link _ _ _ _ q49 q40) (Tropic.Step.cmp_link _ q24 _ _ q63 q66)))) 2 :); have q139 := (fun (q127 : Tropic.Cmp q9 q24 q2 q16) => have q135 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q134 2) _
                 (@Tropic.Mag.times q9 q22 q24 _ (@Tropic.Mag.weak q9 q22 q24 q24 q2 _ (Tropic.spot_intro q9 q22 8 q2 35 rfl rfl) q16 _ (Tropic.spot_intro q9 q22 6 q16 35 rfl rfl) q127 (Tropic.Step.cmp_link _ _ _ _ q49 q40)
                 (Tropic.Mag.rootMark q9 q24)) 2) :); have q136 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q9 q22 q24 _ (@Tropic.Mag.weak q9 q22 q24 q24 q13 _ (Tropic.spot_intro q9 q22 2 q13 35 rfl rfl) q2 _
                 (Tropic.spot_intro q9 q22 8 q2 35 rfl rfl) q49 q40 (Tropic.Mag.rootMark q9 q24)) 2) _ q135 :); have q137 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q22 q24 _ q25 _ (@Tropic.Mag.plus q9 q22 q24 _
                 (Tropic.Mag.ofUnit _ _ q24 _ q41) _ q43)) _ q136 :); have q138 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q22 0 q10 35 rfl rfl) _ _ (Tropic.spot_intro q9 q22 1 q6 35 rfl rfl) q35 q12 _ q137
                 (@Tropic.checked q9 q22 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q138 :) :); have q140 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q22 6 q16 35 rfl rfl) q139 :); have q141 := (Tropic.Lin.times _ _ _ _
                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))) q140 2 :); have q142 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q2 _ q126) _ q141 :); have q150 := (fun (q147 : Tropic.Good q9 true true q2) =>
                 have q148 := (Tropic.Step.prod_sign q9 q2 q4 q5 rfl true false q147 (Classical.byContradiction q69) :); (Tropic.Step.prod_nz q9 q2 q4 q5 rfl (Tropic.Step.cmp_link _ _ _ _ q49 q40) (Tropic.Step.cmp_link _ q24 _ _ q63 q66)
                 (Tropic.Step.sign_zero _ _ q70 q148) :) :); have q152 := (fun (q125 : ¬Tropic.Cmp q9 q24 q2 q13) => have q143 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q22 2 q13 35 rfl rfl) q125 :);
                 have q146 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))) q143 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4))) q145 :); (Tropic.Lin.finish q9 q22 true q2 true (Tropic.Pack.spot
                 (Nat.pow 35 8)) (Tropic.spot_intro q9 q22 8 q2 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 6)) 2) (Tropic.Pack.swap (Tropic.Pack.times
                 (Tropic.Pack.spot (Nat.pow 35 0)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.Pack.spot (Nat.pow 35 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7))))
                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.spot (Nat.pow 35 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8)))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                 (Nat.pow 35 6))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4))))) (Tropic.Lin.plus _ _ _ _ _ q142 _ q146) 0
                 (@Tropic.checked q9 q22 _ 35 rfl rfl) q150 :) :); have q153 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q22 8 q2 35 rfl rfl) _ _ (Tropic.spot_intro q9 q22 2 q13 35 rfl rfl) (Classical.byContradiction q152)
                 (Tropic.Step.cmp_link _ _ _ _ q49 q40) (Tropic.Mag.rootMark q9 q24) :); have q164 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q153 2) _ (Tropic.Mag.times _ _ _ _ q163 2) :); have q167 := (fun
                 (q107 : Tropic.Cmp q9 q24 q6 q5) => have q109 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q22 1 q6 35 rfl rfl) _ _ (Tropic.spot_intro q9 q22 13 q5 35 rfl rfl) q107 (Tropic.Step.cmp_z _ _ _ _ q35)
                 (Tropic.Mag.rootMark q9 q24) :); have q110 := (Tropic.Mag.plus _ _ _ _ q25 _ (Tropic.Mag.plus _ _ _ _ q108 _ q109) :); have q165 := (Tropic.Mag.plus _ _ _ _ q110 _ (Tropic.Mag.plus _ _ _ _ q124 _ q164) :);
                 have q166 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q22 0 q10 35 rfl rfl) _ _ (Tropic.spot_intro q9 q22 13 q5 35 rfl rfl) q105 q12 _ q165 (@Tropic.checked q9 q22 _ 35 rfl rfl) :);
                 (Tropic.Mag.finish _ _ q166 :) :); have q168 := (@Iff.mpr _ (¬Tropic.Cmp q9 q24 q6 q5) (Iff.refl (¬Grow 2 q6 q5)) q167 :); have q171 := (fun (q50 : Tropic.Cmp q9 q5 q6 q10) => have q169 := (@And.intro (Much 2 q5 q6)
                 (Grow q5 q6 1) q168 q50 :); have q170 := (And.intro q73 (@And.intro (Much 2 1 q5) _ q106 q169) :); (q1 q170 :) :); have q173 := (Tropic.Mag.ofUnit _ _ q5 _ (@Tropic.Mag.negUnit q9 q22 _ (@Tropic.Mag.ofMul q9 q22 q2 _
                 (Tropic.spot_intro q9 q22 8 q2 35 rfl rfl) q4 _ (Tropic.spot_intro q9 q22 11 q4 35 rfl rfl) q5 _ (Tropic.spot_intro q9 q22 13 q5 35 rfl rfl) rfl (@Tropic.Step.prod_nz q9 q2 q4 q5 rfl (Tropic.Step.cmp_link _ _ _ _ q49 q40)
                 (Tropic.Step.cmp_link _ q24 _ _ q63 q66)))) :); have q174 := (Tropic.Mag.plus _ _ _ _ q172 _ (Tropic.Mag.times _ _ _ _ q173 2) :); have q176 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q175 2) _
                 (@Tropic.Mag.times q9 q22 q5 _ (@Tropic.Mag.weak q9 q22 q5 q24 q5 _ (Tropic.spot_intro q9 q22 13 q5 35 rfl rfl) q19 _ (Tropic.spot_intro q9 q22 12 q19 35 rfl rfl) (@Tropic.Step.cost_lb q9 q5)
                 (@Tropic.Step.prod_nz q9 q2 q4 q5 rfl (Tropic.Step.cmp_link _ _ _ _ q49 q40) (Tropic.Step.cmp_link _ q24 _ _ q63 q66)) (@Tropic.Mag.twoMark q9 q5)) 2) :); have q178 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q9 q22 q5 _
                 (@Tropic.Mag.weak q9 q22 q5 q24 q13 _ (Tropic.spot_intro q9 q22 2 q13 35 rfl rfl) q2 _ (Tropic.spot_intro q9 q22 8 q2 35 rfl rfl) q49 q40 (@Tropic.Mag.twoMark q9 q5)) 2) _ q177 :); have q179 := (Tropic.Mag.plus _ _ _ _
                 (@Tropic.Mag.plus q9 q22 q5 _ (@Tropic.Mag.ofUnit q9 q22 q5 _ q41) _ (@Tropic.Mag.weak q9 q22 q5 q24 q6 _ (Tropic.spot_intro q9 q22 1 q6 35 rfl rfl) q14 _ (Tropic.spot_intro q9 q22 3 q14 35 rfl rfl)
                 (Classical.byContradiction q38) (Tropic.Step.cmp_z _ _ _ _ q35) (@Tropic.Mag.twoMark q9 q5))) _ q178 :); have q180 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q174 _ q176) _ q179 :);
                 have q181 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q22 0 q10 35 rfl rfl) _ _ (Tropic.spot_intro q9 q22 1 q6 35 rfl rfl) q171 q12 _ q180 (@Tropic.checked q9 q22 _ 35 rfl rfl) :);
                 (Tropic.Mag.finish _ _ q181 :) :); have q183 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q22 8 q2 35 rfl rfl) q182 :); have q184 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q48)
                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8))) q183 :); have q198 := (fun (q44 : ¬Tropic.Cmp q9 q24 q13 q15) => have q190 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q9 q22 4 q15 35 rfl rfl) q44 :);
                 have q191 := (Tropic.Lin.plus _ _ _ _ _ q189 (Tropic.Pack.spot (Nat.pow 35 4)) q190 :); (Tropic.Lin.finish q9 q22 true q13 true (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.spot_intro q9 q22 2 q13 35 rfl rfl) (Tropic.Pack.plus
                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 6)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 0)) 1)))) (Tropic.Pack.plus
                 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.Pack.spot (Nat.pow 35 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7))))) (Tropic.Pack.swap (Tropic.Pack.plus
                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.spot (Nat.pow 35 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8)))) (Tropic.Pack.plus
                 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 6)) 2) (Tropic.Pack.spot (Nat.pow 35 4)))) (Tropic.Lin.plus _ _ _ _ _ q184 _ q191) 0 (@Tropic.checked q9 q22 _ 35 rfl rfl) q196 :) :);
                 have q199 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q22 2 q13 35 rfl rfl) _ _ (Tropic.spot_intro q9 q22 4 q15 35 rfl rfl) (Classical.byContradiction q198) q40 (Tropic.Mag.rootMark q9 q24) :); have q210 := (fun
                 (q208 : Tropic.Good q9 true false q15) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q198) q40 (Tropic.Step.sign_zero _ _ q208 q144) :); have q212 := (fun (q200 : ¬Tropic.Cmp q9 q24 q15 q10) =>
                 have q203 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q22 0 q10 35 rfl rfl) q200 :); have q206 := (Tropic.Lin.plus q9 q22 true q15 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))) q203
                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 15))) q205 :); have q207 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q15 _ q202) _ q206 :); (Tropic.Lin.finish q9 q22 true q15 false (Tropic.Pack.spot
                 (Nat.pow 35 4)) (Tropic.spot_intro q9 q22 4 q15 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 15)) (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.swap
                 (Tropic.Pack.spot (Nat.pow 35 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.Pack.spot (Nat.pow 35 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7))))
                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.spot (Nat.pow 35 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                 (Nat.pow 35 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 15))))) q207 0 (@Tropic.checked q9 q22 _ 35 rfl rfl) q210 :) :); have q213 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q198) q40 :);
                 have q214 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q22 4 q15 35 rfl rfl) _ _ (Tropic.spot_intro q9 q22 0 q10 35 rfl rfl) (Classical.byContradiction q212) q213 (Tropic.Mag.rootMark q9 q24) :);
                 have q215 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q199 2) _ (Tropic.Mag.times _ _ _ _ q214 2) :); have q216 := (Tropic.Mag.plus _ _ _ _ q42 _ (Tropic.Mag.plus _ _ _ _ q43 _ q215) :);
                 have q218 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q22 0 q10 35 rfl rfl) _ _ (Tropic.spot_intro q9 q22 1 q6 35 rfl rfl) q35 q12 _ q216 q217 :); (Tropic.Mag.finish _ _ q218 :)
               exact Classical.byContradiction q219)
  have he : (hcard (roomy n) : ℝˢ) = hexp x := by
    unfold x m roomy; rw [hcard_hFin]; (suffices q0 : ∀ {n : ℕ}, Nat.cast (Nat.cast (nat_lit 2) ^ ⌈√(Nat.cast n)⌉₊) = Real.exp (Nat.cast ⌈√(Nat.cast n)⌉₊ * Real.log (Nat.cast (nat_lit 2))) from (by
                                           set_option backward.isDefEq.respectTransparency false in
                                           have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                           let q5 := hnceil (hsqrt (hnatCast n))
                                           let q6 : (Obj.El (fixed ℕ)) := 2 ^ q5
                                           let q18 : (Hy ℝ) := hnatCast q5
                                           let q19 := q18 * hlog 2
                                           have q34 := fun (q1 : ShelfModel.Stage) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ
                                             (Nat.cast 2)) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ (Nat.cast 2)) :);
                                             have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 2) _ q23 :); have q32 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                             (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q8 :); have q10 := (Transfer.Prog.models_push _
                                             (fun ρ => ℝ) (fixed ℝ) _ (hnatCast n) _ (fun i => Nat.cast (q2 i)) (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (hsqrt._proof_1 (hnatCast n)) _ q10 :);
                                             have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hsqrt (hnatCast n)) _ (fun i => √(Nat.cast (q2 i))) (@Transfer.Prog.models_empty q1) q11 :);
                                             have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (hnceil._proof_1 (hsqrt (hnatCast n))) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q5 _ (fun i => ⌈√(Nat.cast
                                             (q2 i))⌉₊) q7 q13 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q5) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q6 _
                                             (fun i => Nat.cast 2 ^ ⌈√(Nat.cast (q2 i))⌉₊) (@Transfer.Prog.models_empty q1) q15 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q6) _ q16 :);
                                             have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q5 _ (fun i => ⌈√(Nat.cast (q2 i))⌉₊) (@Transfer.Prog.models_empty q1) q13 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _
                                             (@hnatCast._proof_1 ℝ Real.instNatCast q5) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q18 _ (fun i => Nat.cast ⌈√(Nat.cast (q2 i))⌉₊)
                                             (@Transfer.Prog.models_empty q1) q21 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hlog 2) _ (fun i => Real.log (Nat.cast 2)) q22 q24 :);
                                             have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q18 (hlog 2)) _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q19 _ (fun i =>
                                             Nat.cast ⌈√(Nat.cast (q2 i))⌉₊ * Real.log (Nat.cast 2)) (@Transfer.Prog.models_empty q1) q26 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 q19) _ q27 :);
                                             have q29 := (Transfer.tr_eq _ _ (hnatCast q6) (hexp q19) _ _ q17 q28 :); have q31 := (Transfer.finish _ _ q29 (fun (q30 : ShelfModel.Sample) => @q0 (q2 q30)) :);
                                             (Transfer.doneBase q1 _ q31 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q32 :)
                                           exact Transfer.doneClose _ _ q34); clear n roomy_spec hn m x hs hm hx; intro n)
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    norm_cast
  refine ⟨⟨hn, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [he, show hlog (hexp x) = x by (suffices q0 : ∀ {n : ℕ}, Real.log (Real.exp (Nat.cast ⌈√(Nat.cast n)⌉₊ * Real.log (Nat.cast (nat_lit 2)))) = Nat.cast ⌈√(Nat.cast n)⌉₊ * Real.log (Nat.cast (nat_lit 2)) from (by
                                          set_option backward.isDefEq.respectTransparency false in
                                          have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                          have q5 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast m) (hlog 2)
                                          have q27 := fun (q1 : ShelfModel.Stage) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ
                                            (Nat.cast 2)) :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 2) _ q15 :); have q25 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) =>
                                            have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _
                                            (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast n) _ (fun i => Nat.cast (q2 i))
                                            (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (hsqrt._proof_1 (hnatCast n)) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hsqrt
                                            (hnatCast n)) _ (fun i => √(Nat.cast (q2 i))) (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (hnceil._proof_1 (hsqrt (hnatCast n))) _ q10 :);
                                            have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => ⌈√(Nat.cast (q2 i))⌉₊) (@Transfer.Prog.models_empty q1) q11 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _
                                            (@hnatCast._proof_1 ℝ Real.instNatCast m) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast m) _ (fun i => Nat.cast ⌈√(Nat.cast (q2 i))⌉₊)
                                            (@Transfer.Prog.models_empty q1) q13 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hlog 2) _ (fun i => Real.log (Nat.cast 2)) q14 q16 :);
                                            have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ (fun i => Nat.cast ⌈√(Nat.cast (q2 i))⌉₊ * Real.log (Nat.cast 2)) (@Transfer.Prog.models_empty q1)
                                            (Transfer.Prog.rep_read _ _ _ _ _ q5 _ q17) :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 x) _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
                                            (hexp x) _ (fun i => Real.exp (Nat.cast ⌈√(Nat.cast (q2 i))⌉₊ * Real.log (Nat.cast 2))) (@Transfer.Prog.models_empty q1) q19 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1
                                            (hexp x)) _ q20 :); have q22 := (Transfer.tr_eq _ _ (hlog (hexp x)) _ _ _ q21 (Transfer.Prog.rep_read _ _ _ _ _ q5 _ q17) :); have q24 := (Transfer.finish _ _ q22 (fun (q23 : ShelfModel.Sample) =>
                                            @q0 (q2 q23)) :); (Transfer.doneBase q1 _ q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q25 :)
                                          exact Transfer.doneClose _ _ q27); clear n roomy_spec hn m x hs hm hx he; intro n); exact Real.log_exp _]
    exact hx.2.2.1
  · unfold roomy; rw [hcard_hFin]; exact ⟨_,rfl⟩
  intro k
  have hpow : (n : ℝˢ)^k ≼ₐ[x] 1 := by
    induction k with
    | zero => rw [pow_zero]; (set_option backward.isDefEq.respectTransparency false in
                              have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                              let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                              let q4 := Tropic.Step.one q3
                              let q5 : (Tropic.Basis q3) := { base := 3, env := fun h => q4 }
                              have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                              have q7 := @Iff.mp _ (¬Tropic.Cmp q3 (Tropic.Step.two q3) (hnatCast n) x) (Iff.refl (¬Grow 2 (hnatCast n) x)) (And.left (@And.right _ _ (@And.right _ _ hx)))
                              have q8 := Tropic.Step.cmp_link q3 x (hnatCast n) q4 (And.right (@And.right _ _ (@And.right _ _ hx))) (Tropic.Step.cmp_z _ _ _ _ q7)
                              have q10 := fun (q1 : ¬Grow x 1 1) => have q9 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) q1 q8 _ (Tropic.Mag.zero q3 q5 x)
                                (@Tropic.checked q3 q5 _ 3 rfl rfl) :); (Tropic.Mag.finish _ _ q9 :)
                              exact Classical.byContradiction q10)
    | succ k ih => rw [pow_succ]; (set_option backward.isDefEq.respectTransparency false in
                                   let q2 : (Hy ℝ) := hnatCast n
                                   let q3 := q2 ^ k * q2
                                   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                   let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                   have q7 := @Iff.mp _ (¬Tropic.Cmp q6 (Tropic.Step.two q6) q2 x) (Iff.refl (¬Grow 2 q2 x)) (And.left (@And.right _ _ (@And.right _ _ hx)))
                                   let q8 := Tropic.Step.one q6
                                   have q9 := Tropic.Step.cmp_link q6 x q2 q8 (And.right (@And.right _ _ (@And.right _ _ hx))) (Tropic.Step.cmp_z _ _ _ _ q7)
                                   have q10 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q3) (Tropic.fork q6 2 (fun h => q2 ^ k) fun h => q2) }) 0 q8 11 rfl rfl
                                   have q11 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q10)
                                   have q12 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q3) (Tropic.fork q6 2 (fun h => q2 ^ k) fun h => q2) }) 2 (q2 ^ k) 11 rfl rfl
                                   have q13 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q3) (Tropic.fork q6 2 (fun h => q2 ^ k) fun h => q2) }) 3 q2 11 rfl rfl
                                   have q14 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q3) (Tropic.fork q6 2 (fun h => q2 ^ k) fun h => q2) }) 1 q3 11 rfl rfl
                                   have q16 := Tropic.Mag.ofUnit q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q3) (Tropic.fork q6 2 (fun h => q2 ^ k) fun h => q2) }) x (Tropic.Pack.swap
                                     (Tropic.Pack.spot (Nat.pow 11 0))) q11
                                   have q24 := Tropic.checked q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q3) (Tropic.fork q6 2 (fun h => q2 ^ k) fun h => q2) }) (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.plus
                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                     (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))))) 11 rfl rfl
                                   have q26 := fun (q1 : ¬Grow x q3 1) => have q15 := (Tropic.Mag.ofMul _ _ _ _ q12 _ _ q13 _ _ q14 (@Eq.refl (Hy ℝ) q3) (Tropic.Step.cmp_z q6 x q3 q8 q1) :); have q17 := (Tropic.Mag.ofUnit q6
                                     ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q3) (Tropic.fork q6 2 (fun h => q2 ^ k) fun h => q2) }) x (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                     (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) q15 :); have q20 := (fun (q18 : Tropic.Good q6 false false (q2 ^ k)) =>
                                     Tropic.Step.cmp_z q6 x q3 q8 q1 (Tropic.Step.prod_left q6 (q2 ^ k) q2 q3 rfl q18) :); have q21 := (Tropic.Mag.weak _ _ _ _ _ _ q12 _ _ q10 ih q20 (Tropic.Mag.rootMark q6 x) :);
                                     have q22 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 _ x x q2 _ q13 q8 _ q10 (And.right (@And.right _ _ (@And.right _ _ hx))) (Tropic.Step.cmp_z _ _ _ _ q7) (@Tropic.Mag.rootMark q6 x)) _ q21 :);
                                     have q23 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q16 _ q17) _ q22 :); have q25 := (Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ q14 q1 q9 _ q23 q24 :); (Tropic.Mag.finish _ _ q25 :)
                                   exact Classical.byContradiction q26)
  have : (n : ℝˢ)^k ≤ hcard (roomy n) := by
    rw [he]
    have hp : 0 < hexp x := by (suffices q0 : ∀ {n : ℕ}, OfNat.ofNat (nat_lit 0) < Real.exp (Nat.cast ⌈√(Nat.cast n)⌉₊ * Real.log (Nat.cast (nat_lit 2))) from (by
                                   set_option backward.isDefEq.respectTransparency false in
                                   let q4 := fixed ℝ
                                   have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                   have q7 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast m) (hlog 2)
                                   have q28 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :);
                                     have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ (Nat.cast 2)) :);
                                     have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 2) _ q17 :); have q26 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                     (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q8 :); have q10 := (Transfer.Prog.models_push _
                                     (fun ρ => ℝ) q4 _ (hnatCast n) _ (fun i => Nat.cast (q2 i)) (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (hsqrt._proof_1 (hnatCast n)) _ q10 :);
                                     have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hsqrt (hnatCast n)) _ (fun i => √(Nat.cast (q2 i))) (@Transfer.Prog.models_empty q1) q11 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _
                                     (hnceil._proof_1 (hsqrt (hnatCast n))) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => ⌈√(Nat.cast (q2 i))⌉₊) (@Transfer.Prog.models_empty q1) q13 :);
                                     have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast m) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hnatCast m) _ (fun i => Nat.cast ⌈√(Nat.cast
                                     (q2 i))⌉₊) (@Transfer.Prog.models_empty q1) q15 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hlog 2) _ (fun i => Real.log (Nat.cast 2)) q16 q18 :);
                                     have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ x _ (fun i => Nat.cast ⌈√(Nat.cast (q2 i))⌉₊ * Real.log (Nat.cast 2)) (@Transfer.Prog.models_empty q1)
                                     (Transfer.Prog.rep_read _ _ _ _ _ q7 _ q19) :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 x) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hexp x) _ (fun i =>
                                     Real.exp (Nat.cast ⌈√(Nat.cast (q2 i))⌉₊ * Real.log (Nat.cast 2))) q5 q21 :); have q23 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q22 :); have q25 := (Transfer.finish _ _ q23 (fun
                                     (q24 : ShelfModel.Sample) => @q0 (q2 q24)) :); (Transfer.doneBase q1 _ q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q26 :)
                                   exact Transfer.doneClose _ _ q28); clear n roomy_spec hn m x hs hm hx he hpow; intro n); exact Real.exp_pos _
    (set_option backward.isDefEq.respectTransparency false in
     let q2 : (Hy ℝ) := hnatCast n ^ k
     have q3 := hexp_fast _ (@And.left _ _ hx) (@And.left _ _ (@And.right _ _ hx))
     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
     let q6 := Tropic.Step.one q5
     have q7 := @Iff.mp _ (¬Tropic.Cmp q5 x (hexp x) q6) (Iff.refl (¬Grow x (hexp x) 1)) q3
     have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q9 := Tropic.Step.two q5
     have q10 := @Iff.mp _ (¬Tropic.Cmp q5 q9 (hnatCast n) x) (Iff.refl (¬Grow 2 (hnatCast n) x)) (And.left (@And.right _ _ (@And.right _ _ hx)))
     have q11 := Tropic.Step.cmp_link q5 x (hnatCast n) q6 (And.right (@And.right _ _ (@And.right _ _ hx))) (Tropic.Step.cmp_z _ _ _ _ q10)
     let q13 := Tropic.Op.sub q5 q2 (hexp x)
     let q14 : (Tropic.Basis q5) := { base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => hexp x) (Tropic.fork q5 2 (fun h => q2) fun h => q13) }
     have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q14 3 q13 7 rfl rfl) _ _ (Tropic.spot_intro q5 q14 1 (hexp x) 7 rfl rfl) _ _ (Tropic.spot_intro q5 q14 2 q2 7 rfl rfl) (Tropic.Op.subRow q5 q2 (hexp x))
     have q16 := Tropic.Lin.ofZero _ _ true (hexp x) _ (Tropic.Lin.rzNeg _ _ _ q15)
     have q27 := Tropic.Op.ltNot q5 (Tropic.Step.zero q5) (hexp x)
     have q29 := fun (q26 : Tropic.Good q5 false false (hexp x)) => @Iff.mp (0 < hexp x) (¬Tropic.Good q5 true true (hexp x)) q27 hp (Tropic.Step.of_zero q5 (hexp x) true q26)
     have q33 := fun (q1 : ¬q2 ≤ hexp x) => have q20 := (fun (q18 : ¬Tropic.Good q5 true false q13) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q2 _) (@Tropic.Step.sign_cover q5 q13 q18)) :); have q21 := (Tropic.Lin.ofGood _ _ _ (hexp x) _ _ _
       (Tropic.spot_intro q5 q14 3 q13 7 rfl rfl) (Classical.byContradiction q20) :); have q24 := (fun (q12 : ¬Tropic.Promo q5 true (hexp x) q2) => have q17 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
       (Tropic.spot_intro q5 q14 2 q2 7 rfl rfl) q12 :); have q22 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) q17 (Tropic.Pack.spot (Nat.pow 7 3)) q21 :); (Tropic.Lin.finish q5 q14 true (hexp x) true
       (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 _ 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.spot (Nat.pow 7 3)))) (Tropic.Lin.plus _ _ _ _ _ q16 _ q22) 0 (@Tropic.checked q5 q14 _ 7 rfl rfl) (@Iff.mp _ _
       (@Tropic.Op.ltNot q5 _ _) hp) :) :); have q25 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q24) :); have q30 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 2 q2 7 rfl rfl) _ _
       (Tropic.spot_intro q5 q14 0 q6 7 rfl rfl) hpow (Tropic.Step.cmp_link _ q9 _ _ q25 q29) (Tropic.Mag.rootMark q5 x) :); have q31 := (Tropic.Mag.weak _ _ _ q9 _ _ (Tropic.spot_intro q5 q14 1 (hexp x) 7 rfl rfl) _ _
       (Tropic.spot_intro q5 q14 2 q2 7 rfl rfl) q25 q29 (Tropic.Mag.twoMark q5 x) :); have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) q7 q11 _
       (Tropic.Mag.plus _ _ _ _ q30 _ q31) (@Tropic.checked q5 q14 _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q32 :)
     exact Classical.byContradiction q33)
  exact_mod_cast this

def Spectator.ofLarge (n : ℕˢ) (hn : 1 ≺ (n : ℝˢ)) : Spectator where
  S := roomy n
  n := n
  fits := (roomy_spec hn).1
  room := (roomy_spec hn).2

instance : Nonempty Spectator :=
  ⟨.ofLarge (ScaleSeq.QN 0) (ScaleSeq.Q_large 0).2⟩

end OAI.NumberTheory.ShaFiniteness
