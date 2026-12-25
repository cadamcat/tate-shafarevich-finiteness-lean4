-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
-- OAI.NumberTheory.EllipticRank: radio parameters; change packet and cell bounds to match.

public import OAI.NumberTheory.RankCircuits.Igneous.Giant

public import OAI.NumberTheory.EllipticRank.Oscillator.Radio

/-!
Information contents for the Activation packet.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous
open scoped Rack

universe u v

/-- Information content in nats under uniform measure. -/
def info (A : Obj) : ℝˢ := hlog (hcard A)

theorem info_nonneg (A : Obj) : 0 ≤ info A := by
  (suffices q0 : ∀ (A : Type u_1), 0 ≤ Real.log (Nat.cast (Nat.card A)) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q17 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q15 := (fun
        (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 A q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ A _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 A) _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard A) _ (fun i => Nat.card (q2 i)) (@Transfer.Prog.models_empty q1) q6 :);
        have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hcard A)) _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (hcard A)) _ (fun i => Nat.cast (Nat.card (q2 i)))
        (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (hnatCast (hcard A))) _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (info A) _ (fun i => Real.log
        (Nat.cast (Nat.card (q2 i)))) q4 q10 :); have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q11 :); have q14 := (Transfer.finish _ _ q12 (fun (q13 : ShelfModel.Sample) => q0 (q2 q13)) :);
        (Transfer.doneBase q1 _ q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q15 :)
      exact Transfer.doneClose _ _ q17); clear A; intro A)
  cases Nat.card A with
  | zero => simp
  | succ n => apply Real.log_nonneg; exact_mod_cast Nat.succ_pos n

theorem info_prod (A : Obj.{u}) (B : Obj.{v})
    [fa : HFinite A] [fb : HFinite B] [na : Nonempty A] [nb : Nonempty B] :
    info (A ×ᵢ B) = info A + info B := by
  (suffices q0 : ∀ (A : Type u) [fa : Finite A] (B : Type v) [fb : Finite B] [na : Nonempty A] [nb : Nonempty B], Real.log (Nat.cast (Nat.card (A × B))) = Real.log (Nat.cast (Nat.card A)) + Real.log (Nat.cast (Nat.card B)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q19 := hcard (ProdObj A B)
      have q30 := @instAddHy._proof_1 ℝ Real.instAdd (info A) (info B)
      have q56 := fun (q1 : ShelfModel.Stage) => have q54 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 A q2) => have q4 := (Transfer.tr_fact (IsHFinite A) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ A _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q53 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q7 := (@Transfer.tr_std q5.stage (Type (v + 1)) (Type v) :);
        have q52 := (fun (q8 : ShelfModel.Sample → Type v) (q9 : Rep q5.stage B q8) => have q10 := (Transfer.tr_fact (IsHFinite B) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ B _ q8
        (@Transfer.Prog.models_empty _) q9)) :); have q51 := (fun (q11 : Reidx q5.stage) (q12 : ∀ (i : ShelfModel.Sample), Finite (q8 (q11.run i))) => have q13 := (Transfer.tr_nonempty _ _ (Rep.reidx (Rep.reidx q3 q5) q11) :);
        have q50 := (fun (q14 : Reidx q11.stage) (q15 : ∀ (i : ShelfModel.Sample), Nonempty (q2 (q5.run (q11.run (q14.run i))))) => have q16 := (Transfer.tr_nonempty _ _ (Rep.reidx (Rep.reidx q9 q11) q14) :); have q49 := (fun
        (q17 : Reidx q14.stage) (q18 : ∀ (i : ShelfModel.Sample), Nonempty (q8 (q11.run (q14.run (q17.run i))))) => have q20 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q11) q14) q17 :); have q21 := (Transfer.Prog.models_push _
        (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q2 (q5.run (q11.run (q14.run (q17.run i))))) (@Transfer.Prog.models_empty q17.stage) q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type v)
        (GermKit.U.standard (Type v)) _ B _ (fun i => q8 (q11.run (q14.run (q17.run i)))) q21 (Rep.reidx (Rep.reidx (Rep.reidx q9 q11) q14) q17) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q22 :);
        have q24 := (Transfer.Prog.models_push _ (fun ρ => Type (max v u)) (GermKit.U.standard (Type (max v u))) _ (ProdObj A B) _ (fun i => q2 (q5.run (q11.run (q14.run (q17.run i)))) × q8 (q11.run (q14.run (q17.run i))))
        (@Transfer.Prog.models_empty q17.stage) q23 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (ProdObj A B)) _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q19 _ (fun i => Nat.card (q2
        (q5.run (q11.run (q14.run (q17.run i)))) × q8 (q11.run (q14.run (q17.run i))))) (@Transfer.Prog.models_empty q17.stage) q25 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q19) _ q26 :);
        have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast q19) _ (fun i => Nat.cast (Nat.card (q2 (q5.run (q11.run (q14.run (q17.run i)))) × q8 (q11.run (q14.run (q17.run i))))))
        (@Transfer.Prog.models_empty q17.stage) q27 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (hnatCast q19)) _ q28 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 A) _ q21 :);
        have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard A) _ (fun i => Nat.card (q2 (q5.run (q11.run (q14.run (q17.run i)))))) (@Transfer.Prog.models_empty q17.stage) q31 :);
        have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hcard A)) _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (hcard A)) _ (fun i => Nat.cast (Nat.card (q2
        (q5.run (q11.run (q14.run (q17.run i))))))) (@Transfer.Prog.models_empty q17.stage) q33 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (hnatCast (hcard A))) _ q34 :); have q36 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) (fixed ℝ) _ (info A) _ (fun i => Real.log (Nat.cast (Nat.card (q2 (q5.run (q11.run (q14.run (q17.run i)))))))) (@Transfer.Prog.models_empty q17.stage) q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type v)
        (GermKit.U.standard (Type v)) _ B _ (fun i => q8 (q11.run (q14.run (q17.run i)))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx (Rep.reidx q9 q11) q14) q17) :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _
        (hcard._proof_1 B) _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard B) _ (fun i => Nat.card (q8 (q11.run (q14.run (q17.run i))))) (@Transfer.Prog.models_empty q17.stage) q38 :);
        have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hcard B)) _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (hcard B)) _ (fun i => Nat.cast (Nat.card (q8
        (q11.run (q14.run (q17.run i)))))) (@Transfer.Prog.models_empty q17.stage) q40 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (hnatCast (hcard B))) _ q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ (info B) _ (fun i => Real.log (Nat.cast (Nat.card (q8 (q11.run (q14.run (q17.run i))))))) q36 q42 :); have q44 := (Transfer.tr_eq _ _ (info (ProdObj A B)) _ _ _ q29 (Transfer.Prog.rep_read _ _ _ _ _ q30 _ q43) :);
        have q47 := (fun (q45 : ShelfModel.Sample) => @q0 _ (q6 (q11.run (q14.run (q17.run q45)))) _ (q12 (q14.run (q17.run q45))) (q15 (q17.run q45)) (q18 q45) :); (Transfer.doneBase q17.stage _ (Transfer.finish _ _ q44 q47) :) :);
        (Transfer.dischargeProof _ _ _ nb _ q16 q49 :) :); (Transfer.dischargeProof _ _ _ na _ q13 q50 :) :); (Transfer.dischargeProof _ _ _ fb _ q10 q51 :) :); (Transfer.dischargeFixed _ _ _ _ _ q7 q52 :) :);
        (Transfer.dischargeProof _ _ _ fa _ q4 q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q54 :)
      exact Transfer.doneClose _ _ q56); clear A B fa fb na nb; intro A fa B fb na nb)
  rw [Nat.card_prod, Nat.cast_mul, Real.log_mul]
  · exact (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  · exact (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

theorem info_array (A : Obj.{u}) (B : Obj.{v}) [fa : HFinite A] [fb : HFinite B] :
    info (A ⟶ᵢ B) = hcard A * info B := by
  (suffices q0 : ∀ (A : Type u) [fa : Finite A] (B : Type v) [fb : Finite B], Real.log (Nat.cast (Nat.card (A → B))) = Nat.cast (Nat.card A) * Real.log (Nat.cast (Nat.card B)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q13 := Arr A B
      have q14 := @hnatCast._proof_1 ℝ Real.instNatCast (hcard q13)
      have q23 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast (hcard A)) (info B)
      have q44 := fun (q1 : ShelfModel.Stage) => have q42 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 A q2) => have q4 := (Transfer.tr_fact (IsHFinite A) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ A _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q41 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q7 := (@Transfer.tr_std q5.stage (Type (v + 1)) (Type v) :);
        have q40 := (fun (q8 : ShelfModel.Sample → Type v) (q9 : Rep q5.stage B q8) => have q10 := (Transfer.tr_fact (IsHFinite B) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ B _ q8
        (@Transfer.Prog.models_empty _) q9)) :); have q39 := (fun (q11 : Reidx q5.stage) (q12 : ∀ (i : ShelfModel.Sample), Finite (q8 (q11.run i))) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard
        (Type u)) _ A _ (fun i => q2 (q5.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q5) q11) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ B _
        (fun i => q8 (q11.run i)) q15 (Rep.reidx q9 q11) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type (max v u)) (GermKit.U.standard (Type
        (max v u))) _ q13 _ (fun i => q2 (q5.run (q11.run i)) → q8 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) q17 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 q13) _ q18 :);
        have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard q13) _ (fun i => Nat.card (q2 (q5.run (q11.run i)) → q8 (q11.run i))) (@Transfer.Prog.models_empty q11.stage) q19 :); have q21 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (hcard q13)) _ (fun i => Nat.cast (Nat.card (q2 (q5.run (q11.run i)) → q8 (q11.run i)))) (@Transfer.Prog.models_empty q11.stage) (Transfer.Prog.rep_read _ _ _ _ _ q14 _ q20) :);
        have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (hnatCast (hcard q13))) _ q21 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 A) _ q15 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ (hcard A) _ (fun i => Nat.card (q2 (q5.run (q11.run i)))) (@Transfer.Prog.models_empty q11.stage) q24 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hcard A)) _ q25 :);
        have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (hcard A)) _ (fun i => Nat.cast (Nat.card (q2 (q5.run (q11.run i))))) (@Transfer.Prog.models_empty q11.stage) q26 :);
        have q28 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ B _ (fun i => q8 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q9 q11) :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _
        (hcard._proof_1 B) _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard B) _ (fun i => Nat.card (q8 (q11.run i))) (@Transfer.Prog.models_empty q11.stage) q29 :);
        have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hcard B)) _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (hcard B)) _ (fun i => Nat.cast (Nat.card (q8
        (q11.run i)))) (@Transfer.Prog.models_empty q11.stage) q31 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (hnatCast (hcard B))) _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (info B) _
        (fun i => Real.log (Nat.cast (Nat.card (q8 (q11.run i))))) q27 q33 :); have q35 := (Transfer.tr_eq _ _ (info q13) _ _ _ q22 (Transfer.Prog.rep_read _ _ _ _ _ q23 _ q34) :); have q37 := (fun (q36 : ShelfModel.Sample) => @q0 _ (q6
        (q11.run q36)) _ (q12 q36) :); (Transfer.doneBase q11.stage _ (Transfer.finish _ _ q35 q37) :) :); (Transfer.dischargeProof _ _ _ fb _ q10 q39 :) :); (Transfer.dischargeFixed _ _ _ _ _ q7 q40 :) :);
        (Transfer.dischargeProof _ _ _ fa _ q4 q41 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q42 :)
      exact Transfer.doneClose _ _ q44); clear A B fa fb; intro A fa B fb)
  classical
  let := Fintype.ofFinite A; let := Fintype.ofFinite B
  simp [Nat.card_eq_fintype_card,Real.log_pow]

theorem info_zmod (n : ℕˢ) [NeZero n] :
    info (HZMod n) = hlog n := by
  have pn := NeZero.ne n
  (suffices q0 : ∀ (n : ℕ), ¬n = 0 → Real.log (Nat.cast (Nat.card (ZMod n))) = Real.log (Nat.cast n) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q7 := @hnatCast._proof_1 ℝ Real.instNatCast (hcard (HZMod n))
      have q25 := fun (q1 : ShelfModel.Stage) => have q23 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.tr_eq _ _ _ _ _ _ q3 (@Transfer.tr_std q1 ℕ 0) :); have q21 := (fun (q5 : Reidx q1)
        (q6 : ∀ (i : ShelfModel.Sample), ¬q2 (q5.run i) = 0) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :);
        have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ZMod ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HZMod n) _ (fun i => ZMod (q2 (q5.run i)))
        (@Transfer.Prog.models_empty q5.stage) q9 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (HZMod n)) _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard (HZMod n)) _ (fun i =>
        Nat.card (ZMod (q2 (q5.run i)))) (@Transfer.Prog.models_empty q5.stage) q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (hcard (HZMod n))) _ (fun i => Nat.cast (Nat.card (ZMod (q2 (q5.run i)))))
        (@Transfer.Prog.models_empty q5.stage) (Transfer.Prog.rep_read _ _ _ _ _ q7 _ q12) :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (hnatCast (hcard (HZMod n)))) _ q13 :);
        have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q8 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast n) _ (fun i => Nat.cast (q2 (q5.run i)))
        (@Transfer.Prog.models_empty q5.stage) q15 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (hnatCast n)) _ q16 :); have q18 := (Transfer.tr_eq _ _ (info (HZMod n)) (hlog (hnatCast n)) _ _ q14 q17 :);
        have q20 := (Transfer.finish _ _ q18 (fun (q19 : ShelfModel.Sample) => q0 _ (q6 q19)) :); (Transfer.doneBase q5.stage _ q20 :) :); (Transfer.dischargeProof _ _ _ pn _ (Transfer.tr_not _ _ q4) q21 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q23 :)
      exact Transfer.doneClose _ _ q25); rename_i qc0; clear n qc0 pn; intro n pn)
  let : NeZero n := ⟨pn⟩
  rw [Nat.card_eq_fintype_card,ZMod.card]

theorem info_grid (n : ℕˢ) [NeZero n] :
    info (EC.HGrid n) = 2 * hlog n := by
  rw [info,EC.HGrid.card n (NeZero.ne _)]
  (suffices q0 : ∀ (n : ℕ), Real.log (Nat.cast (n ^ OfNat.ofNat (nat_lit 2))) = Nat.cast (nat_lit 2) * Real.log (Nat.cast n) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 : (Hy ℝ) := hnatCast (n ^ 2)
      have q11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q12 := @instMulHy._proof_1 ℝ Real.instMul 2 (hlog (hnatCast n))
      have q23 := fun (q1 : ShelfModel.Stage) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ (Nat.cast 2)) :); have q21 := (fun
        (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow 2 n) _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n ^ 2) _ (fun i => q2 i ^ 2) (@Transfer.Prog.models_empty q1) q6 :);
        have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (n ^ 2)) _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q4 _ (fun i => Nat.cast (q2 i ^ 2))
        (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 q4) _ q9 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q5 :);
        have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast n) _ (fun i => Nat.cast (q2 i)) (@Transfer.Prog.models_empty q1) q14 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1
        (hnatCast n)) _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hlog (hnatCast n)) _ (fun i => Real.log (Nat.cast (q2 i))) q13 q16 :); have q18 := (Transfer.tr_eq _ _ (hlog q4) _ _ _ q10
        (Transfer.Prog.rep_read _ _ _ _ _ q12 _ q17) :); have q20 := (Transfer.finish _ _ q18 (fun (q19 : ShelfModel.Sample) => q0 (q2 q19)) :); (Transfer.doneBase q1 _ q20 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q21 :)
      exact Transfer.doneClose _ _ q23); rename_i qc0; clear n qc0; intro n)
  simp [Real.log_pow]

variable (E : EC.Env)

theorem radix_mass : (radix E : ℝˢ) = primeBase E := by (suffices q0 : Eq (α := ℝ) (Nat.cast (EC.Base.ℓ E.toBase)) (Nat.cast (EC.Base.ℓ E.toBase)) from (by
                                                            set_option backward.isDefEq.respectTransparency false in
                                                            have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                                            have q2 := @Transfer.tr_std ShelfModel.Stage.first ℕ (EC.Base.ℓ E.toBase)
                                                            have q3 := Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (radix E) _ (fun i => EC.Base.ℓ E.toBase) q1 q2
                                                            have q4 := Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (radix E)) _ q3
                                                            have q5 := @Transfer.tr_std ShelfModel.Stage.first ℝ (Nat.cast (EC.Base.ℓ E.toBase))
                                                            have q6 := Transfer.tr_eq _ _ (hnatCast (radix E)) (primeBase E) _ _ q4 q5
                                                            exact Transfer.finish _ _ q6 (fun (q7 : ShelfModel.Sample) => q0))); rfl

theorem info_marks : info (Marks E) = m * hlog (master E) := by
  rw [Marks,info_array,info_zmod,master_cast]
  rw [← markerCount_cast]
  (suffices q0 : ∀ (capture : Rack) (capture_1 : EC.Job E), Nat.cast (Nat.card (Fin capture.markers)) * Real.log (Nat.cast (EC.Job.d capture_1)) = Nat.cast capture.markers * Real.log (Nat.cast (EC.Job.d capture_1)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q6 := hlog (master E)
      have q7 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast (hcard Marker)) q6
      have q8 := @hnatCast._proof_1 ℝ Real.instNatCast (hcard Marker)
      have q17 := @hnatCast._proof_1 ℝ Real.instNatCast (masterN E)
      have q24 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast markerCount) q6
      have q25 := @hnatCast._proof_1 ℝ Real.instNatCast markerCount
      have q36 := fun (q1 : ShelfModel.Stage) => have q34 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _ markerCount._proof_1 _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ markerCount _ (fun i => (q2 i).markers)
        (@Transfer.Prog.models_empty q1) q10 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Marker _ (fun i => Fin
        (q2 i).markers) (@Transfer.Prog.models_empty q1) q12 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 Marker) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard Marker) _ (fun i =>
        Nat.card (Fin (q2 i).markers)) (@Transfer.Prog.models_empty q1) q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (hcard Marker)) _ (fun i => Nat.cast (Nat.card (Fin (q2 i).markers)))
        (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q8 _ q15) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast markerCount) _ (fun i => Nat.cast (q2 i).markers)
        (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q25 _ q11) :); have q32 := (fun (q4 : ShelfModel.Sample → EC.Job E) (q5 : Rep q1 (job E) q4) => have q18 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed
        (EC.Job E)) _ (job E) _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (masterN._proof_1 E) _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (masterN E) _
        (fun i => EC.Job.d (q4 i)) (@Transfer.Prog.models_empty q1) q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (master E) _ (fun i => Nat.cast (EC.Job.d (q4 i))) (@Transfer.Prog.models_empty q1)
        (Transfer.Prog.rep_read _ _ _ _ _ q17 _ q20) :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (master E)) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q6 _ (fun i => Real.log (Nat.cast
        (EC.Job.d (q4 i)))) q16 q22 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q6 _ (fun i => Real.log (Nat.cast (EC.Job.d (q4 i)))) q26 q22 :); have q28 := (Transfer.tr_eq _ _ _ _ _ _
        (Transfer.Prog.rep_read _ _ _ _ _ q7 _ q23) (Transfer.Prog.rep_read _ _ _ _ _ q24 _ q27) :); have q30 := (fun (q29 : ShelfModel.Sample) => q0 (q2 q29) (q4 q29) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q28 q30) :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (EC.Job E)) q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q34 :)
      exact Transfer.doneClose _ _ q36); intro capture capture)
  simp

theorem info_bits : info (Bits E) = hcard Bit * primeLog E := by
  rw [Bits,info_array,info_zmod,radix_mass,primeLog]

theorem info_letter (i : Level) : info (Letter E i) = 2*hlog (side E i) := by
  rw [Letter,info_grid,side_cast]

theorem info_dummy : info (Dummy E) = 48 * hlog (step E) := by
  rw [Dummy,info_zmod, ← step_cast]
  (suffices q0 : ∀ (capture : Rack) (capture_1 : EC.Job E), Real.log (Nat.cast (Rack.step capture capture_1 ^ OfNat.ofNat (nat_lit 48))) = Nat.cast (nat_lit 48) * Real.log (Nat.cast (Rack.step capture capture_1)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q6 := stepN E ^ 48
      let q7 : (Hy ℝ) := hnatCast q6
      have q8 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow 48 (stepN E)
      have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 46)
      let q18 : (Hy ℝ) := hnatCast (stepN E)
      have q32 := fun (q1 : ShelfModel.Stage) => have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 48 _ (fun i => Nat.cast 48) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ (Nat.cast 48)) :); have q30 := (fun
        (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q28 := (fun (q4 : ShelfModel.Sample → EC.Job E)
        (q5 : Rep q1 (job E) q4) => have q10 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ (job E) _ q4 q9 q5 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (stepN._proof_1 E) _ q10 :);
        have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (stepN E) _ (fun i => Rack.step (q2 i) (q4 i)) (@Transfer.Prog.models_empty q1) q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q6 _
        (fun i => Rack.step (q2 i) (q4 i) ^ 48) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q8 _ q12) :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q6) _ q13 :);
        have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q7 _ (fun i => Nat.cast (Rack.step (q2 i) (q4 i) ^ 48)) (@Transfer.Prog.models_empty q1) q14 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _
        (hlog._proof_1 q7) _ q15 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (stepN E)) _ q12 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q18 _ (fun i => Nat.cast
        (Rack.step (q2 i) (q4 i))) (@Transfer.Prog.models_empty q1) q20 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 q18) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hlog q18) _ (fun i =>
        Real.log (Nat.cast (Rack.step (q2 i) (q4 i)))) q19 q22 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul 48 (hlog q18)) _ q23 :); have q26 := (fun (q25 : ShelfModel.Sample) => q0 (q2 q25)
        (q4 q25) :); have q27 := (Transfer.finish _ _ (Transfer.tr_eq _ _ (hlog q7) _ _ _ q16 q24) q26 :); (Transfer.doneBase q1 _ q27 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (EC.Job E)) q28 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q30 :)
      exact Transfer.doneClose _ _ q32); intro capture capture); simp [Real.log_pow]

set_option maxHeartbeats 4000000 in
theorem info_packet : info (Packet E) =
    info (Marks E) + (info (Bits E) +
      (info (Letters E) + (info (Dummy E) + info (Annex E)))) := by
  rw [← info_prod (Dummy E), ← info_prod (Letters E),
    ← info_prod (Bits E), ← info_prod (Marks E)]
  (suffices q0 : ∀ (capture : Rack) (capture_1 : EC.Job E), Real.log (Nat.cast (Nat.card (Rack.Packet capture capture_1))) = Real.log (Nat.cast (Nat.card ((Fin capture.markers → ZMod (EC.Job.d capture_1)) × (Fin
     (Rack.slots capture) × Fin capture.breadth × Fin capture.batch × Bool → ZMod (EC.Base.ℓ E.toBase)) × Rack.Letters capture capture_1 × ZMod (Rack.step capture capture_1 ^ 48) × (Fin capture.markers → ZMod
     (EC.Job.d capture_1)) × (Fin capture.radio.echoes → ZMod (EC.Job.d capture_1))))) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q6 := hcard (Packet E)
      let q7 := GermKit.U.standard Type
      let q17 := ProdObj (Letters E) (ProdObj (Dummy E) (Annex E))
      let q18 := ProdObj (Bits E) q17
      let q19 := ProdObj (Marks E) q18
      let q20 := hcard q19
      let q21 : (Hy ℝ) := hnatCast q20
      have q44 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow 48 (stepN E)
      have q77 := fun (q1 : ShelfModel.Stage) => have q75 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ Marker _ (fun i => Fin (q2 i).markers) (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_readType q1 _ _ _ _
        (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_read q1 _ _ _ _ _ markerCount._proof_1 _ q8))) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ BitSlot _
        (fun i => Fin (Rack.slots (q2 i))) (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1)
        (@Transfer.Prog.rep_read q1 _ _ _ _ _ slotCount._proof_1 _ q8))) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ Mask _ (fun i => Fin (q2 i).breadth) (@Transfer.Prog.models_empty q1)
        (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_read q1 _ _ _ _ _ maskCount._proof_1 _ q8))) :);
        have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ Batch _ (fun i => Fin (q2 i).batch) (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_read q1 _ _ _ _ _ batchCount._proof_1 _ q8))) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (fixed Bool) _ (fun i => Bool) q32
        (@Transfer.tr_std q1 Type Bool) :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (ProdObj Batch (fixed Bool)) _ (fun i => Fin
        (q2 i).batch × Bool) q31 q34 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (ProdObj Mask (ProdObj Batch (fixed Bool))) _ (fun i => Fin
        (q2 i).breadth × Fin (q2 i).batch × Bool) q30 q36 :); have q38 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ Bit _ (fun i => Fin (Rack.slots
        (q2 i)) × Fin (q2 i).breadth × Fin (q2 i).batch × Bool) (@Transfer.Prog.models_empty q1) q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (HZMod (radix E)) _ (fun i => ZMod (EC.Base.ℓ E.toBase)) q39
        (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ _))) :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (Bits E) _ (fun i => Fin (Rack.slots (q2 i)) × Fin (q2 i).breadth × Fin (q2 i).batch × Bool → ZMod (EC.Base.ℓ E.toBase))
        (@Transfer.Prog.models_empty q1) q41 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (HFin Radio.echoes) _ (fun i => Fin (q2 i).radio.echoes) (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_readType q1 _ _ _ _
        (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_read q1 _ _ _ _ _ Radio.echoes._proof_1 _ q8))) :); have q73 := (fun (q4 : ShelfModel.Sample → EC.Job E) (q5 : Rep q1
        (job E) q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ (job E) _ q4 q8 q5 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Rack.Packet ρ.1.2 ρ.2) _ _ q9 :);
        have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (Packet E) _ (fun i => Rack.Packet (q2 i) (q4 i)) (@Transfer.Prog.models_empty q1) q10 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1
        (Packet E)) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q6 _ (fun i => Nat.card (Rack.Packet (q2 i) (q4 i))) (@Transfer.Prog.models_empty q1) q12 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast q6) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast q6) _ (fun i => Nat.cast (Nat.card (Rack.Packet (q2 i) (q4 i))))
        (@Transfer.Prog.models_empty q1) q14 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (hnatCast q6)) _ q15 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ (job E) _ q4
        (@Transfer.Prog.models_empty q1) q5 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (masterN._proof_1 E) _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (masterN E) _ (fun i => EC.Job.d (q4 i))
        (@Transfer.Prog.models_empty q1) q24 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => ZMod ρ.2) _ _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (HZMod (masterN E)) _ (fun i => ZMod (EC.Job.d
        (q4 i))) q22 q26 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (Marks E) _ (fun i => Fin (q2 i).markers → ZMod (EC.Job.d (q4 i)))
        (@Transfer.Prog.models_empty q1) q28 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (Letters E) _ (fun i => Rack.Letters (q2 i) (q4 i)) (@Transfer.Prog.models_empty q1)
        (@Transfer.Prog.rep_readType q1 _ _ _ _ q9) :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (stepN._proof_1 E) _ q9 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (stepN E) _ (fun i => Rack.step (q2 i)
        (q4 i)) (@Transfer.Prog.models_empty q1) q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (stepN E ^ 48) _ (fun i => Rack.step (q2 i) (q4 i) ^ 48) (@Transfer.Prog.models_empty q1)
        (Transfer.Prog.rep_read _ _ _ _ _ q44 _ q46) :); have q48 := (Transfer.Prog.rep_readType _ (fun ρ => ZMod ρ.2) _ _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (Dummy E) _ (fun i => ZMod (Rack.step (q2 i)
        (q4 i) ^ 48)) (@Transfer.Prog.models_empty q1) q48 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (HZMod (masterN E)) _ (fun i => ZMod (EC.Job.d (q4 i))) q50 q26 :); have q52 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 → ρ.2) _ _ q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (Soundings E) _ (fun i => Fin (q2 i).radio.echoes → ZMod (EC.Job.d (q4 i))) q29 q52 :); have q54 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 × ρ.2) _ _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (Annex E) _ (fun i => (Fin (q2 i).markers → ZMod (EC.Job.d (q4 i))) × (Fin (q2 i).radio.echoes → ZMod (EC.Job.d (q4 i)))) q49 q54 :);
        have q56 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (ProdObj (Dummy E) (Annex E)) _ (fun i => ZMod (Rack.step (q2 i) (q4 i) ^ 48) × (Fin
        (q2 i).markers → ZMod (EC.Job.d (q4 i))) × (Fin (q2 i).radio.echoes → ZMod (EC.Job.d (q4 i)))) q43 q56 :); have q58 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q57 :); have q59 := (Transfer.Prog.models_push _
        (fun ρ => Type) q7 _ q17 _ (fun i => Rack.Letters (q2 i) (q4 i) × ZMod (Rack.step (q2 i) (q4 i) ^ 48) × (Fin (q2 i).markers → ZMod (EC.Job.d (q4 i))) × (Fin (q2 i).radio.echoes → ZMod (EC.Job.d (q4 i)))) q42 q58 :);
        have q60 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q18 _ (fun i => (Fin (Rack.slots (q2 i)) × Fin (q2 i).breadth × Fin
        (q2 i).batch × Bool → ZMod (EC.Base.ℓ E.toBase)) × Rack.Letters (q2 i) (q4 i) × ZMod (Rack.step (q2 i) (q4 i) ^ 48) × (Fin (q2 i).markers → ZMod (EC.Job.d (q4 i))) × (Fin (q2 i).radio.echoes → ZMod (EC.Job.d (q4 i)))) q29 q60 :);
        have q62 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q19 _ (fun i => (Fin (q2 i).markers → ZMod (EC.Job.d (q4 i))) × (Fin (Rack.slots
        (q2 i)) × Fin (q2 i).breadth × Fin (q2 i).batch × Bool → ZMod (EC.Base.ℓ E.toBase)) × Rack.Letters (q2 i) (q4 i) × ZMod (Rack.step (q2 i) (q4 i) ^ 48) × (Fin (q2 i).markers → ZMod (EC.Job.d (q4 i))) × (Fin (q2 i).radio.echoes → ZMod
        (EC.Job.d (q4 i)))) (@Transfer.Prog.models_empty q1) q62 :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 q19) _ q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q20 _ (fun i => Nat.card
        ((Fin (q2 i).markers → ZMod (EC.Job.d (q4 i))) × (Fin (Rack.slots (q2 i)) × Fin (q2 i).breadth × Fin (q2 i).batch × Bool → ZMod (EC.Base.ℓ E.toBase)) × Rack.Letters (q2 i) (q4 i) × ZMod (Rack.step (q2 i) (q4 i) ^ 48) × (Fin
        (q2 i).markers → ZMod (EC.Job.d (q4 i))) × (Fin (q2 i).radio.echoes → ZMod (EC.Job.d (q4 i))))) (@Transfer.Prog.models_empty q1) q64 :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast q20) _ q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q21 _ (fun i => Nat.cast (Nat.card ((Fin (q2 i).markers → ZMod (EC.Job.d (q4 i))) × (Fin (Rack.slots
        (q2 i)) × Fin (q2 i).breadth × Fin (q2 i).batch × Bool → ZMod (EC.Base.ℓ E.toBase)) × Rack.Letters (q2 i) (q4 i) × ZMod (Rack.step (q2 i) (q4 i) ^ 48) × (Fin (q2 i).markers → ZMod (EC.Job.d (q4 i))) × (Fin (q2 i).radio.echoes → ZMod
        (EC.Job.d (q4 i)))))) (@Transfer.Prog.models_empty q1) q66 :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 q21) _ q67 :); have q69 := (Transfer.tr_eq _ _ (info (Packet E)) (info q19) _ _ q16 q68 :); have q71 := (fun
        (q70 : ShelfModel.Sample) => q0 (q2 q70) (q4 q70) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q69 q71) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (EC.Job E)) q73 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q75 :)
      exact Transfer.doneClose _ _ q77); intro capture capture); rfl

private theorem pi_bound_std {I : Type} {X : I → Type}
    [Finite I] [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {b : ℝ}
    (h : ∀ i, Real.log (Nat.card (X i)) ≤ b) :
    Real.log (Nat.card (∀ i, X i)) ≤ Nat.card I * b := by
  classical
  let := Fintype.ofFinite I
  rw [Nat.card_pi, Nat.cast_prod, Real.log_prod (by
    intros; exact Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum (fun i _ => h i)

set_option maxHeartbeats 4000000 in
theorem info_letters_bound : info (Letters E) ≺ Q 451 := by
  have l (r : Row) : info (Letter E (rowLevel r)) ≤ Q 201 := by
    rw [info_letter]; (set_option backward.isDefEq.respectTransparency false in
                       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                       let q3 := 2 * hlog (side E (rowLevel r))
                       let q4 := Q 201
                       have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                       let q7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                       let q8 := Tropic.Step.one q7
                       have q10 := fun (q5 : Tropic.Good q7 false false q8) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q5)
                       let q12 := height E (rowLevel r)
                       let q13 := q12 * primeLog E
                       have q14 := Tropic.Op.scaleMul q7 2 (hlog (side E (rowLevel r))) q3 1 2 rfl (Tropic.Op.castRow q7 2)
                       have q15 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 10)
                       let q16 := level (rowLevel r)
                       let q17 := 12 * q16
                       let q18 := Q 0
                       let q19 := Q 200
                       let q20 : (Tropic.Basis q7) := { base := 32809, env := Tropic.fork q7 11 (Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q8) (Tropic.fork q7 1 (fun h => q4) fun h => q12)) (Tropic.fork q7 3 (fun h =>
                                                          primeLog E) (Tropic.fork q7 4 (fun h => q13) fun h => q17))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => stride E) (Tropic.fork q7 7 (fun h => q17 * stride E) fun h => q18))
                                                          (Tropic.fork q7 9 (fun h => U ^ 1024) (Tropic.fork q7 10 (fun h => W ^ 8) fun h => Tropic.Step.cost q7 q18)))) (Tropic.fork q7 17 (Tropic.fork q7 14 (Tropic.fork q7 12 (fun h =>
                         Tropic.Step.cost q7 q19) (Tropic.fork q7 13 (fun h => q19) fun h => q16)) (Tropic.fork q7 15 (fun h => q3) (Tropic.fork q7 16 (fun h => hlog (side E (rowLevel r))) fun h => Tropic.Op.sub q7 q3 q4)))
                         (Tropic.fork q7 20 (Tropic.fork q7 18 (fun h => Tropic.Op.sub q7 (hlog (side E (rowLevel r))) q13) (Tropic.fork q7 19 (fun h => J ^ 8 - q17 * stride E) fun h => J ^ 8)) (Tropic.fork q7 22 (Tropic.fork q7 21
                         (fun h => Tropic.Op.sub q7 q12 (J ^ 8 - q17 * stride E)) fun h => Tropic.Op.sub q7 q8 (primeLog E)) (Tropic.fork q7 23 (fun h => Tropic.Op.sub q7 q19 q16) fun h => Tropic.Op.sub q7 (stride E) (W ^ 8))))) }
                       have q21 := Tropic.spot_intro q7 q20 16 (hlog (side E (rowLevel r))) 32809 rfl rfl
                       have q22 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q20 15 q3 32809 rfl rfl) _ _ q21 _ _ q14
                       have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q20 _ (@Tropic.Lin.radd q7 q20 _ _ (@Tropic.spot_intro q7 q20 17 _ 32809 rfl rfl) q4 _ (@Tropic.spot_intro q7 q20 1 q4 32809 rfl rfl) q3 _
                         (Tropic.spot_intro q7 q20 15 q3 32809 rfl rfl) (@Tropic.Op.subRow q7 q3 q4))) _ (@Tropic.Lin.rzTimes q7 q20 _ (@Tropic.Lin.radd q7 q20 _ _ (@Tropic.spot_intro q7 q20 18 _ 32809 rfl rfl) q13 _
                         (@Tropic.spot_intro q7 q20 4 q13 32809 rfl rfl) _ _ q21 (@Tropic.Op.subRow q7 _ q13)) 2)
                       have q24 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q22) _ q23
                       have q32 := Tropic.spot_intro q7 q20 18 (Tropic.Op.sub q7 (hlog (side E (rowLevel r))) q13) 32809 rfl rfl
                       have q33 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q7 _ q13) (@log_side E _))
                       have q34 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32809 18))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q32 q33) 2
                       have q39 := Q_gap (@Nat.le_of_ble_eq_true (Nat.succ 200) 201 rfl)
                       have q40 := @Iff.mp _ (¬Tropic.Cmp q7 q19 q4 q8) (@Iff.refl _) q39
                       let q41 := Tropic.Step.two q7
                       have q43 := Tropic.spot_intro q7 q20 3 (primeLog E) 32809 rfl rfl
                       let q45 := Tropic.Mag.join q7 q19 q18
                       have q46 := Tropic.spot_intro q7 q20 6 (stride E) 32809 rfl rfl
                       have q48 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q20 _ (@Tropic.Lin.radd q7 q20 _ _ (@Tropic.spot_intro q7 q20 19 _ 32809 rfl rfl) _ _ (@Tropic.spot_intro q7 q20 7 _ 32809 rfl rfl) _ _
                         (@Tropic.spot_intro q7 q20 20 _ 32809 rfl rfl) (@Tropic.Op.subRow q7 _ _))) _ (@Tropic.Lin.radd q7 q20 _ _ (@Tropic.spot_intro q7 q20 21 _ 32809 rfl rfl) _ _ (@Tropic.spot_intro q7 q20 19 _ 32809 rfl rfl) q12 _
                         (Tropic.spot_intro q7 q20 2 q12 32809 rfl rfl) (@Tropic.Op.subRow q7 q12 _))
                       have q49 := Tropic.spot_intro q7 q20 20 (J ^ 8) 32809 rfl rfl
                       have q51 := Q_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 200 rfl)
                       have q52 := @Iff.mp _ (¬Tropic.Cmp q7 q18 q19 q8) (@Iff.refl _) q51
                       have q53 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q7 q20 13 q19 32809 rfl rfl) _ _ q49 _ rfl (Tropic.Step.cmp_z _ _ _ _ q52)
                       have q55 := Tropic.spot_intro q7 q20 22 (Tropic.Op.sub q7 q8 (primeLog E)) 32809 rfl rfl
                       have q56 := @Iff.mp (1 ≤ primeLog E) (Tropic.Good q7 true true (Tropic.Op.sub q7 q8 (primeLog E))) (Tropic.Op.leSub q7 q8 (primeLog E)) (And.left (primeLog_size E))
                       have q60 := fun (q54 : ¬Tropic.Promo q7 true q8 (primeLog E)) => have q57 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32809 3))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q43 q54)
                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32809 22))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q55 q56) :); have q58 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q20 _ q8 _ (@Tropic.Lin.radd q7 q20 _ _
                         (@Tropic.spot_intro q7 q20 22 _ 32809 rfl rfl) _ _ q43 q8 _ (Tropic.spot_intro q7 q20 0 q8 32809 rfl rfl) (@Tropic.Op.subRow q7 q8 _))) _ q57 :);
                         (Tropic.Lin.finish q7 q20 true q8 true (Tropic.Pack.spot (Nat.pow 32809 0)) (Tropic.spot_intro q7 q20 0 q8 32809 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32809 22))
                            (Tropic.Pack.spot (Nat.pow 32809 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32809 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32809 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 32809 22))))) q58 0 (@Tropic.checked q7 q20 _ 32809 rfl rfl) (Tropic.Step.pos_one q7) :)
                       have q61 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q60)
                       have q62 := Tropic.Mag.weak _ _ _ q41 _ _ q43 _ _ (Tropic.spot_intro q7 q20 0 q8 32809 rfl rfl) (And.right (primeLog_size E)) (Tropic.Step.cmp_link _ q41 _ _ q61 q10) (Tropic.Mag.twoMark q7 q19)
                       have q63 := Tropic.Mag.ofUnit _ _ q19 _ q53
                       have q65 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q20 12 _ 32809 rfl rfl) (Tropic.Mag.rootMark q7 q19)
                       have q66 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q65 8) _ (@Tropic.Mag.times q7 q20 q19 _ (@Tropic.Mag.weak q7 q20 q19 q41 q19 _ (Tropic.spot_intro q7 q20 13 q19 32809 rfl rfl) _ _
                         (@Tropic.spot_intro q7 q20 12 _ 32809 rfl rfl) (@Tropic.Step.cost_lb q7 q19) (Tropic.Step.cmp_z _ _ _ _ q52) (Tropic.Mag.twoMark q7 q19)) 8)
                       have q77 := Tropic.spot_intro q7 q20 21 (Tropic.Op.sub q7 q12 (J ^ 8 - q17 * stride E)) 32809 rfl rfl
                       have q78 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q12 _) (@height_eq E _))
                       have q83 := fun (q81 : ¬Tropic.Good q7 true false (primeLog E)) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q60) (Tropic.Step.sign_cover _ _ q81)
                       have q91 := Tropic.Mag.weak _ _ _ q41 _ _ q43 _ _ (Tropic.spot_intro q7 q20 0 q8 32809 rfl rfl) (And.right (primeLog_size E)) (Tropic.Step.cmp_link _ q41 _ _ q61 q10) (Tropic.Mag.twoMark q7 q45)
                       have q94 := Tropic.spot_intro q7 q20 9 (U ^ 1024) 32809 rfl rfl
                       have q97 := fun (q95 : Tropic.Good q7 false false q18) => @Iff.mp (0 < q18) (¬Tropic.Good q7 true true q18) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q18) (@And.left _ _ (@Q_large _))
                         (Tropic.Step.of_zero q7 q18 true q95)
                       have q98 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q7 q20 8 q18 32809 rfl rfl) _ _ q94 _ rfl q97
                       have q99 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q45 _ q98) 8
                       have q100 := Tropic.spot_intro q7 q20 10 (W ^ 8) 32809 rfl rfl
                       have q104 := fun (q101 : Tropic.Good q7 false false (U ^ 1024)) => have q102 := (Tropic.Step.of_zero q7 q18 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 q18 _ 1023 rfl) q101) :);
                         (@Iff.mp (0 < q18) (¬Tropic.Good q7 true true q18) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q18) (@And.left _ _ (@Q_large _)) q102 :)
                       have q105 := Tropic.Mag.ofUnit _ _ q45 _ (Tropic.Mag.ofPow _ _ _ _ q94 _ _ q100 _ rfl q104)
                       have q106 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q7 q45)
                       have q107 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q20 11 _ 32809 rfl rfl) q106
                       have q108 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q107 8192) _ (@Tropic.Mag.times q7 q20 q45 _ (@Tropic.Mag.weak q7 q20 q45 q41 q18 _ (Tropic.spot_intro q7 q20 8 q18 32809 rfl rfl) _ _
                         (@Tropic.spot_intro q7 q20 11 _ 32809 rfl rfl) (@Tropic.Step.cost_lb q7 q18) q97 (Tropic.Mag.twoMark q7 q45)) 8192)
                       have q109 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q99 _ q105) _ q108
                       have q110 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q7 q45)
                       have q111 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q20 12 _ 32809 rfl rfl) q110
                       have q114 := Tropic.Op.scaleMul q7 12 q16 q17 1 12 rfl (Tropic.Op.castRow q7 12)
                       have q115 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q20 5 q17 32809 rfl rfl) _ _ (Tropic.spot_intro q7 q20 14 q16 32809 rfl rfl) _ _ q114
                       have q116 := Tropic.Lin.ofZero _ _ false q17 _ (Tropic.Lin.rzNeg _ _ _ q115)
                       have q127 := Tropic.Lin.ofZero _ _ true q16 _ (@Tropic.Lin.rzNeg q7 q20 _ (@Tropic.Lin.radd q7 q20 _ _ (@Tropic.spot_intro q7 q20 23 _ 32809 rfl rfl) q16 _ (Tropic.spot_intro q7 q20 14 q16 32809 rfl rfl) q19 _
                         (Tropic.spot_intro q7 q20 13 q19 32809 rfl rfl) (@Tropic.Op.subRow q7 q19 q16)))
                       have q131 := fun (q129 : ¬Tropic.Good q7 true false (Tropic.Op.sub q7 q19 q16)) => Iff.mp (Tropic.Op.ltNot q7 q16 q19) (And.right (level_range (rowLevel r))) (@Iff.mpr _ _ (@Tropic.Op.leSub q7 q19 q16)
                         (@Tropic.Step.sign_cover q7 _ q129))
                       have q132 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (@Tropic.spot_intro q7 q20 23 _ 32809 rfl rfl) (Classical.byContradiction q131)
                       have q143 := Tropic.Lin.ofZero _ _ false (stride E) _ (@Tropic.Lin.rzNeg q7 q20 _ (@Tropic.Lin.radd q7 q20 _ _ (@Tropic.spot_intro q7 q20 24 _ 32809 rfl rfl) _ _ q100 _ _ q46 (@Tropic.Op.subRow q7 _ _)))
                       have q145 := Tropic.spot_intro q7 q20 24 (Tropic.Op.sub q7 (stride E) (W ^ 8)) 32809 rfl rfl
                       have q146 := @Iff.mp _ (Tropic.Good q7 false false (Tropic.Op.sub q7 (stride E) (W ^ 8))) (Tropic.Op.eqSub q7 (stride E) (W ^ 8)) (stride_eq E)
                       have q147 := Tropic.Lin.ofGood _ _ _ (stride E) _ _ _ q145 q146
                       have q157 := Tropic.checked q7 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32809 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32809 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32809 2)) (Tropic.Pack.spot (Nat.pow 32809 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32809 4)))) (Tropic.Pack.plus
                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32809 5)) (Tropic.Pack.spot (Nat.pow 32809 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32809 7)))) (Tropic.Pack.plus (Tropic.Pack.spot
                         (Nat.pow 32809 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32809 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 32809 8)) 1024)
                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32809 9)))) 8) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 32809 9)) 8) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32809 10))))) (Tropic.Pack.plus
                         (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32809 11))) 8192) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32809 11)) (Tropic.Pack.swap (Tropic.Pack.spot
                         (Nat.pow 32809 8)))) 8192)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32809 12))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32809 12)) (Tropic.Pack.swap
                         (Tropic.Pack.spot (Nat.pow 32809 13)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32809 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32809 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                         (Tropic.Pack.spot (Nat.pow 32809 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32809 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32809 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32809 5)))))
                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32809 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32809 14)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32809 10)) (Tropic.Pack.swap
                         (Tropic.Pack.spot (Nat.pow 32809 6))))))))) 32809 rfl rfl
                       have q159 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q20 0 q8 32809 rfl rfl)
                       have q160 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q45 _ q159) _ (@Tropic.Mag.plus q7 q20 q45 _ q111 _ (@Tropic.Mag.weak q7 q20 q45 q41 q19 _ (Tropic.spot_intro q7 q20 13 q19 32809 rfl rfl) _ _
                         (@Tropic.spot_intro q7 q20 12 _ 32809 rfl rfl) (@Tropic.Step.cost_lb q7 q19) (Tropic.Step.cmp_z _ _ _ _ q52) (Tropic.Mag.twoMark q7 q45)))
                       have q161 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q20 0 q8 32809 rfl rfl) _ _ (Tropic.spot_intro q7 q20 13 q19 32809 rfl rfl) q52 q10 _ q160 (@Tropic.checked q7 q20 _ 32809 rfl rfl)
                       have q163 := fun (q1 : ¬q3 ≤ q4) => have q27 := (fun (q25 : ¬Tropic.Good q7 true false (Tropic.Op.sub q7 q3 q4)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q7 q3 q4) (@Tropic.Step.sign_cover q7 _ q25)) :);
                         have q28 := (Tropic.Lin.ofGood _ _ _ q4 _ _ _ (@Tropic.spot_intro q7 q20 17 _ 32809 rfl rfl) (Classical.byContradiction q27) :); have q29 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q24)
                         (Tropic.Pack.spot (Nat.pow 32809 17)) q28 :); have q37 := (fun (q11 : ¬Tropic.Promo q7 true q4 q13) => have q30 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q20 4 q13 32809 rfl rfl) q11 :);
                         have q31 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32809 4))) q30 2 :); have q35 := (Tropic.Lin.plus _ _ _ _ _ q29 _ (Tropic.Lin.plus _ _ _ _ _ q31 _ q34) :);
                         (Tropic.Lin.finish q7 q20 true q4 true (Tropic.Pack.spot (Nat.pow 32809 1)) (@Tropic.spot_intro q7 _ 1 q4 32809 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                         (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 32809 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 32809 16)) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                         (Tropic.Pack.spot (Nat.pow 32809 17)) (Tropic.Pack.spot (Nat.pow 32809 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32809 15))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                         (Nat.pow 32809 18)) (Tropic.Pack.spot (Nat.pow 32809 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32809 16)))) 2))) (Tropic.Pack.spot (Nat.pow 32809 17))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                         (Tropic.Pack.spot (Nat.pow 32809 4))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32809 18))) 2))) q35 0 (@Tropic.checked q7 q20 _ 32809 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q7 _ q4)
                         (@And.left _ _ (@Q_large _))) :) :); have q38 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q37) :); have q42 := (Tropic.Step.cmp_link _ q41 _ _ q38 (Tropic.Step.cmp_z _ _ _ _ q40) :);
                         have q44 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q20 2 q12 32809 rfl rfl) _ _ q43 _ _ (Tropic.spot_intro q7 q20 4 q13 32809 rfl rfl) (@Eq.refl (Obj.El (fixed ℝ)) q13) q42 :);
                         have q64 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q20 q19 _ q44) _ (Tropic.Mag.plus _ _ _ _ q63 _ q62) :); have q67 := (Tropic.Mag.weak _ _ _ q41 _ _ (Tropic.spot_intro q7 q20 1 q4 32809 rfl rfl) _ _
                         (Tropic.spot_intro q7 q20 4 q13 32809 rfl rfl) q38 (Tropic.Step.cmp_z _ _ _ _ q40) (Tropic.Mag.twoMark q7 q19) :); have q71 := (fun (q68 : Tropic.Good q7 false false q12) => have q69 := (Tropic.Step.prod_left q7 q12
                         (primeLog E) q13 rfl q68 :); (Tropic.Step.cmp_link _ q41 _ _ q38 (Tropic.Step.cmp_z _ _ _ _ q40) q69 :) :); have q75 := (fun (q50 : Tropic.Cmp q7 q41 q12 (J ^ 8)) => have q72 := (Tropic.Mag.weak _ _ _ _ _ _
                         (Tropic.spot_intro q7 q20 2 q12 32809 rfl rfl) _ _ q49 q50 q71 (Tropic.Mag.twoMark q7 q19) :); have q73 := (Tropic.Mag.plus _ _ _ _ q66 _ (Tropic.Mag.plus _ _ _ _ q67 _ q72) :);
                         have q74 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q20 0 q8 32809 rfl rfl) _ _ (Tropic.spot_intro q7 q20 1 q4 32809 rfl rfl) q40 q10 _ (Tropic.Mag.plus _ _ _ _ q64 _ q73)
                         (@Tropic.checked q7 q20 _ 32809 rfl rfl) :); (Tropic.Mag.finish _ _ q74 :) :); have q76 := (Tropic.Lin.plus q7 q20 true q12 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                         (Nat.pow 32809 19)) (Tropic.Pack.spot (Nat.pow 32809 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32809 20))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32809 21)) (Tropic.Pack.spot
                         (Nat.pow 32809 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32809 2))))) (Tropic.Lin.ofZero _ _ true q12 _ q48) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32809 20)))
                         (Tropic.Lin.ofSmall _ _ true _ true _ _ q49 q75) :); have q86 := (fun (q80 : Tropic.Good q7 true true q12) => have q84 := (Tropic.Step.prod_sign q7 q12 (primeLog E) q13 rfl true false q80
                         (Classical.byContradiction q83) :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q37) q84 :) :); have q88 := (fun (q47 : ¬Tropic.Promo q7 false q12 (q17 * stride E)) =>
                         have q79 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 32809 7)) (@Tropic.Lin.ofNotPromo q7 q20 q12 _ _ _ (@Tropic.spot_intro q7 q20 7 _ 32809 rfl rfl) q47) (Tropic.Pack.swap (Tropic.Pack.spot
                         (Nat.pow 32809 21))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q77 q78) :); (Tropic.Lin.finish q7 q20 true q12 true (Tropic.Pack.spot (Nat.pow 32809 2)) (Tropic.spot_intro q7 q20 2 q12 32809 rfl rfl) (Tropic.Pack.plus
                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32809 19)) (Tropic.Pack.spot (Nat.pow 32809 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                         (Nat.pow 32809 20))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32809 21)) (Tropic.Pack.spot (Nat.pow 32809 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32809 2))))) (Tropic.Pack.swap
                         (Tropic.Pack.spot (Nat.pow 32809 20)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32809 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32809 21))))) (Tropic.Lin.plus _ _ _ _ _ q76 _ q79) 0
                         (@Tropic.checked q7 q20 _ 32809 rfl rfl) q86 :) :); have q89 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q88) :); have q90 := (Tropic.Mag.ofMul _ _ _ _
                         (Tropic.spot_intro q7 q20 5 q17 32809 rfl rfl) _ _ q46 _ _ (@Tropic.spot_intro q7 q20 7 _ 32809 rfl rfl) rfl (Tropic.Step.cmp_link _ q41 _ _ q89 q71) :); have q92 := (Tropic.Mag.plus _ _ _ _
                         (Tropic.Mag.ofUnit _ _ q45 _ q90) _ q91 :); have q93 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q45 _ q44) _ q92 :); have q112 := (Tropic.Mag.plus _ _ _ _ q111 _ (@Tropic.Mag.plus q7 q20 q45 _
                         (@Tropic.Mag.weak q7 q20 q45 q41 q19 _ (Tropic.spot_intro q7 q20 13 q19 32809 rfl rfl) _ _ (@Tropic.spot_intro q7 q20 12 _ 32809 rfl rfl) (@Tropic.Step.cost_lb q7 q19) (Tropic.Step.cmp_z _ _ _ _ q52)
                         (Tropic.Mag.twoMark q7 q45)) _ (@Tropic.Mag.weak q7 q20 q45 q41 q4 _ (Tropic.spot_intro q7 q20 1 q4 32809 rfl rfl) q13 _ (Tropic.spot_intro q7 q20 4 q13 32809 rfl rfl) q38 (Tropic.Step.cmp_z _ _ _ _ q40)
                         (Tropic.Mag.twoMark q7 q45))) :); have q121 := (fun (q119 : Tropic.Good q7 false false q17) => Tropic.Step.cmp_link _ q41 _ _ q89 q71 (@Tropic.Step.prod_left q7 q17 _ _ rfl q119) :); have q123 := (fun
                         (q113 : ¬Tropic.Cmp q7 q41 q17 q16) => have q117 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q20 14 q16 32809 rfl rfl) q113 :); have q118 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                         (Tropic.Pack.spot (Nat.pow 32809 14))) q117 12 :); (Tropic.Lin.finish q7 q20 false q17 true (Tropic.Pack.spot (Nat.pow 32809 5)) (Tropic.spot_intro q7 q20 5 q17 32809 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                         (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 32809 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 32809 14)) 12)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                         (Nat.pow 32809 14))) 12)) (Tropic.Lin.plus _ _ _ _ _ q116 _ q118) 0 (@Tropic.checked q7 q20 _ 32809 rfl rfl) q121 :) :); have q124 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q20 5 q17 32809 rfl rfl) _ _
                         (Tropic.spot_intro q7 q20 14 q16 32809 rfl rfl) (Classical.byContradiction q123) q121 (Tropic.Mag.twoMark q7 q45) :); have q125 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 q20 q45 q41 q12 _
                         (Tropic.spot_intro q7 q20 2 q12 32809 rfl rfl) _ _ (@Tropic.spot_intro q7 q20 7 _ 32809 rfl rfl) q89 q71 (Tropic.Mag.twoMark q7 q45)) _ q124 :); have q137 := (fun (q134 : Tropic.Good q7 true true q16) =>
                         have q135 := (Tropic.Step.sign_zero q7 q16 (And.left (level_range (rowLevel r))) q134 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q123) q121 q135 :) :); have q139 := (fun
                         (q126 : ¬Tropic.Cmp q7 q41 q16 q19) => have q128 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q20 13 q19 32809 rfl rfl) q126 :); have q133 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                         (Tropic.Pack.spot (Nat.pow 32809 13))) q128 (Tropic.Pack.spot (Nat.pow 32809 23)) q132 :); (Tropic.Lin.finish q7 q20 true q16 true (Tropic.Pack.spot (Nat.pow 32809 14))
                         (Tropic.spot_intro q7 q20 14 q16 32809 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32809 23)) (Tropic.Pack.spot (Nat.pow 32809 14))) (Tropic.Pack.swap
                         (Tropic.Pack.spot (Nat.pow 32809 13))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32809 13))) (Tropic.Pack.spot (Nat.pow 32809 23)))) (Tropic.Lin.plus _ _ _ _ _ q127 _ q133) 0
                         (@Tropic.checked q7 q20 _ 32809 rfl rfl) q137 :) :); have q140 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q123) q121 :); have q141 := (Tropic.Mag.weak _ _ _ _ _ _
                         (Tropic.spot_intro q7 q20 14 q16 32809 rfl rfl) _ _ (Tropic.spot_intro q7 q20 13 q19 32809 rfl rfl) (Classical.byContradiction q139) q140 (Tropic.Mag.twoMark q7 q45) :); have q151 := (fun
                         (q149 : Tropic.Good q7 false false (stride E)) => Tropic.Step.cmp_link _ q41 _ _ q89 q71 (@Tropic.Step.prod_right q7 q17 _ _ rfl q149) :); have q153 := (fun (q142 : ¬Tropic.Cmp q7 q41 (stride E) (W ^ 8)) =>
                         have q144 := (Tropic.Lin.ofSmall _ _ false _ false _ _ q100 q142 :); have q148 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 32809 10)) q144 (Tropic.Pack.spot (Nat.pow 32809 24)) q147 :);
                         (Tropic.Lin.finish q7 q20 false (stride E) false (Tropic.Pack.spot (Nat.pow 32809 6)) q46 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32809 24))
                         (Tropic.Pack.spot (Nat.pow 32809 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32809 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32809 10)) (Tropic.Pack.spot (Nat.pow 32809 24))))
                         (Tropic.Lin.plus _ _ _ _ _ q143 _ q148) 0 (@Tropic.checked q7 q20 _ 32809 rfl rfl) q151 :) :); have q154 := (Tropic.Mag.weak _ _ _ _ _ _ q46 _ _ q100 (Classical.byContradiction q153) q151
                         (Tropic.Mag.twoMark q7 q45) :); have q155 := (Tropic.Mag.plus _ _ _ _ q125 _ (Tropic.Mag.plus _ _ _ _ q141 _ q154) :); have q156 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q93 _ q109) _
                         (Tropic.Mag.plus _ _ _ _ q112 _ q155) :); have q158 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q20 0 q8 32809 rfl rfl) _ _ (Tropic.spot_intro q7 q20 1 q4 32809 rfl rfl) q40 q10 _ q156 q157 :);
                         (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q158 q161) :)
                       exact Classical.byContradiction q163)
  have upper : info (Letters E) ≤ hcard Row * Q 201 := by
    (suffices q0 : ∀ (capture : Rack) (capture_1 : EC.Job E) (capture_2 : ℝ), (∀ (r : Fin capture.levels × Bool × Fin capture.copies), Real.log (Nat.cast (Nat.card (EC.Grid (Rack.side capture capture_1 r.1)))) ≤ capture_2) → Real.log
       (Nat.cast (Nat.card (Rack.Letters capture capture_1))) ≤ Nat.cast (Nat.card (Fin capture.levels × Bool × Fin capture.copies)) * capture_2 from (by
        set_option backward.isDefEq.respectTransparency false in
        let q8 := fixed ℝ
        let q9 := Q 201
        let q14 := GermKit.U.standard Type
        let q19 := ProdObj (fixed Bool) Copy
        let q58 := hcard (Letters E)
        have q69 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast (hcard Row)) q9
        have q70 := @hnatCast._proof_1 ℝ Real.instNatCast (hcard Row)
        have q94 := fun (q1 : ShelfModel.Stage) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ (fixed Bool) _ (fun i => Bool) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Bool) :); have q92 := (fun
          (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q11 := (Transfer.Prog.rep_read _ _ _ _ _ levelCount._proof_1 _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ levelCount _ (fun i => (q2 i).levels) (@Transfer.Prog.models_empty q1) q11 :);
          have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q12 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ Level _ (fun i => Fin (q2 i).levels) (@Transfer.Prog.models_empty q1) q13 :);
          have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ Copy _ (fun i => Fin (q2 i).copies) q16 (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1)
          (@Transfer.Prog.rep_read q1 _ _ _ _ _ copyCount._proof_1 _ q10))) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q17 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q19 _ (fun i =>
          Bool × Fin (q2 i).copies) q15 q18 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q20 :); have q90 := (fun (q4 : ShelfModel.Sample → EC.Job E) (q5 : Rep q1 (job E) q4) => have q88 := (fun
          (q6 : ShelfModel.Sample → ℝ) (q7 : Rep q1 q9 q6) => have q54 := (fun (q22 : Obj.El Row) (q23 : Reidx q1) (q24 : (i : ShelfModel.Sample) → Fin (q2 (q23.run i)).levels × Bool × Fin (q2 (q23.run i)).copies)
          (q25 : Rep q23.stage q22 q24) => let q26 := (Letter E (rowLevel q22) :); let q27 := (hcard q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ levelCount _ (fun i => (q2 (q23.run i)).levels)
          (@Transfer.Prog.models_empty q23.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ levelCount._proof_1 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q23.stage) (@Rep.reidx q1 _ _ _ q2 q3 q23))) :);
          have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ Level _ (fun i => Fin (q2 (q23.run i)).levels) (@Transfer.Prog.models_empty q23.stage) q29 :);
          have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ (fixed Bool) _ (fun i => Bool) (@Transfer.Prog.models_empty q23.stage) (@Transfer.tr_std q23.stage Type Bool) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ copyCount _ (fun i => (q2 (q23.run i)).copies) (@Transfer.Prog.models_empty q23.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ copyCount._proof_1 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
          (@Transfer.Prog.models_empty q23.stage) (@Rep.reidx q1 _ _ _ q2 q3 q23))) :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ Copy _ (fun i =>
          Fin (q2 (q23.run i)).copies) q31 q33 :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q19 _ (fun i => Bool × Fin (q2
          (q23.run i)).copies) q30 q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 × ρ.2) (ProdObj Level q19) _ q22 _ q24 q36 q25 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 Level q19 q22) _ q37 :);
          have q39 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ (fun i => q2 (q23.run i)) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx q3 q23) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E)
          (fixed (EC.Job E)) _ (job E) _ (fun i => q4 (q23.run i)) q39 (Rep.reidx q5 q23) :); have q41 := (@Transfer.Prog.models_push q23.stage ((_ : (_ : PUnit.{1}) × Rack) × EC.Job E) (fun ρ => Fin ρ.1.2.levels) Level (Transfer.Prog.push
          ((_ : PUnit.{1}) × Rack) (fun ρ => EC.Job E) (fixed (EC.Job E)) (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty rack) (job E)) (rowLevel q22) (fun i => ⟨⟨PUnit.unit, q2 (q23.run i)⟩, q4 (q23.run i)⟩)
          (fun i => (q24 i).1) q40 q38 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (sideN._proof_1 E (rowLevel q22)) _ q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (sideN E (rowLevel q22)) _ (fun i =>
          Rack.side (q2 (q23.run i)) (q4 (q23.run i)) (q24 i).1) (@Transfer.Prog.models_empty q23.stage) q42 :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ => EC.Grid ρ.2) _ _ q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q14 _ q26 _ (fun i => EC.Grid (Rack.side (q2 (q23.run i)) (q4 (q23.run i)) (q24 i).1)) (@Transfer.Prog.models_empty q23.stage) q44 :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 q26) _ q45 :);
          have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q27 _ (fun i => Nat.card (EC.Grid (Rack.side (q2 (q23.run i)) (q4 (q23.run i)) (q24 i).1))) (@Transfer.Prog.models_empty q23.stage) q46 :);
          have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q27) _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ (hnatCast q27) _ (fun i => Nat.cast (Nat.card (EC.Grid (Rack.side (q2
          (q23.run i)) (q4 (q23.run i)) (q24 i).1)))) (@Transfer.Prog.models_empty q23.stage) q48 :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (hnatCast q27)) _ q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q8 _ (info q26) _ (fun i => Real.log (Nat.cast (Nat.card (EC.Grid (Rack.side (q2 (q23.run i)) (q4 (q23.run i)) (q24 i).1))))) (@Transfer.Prog.models_empty q23.stage) q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q8 _ q9 _ (fun i => q6 (q23.run i)) q51 (Rep.reidx q7 q23) :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q52 :) :); have q55 := (@Transfer.tr_all q1 Row (fun i => Fin (q2 i).levels × Bool × Fin (q2 i).copies)
          (fun r => info (Letter E (rowLevel r)) ≤ q9) (fun i r => Real.log (Nat.cast (Nat.card (EC.Grid (Rack.side (q2 i) (q4 i) r.1)))) ≤ q6 i) q21 q54 :); have q87 := (fun (q56 : Reidx q1) (q57 : ∀ (i : ShelfModel.Sample) (r : Fin (q2
          (q56.run i)).levels × Bool × Fin (q2 (q56.run i)).copies), Real.log (Nat.cast (Nat.card (EC.Grid (Rack.side (q2 (q56.run i)) (q4 (q56.run i)) r.1)))) ≤ q6 (q56.run i)) => have q59 := (Transfer.Prog.models_push _ (fun ρ => Rack)
          (fixed Rack) _ rack _ (fun i => q2 (q56.run i)) (@Transfer.Prog.models_empty q56.stage) (Rep.reidx q3 q56) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ (job E) _ (fun i => q4
          (q56.run i)) q59 (Rep.reidx q5 q56) :); have q61 := (Transfer.Prog.rep_readType _ (fun ρ => Rack.Letters ρ.1.2 ρ.2) _ _ q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ (Letters E) _ (fun i => Rack.Letters
          (q2 (q56.run i)) (q4 (q56.run i))) (@Transfer.Prog.models_empty q56.stage) q61 :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (Letters E)) _ q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ q58 _ (fun i => Nat.card (Rack.Letters (q2 (q56.run i)) (q4 (q56.run i)))) (@Transfer.Prog.models_empty q56.stage) q63 :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _
          (@hnatCast._proof_1 ℝ Real.instNatCast q58) _ q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ (hnatCast q58) _ (fun i => Nat.cast (Nat.card (Rack.Letters (q2 (q56.run i)) (q4 (q56.run i)))))
          (@Transfer.Prog.models_empty q56.stage) q65 :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (hnatCast q58)) _ q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ (info (Letters E)) _ (fun i =>
          Real.log (Nat.cast (Nat.card (Rack.Letters (q2 (q56.run i)) (q4 (q56.run i)))))) (@Transfer.Prog.models_empty q56.stage) q67 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ Level _ (fun i => Fin (q2
          (q56.run i)).levels) (@Transfer.Prog.models_empty q56.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q56.stage)
          (@Transfer.Prog.rep_read _ _ _ _ _ _ levelCount._proof_1 _ q59))) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ (fixed Bool) _ (fun i => Bool) (@Transfer.Prog.models_empty q56.stage)
          (@Transfer.tr_std q56.stage Type Bool) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ Copy _ (fun i => Fin (q2 (q56.run i)).copies) q72 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q56.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ copyCount._proof_1 _ q59))) :); have q74 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q73 :);
          have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q19 _ (fun i => Bool × Fin (q2 (q56.run i)).copies) q71 q74 :); have q76 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q75 :);
          have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ Row _ (fun i => Fin (q2 (q56.run i)).levels × Bool × Fin (q2 (q56.run i)).copies) (@Transfer.Prog.models_empty q56.stage) q76 :);
          have q78 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 Row) _ q77 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard Row) _ (fun i => Nat.card (Fin (q2 (q56.run i)).levels × Bool × Fin (q2
          (q56.run i)).copies)) (@Transfer.Prog.models_empty q56.stage) q78 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ (hnatCast (hcard Row)) _ (fun i => Nat.cast (Nat.card (Fin (q2 (q56.run i)).levels × Bool × Fin (q2
          (q56.run i)).copies))) (@Transfer.Prog.models_empty q56.stage) (Transfer.Prog.rep_read _ _ _ _ _ q70 _ q79) :); have q81 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ q9 _ (fun i => q6 (q56.run i)) q80 (Rep.reidx q7 q56) :);
          have q82 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q8 _ (hnatCast (hcard Row) * q9) _ (fun i => Nat.cast (Nat.card (Fin (q2 (q56.run i)).levels × Bool × Fin (q2 (q56.run i)).copies)) * q6 (q56.run i)) q68
          (Transfer.Prog.rep_read _ _ _ _ _ q69 _ q81) :); have q83 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q82 :); have q85 := (fun (q84 : ShelfModel.Sample) => q0 _ _ _ (q57 q84) :); (Transfer.doneBase q56.stage _
          (Transfer.finish _ _ q83 q85) :) :); (Transfer.dischargeProof _ _ _ l _ q55 q87 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q88 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type
          (EC.Job E)) q90 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q92 :)
        exact Transfer.doneClose _ _ q94); clear l; intro capture capture capture l)
    exact pi_bound_std l
  rw [row_card,hnatCast_mul,hnatCast_mul] at upper
  norm_num at upper
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Tropic.Step.one q5
   have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
   let q10 := Tropic.Step.two q5
   let q11 := hlog (hnatCast (hcard (Letters E)))
   have q13 := Q_gap (@Nat.le_of_ble_eq_true (Nat.succ 450) 451 rfl)
   let q14 := Q 450
   have q15 := @Iff.mp _ (¬Tropic.Cmp q5 q14 (Q 451) q6) (@Iff.refl _) q13
   let q16 : (Hy ℝ) := hnatCast levelCount
   let q17 : (Hy ℝ) := hnatCast copyCount
   let q18 := 2 * q17
   let q19 := q16 * q18
   let q20 := Q 201
   let q21 := q19 * q20
   let q22 := Q 200
   let q23 := Tropic.Op.sub q5 q11 q21
   let q24 : (Tropic.Basis q5) := { base := 27, env := Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Q 451) (Tropic.fork q5 2 (fun h => q11) fun h => q16)) (Tropic.fork q5 5 (Tropic.fork q5 4
                                      (fun h => q18) fun h => q19) (Tropic.fork q5 6 (fun h => q20) fun h => q21))) (Tropic.fork q5 11 (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q22) fun h => q22) (Tropic.fork q5 10
     (fun h => Tropic.Step.cost q5 q20) fun h => Tropic.Step.cost q5 q14)) (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h => q14) fun h => q23) (Tropic.fork q5 14 (fun h => Tropic.Op.sub q5 q16 q22) (Tropic.fork q5 15 (fun h => q17) fun h =>
     Tropic.Op.sub q5 q17 q14)))) }
   let q25 := Tropic.Mag.join q5 (Tropic.Mag.join q5 q14 q22) q20
   have q30 := @Iff.mp (info (Letters E) ≤ q21) (Tropic.Good q5 true true q23) (Tropic.Op.leSub q5 q11 q21) upper
   have q31 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q5 q24 13 q23 27 rfl rfl) q30
   have q47 := Tropic.Mag.leftMark q5 q25 (Tropic.Mag.join q5 q14 q22) q20 (Tropic.Mag.rootMark q5 q25)
   have q48 := Tropic.spot_intro q5 q24 8 (Tropic.Step.cost q5 q22) 27 rfl rfl
   have q49 := Tropic.Mag.marked _ _ _ _ _ q48 (Tropic.Mag.rightMark _ _ _ _ q47)
   let q51 := Tropic.Step.zero q5
   have q53 := fun (q50 : Tropic.Good q5 false false q22) => @Iff.mp (0 < q22) (¬Tropic.Good q5 true true q22) (Tropic.Op.ltNot q5 q51 q22) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q22 true q50)
   have q54 := Tropic.Mag.weak _ _ _ q10 _ _ (Tropic.spot_intro q5 q24 9 q22 27 rfl rfl) _ _ q48 (Tropic.Step.cost_lb q5 q22) q53 (Tropic.Mag.twoMark q5 q25)
   have q56 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q24 10 _ 27 rfl rfl) (@Tropic.Mag.rightMark q5 q25 _ q20 (Tropic.Mag.rootMark q5 q25))
   have q57 := Q_gap (@Nat.le_of_ble_eq_true (Nat.succ 200) 201 rfl)
   have q58 := @Iff.mp _ (¬Tropic.Cmp q5 q22 q20 q6) (@Iff.refl _) q57
   have q59 := Tropic.Mag.weak _ _ _ q10 _ _ (Tropic.spot_intro q5 q24 6 q20 27 rfl rfl) _ _ (@Tropic.spot_intro q5 q24 10 _ 27 rfl rfl) (Tropic.Step.cost_lb q5 q20) (Tropic.Step.cmp_z _ _ _ _ q58) (Tropic.Mag.twoMark q5 q25)
   have q60 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q24 11 _ 27 rfl rfl) (Tropic.Mag.leftMark _ _ _ _ q47)
   have q61 := Tropic.Mag.plus _ _ _ _ q56 _ (Tropic.Mag.plus _ _ _ _ q59 _ q60)
   have q62 := Q_gap (@Nat.le_of_ble_eq_true (Nat.succ 201) 450 rfl)
   have q63 := @Iff.mp _ (¬Tropic.Cmp q5 q20 q14 q6) (@Iff.refl _) q62
   have q64 := Tropic.Mag.weak _ _ _ q10 _ _ (Tropic.spot_intro q5 q24 12 q14 27 rfl rfl) _ _ (@Tropic.spot_intro q5 q24 11 _ 27 rfl rfl) (Tropic.Step.cost_lb q5 q14) (Tropic.Step.cmp_z _ _ _ _ q63) (Tropic.Mag.twoMark q5 q25)
   have q68 := Tropic.spot_intro q5 q24 14 (Tropic.Op.sub q5 q16 q22) 27 rfl rfl
   have q69 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q16 q22) levelCount_cast)
   have q83 := Tropic.Op.scaleMul q5 2 q17 q18 1 2 rfl (Tropic.Op.castRow q5 2)
   have q84 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q24 4 q18 27 rfl rfl) _ _ (Tropic.spot_intro q5 q24 15 q17 27 rfl rfl) _ _ q83
   have q85 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q84) _ (@Tropic.Lin.rzTimes q5 q24 _ (@Tropic.Lin.radd q5 q24 _ _ (@Tropic.spot_intro q5 q24 16 _ 27 rfl rfl) q14 _ (Tropic.spot_intro q5 q24 12 q14 27 rfl rfl) q17 _
     (Tropic.spot_intro q5 q24 15 q17 27 rfl rfl) (@Tropic.Op.subRow q5 q17 q14)) 2)
   have q88 := Tropic.spot_intro q5 q24 16 (Tropic.Op.sub q5 q17 q14) 27 rfl rfl
   have q89 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q17 q14) copyCount_cast)
   have q90 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 16))) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q88 q89) 2
   have q96 := fun (q94 : ¬Tropic.Good q5 true false q20) => @Iff.mp (0 < q20) (¬Tropic.Good q5 true true q20) (Tropic.Op.ltNot q5 q51 q20) (@And.left _ _ (@Q_large _)) (Tropic.Step.sign_cover _ _ q94)
   have q108 := Tropic.checked q5 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 27 0)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot
     (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 4))))))))) 27 rfl rfl
   have q110 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q24 0 q6 27 rfl rfl) _ _ (Tropic.spot_intro q5 q24 6 q20 27 rfl rfl) q58 q8 _ (@Tropic.Mag.plus q5 q24 q25 _ (@Tropic.Mag.ofUnit q5 q24 q25 _ (@Tropic.Mag.ofOne q5 q24 _
     (Tropic.spot_intro q5 q24 0 q6 27 rfl rfl))) _ (@Tropic.Mag.plus q5 q24 q25 _ q56 _ q59)) (@Tropic.checked q5 q24 _ 27 rfl rfl)
   have q111 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q24 0 q6 27 rfl rfl) _ _ (Tropic.spot_intro q5 q24 12 q14 27 rfl rfl) q63 q8 _ (@Tropic.Mag.plus q5 q24 q25 _ (@Tropic.Mag.ofUnit q5 q24 q25 _ (@Tropic.Mag.ofOne q5 q24 _
     (Tropic.spot_intro q5 q24 0 q6 27 rfl rfl))) _ (@Tropic.Mag.plus q5 q24 q25 _ q60 _ q64)) (@Tropic.checked q5 q24 _ 27 rfl rfl)
   have q113 := fun (q1 : ¬Much 2 (info (Letters E)) (Q 451)) => have q12 := (fun (q9 : ¬Tropic.Cmp q5 q10 (Q 451) q11) => q1 (@Iff.mpr _ _ (@Iff.refl _) q9) :); have q26 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q24 1
     (Q 451) 27 rfl rfl) _ _ (Tropic.spot_intro q5 q24 2 q11 27 rfl rfl) (Classical.byContradiction q12) (Tropic.Step.cmp_z _ _ _ _ q15) (Tropic.Mag.twoMark q5 q25) :); have q37 := (fun (q34 : Tropic.Good q5 true true q11) =>
     have q35 := (Tropic.Step.sign_zero q5 q11 (info_nonneg (Letters E)) q34 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q12) (Tropic.Step.cmp_z _ _ _ _ q15) q35 :) :); have q39 := (fun
     (q28 : ¬Tropic.Promo q5 true q11 q21) => have q29 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q24 7 q21 27 rfl rfl) q28 :); have q32 := (Tropic.Lin.plus q5 q24 true q11 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 7))) q29 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13))) q31 :); have q33 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q24 _ q11 _ (@Tropic.Lin.radd q5 q24 q23 _
     (@Tropic.spot_intro q5 q24 13 q23 27 rfl rfl) q21 _ (@Tropic.spot_intro q5 q24 7 q21 27 rfl rfl) q11 _ (Tropic.spot_intro q5 q24 2 q11 27 rfl rfl) (@Tropic.Op.subRow q5 q11 q21))) _ q32 :); (Tropic.Lin.finish q5 q24 true q11 true
     (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.spot_intro q5 q24 2 q11 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13))))) q33 0 (@Tropic.checked q5 q24 _ 27 rfl rfl) q37 :) :);
     have q40 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q39) :); have q41 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q12) (Tropic.Step.cmp_z _ _ _ _ q15) :); have q43 := (fun
     (q27 : Tropic.Good q5 false false q19) => Tropic.Step.cmp_link _ q10 _ _ q40 q41 (Tropic.Step.prod_left q5 q19 q20 q21 rfl q27) :); have q44 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q5 q24 3 q16 27 rfl rfl) _ _
     (Tropic.spot_intro q5 q24 4 q18 27 rfl rfl) _ _ (Tropic.spot_intro q5 q24 5 q19 27 rfl rfl) rfl q43 :); have q45 := (Tropic.Mag.plus _ _ _ _ q26 _ (Tropic.Mag.ofUnit _ _ q25 _ q44) :); have q46 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q6 27 rfl rfl))) _ q45 :); have q55 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q24 q25 _ (@Tropic.Mag.ofMul q5 q24 q19 _
     (Tropic.spot_intro q5 q24 5 q19 27 rfl rfl) q20 _ (@Tropic.spot_intro q5 q24 6 q20 27 rfl rfl) q21 _ (Tropic.spot_intro q5 q24 7 q21 27 rfl rfl) rfl (@Tropic.Step.cmp_link q5 q10 q11 q21 q40 q41))) _
     (Tropic.Mag.plus _ _ _ _ q49 _ q54) :); have q65 := (Tropic.Mag.weak _ _ _ q10 _ _ (Tropic.spot_intro q5 q24 2 q11 27 rfl rfl) _ _ (Tropic.spot_intro q5 q24 7 q21 27 rfl rfl) q40 q41 (Tropic.Mag.twoMark q5 q25) :); have q75 := (fun
     (q72 : Tropic.Good q5 true true q16) => have q73 := (Tropic.Step.sign_zero q5 q16 (trop_hnatCast levelCount) q72 :); have q74 := (Tropic.Step.prod_left q5 q19 q20 q21 rfl (Tropic.Step.prod_left q5 q16 q18 q19 rfl q73) :);
     (Tropic.Step.cmp_link _ q10 _ _ q40 q41 q74 :) :); have q77 := (fun (q66 : ¬Tropic.Cmp q5 q10 q16 q22) => have q67 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q24 9 q22 27 rfl rfl) q66 :);
     have q70 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))) q67 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 14))) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q68 q69) :); have q71 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero q5 q24 _ q16 _ (@Tropic.Lin.radd q5 q24 _ _ (@Tropic.spot_intro q5 q24 14 _ 27 rfl rfl) q22 _ (Tropic.spot_intro q5 q24 9 q22 27 rfl rfl) q16 _ (Tropic.spot_intro q5 q24 3 q16 27 rfl rfl)
     (@Tropic.Op.subRow q5 q16 q22))) _ q70 :); (Tropic.Lin.finish q5 q24 true q16 true (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.spot_intro q5 q24 3 q16 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 27 14)) (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 14))))) q71 0 (@Tropic.checked q5 q24 _ 27 rfl rfl) q75 :) :); have q80 := (fun (q78 : Tropic.Good q5 false false q16) => have q79 := (Tropic.Step.prod_left q5 q19 q20 q21 rfl
     (Tropic.Step.prod_left q5 q16 q18 q19 rfl q78) :); (Tropic.Step.cmp_link _ q10 _ _ q40 q41 q79 :) :); have q81 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q24 3 q16 27 rfl rfl) _ _ (Tropic.spot_intro q5 q24 9 q22 27 rfl rfl)
     (Classical.byContradiction q77) q80 (Tropic.Mag.twoMark q5 q25) :); have q99 := (fun (q92 : Tropic.Good q5 true true q18) => have q93 := (Tropic.Step.prod_sign q5 q16 q18 q19 rfl false true (trop_hnatCast levelCount) q92 :);
     have q97 := (Tropic.Step.prod_sign q5 q19 q20 q21 rfl true false q93 (Classical.byContradiction q96) :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q39) q97 :) :); have q101 := (fun (q82 : ¬Tropic.Cmp q5 q10 q18 q14) =>
     have q86 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q24 12 q14 27 rfl rfl) q82 :); have q87 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))) q86 2 :);
     have q91 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q18 _ q85) _ (Tropic.Lin.plus _ _ _ _ _ q87 _ q90) :); (Tropic.Lin.finish q5 q24 true q18 true (Tropic.Pack.spot (Nat.pow 27 4))
     (Tropic.spot_intro q5 q24 4 q18 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 27 15)) 2)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 16)) (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15)))) 2)) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 16))) 2))) q91 0 (@Tropic.checked q5 q24 _ 27 rfl rfl) q99 :) :); have q104 := (fun
     (q102 : Tropic.Good q5 false false q18) => have q103 := (Tropic.Step.prod_left q5 q19 q20 q21 rfl (Tropic.Step.prod_right q5 q16 q18 q19 rfl q102) :); (Tropic.Step.cmp_link _ q10 _ _ q40 q41 q103 :) :);
     have q105 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q24 4 q18 27 rfl rfl) _ _ (Tropic.spot_intro q5 q24 12 q14 27 rfl rfl) (Classical.byContradiction q101) q104 (Tropic.Mag.twoMark q5 q25) :);
     have q106 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q64 _ q65) _ (Tropic.Mag.plus _ _ _ _ q81 _ q105) :); have q107 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q46 _ q55) _ (Tropic.Mag.plus _ _ _ _ q61 _ q106) :);
     have q109 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q24 0 q6 27 rfl rfl) _ _ (Tropic.spot_intro q5 q24 1 (Q 451) 27 rfl rfl) q15 q8 _ q107 q108 :); have q112 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q109 q110) q111 :); (Tropic.Mag.finish _ _ q112 :)
   exact Classical.byContradiction q113)

theorem info_bits_bound : info (Bits E) ≺ Q 500 ^ 8 := by
  have n : (hcard Bit : ℝˢ) = slotCount * maskCount * batchCount * 2 := by
    (suffices q0 : ∀ (capture : Rack), Nat.cast (Nat.card (Fin (Rack.slots capture) × Fin capture.breadth × Fin capture.batch × Bool)) = HMul.hMul (α := ℝ) (Nat.cast (Rack.slots capture))
       (Nat.cast capture.breadth) * Nat.cast capture.batch * Nat.cast (nat_lit 2) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q4 := @hnatCast._proof_1 ℝ Real.instNatCast (hcard Bit)
        let q21 : (Hy ℝ) := hnatCast slotCount * hnatCast maskCount
        let q22 := q21 * hnatCast batchCount
        have q23 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        have q24 := @instMulHy._proof_1 ℝ Real.instMul q21 (hnatCast batchCount)
        have q25 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast slotCount) (hnatCast maskCount)
        have q43 := fun (q1 : ShelfModel.Stage) => have q41 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _ slotCount._proof_1 _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ slotCount _ (fun i => Rack.slots (q2 i))
          (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ BitSlot _ (fun i => Fin (Rack.slots
          (q2 i))) (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Mask _ (fun i => Fin (q2 i).breadth) (@Transfer.Prog.models_empty q1)
          (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_read q1 _ _ _ _ _ maskCount._proof_1 _ q5))) :);
          have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Batch _ (fun i => Fin (q2 i).batch) (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
          (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_read q1 _ _ _ _ _ batchCount._proof_1 _ q5))) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Bool) _
          (fun i => Bool) q11 (@Transfer.tr_std q1 Type Bool) :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
          (ProdObj Batch (fixed Bool)) _ (fun i => Fin (q2 i).batch × Bool) q10 q13 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ (ProdObj Mask (ProdObj Batch (fixed Bool))) _ (fun i => Fin (q2 i).breadth × Fin (q2 i).batch × Bool) q9 q15 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q16 :);
          have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bit _ (fun i => Fin (Rack.slots (q2 i)) × Fin (q2 i).breadth × Fin (q2 i).batch × Bool) (@Transfer.Prog.models_empty q1) q17 :);
          have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 Bit) _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard Bit) _ (fun i => Nat.card (Fin (Rack.slots (q2 i)) × Fin (q2 i).breadth × Fin
          (q2 i).batch × Bool)) (@Transfer.Prog.models_empty q1) q19 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast slotCount) _ q7 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
          (fixed ℝ) _ (hnatCast slotCount) _ (fun i => Nat.cast (Rack.slots (q2 i))) (@Transfer.Prog.models_empty q1) q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ maskCount _ (fun i => (q2 i).breadth)
          (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_read q1 _ _ _ _ _ maskCount._proof_1 _ q5) :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast maskCount) _ q28 :);
          have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast maskCount) _ (fun i => Nat.cast (q2 i).breadth) q27 q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q21 _ (fun i => Nat.cast
          (Rack.slots (q2 i)) * Nat.cast (q2 i).breadth) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q25 _ q30) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ batchCount _ (fun i =>
          (q2 i).batch) (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_read q1 _ _ _ _ _ batchCount._proof_1 _ q5) :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast batchCount) _ q32 :);
          have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast batchCount) _ (fun i => Nat.cast (q2 i).batch) q31 q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q22 _ (fun i => Nat.cast
          (Rack.slots (q2 i)) * Nat.cast (q2 i).breadth * Nat.cast (q2 i).batch) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q24 _ q34) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 2 _
          (fun i => Nat.cast 2) q35 (@Transfer.tr_std q1 ℝ (Nat.cast 2)) :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q22 2) _ q36 :); have q38 := (Transfer.tr_eq _ _ (hnatCast (hcard Bit)) _ _ _
          (Transfer.Prog.rep_read _ _ _ _ _ q4 _ q20) q37 :); have q40 := (Transfer.finish _ _ q38 (fun (q39 : ShelfModel.Sample) => q0 (q2 q39)) :); (Transfer.doneBase q1 _ q40 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q41 :)
        exact Transfer.doneClose _ _ q43); intro capture)
    simp [mul_assoc]
  rw [info_bits,n]
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 : (Hy ℝ) := hnatCast slotCount
   let q4 : (Hy ℝ) := hnatCast maskCount
   let q5 := q3 * q4
   let q6 : (Hy ℝ) := hnatCast batchCount
   let q7 := q5 * q6
   let q8 := q7 * 2
   let q9 := primeLog E
   let q10 := q8 * q9
   let q11 := Q 500
   let q12 := q11 ^ 8
   have q14 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q15 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q14 }
   let q17 := Tropic.Step.two q15
   have q20 := Q_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 500 rfl)
   let q21 := Q 0
   let q22 := Tropic.Step.one q15
   have q23 := @Iff.mp _ (¬Tropic.Cmp q15 q21 q11 q22) (@Iff.refl _) q20
   have q25 := fun (q19 : Tropic.Good q15 false false q12) => have q24 := (@Iff.mp (Tropic.Good q15 false false q12) (Tropic.Good q15 false false q11) (Tropic.Step.pow_zero_link q15 q11 q12 7 rfl) q19 :);
     (Tropic.Step.cmp_z _ _ _ _ q23 q24 :)
   let q29 := q11 ^ 5
   let q30 : (Hy ℝ) := hnatCast (hcard Bit)
   let q31 := Tropic.Op.sub q15 q30 q8
   let q32 : (Tropic.Basis q15) := { base := 4141, env := Tropic.fork q15 10 (Tropic.fork q15 4 (Tropic.fork q15 1 (Tropic.fork q15 0 (fun h => q22) fun h => q11) (Tropic.fork q15 2 (fun h => q12) (Tropic.fork q15 3 (fun h => q3) fun h =>
                                       q4))) (Tropic.fork q15 7 (Tropic.fork q15 5 (fun h => q5) (Tropic.fork q15 6 (fun h => q6) fun h => q7)) (Tropic.fork q15 8 (fun h => q8) (Tropic.fork q15 9 (fun h => q9) fun h => q10))))
                                       (Tropic.fork q15 16 (Tropic.fork q15 13 (Tropic.fork q15 11 (fun h => q21) (Tropic.fork q15 12 (fun h => U ^ 1024) fun h => q29)) (Tropic.fork q15 14 (fun h => Tropic.Step.cost q15 q21)
     (Tropic.fork q15 15 (fun h => q30) fun h => q31))) (Tropic.fork q15 19 (Tropic.fork q15 17 (fun h => 2) (Tropic.fork q15 18 (fun h => 2 * W) fun h => 2 * W + 2)) (Tropic.fork q15 20 (fun h => Tropic.Op.sub q15 q3 (2 * W + 2))
     (Tropic.fork q15 21 (fun h => Tropic.Op.sub q15 q4 q29) fun h => Tropic.Op.sub q15 q6 q11)))) }
   have q33 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q15 q32 1 q11 4141 rfl rfl) _ _ (Tropic.spot_intro q15 q32 2 q12 4141 rfl rfl) _ (@Eq.refl (Obj.El (fixed ℝ)) q12) (Tropic.Step.cmp_z _ _ _ _ q23)
   have q34 := Tropic.Mag.ofUnit _ _ q21 _ (Tropic.Mag.negUnit _ _ _ q33)
   have q35 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q15 _ q21 _ (@Tropic.Mag.ofOne q15 _ _ (@Tropic.spot_intro q15 _ 0 q22 4141 rfl rfl))) _ q34
   have q38 := Tropic.Op.scaleMul _ _ _ _ _ _ (Tropic.Op.flipMul q15 q7 2 q8 rfl) (Tropic.Op.castRow q15 2)
   have q39 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q15 q32 8 q8 4141 rfl rfl) _ _ (Tropic.spot_intro q15 q32 7 q7 4141 rfl rfl) _ _ q38
   have q40 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q15 q32 16 q31 4141 rfl rfl) _ _ (Tropic.spot_intro q15 q32 8 q8 4141 rfl rfl) _ _ (Tropic.spot_intro q15 q32 15 q30 4141 rfl rfl) (Tropic.Op.subRow q15 q30 q8)
   have q41 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q39) _ q40
   have q44 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q15 q30 q8) n)
   have q45 := Tropic.Lin.ofGood q15 q32 true q30 true q31 (Tropic.Pack.spot (Nat.pow 4141 16)) (Tropic.spot_intro q15 q32 16 q31 4141 rfl rfl) q44
   have q51 := @Iff.mp _ (Tropic.Good q15 false false q31) (Tropic.Op.eqSub q15 q30 q8) n
   have q52 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q15 q32 16 q31 4141 rfl rfl) q51
   have q76 := Tropic.spot_intro q15 q32 12 (U ^ 1024) 4141 rfl rfl
   have q79 := fun (q77 : Tropic.Good q15 false false q21) => @Iff.mp (0 < q21) (¬Tropic.Good q15 true true q21) (Tropic.Op.ltNot q15 (Tropic.Step.zero q15) q21) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q15 q21 true q77)
   have q80 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q15 q32 11 q21 4141 rfl rfl) _ _ q76 _ rfl q79
   have q81 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q15 q32 1 q11 4141 rfl rfl) _ _ (Tropic.spot_intro q15 q32 13 q29 4141 rfl rfl) _ rfl (Tropic.Step.cmp_z _ _ _ _ q23)
   have q82 := Tropic.Mag.ofUnit _ _ q21 _ q80
   have q83 := Tropic.Mag.ofUnit _ _ q21 _ q81
   have q86 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q15 q32 14 _ 4141 rfl rfl) (Tropic.Mag.rootMark q15 q21)
   have q91 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q15 q32 _ (@Tropic.Lin.rscale q15 q32 _ _ (@Tropic.spot_intro q15 q32 17 _ 4141 rfl rfl) q22 _ (Tropic.spot_intro q15 q32 0 q22 4141 rfl rfl) 1 2 (Tropic.Op.castRow q15 2))) _
     (@Tropic.Lin.rzNeg q15 q32 _ (@Tropic.Lin.rscale q15 q32 _ _ (@Tropic.spot_intro q15 q32 18 _ 4141 rfl rfl) _ _ q76 1 2 (@Tropic.Op.scaleMul q15 _ _ _ 1 2 rfl (Tropic.Op.castRow q15 2))))
   have q92 := Tropic.Lin.rzPlus _ _ _ q91 _ (@Tropic.Lin.rzPlus q15 q32 _ (@Tropic.Lin.radd q15 q32 _ _ (@Tropic.spot_intro q15 q32 18 _ 4141 rfl rfl) _ _ (@Tropic.spot_intro q15 q32 17 _ 4141 rfl rfl) _ _
     (@Tropic.spot_intro q15 q32 19 _ 4141 rfl rfl) rfl) _ (@Tropic.Lin.radd q15 q32 _ _ (@Tropic.spot_intro q15 q32 20 _ 4141 rfl rfl) _ _ (@Tropic.spot_intro q15 q32 19 _ 4141 rfl rfl) q3 _ (Tropic.spot_intro q15 q32 3 q3 4141 rfl rfl)
     (@Tropic.Op.subRow q15 q3 _)))
   have q104 := Tropic.spot_intro q15 q32 21 (Tropic.Op.sub q15 q4 q29) 4141 rfl rfl
   have q105 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q15 q4 q29) maskCount_cast)
   have q122 := Tropic.spot_intro q15 q32 22 (Tropic.Op.sub q15 q6 q11) 4141 rfl rfl
   have q123 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q15 q6 q11) batchCount_cast)
   have q144 := Tropic.spot_intro q15 q32 20 (Tropic.Op.sub q15 q3 (2 * W + 2)) 4141 rfl rfl
   have q145 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q15 q3 _) slotCount_cast)
   have q159 := Tropic.checked q15 q32 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4141 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4141 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 4141 0)) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4141 1)) 8) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4141 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4141 3)) (Tropic.Pack.spot (Nat.pow 4141 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4141 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4141 5))
     (Tropic.Pack.spot (Nat.pow 4141 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4141 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4141 8)) (Tropic.Pack.spot
     (Nat.pow 4141 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4141 10)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4141 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4141 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4141 11)) 1024) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4141 12)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4141 1)) 5) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 4141 13))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4141 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4141 9)))) (Tropic.Pack.times (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 4141 14))) 1024)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4141 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4141 11)))) 1024) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 4141 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4141 0)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4141 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4141 8))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4141 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4141 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4141 12)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 4141 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4141 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4141 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4141 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 4141 6)))))))))) 4141 rfl rfl
   have q161 := fun (q1 : ¬Much 2 q10 q12) => have q18 := (fun (q16 : ¬Tropic.Cmp q15 q17 q12 q10) => q1 (@Iff.mpr _ _ (@Iff.refl _) q16) :); have q27 := (fun (q13 : Tropic.Good q15 false false q9) => Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q18) q25 (Tropic.Step.prod_right q15 q8 q9 q10 rfl q13) :); have q28 := (Tropic.Step.cmp_link q15 q17 q9 q22 (And.right (primeLog_size E)) q27 :); have q57 := (fun (q55 : Tropic.Good q15 false false q8) =>
     Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q18) q25 (Tropic.Step.prod_left q15 q8 q9 q10 rfl q55) :); have q59 := (fun (q49 : ¬Tropic.Cmp q15 q17 q8 q30) => have q50 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q15 q32 15 q30 4141 rfl rfl) q49 :); have q53 := (Tropic.Lin.plus q15 q32 false q8 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4141 15))) q50 (Tropic.Pack.spot (Nat.pow 4141 16)) q52 :);
     have q54 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q15 q32 _ q8 _ (@Tropic.Lin.rzNeg q15 q32 _ q40)) _ q53 :); (Tropic.Lin.finish q15 q32 false q8 true (Tropic.Pack.spot (Nat.pow 4141 8))
     (Tropic.spot_intro q15 q32 8 q8 4141 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4141 16)) (Tropic.Pack.spot (Nat.pow 4141 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 4141 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4141 15))) (Tropic.Pack.spot (Nat.pow 4141 16)))) q54 0 (@Tropic.checked q15 q32 _ 4141 rfl rfl) q57 :) :); have q62 := (fun
     (q48 : Tropic.Good q15 true true q30) => have q60 := (Tropic.Step.sign_zero q15 q30 (trop_hnatCast (hcard Bit)) q48 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q59) q57 q60 :) :); have q64 := (fun
     (q37 : ¬Tropic.Cmp q15 q17 q30 q7) => have q42 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q15 q32 7 q7 4141 rfl rfl) q37 :); have q43 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 4141 7))) q42 2 :); have q46 := (Tropic.Lin.plus _ _ _ _ _ q43 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4141 16))) q45 :); have q47 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q30 _ q41) _ q46 :);
     (Tropic.Lin.finish q15 q32 true q30 true (Tropic.Pack.spot (Nat.pow 4141 15)) (Tropic.spot_intro q15 q32 15 q30 4141 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 4141 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4141 7)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4141 16)) (Tropic.Pack.spot (Nat.pow 4141 8))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 4141 15))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4141 7))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4141 16))))) q47 0
     (@Tropic.checked q15 q32 _ 4141 rfl rfl) q62 :) :); have q65 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q59) q57 :); have q67 := (fun (q36 : Tropic.Good q15 false false q5) => Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q64) q65 (Tropic.Step.prod_left q15 q5 q6 q7 rfl q36) :); have q68 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q15 q32 3 q3 4141 rfl rfl) _ _ (Tropic.spot_intro q15 q32 4 q4 4141 rfl rfl) _ _
     (Tropic.spot_intro q15 q32 5 q5 4141 rfl rfl) rfl q67 :); have q69 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q64) q65 :); have q70 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q15 q32 5 q5 4141 rfl rfl) _ _
     (Tropic.spot_intro q15 q32 6 q6 4141 rfl rfl) _ _ (Tropic.spot_intro q15 q32 7 q7 4141 rfl rfl) rfl q69 :); have q71 := (Tropic.Mag.ofUnit _ _ q21 _ q68 :); have q72 := (Tropic.Mag.ofUnit _ _ q21 _ q70 :);
     have q73 := (Tropic.Mag.plus _ _ _ _ q35 _ (Tropic.Mag.plus _ _ _ _ q71 _ q72) :); have q74 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q15 q32 2 q12 4141 rfl rfl) _ _ (Tropic.spot_intro q15 q32 10 q10 4141 rfl rfl)
     (Classical.byContradiction q18) q25 (Tropic.Mag.twoMark q15 q21) :); have q75 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q15 q32 q21 _ (@Tropic.Mag.ofMul q15 q32 q8 _ (Tropic.spot_intro q15 q32 8 q8 4141 rfl rfl) q9 _
     (@Tropic.spot_intro q15 q32 9 q9 4141 rfl rfl) q10 _ (@Tropic.spot_intro q15 q32 10 q10 4141 rfl rfl) rfl (@Tropic.Step.cmp_link q15 q17 q12 q10 (Classical.byContradiction q18) q25))) _ q74 :);
     have q84 := (Tropic.Mag.plus _ _ _ _ q75 _ (Tropic.Mag.plus _ _ _ _ q82 _ q83) :); have q85 := (Tropic.Mag.weak _ _ _ q17 _ _ (Tropic.spot_intro q15 q32 9 q9 4141 rfl rfl) _ _ (Tropic.spot_intro q15 q32 0 q22 4141 rfl rfl) (And.right
     (primeLog_size E)) q27 (Tropic.Mag.twoMark q15 q21) :); have q87 := (Tropic.Mag.plus _ _ _ _ q85 _ (Tropic.Mag.times _ _ _ _ q86 1024) :); have q88 := (Tropic.Mag.strong _ _ q21 _ _ _ (Tropic.spot_intro q15 q32 0 q22 4141 rfl rfl) _ _
     (Tropic.spot_intro q15 q32 1 q11 4141 rfl rfl) q23 q28 :); have q89 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q15 q32 q21 _ (@Tropic.Mag.weak q15 q32 q21 q17 q21 _ (Tropic.spot_intro q15 q32 11 q21 4141 rfl rfl) _ _
     (@Tropic.spot_intro q15 q32 14 _ 4141 rfl rfl) (@Tropic.Step.cost_lb q15 q21) q79 (Tropic.Mag.twoMark q15 q21)) 1024) _ q88 :); have q94 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q15 q32 q21 _ (@Tropic.Mag.ofMul q15 q32 q8 _
     (Tropic.spot_intro q15 q32 8 q8 4141 rfl rfl) q9 _ (Tropic.spot_intro q15 q32 9 q9 4141 rfl rfl) q10 _ (Tropic.spot_intro q15 q32 10 q10 4141 rfl rfl) rfl (@Tropic.Step.cmp_link q15 q17 q12 q10 (Classical.byContradiction q18) q25))) _
     (@Tropic.Mag.plus q15 q32 q21 _ q74 _ q83) :); have q95 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q15 q32 q21 _ q34 _ (Tropic.Mag.plus _ _ _ _ q71 _ q72)) _ q94 :); have q96 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q15 q32 15 q30 4141 rfl rfl) _ _ (Tropic.spot_intro q15 q32 7 q7 4141 rfl rfl) (Classical.byContradiction q64) q65 (Tropic.Mag.twoMark q15 q21) :); have q100 := (fun (q97 : Tropic.Good q15 false false q3) =>
     have q98 := (Tropic.Step.prod_left q15 q5 q6 q7 rfl (Tropic.Step.prod_left q15 q3 q4 q5 rfl q97) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q64) q65 q98 :) :); have q112 := (fun
     (q108 : Tropic.Good q15 true true q4) => have q109 := (Tropic.Step.sign_zero q15 q4 (trop_hnatCast maskCount) q108 :); have q110 := (Tropic.Step.prod_left q15 q5 q6 q7 rfl (Tropic.Step.prod_right q15 q3 q4 q5 rfl q109) :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q64) q65 q110 :) :); have q114 := (fun (q102 : ¬Tropic.Cmp q15 q17 q4 q29) => have q103 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q15 q32 13 q29 4141 rfl rfl) q102 :); have q106 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4141 13))) q103 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4141 21)))
     (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q104 q105) :); have q107 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q15 q32 _ q4 _ (@Tropic.Lin.radd q15 q32 _ _ (@Tropic.spot_intro q15 q32 21 _ 4141 rfl rfl) q29 _
     (Tropic.spot_intro q15 q32 13 q29 4141 rfl rfl) q4 _ (Tropic.spot_intro q15 q32 4 q4 4141 rfl rfl) (@Tropic.Op.subRow q15 q4 q29))) _ q106 :); (Tropic.Lin.finish q15 q32 true q4 true (Tropic.Pack.spot (Nat.pow 4141 4))
     (Tropic.spot_intro q15 q32 4 q4 4141 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4141 21)) (Tropic.Pack.spot (Nat.pow 4141 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4141 4))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4141 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4141 21))))) q107 0 (@Tropic.checked q15 q32 _ 4141 rfl rfl) q112 :) :); have q118 := (fun
     (q115 : Tropic.Good q15 false false q4) => have q116 := (Tropic.Step.prod_left q15 q5 q6 q7 rfl (Tropic.Step.prod_right q15 q3 q4 q5 rfl q115) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q64) q65 q116 :) :);
     have q119 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q15 q32 4 q4 4141 rfl rfl) _ _ (Tropic.spot_intro q15 q32 13 q29 4141 rfl rfl) (Classical.byContradiction q114) q118 (Tropic.Mag.twoMark q15 q21) :); have q129 := (fun
     (q126 : Tropic.Good q15 true true q6) => have q127 := (Tropic.Step.sign_zero q15 q6 (trop_hnatCast batchCount) q126 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q64) q65
     (Tropic.Step.prod_right q15 q5 q6 q7 rfl q127) :) :); have q131 := (fun (q120 : ¬Tropic.Cmp q15 q17 q6 q11) => have q121 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q15 q32 1 q11 4141 rfl rfl) q120 :);
     have q124 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4141 1))) q121 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4141 22))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q122 q123) :);
     have q125 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q15 q32 _ q6 _ (@Tropic.Lin.radd q15 q32 _ _ (@Tropic.spot_intro q15 q32 22 _ 4141 rfl rfl) q11 _ (Tropic.spot_intro q15 q32 1 q11 4141 rfl rfl) q6 _
     (Tropic.spot_intro q15 q32 6 q6 4141 rfl rfl) (@Tropic.Op.subRow q15 q6 q11))) _ q124 :); (Tropic.Lin.finish q15 q32 true q6 true (Tropic.Pack.spot (Nat.pow 4141 6)) (Tropic.spot_intro q15 q32 6 q6 4141 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4141 22)) (Tropic.Pack.spot (Nat.pow 4141 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4141 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 4141 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4141 22))))) q125 0 (@Tropic.checked q15 q32 _ 4141 rfl rfl) q129 :) :); have q134 := (fun (q132 : Tropic.Good q15 false false q6) => Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q64) q65 (Tropic.Step.prod_right q15 q5 q6 q7 rfl q132) :); have q135 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q15 q32 6 q6 4141 rfl rfl) _ _ (Tropic.spot_intro q15 q32 1 q11 4141 rfl rfl)
     (Classical.byContradiction q131) q134 (Tropic.Mag.twoMark q15 q21) :); have q139 := (fun (q93 : Tropic.Cmp q15 q17 q3 q22) => have q101 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q15 q32 3 q3 4141 rfl rfl) _ _
     (Tropic.spot_intro q15 q32 0 q22 4141 rfl rfl) q93 q100 (Tropic.Mag.twoMark q15 q21) :); have q136 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q96 _ q101) _ (Tropic.Mag.plus _ _ _ _ q119 _ q135) :);
     have q137 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q15 q32 q21 _ q85 _ (@Tropic.Mag.plus q15 q32 q21 _ q88 _ (@Tropic.Mag.weak q15 q32 q21 q17 q8 _ (Tropic.spot_intro q15 q32 8 q8 4141 rfl rfl) q30 _
     (Tropic.spot_intro q15 q32 15 q30 4141 rfl rfl) (Classical.byContradiction q59) q57 (Tropic.Mag.twoMark q15 q21)))) _ q136 :); have q138 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q15 q32 0 q22 4141 rfl rfl) _ _
     (Tropic.spot_intro q15 q32 1 q11 4141 rfl rfl) q23 q28 _ (Tropic.Mag.plus _ _ _ _ q95 _ q137) (@Tropic.checked q15 q32 _ 4141 rfl rfl) :); (Tropic.Mag.finish _ _ q138 :) :); have q140 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q15 q32 0 q22 4141 rfl rfl) q139 :); have q141 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4141 0))) q140 2 :); have q142 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q3 _ q92) _ q141 :); have q151 := (fun (q147 : Tropic.Good q15 true true q3) => have q148 := (Tropic.Step.sign_zero q15 q3 (trop_hnatCast slotCount) q147 :);
     have q149 := (Tropic.Step.prod_left q15 q5 q6 q7 rfl (Tropic.Step.prod_left q15 q3 q4 q5 rfl q148) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q64) q65 q149 :) :); have q153 := (fun (q90 : ¬Tropic.Cmp q15 q17 q3
     (U ^ 1024)) => have q143 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4141 12))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q76 q90) 2 :); have q146 := (Tropic.Lin.plus _ _ _ _ _ q143 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 4141 20))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q144 q145) :); (Tropic.Lin.finish q15 q32 true q3 true (Tropic.Pack.spot (Nat.pow 4141 3)) (Tropic.spot_intro q15 q32 3 q3 4141 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4141 17)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4141 0)) 2))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4141 18)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4141 12)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 4141 18)) (Tropic.Pack.spot (Nat.pow 4141 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4141 19)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4141 20)) (Tropic.Pack.spot
     (Nat.pow 4141 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4141 3)))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4141 0))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 4141 12))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4141 20))))) (Tropic.Lin.plus _ _ _ _ _ q142 _ q146) 0 (@Tropic.checked q15 q32 _ 4141 rfl rfl) q151 :) :); have q154 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q15 q32 3 q3 4141 rfl rfl) _ _ q76 (Classical.byContradiction q153) q100 (Tropic.Mag.twoMark q15 q21) :); have q155 := (Tropic.Mag.plus _ _ _ _ q154 _ (Tropic.Mag.plus _ _ _ _ q119 _ q135) :);
     have q156 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q15 q32 q21 _ (@Tropic.Mag.weak q15 q32 q21 q17 q8 _ (Tropic.spot_intro q15 q32 8 q8 4141 rfl rfl) q30 _ (Tropic.spot_intro q15 q32 15 q30 4141 rfl rfl)
     (Classical.byContradiction q59) q57 (Tropic.Mag.twoMark q15 q21)) _ (@Tropic.Mag.weak q15 q32 q21 q17 q30 _ (Tropic.spot_intro q15 q32 15 q30 4141 rfl rfl) q7 _ (Tropic.spot_intro q15 q32 7 q7 4141 rfl rfl)
     (Classical.byContradiction q64) q65 (Tropic.Mag.twoMark q15 q21))) _ q155 :); have q157 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q87 _ q89) _ q156 :); have q158 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q73 _ q84) _ q157 :); have q160 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q15 q32 0 q22 4141 rfl rfl) _ _ (Tropic.spot_intro q15 q32 1 q11 4141 rfl rfl) q23 q28 _ q158 q159 :);
     (Tropic.Mag.finish _ _ q160 :)
   exact Classical.byContradiction q161)

open Radio

theorem fin_card (n : ℕˢ) : hcard (HFin n) = n := by (suffices q0 : ∀ (n : ℕ), Nat.card (Fin n) = n from (by
                                                         set_option backward.isDefEq.respectTransparency false in
                                                         have q12 := fun (q1 : ShelfModel.Stage) => have q10 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
                                                           (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                           (GermKit.U.standard Type) _ (HFin n) _ (fun i => Fin (q2 i)) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (HFin n)) _ q6 :);
                                                           have q9 := (Transfer.finish _ _ (Transfer.tr_eq _ _ (hcard (HFin n)) _ _ _ q7 q3) (fun (q8 : ShelfModel.Sample) => q0 (q2 q8)) :); (Transfer.doneBase q1 _ q9 :) :);
                                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q10 :)
                                                         exact Transfer.doneClose _ _ q12); clear n; intro n); simp

theorem info_packet_bound : info (Packet E) ≺ Q 891 := by
  rw [info_packet, Annex, info_prod, info_marks, info_dummy, Soundings,
    info_array (HFin Radio.echoes), info_zmod, master_cast, fin_card]
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 := hlog (master E)
   let q4 := m * q3
   have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 46)
   let q6 : (Hy ℝ) := hnatCast echoes
   let q7 := q4 + (info (Bits E) + (info (Letters E) + (48 * hlog (step E) + (q4 + q6 * q3))))
   have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q10 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q9 }
   let q11 := Tropic.Step.one q10
   have q13 := fun (q8 : Tropic.Good q10 false false q11) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q8)
   let q15 := Tropic.Step.two q10
   have q17 := Q_gap (@Nat.le_of_ble_eq_true (Nat.succ 890) 891 rfl)
   have q18 := @Iff.mp _ (¬Tropic.Cmp q10 (Q 890) (Q 891) q11) (@Iff.refl _) q17
   let q19 := stride E
   let q20 := primeLog E
   let q21 := Q 0
   let q22 := J ^ 8 * q20
   let q23 : (Tropic.Basis q10) := { base := 32799, env := Tropic.fork q10 18 (Tropic.fork q10 8 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q11) fun h => Q 891) (Tropic.fork q10 2 (fun h => q7) fun h => q19))
                                       (Tropic.fork q10 5 (Tropic.fork q10 4 (fun h => q20) fun h => q19 * q20) (Tropic.fork q10 6 (fun h => q21) (Tropic.fork q10 7 (fun h => U ^ 1024) fun h => W ^ 8)))) (Tropic.fork q10 13
                                       (Tropic.fork q10 10 (Tropic.fork q10 9 (fun h => Tropic.Step.cost q10 q21) fun h => Q 200) (Tropic.fork q10 11 (fun h => Tropic.Step.cost q10 (Q 200)) (Tropic.fork q10 12 (fun h => Q 451) fun h =>
                                       Tropic.Step.cost q10 (Q 451)))) (Tropic.fork q10 15 (Tropic.fork q10 14 (fun h => Q 500) fun h => Tropic.Step.cost q10 (Q 500)) (Tropic.fork q10 16 (fun h => Q 890) (Tropic.fork q10 17 (fun h =>
                                       Tropic.Step.cost q10 (Q 890)) fun h => 48 * hlog (step E)))))) (Tropic.fork q10 28 (Tropic.fork q10 23 (Tropic.fork q10 20 (Tropic.fork q10 19 (fun h => hlog (step E)) fun h => q4) (Tropic.fork q10 21
     (fun h => q6 * q3) (Tropic.fork q10 22 (fun h => q4 + q6 * q3) fun h => 48 * hlog (step E) + (q4 + q6 * q3)))) (Tropic.fork q10 25 (Tropic.fork q10 24 (fun h => hlog (hnatCast (hcard (Letters E)))) fun h => info
     (Letters E) + (48 * hlog (step E) + (q4 + q6 * q3))) (Tropic.fork q10 26 (fun h => hlog (hnatCast (hcard (Bits E)))) (Tropic.fork q10 27 (fun h => info (Bits E) + (info (Letters E) + (48 * hlog (step E) + (q4 + q6 * q3)))) fun h =>
     Tropic.Op.sub q10 (hlog (step E)) (q19 * q20))))) (Tropic.fork q10 33 (Tropic.fork q10 30 (Tropic.fork q10 29 (fun h => Tropic.Op.sub q10 q3 q22) fun h => q22) (Tropic.fork q10 31 (fun h => q3) (Tropic.fork q10 32 (fun h =>
     Q 500 ^ 1000) fun h => J ^ 8))) (Tropic.fork q10 35 (Tropic.fork q10 34 (fun h => Tropic.Op.sub q10 q11 q20) fun h => Q 500 ^ 8) (Tropic.fork q10 36 (fun h => Tropic.Op.sub q10 q6 (Q 890)) (Tropic.fork q10 37 (fun h => q6) fun h =>
     Tropic.Op.sub q10 q19 (W ^ 8)))))) }
   have q24 := Tropic.spot_intro q10 q23 1 (Q 891) 32799 rfl rfl
   let q25 := Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Q 890) q21) (Q 200)) (Q 451)) (Q 500)
   have q27 := Tropic.spot_intro q10 q23 5 (q19 * q20) 32799 rfl rfl
   have q29 := Tropic.spot_intro q10 q23 18 (48 * hlog (step E)) 32799 rfl rfl
   have q30 := Tropic.spot_intro q10 q23 19 (hlog (step E)) 32799 rfl rfl
   have q31 := Tropic.Op.scaleMul q10 48 (hlog (step E)) (48 * hlog (step E)) 1 48 rfl (Tropic.Op.castRow q10 48)
   have q32 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q29 _ _ q30 _ _ q31)
   have q33 := Tropic.Lin.rzPlus _ _ _ q32 _ (@Tropic.Lin.rzPlus q10 q23 _ (@Tropic.Lin.radd q10 q23 q4 _ (@Tropic.spot_intro q10 q23 20 q4 32799 rfl rfl) _ _ (@Tropic.spot_intro q10 q23 21 _ 32799 rfl rfl) _ _
     (@Tropic.spot_intro q10 q23 22 _ 32799 rfl rfl) rfl) _ (@Tropic.Lin.radd q10 q23 _ _ q29 _ _ (@Tropic.spot_intro q10 q23 22 _ 32799 rfl rfl) _ _ (@Tropic.spot_intro q10 q23 23 _ 32799 rfl rfl) rfl))
   have q34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q10 q23 q4 _ (@Tropic.spot_intro q10 q23 20 q4 32799 rfl rfl) _ _ (@Tropic.spot_intro q10 q23 27 _ 32799 rfl rfl) q7 _ (Tropic.spot_intro q10 q23 2 q7 32799 rfl rfl) rfl) _
     (@Tropic.Lin.rzTimes q10 q23 _ (@Tropic.Lin.radd q10 q23 _ _ (@Tropic.spot_intro q10 q23 28 _ 32799 rfl rfl) _ _ q27 _ _ q30 (@Tropic.Op.subRow q10 _ _)) 48)
   have q35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q10 q23 _ (@Tropic.Lin.radd q10 q23 _ _ (@Tropic.spot_intro q10 q23 24 _ 32799 rfl rfl) _ _ (@Tropic.spot_intro q10 q23 23 _ 32799 rfl rfl) _ _
     (@Tropic.spot_intro q10 q23 25 _ 32799 rfl rfl) rfl) _ (@Tropic.Lin.radd q10 q23 _ _ (@Tropic.spot_intro q10 q23 26 _ 32799 rfl rfl) _ _ (@Tropic.spot_intro q10 q23 25 _ 32799 rfl rfl) _ _
     (@Tropic.spot_intro q10 q23 27 _ 32799 rfl rfl) rfl)) _ q34
   have q36 := Tropic.Lin.ofZero _ _ false q7 _ (Tropic.Lin.rzPlus _ _ _ q33 _ q35)
   have q38 := Tropic.spot_intro q10 q23 14 (Q 500) 32799 rfl rfl
   have q39 := Tropic.spot_intro q10 q23 32 (Q 500 ^ 1000) 32799 rfl rfl
   have q40 := Q_gap (@Nat.le_of_ble_eq_true (Nat.succ 451) 500 rfl)
   have q41 := @Iff.mp _ (¬Tropic.Cmp q10 (Q 451) (Q 500) q11) (@Iff.refl _) q40
   have q42 := Tropic.Mag.ofPow _ _ _ _ q38 _ _ q39 _ rfl (Tropic.Step.cmp_z _ _ _ _ q41)
   let q43 := Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Q 890) (Q 200)) (Q 451)) (Q 500)
   have q49 := Tropic.spot_intro q10 q23 10 (Q 200) 32799 rfl rfl
   have q50 := Tropic.spot_intro q10 q23 33 (J ^ 8) 32799 rfl rfl
   have q51 := Q_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 200 rfl)
   have q52 := @Iff.mp _ (¬Tropic.Cmp q10 q21 (Q 200) q11) (@Iff.refl _) q51
   have q53 := Tropic.Mag.ofPow _ _ _ _ q49 _ _ q50 _ rfl (Tropic.Step.cmp_z _ _ _ _ q52)
   have q56 := fun (q54 : Tropic.Good q10 false false (J ^ 8)) => Tropic.Step.cmp_z _ _ _ _ q52 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q10 _ _ 7 rfl) q54)
   have q59 := Tropic.spot_intro q10 q23 34 (Tropic.Op.sub q10 q11 q20) 32799 rfl rfl
   have q60 := @Iff.mp (1 ≤ q20) (Tropic.Good q10 true true (Tropic.Op.sub q10 q11 q20)) (Tropic.Op.leSub q10 q11 q20) (And.left (primeLog_size E))
   have q64 := fun (q57 : ¬Tropic.Promo q10 true q11 q20) => have q58 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q23 4 q20 32799 rfl rfl) q57 :); have q61 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 32799 4))) q58 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32799 34))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q59 q60) :); have q62 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q23 _ q11 _ (@Tropic.Lin.radd q10 q23 _ _
     (@Tropic.spot_intro q10 q23 34 _ 32799 rfl rfl) q20 _ (Tropic.spot_intro q10 q23 4 q20 32799 rfl rfl) q11 _ (Tropic.spot_intro q10 q23 0 q11 32799 rfl rfl) (@Tropic.Op.subRow q10 q11 q20))) _ q61 :);
     (Tropic.Lin.finish q10 q23 true q11 true (Tropic.Pack.spot (Nat.pow 32799 0)) (Tropic.spot_intro q10 q23 0 q11 32799 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32799 34)) (Tropic.Pack.spot
        (Nat.pow 32799 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32799 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32799 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32799 34))))) q62 0
        (@Tropic.checked q10 q23 _ 32799 rfl rfl) (Tropic.Step.pos_one q10) :)
   have q65 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q64)
   have q66 := Tropic.Step.prod_nz q10 (J ^ 8) q20 q22 rfl q56 (Tropic.Step.cmp_link _ q15 _ _ q65 q13)
   have q67 := Tropic.Mag.ofMul _ _ _ _ q50 _ _ (Tropic.spot_intro q10 q23 4 q20 32799 rfl rfl) _ _ (Tropic.spot_intro q10 q23 30 q22 32799 rfl rfl) rfl q66
   have q68 := Tropic.Mag.weak _ _ _ q15 _ _ (Tropic.spot_intro q10 q23 4 q20 32799 rfl rfl) _ _ (Tropic.spot_intro q10 q23 0 q11 32799 rfl rfl) (And.right (primeLog_size E)) (Tropic.Step.cmp_link _ q15 _ _ q65 q13)
     (Tropic.Mag.twoMark q10 q43)
   have q69 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q43 _ q67) _ q68
   have q70 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q43 _ q53) _ q69
   have q71 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q10 q43 _ _ (@Tropic.Mag.leftMark q10 q43 _ _ (@Tropic.Mag.rootMark q10 q43)))
   have q72 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q10 q23 11 _ 32799 rfl rfl) q71
   have q73 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q10 q23 15 _ 32799 rfl rfl) (@Tropic.Mag.rightMark q10 q43 _ _ (@Tropic.Mag.rootMark q10 q43))
   have q74 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q10 q23 q43 _ (@Tropic.Mag.weak q10 q23 q43 q15 _ _ q49 _ _ (@Tropic.spot_intro q10 q23 11 _ 32799 rfl rfl) (@Tropic.Step.cost_lb q10 _) (Tropic.Step.cmp_z _ _ _ _ q52)
     (Tropic.Mag.twoMark q10 q43)) 8) _ (Tropic.Mag.times _ _ _ _ q73 1000)
   have q75 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q72 8) _ q74
   have q78 := Tropic.Lin.ofZero _ _ false q3 _ (@Tropic.Lin.rzNeg q10 q23 _ (@Tropic.Lin.radd q10 q23 _ _ (@Tropic.spot_intro q10 q23 29 _ 32799 rfl rfl) q22 _ (Tropic.spot_intro q10 q23 30 q22 32799 rfl rfl) q3 _
     (Tropic.spot_intro q10 q23 31 q3 32799 rfl rfl) (@Tropic.Op.subRow q10 q3 q22)))
   have q80 := Tropic.spot_intro q10 q23 29 (Tropic.Op.sub q10 q3 q22) 32799 rfl rfl
   have q81 := @Iff.mp _ (Tropic.Good q10 false false (Tropic.Op.sub q10 q3 q22)) (Tropic.Op.eqSub q10 q3 q22) (log_master E)
   have q92 := Tropic.spot_intro q10 q23 12 (Q 451) 32799 rfl rfl
   have q93 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q10 q23 0 q11 32799 rfl rfl)
   have q94 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q10 q23 13 _ 32799 rfl rfl) (@Tropic.Mag.rightMark q10 q43 _ _ (@Tropic.Mag.leftMark q10 q43 _ _ (@Tropic.Mag.rootMark q10 q43)))
   have q95 := Q_gap (@Nat.le_of_ble_eq_true (Nat.succ 200) 451 rfl)
   have q96 := @Iff.mp _ (¬Tropic.Cmp q10 (Q 200) (Q 451) q11) (@Iff.refl _) q95
   have q97 := Tropic.Mag.weak _ _ _ q15 _ _ q92 _ _ (@Tropic.spot_intro q10 q23 13 _ 32799 rfl rfl) (Tropic.Step.cost_lb q10 (Q 451)) (Tropic.Step.cmp_z _ _ _ _ q96) (Tropic.Mag.twoMark q10 q43)
   have q98 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q43 _ q93) _ (Tropic.Mag.plus _ _ _ _ q94 _ q97)
   have q99 := Tropic.checked q10 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32799 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32799 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32799 0))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32799 13))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32799 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32799 12))))))) 32799 rfl rfl
   have q100 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q23 0 q11 32799 rfl rfl) _ _ q92 q96 q13 _ q98 q99
   have q101 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q43 _ q93) _ (@Tropic.Mag.plus q10 q23 q43 _ q73 _ (@Tropic.Mag.weak q10 q23 q43 q15 _ _ q38 _ _ (@Tropic.spot_intro q10 q23 15 _ 32799 rfl rfl) (@Tropic.Step.cost_lb q10 _)
     (Tropic.Step.cmp_z _ _ _ _ q41) (Tropic.Mag.twoMark q10 q43)))
   have q102 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q23 0 q11 32799 rfl rfl) _ _ q38 q41 q13 _ q101 (@Tropic.checked q10 q23 _ 32799 rfl rfl)
   have q104 := Tropic.spot_intro q10 q23 16 (Q 890) 32799 rfl rfl
   have q105 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q10 q43 _ _ (@Tropic.Mag.leftMark q10 q43 _ _ (@Tropic.Mag.rootMark q10 q43)))
   have q106 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q10 q23 17 _ 32799 rfl rfl) q105
   have q107 := Q_gap (@Nat.le_of_ble_eq_true (Nat.succ 500) 890 rfl)
   have q108 := @Iff.mp _ (¬Tropic.Cmp q10 (Q 500) (Q 890) q11) (@Iff.refl _) q107
   have q109 := Tropic.Mag.weak _ _ _ q15 _ _ q104 _ _ (@Tropic.spot_intro q10 q23 17 _ 32799 rfl rfl) (Tropic.Step.cost_lb q10 (Q 890)) (Tropic.Step.cmp_z _ _ _ _ q108) (Tropic.Mag.twoMark q10 q43)
   have q110 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q43 _ q93) _ (Tropic.Mag.plus _ _ _ _ q106 _ q109)
   have q111 := Tropic.checked q10 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32799 16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32799 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32799 0))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32799 17))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32799 17)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32799 16))))))) 32799 rfl rfl
   have q112 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q23 0 q11 32799 rfl rfl) _ _ q104 q108 q13 _ q110 q111
   have q117 := Tropic.spot_intro q10 q23 26 (hlog (hnatCast (hcard (Bits E)))) 32799 rfl rfl
   have q119 := Tropic.Mag.twoMark q10 (Tropic.Mag.join q10 (Q 890) (Q 500))
   have q121 := Tropic.spot_intro q10 q23 35 (Q 500 ^ 8) 32799 rfl rfl
   have q122 := Tropic.Mag.ofPow _ _ _ _ q38 _ _ q121 _ rfl (Tropic.Step.cmp_z _ _ _ _ q41)
   have q123 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q10 (Q 890) (Q 500)) _ q122
   have q125 := Tropic.spot_intro q10 q23 15 (Tropic.Step.cost q10 (Q 500)) 32799 rfl rfl
   have q126 := Tropic.Mag.rootMark q10 (Tropic.Mag.join q10 (Q 890) (Q 500))
   have q127 := Tropic.Mag.marked _ _ _ _ _ q125 (Tropic.Mag.rightMark _ _ _ _ q126)
   have q132 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q23 _ _ q93) _ (@Tropic.Mag.plus q10 q23 _ _ (@Tropic.Mag.marked q10 q23 _ _ _ (@Tropic.spot_intro q10 q23 17 _ 32799 rfl rfl) (@Tropic.Mag.leftMark q10 _ _ _ q126)) _
     (@Tropic.Mag.weak q10 q23 _ q15 _ _ q104 _ _ (@Tropic.spot_intro q10 q23 17 _ 32799 rfl rfl) (Tropic.Step.cost_lb q10 (Q 890)) (Tropic.Step.cmp_z _ _ _ _ q108) q119))
   have q133 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q23 0 q11 32799 rfl rfl) _ _ q104 q108 q13 _ q132 q111
   have q138 := Tropic.spot_intro q10 q23 24 (hlog (hnatCast (hcard (Letters E)))) 32799 rfl rfl
   have q140 := Tropic.Mag.twoMark q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Q 890) (Q 451)) (Q 500))
   have q144 := Tropic.spot_intro q10 q23 13 (Tropic.Step.cost q10 (Q 451)) 32799 rfl rfl
   have q145 := Tropic.Mag.rootMark q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Q 890) (Q 451)) (Q 500))
   have q146 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q145)
   have q149 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q23 _ _ q93) _ (@Tropic.Mag.plus q10 q23 _ _ (@Tropic.Mag.marked q10 q23 _ _ _ q125 (@Tropic.Mag.rightMark q10 _ _ _ q145)) _ (@Tropic.Mag.weak q10 q23 _ q15 _ _ q38 _ _ q125
     (@Tropic.Step.cost_lb q10 _) (Tropic.Step.cmp_z _ _ _ _ q41) q140))
   have q150 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q23 0 q11 32799 rfl rfl) _ _ q38 q41 q13 _ q149 (@Tropic.checked q10 q23 _ 32799 rfl rfl)
   have q151 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q23 _ _ q93) _ (@Tropic.Mag.plus q10 q23 _ _ (@Tropic.Mag.marked q10 q23 _ _ _ (@Tropic.spot_intro q10 q23 17 _ 32799 rfl rfl) (@Tropic.Mag.leftMark q10 _ _ _
     (Tropic.Mag.leftMark _ _ _ _ q145))) _ (@Tropic.Mag.weak q10 q23 _ q15 _ _ q104 _ _ (@Tropic.spot_intro q10 q23 17 _ 32799 rfl rfl) (Tropic.Step.cost_lb q10 (Q 890)) (Tropic.Step.cmp_z _ _ _ _ q108) q140))
   have q152 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q23 0 q11 32799 rfl rfl) _ _ q104 q108 q13 _ q151 q111
   have q159 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q10 q23 q43 _ (@Tropic.Mag.weak q10 q23 q43 q15 _ _ q49 _ _ (@Tropic.spot_intro q10 q23 11 _ 32799 rfl rfl) (@Tropic.Step.cost_lb q10 _) (Tropic.Step.cmp_z _ _ _ _ q52)
     (Tropic.Mag.twoMark q10 q43)) 8) _ (Tropic.Mag.plus _ _ _ _ q106 _ q109)
   have q166 := Tropic.checked q10 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32799 29)) (Tropic.Pack.spot (Nat.pow 32799 30))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 32799 31))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32799 30)) (Tropic.Pack.spot (Nat.pow 32799 29)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 32799 31)) 1))) 32799 rfl rfl
   have q171 := Tropic.spot_intro q10 q23 36 (Tropic.Op.sub q10 q6 (Q 890)) 32799 rfl rfl
   have q172 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q10 q6 _) echoes_cast)
   have q193 := Tropic.Lin.ofGood _ _ false q7 true _ _ (@Tropic.spot_intro q10 q23 28 _ 32799 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.eqSub q10 _ _) (@log_step E))
   have q194 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32799 28))) q193 48
   have q202 := Tropic.Mag.weak _ _ _ q15 _ _ (Tropic.spot_intro q10 q23 4 q20 32799 rfl rfl) _ _ (Tropic.spot_intro q10 q23 0 q11 32799 rfl rfl) (And.right (primeLog_size E)) (Tropic.Step.cmp_link _ q15 _ _ q65 q13)
     (Tropic.Mag.twoMark q10 q25)
   have q203 := Tropic.spot_intro q10 q23 7 (U ^ 1024) 32799 rfl rfl
   have q206 := fun (q204 : Tropic.Good q10 false false q21) => @Iff.mp (0 < q21) (¬Tropic.Good q10 true true q21) (Tropic.Op.ltNot q10 (Tropic.Step.zero q10) q21) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q10 q21 true q204)
   have q207 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q10 q23 6 q21 32799 rfl rfl) _ _ q203 _ rfl q206
   have q208 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q25 _ q207) 8
   have q210 := Tropic.spot_intro q10 q23 8 (W ^ 8) 32799 rfl rfl
   have q214 := fun (q211 : Tropic.Good q10 false false (U ^ 1024)) => have q212 := (Tropic.Step.of_zero q10 q21 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q10 q21 _ 1023 rfl) q211) :);
     (@Iff.mp (0 < q21) (¬Tropic.Good q10 true true q21) (Tropic.Op.ltNot q10 (Tropic.Step.zero q10) q21) (@And.left _ _ (@Q_large _)) q212 :)
   have q215 := Tropic.Mag.ofPow _ _ _ _ q203 _ _ q210 _ rfl q214
   have q216 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q10 q25 _ _ (@Tropic.Mag.leftMark q10 q25 _ _ (@Tropic.Mag.rootMark q10 q25)))
   have q217 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q10 q23 9 _ 32799 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q216)
   have q218 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q25 _ q215) _ (Tropic.Mag.times _ _ _ _ q217 8192)
   have q221 := Tropic.Lin.ofZero _ _ false q19 _ (@Tropic.Lin.rzNeg q10 q23 _ (@Tropic.Lin.radd q10 q23 _ _ (@Tropic.spot_intro q10 q23 38 _ 32799 rfl rfl) _ _ q210 q19 _ (Tropic.spot_intro q10 q23 3 q19 32799 rfl rfl)
     (@Tropic.Op.subRow q10 q19 _)))
   have q223 := Tropic.spot_intro q10 q23 38 (Tropic.Op.sub q10 q19 (W ^ 8)) 32799 rfl rfl
   have q224 := @Iff.mp _ (Tropic.Good q10 false false (Tropic.Op.sub q10 q19 (W ^ 8))) (Tropic.Op.eqSub q10 q19 (W ^ 8)) (stride_eq E)
   have q235 := Tropic.checked q10 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32799 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32799 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 32799 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32799 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32799 3)) (Tropic.Pack.spot (Nat.pow 32799 4))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 32799 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32799 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32799 4)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 32799 6)) 1024) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32799 7)))) 8))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 32799 7)) 8) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 32799 8)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32799 9))) 8192)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32799 9)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 32799 6)))) 8192) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32799 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32799 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32799 8))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32799 3))))))))) 32799 rfl rfl
   have q237 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q10 q25 _ _ (@Tropic.Mag.leftMark q10 q25 _ _ (@Tropic.Mag.rootMark q10 q25)))
   have q238 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q10 q23 11 _ 32799 rfl rfl) q237
   have q239 := Tropic.Mag.plus _ _ _ _ q238 _ (@Tropic.Mag.weak q10 q23 q25 q15 _ _ q49 _ _ (@Tropic.spot_intro q10 q23 11 _ 32799 rfl rfl) (@Tropic.Step.cost_lb q10 _) (Tropic.Step.cmp_z _ _ _ _ q52) (Tropic.Mag.twoMark q10 q25))
   have q240 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q25 _ q93) _ q239
   have q241 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q23 0 q11 32799 rfl rfl) _ _ q49 q52 q13 _ q240 (@Tropic.checked q10 q23 _ 32799 rfl rfl)
   have q242 := Tropic.Mag.marked _ _ _ _ _ q144 (@Tropic.Mag.rightMark q10 q25 _ _ (@Tropic.Mag.leftMark q10 q25 _ _ (@Tropic.Mag.rootMark q10 q25)))
   have q243 := Tropic.Mag.plus _ _ _ _ q242 _ (@Tropic.Mag.weak q10 q23 q25 q15 _ _ q92 _ _ q144 (Tropic.Step.cost_lb q10 (Q 451)) (Tropic.Step.cmp_z _ _ _ _ q96) (Tropic.Mag.twoMark q10 q25))
   have q244 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q25 _ q93) _ q243
   have q245 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q23 0 q11 32799 rfl rfl) _ _ q92 q96 q13 _ q244 q99
   have q247 := Tropic.Mag.marked _ _ _ _ _ q125 (@Tropic.Mag.rightMark q10 q25 _ _ (@Tropic.Mag.rootMark q10 q25))
   have q248 := Tropic.Mag.plus _ _ _ _ q247 _ (@Tropic.Mag.weak q10 q23 q25 q15 _ _ q38 _ _ q125 (@Tropic.Step.cost_lb q10 _) (Tropic.Step.cmp_z _ _ _ _ q41) (Tropic.Mag.twoMark q10 q25))
   have q249 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q25 _ q93) _ q248
   have q250 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q23 0 q11 32799 rfl rfl) _ _ q38 q41 q13 _ q249 (@Tropic.checked q10 q23 _ 32799 rfl rfl)
   have q251 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q25 _ q93) _ (@Tropic.Mag.plus q10 q23 q25 _ (@Tropic.Mag.marked q10 q23 q25 _ _ (@Tropic.spot_intro q10 q23 17 _ 32799 rfl rfl) (@Tropic.Mag.leftMark q10 q25 _ q21 q216)) _
     (@Tropic.Mag.weak q10 q23 q25 q15 _ _ q104 _ _ (@Tropic.spot_intro q10 q23 17 _ 32799 rfl rfl) (Tropic.Step.cost_lb q10 (Q 890)) (Tropic.Step.cmp_z _ _ _ _ q108) (Tropic.Mag.twoMark q10 q25)))
   have q252 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q23 0 q11 32799 rfl rfl) _ _ q104 q108 q13 _ q251 q111
   have q254 := fun (q1 : ¬Much 2 q7 (Q 891)) => have q16 := (fun (q14 : ¬Tropic.Cmp q10 q15 (Q 891) q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q14) :); have q26 := (Tropic.Mag.weak _ _ _ _ _ _ q24 _ _
     (Tropic.spot_intro q10 q23 2 q7 32799 rfl rfl) (Classical.byContradiction q16) (Tropic.Step.cmp_z _ _ _ _ q18) (Tropic.Mag.twoMark q10 q25) :); have q44 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q16)
     (Tropic.Step.cmp_z _ _ _ _ q18) :); have q46 := (Tropic.Mag.weak _ _ _ _ _ _ q24 _ _ (Tropic.spot_intro q10 q23 2 q7 32799 rfl rfl) (Classical.byContradiction q16) (Tropic.Step.cmp_z _ _ _ _ q18) (Tropic.Mag.twoMark q10 q43) :);
     have q114 := (fun (q37 : Tropic.Cmp q10 q15 q7 q4) => have q45 := (Tropic.Mag.ofMul _ _ _ _ q39 _ _ (Tropic.spot_intro q10 q23 31 q3 32799 rfl rfl) _ _ (Tropic.spot_intro q10 q23 20 q4 32799 rfl rfl) rfl
     (Tropic.Step.cmp_link _ _ _ _ q37 q44) :); have q47 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q43 _ q45) _ q46 :); have q48 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q43 _ q42) _ q47 :);
     have q76 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q23 2 q7 32799 rfl rfl) _ _ (Tropic.spot_intro q10 q23 20 q4 32799 rfl rfl) q37 q44 (Tropic.Mag.twoMark q10 q43) :); have q85 := (fun
     (q83 : Tropic.Good q10 false false q3) => have q84 := (Tropic.Step.prod_right q10 (Q 500 ^ 1000) q3 q4 rfl q83 :); (Tropic.Step.cmp_link _ _ _ _ q37 q44 q84 :) :); have q87 := (fun (q77 : ¬Tropic.Cmp q10 q15 q3 q22) =>
     have q79 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q10 q23 30 q22 32799 rfl rfl) q77 :); have q82 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 32799 30)) q79 (Tropic.Pack.spot (Nat.pow 32799 29))
     (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q80 q81) :); (Tropic.Lin.finish q10 q23 false q3 false (Tropic.Pack.spot (Nat.pow 32799 31)) (Tropic.spot_intro q10 q23 31 q3 32799 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32799 29)) (Tropic.Pack.spot (Nat.pow 32799 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32799 31))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32799 30)) (Tropic.Pack.spot
     (Nat.pow 32799 29)))) (Tropic.Lin.plus _ _ _ _ _ q78 _ q82) 0 (@Tropic.checked q10 q23 _ 32799 rfl rfl) q85 :) :); have q88 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q23 31 q3 32799 rfl rfl) _ _
     (Tropic.spot_intro q10 q23 30 q22 32799 rfl rfl) (Classical.byContradiction q87) q85 (Tropic.Mag.twoMark q10 q43) :); have q89 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q10 q23 q43 _ (@Tropic.Mag.weak q10 q23 q43 q15 _ _ q38 _ _
     (@Tropic.spot_intro q10 q23 15 _ 32799 rfl rfl) (@Tropic.Step.cost_lb q10 _) (Tropic.Step.cmp_z _ _ _ _ q41) (Tropic.Mag.twoMark q10 q43)) 1000) _ (Tropic.Mag.plus _ _ _ _ q76 _ q88) :); have q90 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q48 _ q70) _ (Tropic.Mag.plus _ _ _ _ q75 _ q89) :); have q91 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q23 0 q11 32799 rfl rfl) _ _ q24 q18 q13 _ q90
     (@Tropic.checked q10 q23 _ 32799 rfl rfl) :); have q103 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q91 q100) q102 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q103 q112) :) :);
     have q115 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q10 q23 20 q4 32799 rfl rfl) q114 :); have q116 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32799 20))) q115 2 :);
     have q120 := (Tropic.Mag.weak _ _ _ _ _ _ q24 _ _ (Tropic.spot_intro q10 q23 2 q7 32799 rfl rfl) (Classical.byContradiction q16) (Tropic.Step.cmp_z _ _ _ _ q18) q119 :); have q124 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q10 q23 _ _ q93) _ (Tropic.Mag.plus _ _ _ _ q120 _ q123) :); have q135 := (fun (q118 : Tropic.Cmp q10 q15 q7 (hlog (hnatCast (hcard (Bits E))))) => have q128 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.strong q10 q23 _ q15 _ _ q117 _ _ q121 (@Iff.mp _ _ (@Iff.refl _) (@info_bits_bound E)) (@Tropic.Step.cmp_link q10 q15 q7 _ q118 q44)) _ (Tropic.Mag.times _ _ _ _ q127 8) :); have q129 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.times q10 q23 _ _ (@Tropic.Mag.weak q10 q23 _ q15 _ _ q38 _ _ q125 (@Tropic.Step.cost_lb q10 _) (Tropic.Step.cmp_z _ _ _ _ q41) q119) 8) _ (@Tropic.Mag.weak q10 q23 _ q15 q7 _
     (Tropic.spot_intro q10 q23 2 q7 32799 rfl rfl) _ _ q117 q118 q44 q119) :); have q130 := (Tropic.Mag.plus _ _ _ _ q124 _ (Tropic.Mag.plus _ _ _ _ q128 _ q129) :); have q131 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q10 q23 0 q11 32799 rfl rfl) _ _ q24 q18 q13 _ q130 (@Tropic.checked q10 q23 _ 32799 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q131 q133) :) :);
     have q136 := (Tropic.Lin.ofSmall _ _ false _ true _ _ q117 q135 :); have q137 := (Tropic.Lin.plus _ _ _ _ _ q116 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32799 26))) q136 :); have q141 := (Tropic.Mag.weak _ _ _ _ _ _ q24 _ _
     (Tropic.spot_intro q10 q23 2 q7 32799 rfl rfl) (Classical.byContradiction q16) (Tropic.Step.cmp_z _ _ _ _ q18) q140 :); have q154 := (fun (q139 : Tropic.Cmp q10 q15 q7 (hlog (hnatCast (hcard (Letters E))))) =>
     have q142 := (Tropic.Mag.strong _ _ (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Q 890) (Q 451)) (Q 500)) _ _ _ q138 _ _ q92 (@Iff.mp _ _ (@Iff.refl _) (@info_letters_bound E)) (Tropic.Step.cmp_link _ _ _ _ q139 q44) :);
     have q143 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q23 _ _ q93) _ (Tropic.Mag.plus _ _ _ _ q141 _ q142) :); have q147 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q144 q146) _ (@Tropic.Mag.plus q10 q23 _ _
     (@Tropic.Mag.weak q10 q23 _ q15 _ _ q92 _ _ q144 (Tropic.Step.cost_lb q10 (Q 451)) (Tropic.Step.cmp_z _ _ _ _ q96) q140) _ (@Tropic.Mag.weak q10 q23 _ q15 q7 _ (Tropic.spot_intro q10 q23 2 q7 32799 rfl rfl) _ _ q138 q139 q44 q140)) :);
     have q148 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q23 0 q11 32799 rfl rfl) _ _ q24 q18 q13 _ (Tropic.Mag.plus _ _ _ _ q143 _ q147) (@Tropic.checked q10 q23 _ 32799 rfl rfl) :);
     have q153 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q148 q150) q152 :); (Tropic.Mag.finish _ _ q153 :) :); have q155 := (Tropic.Lin.ofSmall _ _ false _ true _ _ q138 q154 :); have q189 := (fun
     (q156 : Tropic.Cmp q10 q15 q7 (q6 * q3)) => have q157 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q23 q43 _ (@Tropic.Mag.ofMul q10 q23 q6 _ (@Tropic.spot_intro q10 q23 37 q6 32799 rfl rfl) q3 _
     (Tropic.spot_intro q10 q23 31 q3 32799 rfl rfl) _ _ (@Tropic.spot_intro q10 q23 21 _ 32799 rfl rfl) rfl (@Tropic.Step.cmp_link q10 q15 q7 _ q156 q44))) _ (@Tropic.Mag.plus q10 q23 q43 _ q46 _ (Tropic.Mag.ofUnit _ _ q43 _ q53)) :);
     have q158 := (Tropic.Mag.plus _ _ _ _ q157 _ (@Tropic.Mag.plus q10 q23 q43 _ (Tropic.Mag.ofUnit _ _ q43 _ q67) _ (@Tropic.Mag.plus q10 q23 q43 _ q68 _ (Tropic.Mag.times _ _ _ _ q72 8))) :); have q163 := (fun
     (q161 : Tropic.Good q10 false false q3) => Tropic.Step.cmp_link _ _ _ _ q156 q44 (@Tropic.Step.prod_right q10 q6 q3 _ rfl q161) :); have q168 := (fun (q160 : ¬Tropic.Cmp q10 q15 q3 q22) =>
     have q164 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q10 q23 30 q22 32799 rfl rfl) q160 :); have q165 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 32799 30)) q164 (Tropic.Pack.spot (Nat.pow 32799 29))
     (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q80 q81) :); (Tropic.Lin.finish q10 q23 false q3 false (Tropic.Pack.spot (Nat.pow 32799 31)) (Tropic.spot_intro q10 q23 31 q3 32799 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32799 29)) (Tropic.Pack.spot (Nat.pow 32799 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32799 31))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32799 30)) (Tropic.Pack.spot
     (Nat.pow 32799 29)))) (Tropic.Lin.plus _ _ _ _ _ q78 _ q165) 0 q166 q163 :) :); have q169 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q23 31 q3 32799 rfl rfl) _ _ (Tropic.spot_intro q10 q23 30 q22 32799 rfl rfl)
     (Classical.byContradiction q168) q163 (Tropic.Mag.twoMark q10 q43) :); have q177 := (fun (q175 : Tropic.Good q10 true true q6) => Tropic.Step.cmp_link _ _ _ _ q156 q44 (@Tropic.Step.prod_left q10 q6 q3 _ rfl
     (@Tropic.Step.sign_zero q10 q6 (@trop_hnatCast _) q175)) :); have q179 := (fun (q170 : ¬Tropic.Cmp q10 q15 q6 (Q 890)) => have q173 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32799 16)))
     (Tropic.Lin.ofSmall _ _ true _ true _ _ q104 q170) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32799 36))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q171 q172) :); have q174 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q23 _ q6 _
     (@Tropic.Lin.radd q10 q23 _ _ (@Tropic.spot_intro q10 q23 36 _ 32799 rfl rfl) _ _ q104 q6 _ (Tropic.spot_intro q10 q23 37 q6 32799 rfl rfl) (@Tropic.Op.subRow q10 q6 _))) _ q173 :); (Tropic.Lin.finish q10 q23 true q6 true
     (Tropic.Pack.spot (Nat.pow 32799 37)) (Tropic.spot_intro q10 q23 37 q6 32799 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32799 36)) (Tropic.Pack.spot (Nat.pow 32799 16))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 32799 37)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32799 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32799 36))))) q174 0 (@Tropic.checked q10 q23 _ 32799 rfl rfl) q177 :) :);
     have q182 := (fun (q180 : Tropic.Good q10 false false q6) => Tropic.Step.cmp_link _ _ _ _ q156 q44 (@Tropic.Step.prod_left q10 q6 q3 _ rfl q180) :); have q183 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q10 q23 37 q6 32799 rfl rfl) _ _ q104 (Classical.byContradiction q179) q182 (Tropic.Mag.twoMark q10 q43) :); have q184 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q10 q23 q43 q15 q7 _
     (Tropic.spot_intro q10 q23 2 q7 32799 rfl rfl) _ _ (@Tropic.spot_intro q10 q23 21 _ 32799 rfl rfl) q156 q44 (Tropic.Mag.twoMark q10 q43)) _ (Tropic.Mag.plus _ _ _ _ q169 _ q183) :); have q185 := (Tropic.Mag.plus _ _ _ _ q158 _
     (Tropic.Mag.plus _ _ _ _ q159 _ q184) :); have q186 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q23 0 q11 32799 rfl rfl) _ _ q24 q18 q13 _ q185 (@Tropic.checked q10 q23 _ 32799 rfl rfl) :);
     have q187 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q186 q100) q102 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q187 q112) :) :); have q190 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (@Tropic.spot_intro q10 q23 21 _ 32799 rfl rfl) q189 :); have q191 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32799 24))) q155 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32799 21))) q190 :);
     have q198 := (fun (q28 : ¬Tropic.Cmp q10 q15 q7 (q19 * q20)) => have q192 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32799 5))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q27 q28) 48 :);
     have q195 := (Tropic.Lin.plus _ _ _ _ _ q191 _ (Tropic.Lin.plus _ _ _ _ _ q192 _ q194) :); have q196 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q36 _ q137) _ q195 :); (Tropic.Lin.finish q10 q23 false q7 true
     (Tropic.Pack.spot (Nat.pow 32799 2)) (Tropic.spot_intro q10 q23 2 q7 32799 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 32799 18)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 32799 19)) 48)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32799 20)) (Tropic.Pack.spot (Nat.pow 32799 21)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32799 22)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32799 18)) (Tropic.Pack.spot (Nat.pow 32799 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32799 23))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32799 24)) (Tropic.Pack.spot (Nat.pow 32799 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32799 25)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32799 26)) (Tropic.Pack.spot (Nat.pow 32799 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32799 27))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 32799 20)) (Tropic.Pack.spot (Nat.pow 32799 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32799 2)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32799 28)) (Tropic.Pack.spot
     (Nat.pow 32799 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32799 19)))) 48)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32799 20))) 2) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 32799 26))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32799 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32799 21)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 32799 5))) 48) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32799 28))) 48)))) q196 0 (@Tropic.checked q10 q23 _ 32799 rfl rfl) q44 :) :); have q199 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q198) q44 :); have q200 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q10 q23 3 q19 32799 rfl rfl) _ _ (Tropic.spot_intro q10 q23 4 q20 32799 rfl rfl) _ _ q27 rfl q199 :);
     have q201 := (Tropic.Mag.plus _ _ _ _ q26 _ (Tropic.Mag.ofUnit _ _ q25 _ q200) :); have q209 := (Tropic.Mag.plus _ _ _ _ q201 _ (Tropic.Mag.plus _ _ _ _ q202 _ q208) :); have q219 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q10 q23 2 q7 32799 rfl rfl) _ _ q27 (Classical.byContradiction q198) q44 (Tropic.Mag.twoMark q10 q25) :); have q229 := (fun (q226 : Tropic.Good q10 false false q19) => have q227 := (Tropic.Step.prod_left q10 q19 q20
     (q19 * q20) rfl q226 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q198) q44 q227 :) :); have q231 := (fun (q220 : ¬Tropic.Cmp q10 q15 q19 (W ^ 8)) => have q222 := (Tropic.Lin.ofSmall _ _ false _ false _ _ q210 q220 :);
     have q225 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 32799 8)) q222 (Tropic.Pack.spot (Nat.pow 32799 38)) (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q223 q224) :); (Tropic.Lin.finish q10 q23 false q19 false (Tropic.Pack.spot
     (Nat.pow 32799 3)) (Tropic.spot_intro q10 q23 3 q19 32799 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32799 38)) (Tropic.Pack.spot (Nat.pow 32799 8))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 32799 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32799 8)) (Tropic.Pack.spot (Nat.pow 32799 38)))) (Tropic.Lin.plus _ _ _ _ _ q221 _ q225) 0 (@Tropic.checked q10 q23 _ 32799 rfl rfl) q229 :) :);
     have q232 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q23 3 q19 32799 rfl rfl) _ _ q210 (Classical.byContradiction q231) q229 (Tropic.Mag.twoMark q10 q25) :); have q233 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.times q10 q23 q25 _ (@Tropic.Mag.weak q10 q23 q25 q15 q21 _ (Tropic.spot_intro q10 q23 6 q21 32799 rfl rfl) _ _ (@Tropic.spot_intro q10 q23 9 _ 32799 rfl rfl) (@Tropic.Step.cost_lb q10 q21) q206
     (Tropic.Mag.twoMark q10 q25)) 8192) _ (Tropic.Mag.plus _ _ _ _ q219 _ q232) :); have q234 := (Tropic.Mag.plus _ _ _ _ q209 _ (Tropic.Mag.plus _ _ _ _ q218 _ q233) :); have q236 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q10 q23 0 q11 32799 rfl rfl) _ _ q24 q18 q13 _ q234 q235 :); have q246 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q236 q241) q245 :); have q253 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q246 q250) q252 :); (Tropic.Mag.finish _ _ q253 :)
   exact Classical.byContradiction q254)

theorem info_pow_two (n : ℕˢ) : info (HFin (2 ^ n)) = n * hlog 2 := by
  (suffices q0 : ∀ (n : ℕ), Real.log (Nat.cast (Nat.card (Fin (Nat.cast (nat_lit 2) ^ n)))) = Nat.cast n * Real.log (Nat.cast (nat_lit 2)) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let q5 := HFin (2 ^ n)
      let q6 := hcard q5
      have q16 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast n) (hlog 2)
      have q28 := fun (q1 : ShelfModel.Stage) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ (Nat.cast 2)) :);
        have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 2) _ q20 :); have q26 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 n) _
        (@Transfer.Prog.models_push q1 _ _ _ _ n _ q2 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ _)) q3) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ (2 ^ n) _ (fun i => Nat.cast 2 ^ q2 i) (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q5 _ (fun i => Fin (Nat.cast 2 ^ q2 i)) (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 q5) _ q10 :); have q12 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ q6 _ (fun i => Nat.card (Fin (Nat.cast 2 ^ q2 i))) (@Transfer.Prog.models_empty q1) q11 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q6) _ q12 :);
        have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast q6) _ (fun i => Nat.cast (Nat.card (Fin (Nat.cast 2 ^ q2 i)))) (@Transfer.Prog.models_empty q1) q13 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _
        (hlog._proof_1 (hnatCast q6)) _ q14 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast n) _ (fun i => Nat.cast (q2 i)) (@Transfer.Prog.models_empty q1) q18 :);
        have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hlog 2) _ (fun i => Real.log (Nat.cast 2)) q19 q21 :); have q23 := (Transfer.tr_eq _ _ (info q5) _ _ _ q15 (Transfer.Prog.rep_read _ _ _ _ _ q16 _ q22) :);
        have q25 := (Transfer.finish _ _ q23 (fun (q24 : ShelfModel.Sample) => q0 (q2 q24)) :); (Transfer.doneBase q1 _ q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q26 :)
      exact Transfer.doneClose _ _ q28); clear n; intro n); simp [Real.log_pow]

theorem info_bank : info Bank = Radio.slips * ((flips * hlog 2) * 4) := by
  rw [Bank, info_array, info_prod, info_prod, fin_card, Coin, info_pow_two]
  ring

theorem info_feed : info (Feed E) ≺ Q 1101000 := by
  rw [Feed, info_prod, info_bank]
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 : (Hy ℝ) := hnatCast slips
   let q4 : (Hy ℝ) := hnatCast flips
   let q5 := hlog 2
   let q6 := q4 * q5
   have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
   let q8 := q6 * 4
   let q9 := q3 * q8
   let q10 := info (Packet E) + q9
   have q12 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q13 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q12 }
   let q14 := Tropic.Step.one q13
   have q16 := fun (q11 : Tropic.Good q13 false false q14) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q11)
   let q18 := Tropic.Step.two q13
   have q19 := Tropic.Op.scaleMul _ _ _ _ _ _ (Tropic.Op.flipMul q13 q6 4 q8 rfl) (Tropic.Op.castRow q13 4)
   let q20 := Tropic.Op.sub q13 q5 q14
   let q21 := Q 891
   let q22 := Tropic.Op.inv q13 2
   let q23 : (Tropic.Basis q13) := { base := 29, env := Tropic.fork q13 10 (Tropic.fork q13 4 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => q14) fun h => Q 1101000) (Tropic.fork q13 2 (fun h => q4) (Tropic.fork q13 3 (fun h => q5)
                                       fun h => q6))) (Tropic.fork q13 7 (Tropic.fork q13 5 (fun h => q3) (Tropic.fork q13 6 (fun h => q8) fun h => q9)) (Tropic.fork q13 8 (fun h => q10) (Tropic.fork q13 9 (fun h => Tropic.Step.cost q13
                                       (Q 975)) fun h => Q 975)))) (Tropic.fork q13 15 (Tropic.fork q13 12 (Tropic.fork q13 11 (fun h => Tropic.Step.cost q13 (Q 1100000)) fun h => Q 1100000) (Tropic.fork q13 13 (fun h => q20)
     (Tropic.fork q13 14 (fun h => hlog (hnatCast (hcard (Packet E)))) fun h => q21))) (Tropic.fork q13 18 (Tropic.fork q13 16 (fun h => Tropic.Step.cost q13 q21) (Tropic.fork q13 17 (fun h => Tropic.Op.sub q13 q3 (Q 1100000)) fun h =>
     Tropic.Op.sub q13 q4 (Q 975))) (Tropic.fork q13 19 (fun h => q22) (Tropic.fork q13 20 (fun h => 1 / 2) fun h => Tropic.Op.sub q13 (1 / 2) q5)))) }
   have q24 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q13 q23 6 q8 29 rfl rfl) _ _ (Tropic.spot_intro q13 q23 4 q6 29 rfl rfl) _ _ q19
   have q25 := Tropic.Lin.ofZero _ _ false q8 _ (Tropic.Lin.rzNeg _ _ _ q24)
   have q30 := Tropic.Lin.ofZero _ _ false q10 _ (@Tropic.Lin.rzNeg q13 q23 _ (@Tropic.Lin.radd q13 q23 _ _ (@Tropic.spot_intro q13 q23 14 _ 29 rfl rfl) q9 _ (@Tropic.spot_intro q13 q23 7 q9 29 rfl rfl) q10 _
     (Tropic.spot_intro q13 q23 8 q10 29 rfl rfl) rfl))
   have q31 := Tropic.spot_intro q13 q23 14 (hlog (hnatCast (hcard (Packet E)))) 29 rfl rfl
   have q33 := Tropic.spot_intro q13 q23 1 (Q 1101000) 29 rfl rfl
   have q36 := @Nat.le_of_ble_eq_true (Nat.succ 1100000) 1101000 rfl
   have q37 := @Iff.mp _ (¬Tropic.Cmp q13 (Q 1100000) (Q 1101000) q14) (@Iff.refl _) (Q_gap q36)
   have q38 := Tropic.Mag.twoMark q13 (Tropic.Mag.join q13 (Tropic.Mag.join q13 (Q 1100000) q21) (Q 975))
   have q42 := Tropic.spot_intro q13 q23 16 (Tropic.Step.cost q13 q21) 29 rfl rfl
   have q43 := Tropic.Mag.rootMark q13 (Tropic.Mag.join q13 (Tropic.Mag.join q13 (Q 1100000) q21) (Q 975))
   have q44 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q43)
   have q47 := fun (q45 : Tropic.Good q13 false false q21) => @Iff.mp (0 < q21) (¬Tropic.Good q13 true true q21) (Tropic.Op.ltNot q13 (Tropic.Step.zero q13) q21) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q13 q21 true q45)
   have q48 := Tropic.Mag.weak _ _ _ q18 _ _ (Tropic.spot_intro q13 q23 15 q21 29 rfl rfl) _ _ q42 (Tropic.Step.cost_lb q13 q21) q47 q38
   have q51 := Tropic.checked q13 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 14))))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 16))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 15)))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 29 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8)))))))) 29 rfl rfl
   have q53 := Q_gap (@Nat.le_of_ble_eq_true (Nat.succ 891) 975 rfl)
   have q54 := @Iff.mp _ (¬Tropic.Cmp q13 q21 (Q 975) q14) (@Iff.refl _) q53
   have q55 := Tropic.Mag.weak _ _ _ q18 _ _ (Tropic.spot_intro q13 q23 10 (Q 975) 29 rfl rfl) _ _ (@Tropic.spot_intro q13 q23 9 _ 29 rfl rfl) (Tropic.Step.cost_lb q13 (Q 975)) (Tropic.Step.cmp_z _ _ _ _ q54) q38
   have q56 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q13 q23 _ _ _ (@Tropic.spot_intro q13 q23 9 _ 29 rfl rfl) (@Tropic.Mag.rightMark q13 _ _ _ q43)) _ q55
   have q57 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 q23 _ _ (@Tropic.Mag.ofOne q13 q23 _ (Tropic.spot_intro q13 q23 0 q14 29 rfl rfl))) _ q56
   have q58 := Tropic.checked q13 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10))))))) 29 rfl rfl
   have q59 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q23 0 q14 29 rfl rfl) _ _ (Tropic.spot_intro q13 q23 10 (Q 975) 29 rfl rfl) q54 q16 _ q57 q58
   have q60 := Tropic.spot_intro q13 q23 12 (Q 1100000) 29 rfl rfl
   have q61 := @Nat.le_of_ble_eq_true (Nat.succ 975) 1100000 rfl
   have q62 := @Iff.mp _ (¬Tropic.Cmp q13 (Q 975) (Q 1100000) q14) (@Iff.refl _) (Q_gap q61)
   have q63 := Tropic.Mag.weak _ _ _ q18 _ _ q60 _ _ (@Tropic.spot_intro q13 q23 11 _ 29 rfl rfl) (Tropic.Step.cost_lb q13 (Q 1100000)) (Tropic.Step.cmp_z _ _ _ _ q62) q38
   have q64 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q13 q23 _ _ _ (@Tropic.spot_intro q13 q23 11 _ 29 rfl rfl) (@Tropic.Mag.leftMark q13 _ _ q21 (Tropic.Mag.leftMark _ _ _ _ q43))) _ q63
   have q65 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 q23 _ _ (@Tropic.Mag.ofOne q13 q23 _ (Tropic.spot_intro q13 q23 0 q14 29 rfl rfl))) _ q64
   have q66 := Tropic.checked q13 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))))))) 29 rfl rfl
   have q67 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q23 0 q14 29 rfl rfl) _ _ q60 q62 q16 _ q65 q66
   let q81 := Tropic.Mag.join q13 (Q 1100000) (Q 975)
   have q85 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q13 q81)
   have q86 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q13 q23 9 _ 29 rfl rfl) q85
   have q87 := Tropic.Mag.plus _ _ _ _ q86 _ (@Tropic.Mag.plus q13 q23 q81 _ (@Tropic.Mag.weak q13 q23 q81 q18 _ _ (Tropic.spot_intro q13 q23 10 (Q 975) 29 rfl rfl) _ _ (@Tropic.spot_intro q13 q23 9 _ 29 rfl rfl) (Tropic.Step.cost_lb q13
     (Q 975)) (Tropic.Step.cmp_z _ _ _ _ q54) (Tropic.Mag.twoMark q13 q81)) _ (@Tropic.Mag.marked q13 q23 q81 _ _ (@Tropic.spot_intro q13 q23 11 _ 29 rfl rfl) (@Tropic.Mag.leftMark q13 q81 _ _ (Tropic.Mag.rootMark q13 q81))))
   have q90 := Tropic.spot_intro q13 q23 17 (Tropic.Op.sub q13 q3 (Q 1100000)) 29 rfl rfl
   have q91 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q13 q3 _) slips_cast)
   have q108 := Tropic.spot_intro q13 q23 18 (Tropic.Op.sub q13 q4 (Q 975)) 29 rfl rfl
   have q109 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q13 q4 _) flips_cast)
   have q123 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q13 2)
   have q124 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q13 q23 19 q22 29 rfl rfl) _ _ (Tropic.spot_intro q13 q23 0 q14 29 rfl rfl) _ _ q123
   have q125 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q13 q23 13 q20 29 rfl rfl) _ _ (Tropic.spot_intro q13 q23 0 q14 29 rfl rfl) _ _ (Tropic.spot_intro q13 q23 3 q5 29 rfl rfl) (Tropic.Op.subRow q13 q5 q14)
   have q126 := Tropic.Lin.ofZero _ _ false q5 _ (Tropic.Lin.rzPlus _ _ _ q124 _ q125)
   have q135 := Tropic.checked q13 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 19)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 29 0)) 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 19))) 2))) 29 rfl rfl
   have q137 := fun (q132 : ¬Tropic.Cmp q13 q18 q22 q14) => have q133 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q13 q23 0 q14 29 rfl rfl) q132 :); have q134 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero q13 q23 _ q22 _ (@Tropic.Lin.rzNeg q13 q23 _ q124)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))) q133 :);
     (Tropic.Lin.finish q13 q23 true q22 true (Tropic.Pack.spot (Nat.pow 29 19)) (Tropic.spot_intro q13 q23 19 q22 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 19)) 2)
        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 0)) 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))) q134 1 q135 (Tropic.Op.scalePos _ _ _ _ q123) :)
   have q140 := fun (q138 : Tropic.Good q13 false false q22) => Tropic.Op.scalePos _ _ _ _ q123 (Tropic.Step.of_zero _ _ true q138)
   have q141 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q23 19 q22 29 rfl rfl) _ _ (Tropic.spot_intro q13 q23 0 q14 29 rfl rfl) (Classical.byContradiction q137) q140 (Tropic.Mag.twoMark q13 q81)
   have q145 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q13 q23 0 q14 29 rfl rfl)
   have q146 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q81 _ q145) _ (@Tropic.Mag.plus q13 q23 q81 _ (@Tropic.Mag.marked q13 q23 q81 _ _ (@Tropic.spot_intro q13 q23 11 _ 29 rfl rfl) (@Tropic.Mag.leftMark q13 q81 _ _
     (Tropic.Mag.rootMark q13 q81))) _ (@Tropic.Mag.weak q13 q23 q81 q18 _ _ q60 _ _ (@Tropic.spot_intro q13 q23 11 _ 29 rfl rfl) (Tropic.Step.cost_lb q13 (Q 1100000)) (Tropic.Step.cmp_z _ _ _ _ q62) (Tropic.Mag.twoMark q13 q81)))
   have q147 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q23 0 q14 29 rfl rfl) _ _ q60 q62 q16 _ q146 q66
   have q158 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q13 q14 2) (Tropic.Op.oneRow q13)
   have q159 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q13 q23 20 (1 / 2) 29 rfl rfl) _ _ (Tropic.spot_intro q13 q23 19 q22 29 rfl rfl) _ _ q158
   have q160 := Tropic.Lin.rzPlus _ _ _ q124 _ (Tropic.Lin.rzTimes _ _ _ q159 2)
   have q161 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q13 q23 _ (@Tropic.Lin.radd q13 q23 _ _ (@Tropic.spot_intro q13 q23 21 _ 29 rfl rfl) q5 _ (Tropic.spot_intro q13 q23 3 q5 29 rfl rfl) _ _ (Tropic.spot_intro q13 q23 20
     (1 / 2) 29 rfl rfl) (@Tropic.Op.subRow q13 _ q5)) 2) _ (@Tropic.Lin.rzTimes q13 q23 _ q125 2)
   have q162 := Tropic.Lin.ofZero _ _ true q20 _ (Tropic.Lin.rzPlus _ _ _ q160 _ q161)
   have q164 := Tropic.spot_intro q13 q23 21 (Tropic.Op.sub q13 (1 / 2) q5) 29 rfl rfl
   have q165 := @Iff.mp _ (Tropic.Good q13 true true (Tropic.Op.sub q13 (1 / 2) q5)) (Tropic.Op.leSub q13 (1 / 2) q5) (@And.left _ _ hlog_two)
   have q166 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 21))) (Tropic.Lin.ofGood _ _ _ q20 _ _ _ q164 q165) 2
   have q178 := Tropic.checked q13 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.Pack.spot (Nat.pow 29 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5))
     (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11)))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 29 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 29 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 13)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 29 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13))))))))) 29 rfl rfl
   have q181 := fun (q1 : ¬Much 2 q10 (Q 1101000)) => have q35 := (fun (q34 : ¬Tropic.Cmp q13 q18 (Q 1101000) q10) => q1 (@Iff.mpr _ _ (@Iff.refl _) q34) :); have q39 := (Tropic.Mag.weak _ _ _ _ _ _ q33 _ _
     (Tropic.spot_intro q13 q23 8 q10 29 rfl rfl) (Classical.byContradiction q35) (Tropic.Step.cmp_z _ _ _ _ q37) q38 :); have q69 := (fun (q32 : Tropic.Cmp q13 q18 q10 (hlog (hnatCast (hcard (Packet E))))) =>
     have q40 := (Tropic.Mag.plus _ _ _ _ q39 _ (@Tropic.Mag.strong q13 q23 _ q18 _ _ q31 q21 _ (@Tropic.spot_intro q13 q23 15 q21 29 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@info_packet_bound E)) (@Tropic.Step.cmp_link q13 q18 q10 _ q32
     (@Tropic.Step.cmp_link q13 q18 _ q10 (Classical.byContradiction q35) (Tropic.Step.cmp_z _ _ _ _ q37)))) :); have q41 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 q23 _ _ (@Tropic.Mag.ofOne q13 q23 _
     (Tropic.spot_intro q13 q23 0 q14 29 rfl rfl))) _ q40 :); have q49 := (Tropic.Mag.plus _ _ _ _ q48 _ (@Tropic.Mag.weak q13 q23 _ q18 q10 _ (Tropic.spot_intro q13 q23 8 q10 29 rfl rfl) _ _ q31 q32 (@Tropic.Step.cmp_link q13 q18 _ q10
     (Classical.byContradiction q35) (Tropic.Step.cmp_z _ _ _ _ q37)) q38) :); have q50 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q42 q44) _ q49 :); have q52 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q13 q23 0 q14 29 rfl rfl) _ _ q33 q37 q16 _ (Tropic.Mag.plus _ _ _ _ q41 _ q50) q51 :); have q68 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q52 q59) q67 :); (Tropic.Mag.finish _ _ q68 :) :);
     have q72 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q35) (Tropic.Step.cmp_z _ _ _ _ q37) :); have q74 := (fun (q29 : ¬Tropic.Cmp q13 q18 q10 q9) => have q70 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q13 q23 7 q9 29 rfl rfl) q29 :); have q71 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 14)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q31 q69) (Tropic.Pack.spot (Nat.pow 29 7)) q70 :);
     (Tropic.Lin.finish q13 q23 false q10 false (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.spot_intro q13 q23 8 q10 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 14))
     (Tropic.Pack.spot (Nat.pow 29 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 14)) (Tropic.Pack.spot (Nat.pow 29 7)))) (Tropic.Lin.plus _ _ _ _ _ q30 _ q71) 0
     (@Tropic.checked q13 q23 _ 29 rfl rfl) q72 :) :); have q76 := (fun (q28 : Tropic.Good q13 false false q8) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q74) q72 (Tropic.Step.prod_right q13 q3 q8 q9 rfl q28) :);
     have q78 := (fun (q17 : ¬Tropic.Cmp q13 q18 q8 q6) => have q26 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q13 q23 4 q6 29 rfl rfl) q17 :); have q27 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 29 4))) q26 4 :); (Tropic.Lin.finish q13 q23 false q8 true (Tropic.Pack.spot (Nat.pow 29 6)) (@Tropic.spot_intro q13 _ 6 q8 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 29 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 4)) 4)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))) 4)) (Tropic.Lin.plus _ _ _ _ _ q25 _ q27) 0
     (@Tropic.checked q13 q23 _ 29 rfl rfl) q76 :) :); have q79 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q78) q76 :); have q80 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q13 q23 2 q4 29 rfl rfl) _ _
     (Tropic.spot_intro q13 q23 3 q5 29 rfl rfl) _ _ (Tropic.spot_intro q13 q23 4 q6 29 rfl rfl) (@Eq.refl (Obj.El (fixed ℝ)) q6) q79 :); have q82 := (Tropic.Mag.weak _ _ _ _ _ _ q33 _ _ (Tropic.spot_intro q13 q23 8 q10 29 rfl rfl)
     (Classical.byContradiction q35) (Tropic.Step.cmp_z _ _ _ _ q37) (Tropic.Mag.twoMark q13 q81) :); have q83 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 q23 q81 _ (@Tropic.Mag.ofMul q13 q23 q3 _
     (@Tropic.spot_intro q13 q23 5 q3 29 rfl rfl) q8 _ (Tropic.spot_intro q13 q23 6 q8 29 rfl rfl) q9 _ (Tropic.spot_intro q13 q23 7 q9 29 rfl rfl) rfl (@Tropic.Step.cmp_link q13 q18 q10 q9 (Classical.byContradiction q74) q72))) _ q82 :);
     have q84 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q81 _ q80) _ q83 :); have q88 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q23 8 q10 29 rfl rfl) _ _ (Tropic.spot_intro q13 q23 7 q9 29 rfl rfl)
     (Classical.byContradiction q74) q72 (Tropic.Mag.twoMark q13 q81) :); have q97 := (fun (q94 : Tropic.Good q13 true true q3) => have q95 := (Tropic.Step.sign_zero q13 q3 (trop_hnatCast slips) q94 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q74) q72 (Tropic.Step.prod_left q13 q3 q8 q9 rfl q95) :) :); have q99 := (fun (q89 : ¬Tropic.Cmp q13 q18 q3 (Q 1100000)) => have q92 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 29 12))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q60 q89) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 17))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q90 q91) :); have q93 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero q13 q23 _ q3 _ (@Tropic.Lin.radd q13 q23 _ _ (@Tropic.spot_intro q13 q23 17 _ 29 rfl rfl) _ _ q60 q3 _ (Tropic.spot_intro q13 q23 5 q3 29 rfl rfl) (@Tropic.Op.subRow q13 q3 _))) _ q92 :);
     (Tropic.Lin.finish q13 q23 true q3 true (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.spot_intro q13 q23 5 q3 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 17)) (Tropic.Pack.spot
     (Nat.pow 29 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 17))))) q93 0
     (@Tropic.checked q13 q23 _ 29 rfl rfl) q97 :) :); have q102 := (fun (q100 : Tropic.Good q13 false false q3) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q74) q72 (Tropic.Step.prod_left q13 q3 q8 q9 rfl q100) :);
     have q103 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q23 5 q3 29 rfl rfl) _ _ q60 (Classical.byContradiction q99) q102 (Tropic.Mag.twoMark q13 q81) :); have q104 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.weak q13 q23 q81 q18 _ _ q60 _ _ (@Tropic.spot_intro q13 q23 11 _ 29 rfl rfl) (Tropic.Step.cost_lb q13 (Q 1100000)) (Tropic.Step.cmp_z _ _ _ _ q62) (Tropic.Mag.twoMark q13 q81)) _ (Tropic.Mag.plus _ _ _ _ q88 _ q103) :);
     have q105 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q23 6 q8 29 rfl rfl) _ _ (Tropic.spot_intro q13 q23 4 q6 29 rfl rfl) (Classical.byContradiction q78) q76 (Tropic.Mag.twoMark q13 q81) :); have q115 := (fun
     (q112 : Tropic.Good q13 true true q4) => have q113 := (Tropic.Step.sign_zero q13 q4 (trop_hnatCast flips) q112 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q78) q76 (Tropic.Step.prod_left q13 q4 q5 q6 rfl q113) :) :);
     have q117 := (fun (q106 : ¬Tropic.Cmp q13 q18 q4 (Q 975)) => have q107 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q13 q23 10 (Q 975) 29 rfl rfl) q106 :); have q110 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 29 10))) q107 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 18))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q108 q109) :); have q111 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q13 q23 _ q4 _
     (@Tropic.Lin.radd q13 q23 _ _ (@Tropic.spot_intro q13 q23 18 _ 29 rfl rfl) _ _ (Tropic.spot_intro q13 q23 10 (Q 975) 29 rfl rfl) q4 _ (Tropic.spot_intro q13 q23 2 q4 29 rfl rfl) (@Tropic.Op.subRow q13 q4 _))) _ q110 :);
     (Tropic.Lin.finish q13 q23 true q4 true (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.spot_intro q13 q23 2 q4 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 18)) (Tropic.Pack.spot
     (Nat.pow 29 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 18))))) q111 0
     (@Tropic.checked q13 q23 _ 29 rfl rfl) q115 :) :); have q120 := (fun (q118 : Tropic.Good q13 false false q4) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q78) q76 (Tropic.Step.prod_left q13 q4 q5 q6 rfl q118) :);
     have q121 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q23 2 q4 29 rfl rfl) _ _ (Tropic.spot_intro q13 q23 10 (Q 975) 29 rfl rfl) (Classical.byContradiction q117) q120 (Tropic.Mag.twoMark q13 q81) :); have q130 := (fun
     (q128 : Tropic.Good q13 false false q5) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q78) q76 (Tropic.Step.prod_right q13 q4 q5 q6 rfl q128) :); have q149 := (fun (q127 : Tropic.Cmp q13 q18 q5 q22) =>
     have q131 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q23 3 q5 29 rfl rfl) _ _ (Tropic.spot_intro q13 q23 19 q22 29 rfl rfl) q127 q130 (Tropic.Mag.twoMark q13 q81) :); have q142 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q105 _ q121) _ (Tropic.Mag.plus _ _ _ _ q131 _ q141) :); have q143 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q84 _ q87) _ (Tropic.Mag.plus _ _ _ _ q104 _ q142) :);
     have q144 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q23 0 q14 29 rfl rfl) _ _ q33 q37 q16 _ q143 (@Tropic.checked q13 q23 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q144 q147) :) :);
     have q150 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q13 q23 19 q22 29 rfl rfl) q149 :); have q151 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 19))) q150 2 :); have q155 := (fun
     (q122 : ¬Tropic.Cmp q13 q18 q5 q20) => have q152 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q13 q23 13 q20 29 rfl rfl) q122 :); have q153 := (Tropic.Lin.plus _ _ _ _ _ q151 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 29 13))) q152 :); (Tropic.Lin.finish q13 q23 false q5 true (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.spot_intro q13 q23 3 q5 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 29 19)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 0)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 13)) (Tropic.Pack.spot (Nat.pow 29 0)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 19))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13)))))
     (Tropic.Lin.plus _ _ _ _ _ q126 _ q153) 0 (@Tropic.checked q13 q23 _ 29 rfl rfl) q130 :) :); have q156 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q23 3 q5 29 rfl rfl) _ _ (Tropic.spot_intro q13 q23 13 q20 29 rfl rfl)
     (Classical.byContradiction q155) q130 (Tropic.Mag.twoMark q13 q81) :); have q171 := (fun (q168 : Tropic.Good q13 true false q20) => have q169 := (Tropic.Step.sign_zero _ _ q168 (@Iff.mp _ _ (@Tropic.Op.leSub q13 q5 q14)
     (@And.right _ _ hlog_two)) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q155) q130 q169 :) :); have q173 := (fun (q157 : ¬Tropic.Cmp q13 q18 q20 q14) => have q163 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q13 q23 0 q14 29 rfl rfl) q157 :); have q167 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))) q163 _ q166 :); (Tropic.Lin.finish q13 q23 true q20 false (Tropic.Pack.spot
     (Nat.pow 29 13)) (Tropic.spot_intro q13 q23 13 q20 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 19)) 2) (Tropic.Pack.swap (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 29 0)) 1))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 20)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 19)) 1))) 2)) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 21)) (Tropic.Pack.spot (Nat.pow 29 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 20)))) 2) (Tropic.Pack.times (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 13)) (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3)))) 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 21))) 2))) (Tropic.Lin.plus _ _ _ _ _ q162 _ q167) 1 (@Tropic.checked q13 q23 _ 29 rfl rfl) q171 :) :); have q174 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q155) q130 :); have q175 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q23 13 q20 29 rfl rfl) _ _ (Tropic.spot_intro q13 q23 0 q14 29 rfl rfl) (Classical.byContradiction q173) q174
     (Tropic.Mag.twoMark q13 q81) :); have q176 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q105 _ q121) _ (Tropic.Mag.plus _ _ _ _ q156 _ q175) :); have q177 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q84 _ q87) _
     (Tropic.Mag.plus _ _ _ _ q104 _ q176) :); have q179 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q23 0 q14 29 rfl rfl) _ _ q33 q37 q16 _ q177 q178 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q179 q147) :)
   exact Classical.byContradiction q181)

theorem info_stock_eq :
    info (Feedstock E) = info (Feed E) + rooms * info (Feed E) := by
  rw [← show hcard (HFin rooms) = rooms from fin_card _, ← info_array, ← info_prod]
  (suffices q0 : ∀ (capture : Rack) (capture_1 : EC.Job E), Real.log (Nat.cast (Nat.card (Rack.Radio.Feedstock capture capture_1))) = Real.log (Nat.cast (Nat.card ((Rack.Packet capture capture_1 × (Fin capture.radio.slips → (Fin (Nat.cast
     (nat_lit 2) ^ capture.radio.flips) × Fin (Nat.cast (nat_lit 2) ^ capture.radio.flips)) × Fin (Nat.cast (nat_lit 2) ^ capture.radio.flips) × Fin (Nat.cast
     (nat_lit 2) ^ capture.radio.flips))) × (Fin capture.radio.rooms → Rack.Packet capture capture_1 × (Fin capture.radio.slips → (Fin (Nat.cast (nat_lit 2) ^ capture.radio.flips) × Fin (Nat.cast (nat_lit 2) ^ capture.radio.flips)) × Fin
     (Nat.cast (nat_lit 2) ^ capture.radio.flips) × Fin (Nat.cast (nat_lit 2) ^ capture.radio.flips)))))) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q6 := hcard (Feedstock E)
      let q7 := GermKit.U.standard Type
      let q17 := ProdObj (Feed E) (Arr (HFin rooms) (Feed E))
      let q18 := hcard q17
      let q19 : (Hy ℝ) := hnatCast q18
      let q28 := ProdObj Coin Coin
      have q56 := fun (q1 : ShelfModel.Stage) => have q54 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (HFin slips) _ (fun i => Fin (q2 i).radio.slips) (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_readType q1 _ _ _ _
        (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_read q1 _ _ _ _ _ slips._proof_1 _ q8))) :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 flips) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ _))
        (@Transfer.Prog.rep_read q1 _ _ _ _ _ flips._proof_1 _ q8)) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (2 ^ flips) _ (fun i => Nat.cast 2 ^ (q2 i).radio.flips) (@Transfer.Prog.models_empty q1) q22 :);
        have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ Coin _ (fun i => Fin (Nat.cast 2 ^ (q2 i).radio.flips)) (@Transfer.Prog.models_empty q1) q24 :);
        have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ Coin _ (fun i => Fin (Nat.cast 2 ^ (q2 i).radio.flips)) q25 q24 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q26 :);
        have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q28 _ (fun i => Fin (Nat.cast 2 ^ (q2 i).radio.flips) × Fin (Nat.cast 2 ^ (q2 i).radio.flips)) (@Transfer.Prog.models_empty q1) q27 :);
        have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q28 _ (fun i => Fin (Nat.cast 2 ^ (q2 i).radio.flips) × Fin (Nat.cast 2 ^ (q2 i).radio.flips)) q29 q27 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (ProdObj q28 q28) _ (fun i => (Fin (Nat.cast 2 ^ (q2 i).radio.flips) × Fin (Nat.cast 2 ^ (q2 i).radio.flips)) × Fin
        (Nat.cast 2 ^ (q2 i).radio.flips) × Fin (Nat.cast 2 ^ (q2 i).radio.flips)) q21 q31 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q32 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _
        (HFin rooms) _ (fun i => Fin (q2 i).radio.rooms) (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1)
        (@Transfer.Prog.rep_read q1 _ _ _ _ _ rooms._proof_1 _ q8))) :); have q52 := (fun (q4 : ShelfModel.Sample → EC.Job E) (q5 : Rep q1 (job E) q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _
        (job E) _ q4 q8 q5 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Rack.Radio.Feedstock ρ.1.2 ρ.2) _ _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (Feedstock E) _ (fun i => Rack.Radio.Feedstock
        (q2 i) (q4 i)) (@Transfer.Prog.models_empty q1) q10 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (Feedstock E)) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q6 _ (fun i => Nat.card
        (Rack.Radio.Feedstock (q2 i) (q4 i))) (@Transfer.Prog.models_empty q1) q12 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q6) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ (hnatCast q6) _ (fun i => Nat.cast (Nat.card (Rack.Radio.Feedstock (q2 i) (q4 i)))) (@Transfer.Prog.models_empty q1) q14 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (hnatCast q6)) _ q15 :);
        have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (Packet E) _ (fun i => Rack.Packet (q2 i) (q4 i)) (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_readType q1 _ _ _ _ q9) :);
        have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ Bank _ (fun i => Fin (q2 i).radio.slips → (Fin (Nat.cast 2 ^ (q2 i).radio.flips) × Fin (Nat.cast 2 ^ (q2 i).radio.flips)) × Fin (Nat.cast 2 ^ (q2 i).radio.flips) × Fin
        (Nat.cast 2 ^ (q2 i).radio.flips)) q20 q33 :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (Feed E) _ (fun i => Rack.Packet (q2 i)
        (q4 i) × (Fin (q2 i).radio.slips → (Fin (Nat.cast 2 ^ (q2 i).radio.flips) × Fin (Nat.cast 2 ^ (q2 i).radio.flips)) × Fin (Nat.cast 2 ^ (q2 i).radio.flips) × Fin (Nat.cast 2 ^ (q2 i).radio.flips)))
        (@Transfer.Prog.models_empty q1) q35 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (Feed E) _ (fun i => Rack.Packet (q2 i) (q4 i) × (Fin (q2 i).radio.slips → (Fin (Nat.cast 2 ^ (q2 i).radio.flips) × Fin
        (Nat.cast 2 ^ (q2 i).radio.flips)) × Fin (Nat.cast 2 ^ (q2 i).radio.flips) × Fin (Nat.cast 2 ^ (q2 i).radio.flips))) q37 q35 :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q38 :);
        have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (Arr (HFin rooms) (Feed E)) _ (fun i => Fin (q2 i).radio.rooms → Rack.Packet (q2 i) (q4 i) × (Fin (q2 i).radio.slips → (Fin (Nat.cast 2 ^ (q2 i).radio.flips) × Fin
        (Nat.cast 2 ^ (q2 i).radio.flips)) × Fin (Nat.cast 2 ^ (q2 i).radio.flips) × Fin (Nat.cast 2 ^ (q2 i).radio.flips))) q36 q39 :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q40 :);
        have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q17 _ (fun i => (Rack.Packet (q2 i) (q4 i) × (Fin (q2 i).radio.slips → (Fin (Nat.cast 2 ^ (q2 i).radio.flips) × Fin (Nat.cast 2 ^ (q2 i).radio.flips)) × Fin
        (Nat.cast 2 ^ (q2 i).radio.flips) × Fin (Nat.cast 2 ^ (q2 i).radio.flips))) × (Fin (q2 i).radio.rooms → Rack.Packet (q2 i) (q4 i) × (Fin (q2 i).radio.slips → (Fin (Nat.cast 2 ^ (q2 i).radio.flips) × Fin
        (Nat.cast 2 ^ (q2 i).radio.flips)) × Fin (Nat.cast 2 ^ (q2 i).radio.flips) × Fin (Nat.cast 2 ^ (q2 i).radio.flips)))) (@Transfer.Prog.models_empty q1) q41 :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _
        (hcard._proof_1 q17) _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q18 _ (fun i => Nat.card ((Rack.Packet (q2 i) (q4 i) × (Fin (q2 i).radio.slips → (Fin (Nat.cast 2 ^ (q2 i).radio.flips) × Fin
        (Nat.cast 2 ^ (q2 i).radio.flips)) × Fin (Nat.cast 2 ^ (q2 i).radio.flips) × Fin (Nat.cast 2 ^ (q2 i).radio.flips))) × (Fin (q2 i).radio.rooms → Rack.Packet (q2 i) (q4 i) × (Fin (q2 i).radio.slips → (Fin
        (Nat.cast 2 ^ (q2 i).radio.flips) × Fin (Nat.cast 2 ^ (q2 i).radio.flips)) × Fin (Nat.cast 2 ^ (q2 i).radio.flips) × Fin (Nat.cast 2 ^ (q2 i).radio.flips))))) (@Transfer.Prog.models_empty q1) q43 :);
        have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q18) _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q19 _ (fun i => Nat.cast (Nat.card ((Rack.Packet (q2 i)
        (q4 i) × (Fin (q2 i).radio.slips → (Fin (Nat.cast 2 ^ (q2 i).radio.flips) × Fin (Nat.cast 2 ^ (q2 i).radio.flips)) × Fin (Nat.cast 2 ^ (q2 i).radio.flips) × Fin (Nat.cast 2 ^ (q2 i).radio.flips))) × (Fin
        (q2 i).radio.rooms → Rack.Packet (q2 i) (q4 i) × (Fin (q2 i).radio.slips → (Fin (Nat.cast 2 ^ (q2 i).radio.flips) × Fin (Nat.cast 2 ^ (q2 i).radio.flips)) × Fin (Nat.cast 2 ^ (q2 i).radio.flips) × Fin
        (Nat.cast 2 ^ (q2 i).radio.flips)))))) (@Transfer.Prog.models_empty q1) q45 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 q19) _ q46 :); have q48 := (Transfer.tr_eq _ _ (info (Feedstock E))
        (info q17) _ _ q16 q47 :); have q50 := (fun (q49 : ShelfModel.Sample) => q0 (q2 q49) (q4 q49) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q48 q50) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type
        (EC.Job E)) q52 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q54 :)
      exact Transfer.doneClose _ _ q56); intro capture capture); rfl

theorem info_stock : info (Feedstock E) ≺ Q 1200000 := by
  rw [info_stock_eq]; (set_option backward.isDefEq.respectTransparency false in
                       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                       let q3 : (Hy ℝ) := hnatCast rooms
                       let q4 := q3 * info (Feed E)
                       let q5 := info (Feed E) + q4
                       have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                       let q8 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                       have q10 := fun (q6 : Tropic.Good q8 false false (Tropic.Step.one q8)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q6)
                       let q12 := Tropic.Step.two q8
                       let q13 := hlog (hnatCast (hcard (Feed E)))
                       let q14 := Q 995
                       let q15 : (Tropic.Basis q8) := { base := 21, env := Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => Tropic.Step.one q8) fun h => Q 1200000) (Tropic.fork q8 2 (fun h => q3) (Tropic.fork q8 3 (fun h =>
                                                          q13) fun h => q4))) (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => q5) (Tropic.fork q8 6 (fun h => Q 1101000) fun h => Tropic.Step.cost q8 q14)) (Tropic.fork q8 8 (fun h => q14)
                         (Tropic.fork q8 9 (fun h => Tropic.Step.cost q8 (Q 1101000)) fun h => Tropic.Op.sub q8 q3 q14))) }
                       have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q15 3 q13 21 rfl rfl) _ _ (Tropic.spot_intro q8 q15 4 q4 21 rfl rfl) _ _ (Tropic.spot_intro q8 q15 5 q5 21 rfl rfl) (@Eq.refl (Obj.El (fixed ℝ)) q5)
                       have q17 := Tropic.Lin.ofZero _ _ false q5 _ (Tropic.Lin.rzNeg _ _ _ q16)
                       have q19 := Tropic.spot_intro q8 q15 0 (Tropic.Step.one q8) 21 rfl rfl
                       have q20 := Tropic.spot_intro q8 q15 1 (Q 1200000) 21 rfl rfl
                       have q21 := Tropic.Mag.ofUnit _ _ (Q 1101000) _ (Tropic.Mag.ofOne _ _ _ q19)
                       have q24 := @Nat.le_of_ble_eq_true (Nat.succ 1101000) 1200000 rfl
                       have q25 := @Iff.mp _ (¬Tropic.Cmp q8 (Q 1101000) (Q 1200000) (Tropic.Step.one q8)) (@Iff.refl _) (Q_gap q24)
                       have q27 := Tropic.spot_intro q8 q15 6 (Q 1101000) 21 rfl rfl
                       have q31 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q15 9 _ 21 rfl rfl) (Tropic.Mag.rootMark q8 (Q 1101000))
                       have q32 := @Nat.le_of_ble_eq_true (Nat.succ 995) 1101000 rfl
                       have q33 := @Iff.mp _ (¬Tropic.Cmp q8 q14 (Q 1101000) (Tropic.Step.one q8)) (@Iff.refl _) (Q_gap q32)
                       have q34 := Tropic.Mag.weak _ _ _ q12 _ _ q27 _ _ (@Tropic.spot_intro q8 q15 9 _ 21 rfl rfl) (Tropic.Step.cost_lb q8 (Q 1101000)) (Tropic.Step.cmp_z _ _ _ _ q33) (Tropic.Mag.twoMark q8 (Q 1101000))
                       have q37 := Tropic.checked q8 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                         (Nat.pow 21 0)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.swap
                         (Tropic.Pack.spot (Nat.pow 21 3)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.swap (Tropic.Pack.spot
                         (Nat.pow 21 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5)))))))) 21 rfl rfl
                       let q47 := Tropic.Mag.join q8 (Q 1101000) q14
                       have q54 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q8 q47)
                       have q55 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q15 7 _ 21 rfl rfl) q54
                       have q59 := fun (q57 : Tropic.Good q8 false false q14) => @Iff.mp (0 < q14) (¬Tropic.Good q8 true true q14) (Tropic.Op.ltNot q8 (Tropic.Step.zero q8) q14) (@And.left _ _ (@Q_large _))
                         (Tropic.Step.of_zero q8 q14 true q57)
                       have q60 := Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q8 q15 8 q14 21 rfl rfl) _ _ (@Tropic.spot_intro q8 q15 7 _ 21 rfl rfl) (Tropic.Step.cost_lb q8 q14) q59 (Tropic.Mag.twoMark q8 q47)
                       have q61 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q8 q47)
                       have q62 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q15 9 _ 21 rfl rfl) q61
                       have q66 := Tropic.spot_intro q8 q15 10 (Tropic.Op.sub q8 q3 q14) 21 rfl rfl
                       have q67 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q3 q14) rooms_cast)
                       have q83 := Tropic.checked q8 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                         (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))) (Tropic.Pack.plus
                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.swap (Tropic.Pack.spot
                         (Nat.pow 21 3)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))))
                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6)))) (Tropic.Pack.plus (Tropic.Pack.plus
                         (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))))))) 21 rfl rfl
                       have q85 := Tropic.Mag.ofUnit _ _ q47 _ (Tropic.Mag.ofOne _ _ _ q19)
                       have q86 := Tropic.Mag.plus _ _ _ _ q85 _ (@Tropic.Mag.plus q8 q15 q47 _ q62 _ (@Tropic.Mag.weak q8 q15 q47 q12 _ _ q27 _ _ (@Tropic.spot_intro q8 q15 9 _ 21 rfl rfl) (Tropic.Step.cost_lb q8 (Q 1101000))
                         (Tropic.Step.cmp_z _ _ _ _ q33) (Tropic.Mag.twoMark q8 q47)))
                       have q87 := Tropic.Mag.forceOut _ _ _ _ _ _ q19 _ _ q27 q33 q10 _ q86 (@Tropic.checked q8 q15 _ 21 rfl rfl)
                       have q89 := fun (q1 : ¬Much 2 q5 (Q 1200000)) => have q23 := (fun (q22 : ¬Tropic.Cmp q8 q12 (Q 1200000) q5) => q1 (@Iff.mpr _ _ (@Iff.refl _) q22) :); have q26 := (Tropic.Mag.weak _ _ _ _ _ _ q20 _ _
                         (Tropic.spot_intro q8 q15 5 q5 21 rfl rfl) (Classical.byContradiction q23) (Tropic.Step.cmp_z _ _ _ _ q25) (Tropic.Mag.twoMark q8 (Q 1101000)) :); have q28 := (Tropic.Step.cmp_link _ _ _ _
                         (Classical.byContradiction q23) (Tropic.Step.cmp_z _ _ _ _ q25) :); have q39 := (fun (q18 : Tropic.Cmp q8 q12 q5 q13) => have q29 := (Tropic.Mag.strong _ _ (Q 1101000) _ _ _
                         (Tropic.spot_intro q8 q15 3 q13 21 rfl rfl) _ _ q27 (@Iff.mp _ _ (@Iff.refl _) (@info_feed E)) (Tropic.Step.cmp_link _ _ _ _ q18 q28) :); have q30 := (Tropic.Mag.plus _ _ _ _ q21 _
                         (Tropic.Mag.plus _ _ _ _ q26 _ q29) :); have q35 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q15 5 q5 21 rfl rfl) _ _ (Tropic.spot_intro q8 q15 3 q13 21 rfl rfl) q18 q28 (Tropic.Mag.twoMark q8
                         (Q 1101000)) :); have q36 := (Tropic.Mag.plus _ _ _ _ q31 _ (Tropic.Mag.plus _ _ _ _ q34 _ q35) :); have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _ q19 _ _ q20 q25 q10 _ (Tropic.Mag.plus _ _ _ _ q30 _ q36) q37 :);
                         (Tropic.Mag.finish _ _ q38 :) :); have q40 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q15 3 q13 21 rfl rfl) q39 :); have q44 := (fun (q11 : ¬Tropic.Cmp q8 q12 q5 q4) =>
                         have q41 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q15 4 q4 21 rfl rfl) q11 :); have q42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 3)) q40 (Tropic.Pack.spot
                         (Nat.pow 21 4)) q41 :); (Tropic.Lin.finish q8 q15 false q5 false (Tropic.Pack.spot (Nat.pow 21 5)) (@Tropic.spot_intro q8 _ 5 q5 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                         (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 4))))
                         (Tropic.Lin.plus _ _ _ _ _ q17 _ q42) 0 (@Tropic.checked q8 q15 _ 21 rfl rfl) q28 :) :); have q45 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q44) q28 :); have q46 := (Tropic.Mag.ofMul _ _ _ _
                         (Tropic.spot_intro q8 q15 2 q3 21 rfl rfl) _ _ (Tropic.spot_intro q8 q15 3 q13 21 rfl rfl) _ _ (Tropic.spot_intro q8 q15 4 q4 21 rfl rfl) (@Eq.refl (Obj.El (fixed ℝ)) q4) q45 :); have q48 := (Tropic.Mag.plus _ _ _ _
                         (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.ofOne q8 _ _ (@Tropic.spot_intro q8 _ 0 _ 21 rfl rfl))) _ (Tropic.Mag.ofUnit _ _ q47 _ q46) :); have q49 := (Tropic.Mag.weak _ _ _ _ _ _ q20 _ _
                         (Tropic.spot_intro q8 q15 5 q5 21 rfl rfl) (Classical.byContradiction q23) (Tropic.Step.cmp_z _ _ _ _ q25) (Tropic.Mag.twoMark q8 q47) :); have q52 := (fun (q50 : Tropic.Good q8 false false q13) =>
                         Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q44) q28 (Tropic.Step.prod_right q8 q3 q13 q4 rfl q50) :); have q53 := (Tropic.Mag.strong _ _ q47 _ _ _ (Tropic.spot_intro q8 q15 3 q13 21 rfl rfl) _ _ q27
                         (@Iff.mp _ _ (@Iff.refl _) (@info_feed E)) q52 :); have q56 := (Tropic.Mag.plus _ _ _ _ q49 _ (Tropic.Mag.plus _ _ _ _ q53 _ q55) :); have q63 := (Tropic.Mag.weak _ _ _ _ _ _
                         (Tropic.spot_intro q8 q15 5 q5 21 rfl rfl) _ _ (Tropic.spot_intro q8 q15 4 q4 21 rfl rfl) (Classical.byContradiction q44) q28 (Tropic.Mag.twoMark q8 q47) :); have q73 := (fun (q70 : Tropic.Good q8 true true q3) =>
                         have q71 := (Tropic.Step.sign_zero q8 q3 (trop_hnatCast rooms) q70 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q44) q28 (Tropic.Step.prod_left q8 q3 q13 q4 rfl q71) :) :); have q75 := (fun
                         (q64 : ¬Tropic.Cmp q8 q12 q3 q14) => have q65 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q15 8 q14 21 rfl rfl) q64 :); have q68 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                         (Nat.pow 21 8))) q65 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q66 q67) :); have q69 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q15 _ q3 _
                         (@Tropic.Lin.radd q8 q15 _ _ (@Tropic.spot_intro q8 q15 10 _ 21 rfl rfl) q14 _ (Tropic.spot_intro q8 q15 8 q14 21 rfl rfl) q3 _ (Tropic.spot_intro q8 q15 2 q3 21 rfl rfl) (@Tropic.Op.subRow q8 q3 q14))) _ q68 :);
                         (Tropic.Lin.finish q8 q15 true q3 true (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.spot_intro q8 q15 2 q3 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 10))
                         (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                         (Nat.pow 21 10))))) q69 0 (@Tropic.checked q8 q15 _ 21 rfl rfl) q73 :) :); have q78 := (fun (q76 : Tropic.Good q8 false false q3) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q44) q28
                         (Tropic.Step.prod_left q8 q3 q13 q4 rfl q76) :); have q79 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q15 2 q3 21 rfl rfl) _ _ (Tropic.spot_intro q8 q15 8 q14 21 rfl rfl)
                         (Classical.byContradiction q75) q78 (Tropic.Mag.twoMark q8 q47) :); have q80 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q8 q15 q47 q12 _ _ q27 _ _ (@Tropic.spot_intro q8 q15 9 _ 21 rfl rfl)
                         (Tropic.Step.cost_lb q8 (Q 1101000)) (Tropic.Step.cmp_z _ _ _ _ q33) (Tropic.Mag.twoMark q8 q47)) _ (Tropic.Mag.plus _ _ _ _ q63 _ q79) :); have q81 := (Tropic.Mag.plus _ _ _ _
                         (Tropic.Mag.plus _ _ _ _ q60 _ q62) _ q80 :); have q82 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q48 _ q56) _ q81 :); have q84 := (Tropic.Mag.forceOut _ _ _ _ _ _ q19 _ _ q20 q25 q10 _ q82 q83 :);
                         (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q84 q87) :)
                       exact Classical.byContradiction q89)

theorem wordLength_eq :
    wordLength E = hnceil
      ((aepBatch : ℝˢ) * (info (Feedstock E) / hlog 2) + hsqrt aepBatch) := by
  (suffices q0 : ∀ (capture : Rack) (capture_1 : EC.Job E), Rack.Radio.wordLength capture capture_1 = ⌈Nat.cast capture.radio.aepBatch * (Real.log (Nat.cast (Nat.card (Rack.Radio.Feedstock capture capture_1))) / Real.log (Nat.cast
     (nat_lit 2))) + √(Nat.cast capture.radio.aepBatch)⌉₊ from (by
      set_option backward.isDefEq.respectTransparency false in
      let q9 := fixed ℝ
      let q10 : (Hy ℝ) := hnatCast aepBatch
      let q11 := Feedstock E
      have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let q13 := info q11 / hlog 2
      let q14 := q10 * q13
      let q15 := q14 + hsqrt q10
      have q16 := @instAddHy._proof_1 ℝ Real.instAdd q14 (hsqrt q10)
      have q20 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (info q11) (hlog 2)
      let q21 := hcard q11
      have q47 := fun (q1 : ShelfModel.Stage) => have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ (Nat.cast 2)) :);
        have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 2) _ q29 :); have q45 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ aepBatch _ (fun i => (q2 i).radio.aepBatch) (@Transfer.Prog.models_empty q1)
        (@Transfer.Prog.rep_read q1 _ _ _ _ _ aepBatch._proof_1 _ q6) :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast aepBatch) _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q9 _ q10 _ (fun i => Nat.cast (q2 i).radio.aepBatch) (@Transfer.Prog.models_empty q1) q18 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (hsqrt._proof_1 q10) _ q19 :); have q43 := (fun (q4 : ShelfModel.Sample → EC.Job E)
        (q5 : Rep q1 (job E) q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ (job E) _ q4 q6 q5 :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (wordLength._proof_1 E) _ q7 :);
        have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q11 _ (fun i => Rack.Radio.Feedstock (q2 i) (q4 i)) (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_readType q1 _ _ _ _ q7) :);
        have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 q11) _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q21 _ (fun i => Nat.card (Rack.Radio.Feedstock (q2 i) (q4 i)))
        (@Transfer.Prog.models_empty q1) q23 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q21) _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ (hnatCast q21) _ (fun i =>
        Nat.cast (Nat.card (Rack.Radio.Feedstock (q2 i) (q4 i)))) (@Transfer.Prog.models_empty q1) q25 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (hnatCast q21)) _ q26 :); have q28 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q9 _ (info q11) _ (fun i => Real.log (Nat.cast (Nat.card (Rack.Radio.Feedstock (q2 i) (q4 i))))) (@Transfer.Prog.models_empty q1) q27 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ (hlog 2) _ (fun i =>
        Real.log (Nat.cast 2)) q28 q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ q13 _ (fun i => Real.log (Nat.cast (Nat.card (Rack.Radio.Feedstock (q2 i) (q4 i)))) / Real.log (Nat.cast 2)) q19
        (Transfer.Prog.rep_read _ _ _ _ _ q20 _ q31) :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q10 q13) _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ q14 _ (fun i =>
        Nat.cast (q2 i).radio.aepBatch * (Real.log (Nat.cast (Nat.card (Rack.Radio.Feedstock (q2 i) (q4 i)))) / Real.log (Nat.cast 2))) (@Transfer.Prog.models_empty q1) q33 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _
        (hsqrt q10) _ (fun i => √(Nat.cast (q2 i).radio.aepBatch)) q34 q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ q15 _ (fun i => Nat.cast (q2 i).radio.aepBatch * (Real.log (Nat.cast (Nat.card (Rack.Radio.Feedstock
        (q2 i) (q4 i)))) / Real.log (Nat.cast 2)) + √(Nat.cast (q2 i).radio.aepBatch)) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q16 _ q36) :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _
        (hnceil._proof_1 q15) _ q37 :); have q39 := (Transfer.tr_eq _ _ (wordLength E) (hnceil q15) _ _ q8 q38 :); have q41 := (fun (q40 : ShelfModel.Sample) => q0 (q2 q40) (q4 q40) :); (Transfer.doneBase q1 _
        (Transfer.finish _ _ q39 q41) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (EC.Job E)) q43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q45 :)
      exact Transfer.doneClose _ _ q47); intro capture capture); rfl

private theorem ceil_add_one {x : ℝˢ} (h : 0 ≤ x) : (hnceil x : ℝˢ) ≤ x + 1 := by
  (suffices q0 : ∀ {x : ℝ}, 0 ≤ x → Nat.cast ⌈x⌉₊ ≤ x + 1 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q23 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q21 := (fun (q2 : ShelfModel.Sample → ℝ)
        (q3 : Rep q1 x q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q5 :); have q20 := (fun (q7 : Reidx q1)
        (q8 : ∀ (i : ShelfModel.Sample), 0 ≤ q2 (q7.run i)) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :);
        have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (hnceil._proof_1 x) _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hnceil x) _ (fun i => ⌈q2 (q7.run i)⌉₊) (@Transfer.Prog.models_empty q7.stage) q10 :);
        have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hnceil x)) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (hnceil x)) _ (fun i => Nat.cast ⌈q2
        (q7.run i)⌉₊) (@Transfer.Prog.models_empty q7.stage) q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) q9 (@Transfer.tr_std q7.stage ℝ 1) :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instAddHy._proof_1 ℝ Real.instAdd x 1) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (x + 1) _ (fun i => q2 (q7.run i) + 1) q13 q15 :); have q17 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q16 :); have q19 := (Transfer.finish _ _ q17 (fun (q18 : ShelfModel.Sample) => q0 (q8 q18)) :); (Transfer.doneBase q7.stage _ q19 :) :); (Transfer.dischargeProof _ _ _ h _ q6 q20 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q21 :)
      exact Transfer.doneClose _ _ q23); clear x h; intro x h); exact (Nat.ceil_lt_add_one h).le

set_option maxHeartbeats 4000000 in
theorem wordLength_bound : (wordLength E : ℝˢ) ≺ Q 1401000 := by
  have p : 0 ≤ (aepBatch : ℝˢ) * (info (Feedstock E) / hlog 2) + hsqrt aepBatch := by
    (set_option backward.isDefEq.respectTransparency false in
     let q2 : (Hy ℝ) := hnatCast aepBatch
     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q4 := hlog 2
     let q5 := info (Feedstock E) / q4
     let q6 := q2 * q5
     let q7 := hsqrt q2
     have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q9 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
     let q10 : (Obj.El (fixed ℝ)) := 1 / 2
     have q11 := Tropic.Op.scaleMul _ _ _ q10 _ _ (Tropic.Op.divRow q9 (Tropic.Step.one q9) 2) (Tropic.Op.oneRow q9)
     let q12 := Tropic.Op.inv q9 2
     let q13 := Tropic.Op.sub q9 q10 q4
     let q14 := Q 1400000
     let q15 := q7 ^ 2
     let q16 : (Tropic.Basis q9) := { base := 15, env := Tropic.fork q9 6 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q10) (Tropic.fork q9 1 (fun h => q12) fun h => q13)) (Tropic.fork q9 4 (Tropic.fork q9 3 (fun h => q4) fun h => q6)
                                        (Tropic.fork q9 5 (fun h => q7) fun h => q6 + q7))) (Tropic.fork q9 9 (Tropic.fork q9 7 (fun h => Tropic.Op.sub q9 q2 q14) (Tropic.fork q9 8 (fun h => q14) fun h => q2)) (Tropic.fork q9 11
       (Tropic.fork q9 10 (fun h => Tropic.Op.sub q9 (max q2 0) q2) fun h => max q2 0) (Tropic.fork q9 12 (fun h => Tropic.Op.sub q9 q15 (max q2 0)) fun h => q15))) }
     have q17 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q9 q16 0 q10 15 rfl rfl) _ _ (Tropic.spot_intro q9 q16 1 q12 15 rfl rfl) _ _ q11
     have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q16 2 q13 15 rfl rfl) _ _ (Tropic.spot_intro q9 q16 3 q4 15 rfl rfl) _ _ (Tropic.spot_intro q9 q16 0 q10 15 rfl rfl) (Tropic.Op.subRow q9 q10 q4)
     have q19 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q17 _ q18)
     have q21 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q9 2)
     have q23 := fun (q20 : ¬Tropic.Good q9 true false q12) => Tropic.Op.scalePos _ _ _ _ q21 (Tropic.Step.sign_cover _ _ q20)
     have q24 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ (Tropic.spot_intro q9 q16 1 q12 15 rfl rfl) (Classical.byContradiction q23)
     have q25 := @Iff.mp _ (Tropic.Good q9 true true q13) (Tropic.Op.leSub q9 q10 q4) (@And.left _ _ hlog_two)
     have q26 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ (Tropic.spot_intro q9 q16 2 q13 15 rfl rfl) q25
     have q27 := Tropic.Lin.plus q9 q16 true q4 (Tropic.Pack.spot (Nat.pow 15 1)) q24 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) q26
     have q30 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzNeg q9 q16 _ (@Tropic.Lin.radd q9 q16 q6 _ (@Tropic.spot_intro q9 q16 4 q6 15 rfl rfl) q7 _ (Tropic.spot_intro q9 q16 5 q7 15 rfl rfl) _ _
       (@Tropic.spot_intro q9 q16 6 _ 15 rfl rfl) rfl))
     have q36 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q16 _ (@Tropic.Lin.radd q9 q16 _ _ (@Tropic.spot_intro q9 q16 10 _ 15 rfl rfl) q2 _ (@Tropic.spot_intro q9 q16 9 q2 15 rfl rfl) _ _ (@Tropic.spot_intro q9 q16 11 _ 15 rfl rfl)
       (@Tropic.Op.subRow q9 _ q2))) _ (@Tropic.Lin.rzNeg q9 q16 _ (@Tropic.Lin.radd q9 q16 _ _ (@Tropic.spot_intro q9 q16 12 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q9 q16 11 _ 15 rfl rfl) q15 _ (@Tropic.spot_intro q9 q16 13 q15 15 rfl rfl)
       (@Tropic.Op.subRow q9 q15 _)))
     have q37 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q16 _ (@Tropic.Lin.radd q9 q16 _ _ (@Tropic.spot_intro q9 q16 7 _ 15 rfl rfl) q14 _ (Tropic.spot_intro q9 q16 8 q14 15 rfl rfl) q2 _ (@Tropic.spot_intro q9 q16 9 q2 15 rfl rfl)
       (@Tropic.Op.subRow q9 q2 q14))) _ q36
     have q38 := Tropic.spot_intro q9 q16 7 (Tropic.Op.sub q9 q2 q14) 15 rfl rfl
     have q39 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q9 q2 q14) aepBatch_cast)
     have q40 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q37) (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q38 q39)
     have q42 := @Iff.mp _ (Tropic.Good q9 false false (Tropic.Op.sub q9 q15 (max q2 0))) (Tropic.Op.eqSub q9 q15 (max q2 0)) (@And.right _ _ (@trop_hsqrt q2))
     have q43 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro q9 q16 12 _ 15 rfl rfl) (Tropic.Step.of_zero _ _ false q42)
     let q44 := Tropic.Step.zero q9
     have q45 := Tropic.Lin.ofGood _ _ true q14 false _ _ (@Tropic.spot_intro q9 q16 10 _ 15 rfl rfl) (Tropic.Op.maxX q9 q2 q44)
     have q46 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 10)) q45 (Tropic.Pack.spot (Nat.pow 15 12)) q43
     have q49 := fun (q35 : ¬Tropic.Cmp q9 (Tropic.Step.two q9) q14 q15) => have q41 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q16 13 q15 15 rfl rfl) q35 :); have q47 := (Tropic.Lin.plus q9 q16 true q14
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))) q41 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.Pack.spot (Nat.pow 15 12))) q46 :);
       (Tropic.Lin.finish q9 q16 true q14 true (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.spot_intro q9 q16 8 q14 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 10))
          (Tropic.Pack.spot (Nat.pow 15 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 12)) (Tropic.Pack.spot (Nat.pow 15 11)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))))))) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 10))
          (Tropic.Pack.spot (Nat.pow 15 12))))) (Tropic.Lin.plus _ _ _ _ _ q40 _ q47) 0 (@Tropic.checked q9 q16 _ 15 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q9 q44 q14) (@And.left _ _ (@Q_large _))) :)
     have q52 := fun (q50 : Tropic.Good q9 false false q14) => @Iff.mp (0 < q14) (¬Tropic.Good q9 true true q14) (Tropic.Op.ltNot q9 q44 q14) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q9 q14 true q50)
     have q56 := fun (q34 : Tropic.Good q9 true true q7) => have q53 := (Tropic.Step.sign_zero q9 q7 (@And.left _ _ (@trop_hsqrt q2)) q34 :); have q54 := (@Iff.mpr (Tropic.Good q9 false false q15) (Tropic.Good q9 false false q7)
       (Tropic.Step.pow_zero_link q9 q7 q15 1 rfl) q53 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q49) q52 q54 :)
     have q59 := Tropic.Op.divRow q9 (hlog (hnatCast (hcard (Feedstock E)))) q4
     let q60 := Tropic.Op.inv q9 q4
     have q66 := Tropic.checked q9 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 15 1)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 3)) 1))) 15 rfl rfl
     have q68 := fun (q1 : ¬0 ≤ q6 + q7) => have q32 := (Tropic.Lin.ofGood _ _ true q7 true _ _ (@Tropic.spot_intro q9 q16 6 _ 15 rfl rfl) (@Tropic.Step.sign_cover q9 _ q1) :); have q58 := (fun (q29 : ¬Tropic.Promo q9 false q7 q6) =>
       have q31 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q16 4 q6 15 rfl rfl) q29 :); have q33 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 4)) q31 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) q32 :);
       (Tropic.Lin.finish q9 q16 true q7 true (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.spot_intro q9 q16 5 q7 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4))
       (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))
       (Tropic.Lin.plus _ _ _ _ _ q30 _ q33) 0 (@Tropic.checked q9 q16 _ 15 rfl rfl) q56 :) :); have q65 := (fun (q28 : Tropic.Good q9 true false q4) => have q61 := (Iff.mpr (Tropic.Step.inv_good q9 q4 q60 rfl true false) q28 :);
       have q62 := (Tropic.Step.prod_sign q9 (hlog (hnatCast (hcard (Feedstock E)))) q60 q5 q59 false false (info_nonneg (Feedstock E)) q61 :); have q63 := (Tropic.Step.prod_sign q9 q2 q5 q6 (@Eq.refl (Hy ℝ) q6) false false
       (trop_hnatCast aepBatch) q62 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q58) q63 :) :);
       (Tropic.Lin.finish q9 q16 true q4 false (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.spot_intro q9 q16 3 q4 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 0)) 1)
          (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 15 0))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Lin.plus _ _ _ _ _ q19 _ q27) 0 q66 q65 :)
     exact Classical.byContradiction q68)
  have n : 0 ≤ (wordLength E : ℝˢ) := by (suffices q0 : ∀ (capture : Rack), ∀ (x4 : EC.Job E), @LE.le ℝ _ 0 (Nat.cast (Rack.Radio.wordLength capture x4)) from (by
                                             set_option backward.isDefEq.respectTransparency false in
                                             have q7 := @hnatCast._proof_1 ℝ Real.instNatCast (wordLength E)
                                             have q21 := fun (q1 : ShelfModel.Stage) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :);
                                               have q19 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q2
                                               (@Transfer.Prog.models_empty q1) q3 :); have q17 := (fun (q4 : ShelfModel.Sample → EC.Job E) (q5 : Rep q1 (job E) q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed
                                               (EC.Job E)) _ (job E) _ q4 q8 q5 :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (wordLength._proof_1 E) _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                               (wordLength E) _ (fun i => Rack.Radio.wordLength (q2 i) (q4 i)) (@Transfer.Prog.models_empty q1) q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast
                                               (wordLength E)) _ (fun i => Nat.cast (Rack.Radio.wordLength (q2 i) (q4 i))) q6 (Transfer.Prog.rep_read _ _ _ _ _ q7 _ q11) :); have q13 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                               ρ.1.2 ≤ ρ.2) _ _ q12 :); have q15 := (fun (q14 : ShelfModel.Sample) => q0 (q2 q14) (q4 q14) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q13 q15) :) :); (Transfer.dischargeFixed _ _ _ _ _
                                               (@Transfer.tr_std q1 Type (EC.Job E)) q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q19 :)
                                             exact Transfer.doneClose _ _ q21); intro capture capture); positivity
  rw [wordLength_eq] at *
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 : (Hy ℝ) := hnatCast aepBatch
   let q4 := q3 * (info (Feedstock E) / hlog 2)
   let q5 := hsqrt q3
   let q6 : (Hy ℝ) := hnatCast (hnceil (q4 + q5))
   have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q9 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
   let q10 := Tropic.Step.one q9
   have q12 := fun (q7 : Tropic.Good q9 false false q10) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q7)
   let q13 := Q 1400000
   let q14 := q5 ^ 2
   let q15 := Tropic.Op.inv q9 2
   let q16 := Q 1200000
   let q17 := Tropic.Step.zero q9
   let q18 : (Tropic.Basis q9) := { base := 31, env := Tropic.fork q9 12 (Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q10) (Tropic.fork q9 1 (fun h => Q 1401000) fun h => q6)) (Tropic.fork q9 3 (fun h => q5)
                                      (Tropic.fork q9 4 (fun h => q14) fun h => Tropic.Step.cost q9 q13))) (Tropic.fork q9 8 (Tropic.fork q9 6 (fun h => q13) (Tropic.fork q9 7 (fun h => Tropic.Op.sub q9 q3 q13) fun h => q3))
                                      (Tropic.fork q9 10 (Tropic.fork q9 9 (fun h => Tropic.Op.sub q9 (max q3 0) q3) fun h => max q3 0) (Tropic.fork q9 11 (fun h => Tropic.Op.sub q9 q14 (max q3 0)) fun h => q15)))) (Tropic.fork q9 19
     (Tropic.fork q9 15 (Tropic.fork q9 13 (fun h => q4) (Tropic.fork q9 14 (fun h => q4 + q5) fun h => q4 + q5 + 1)) (Tropic.fork q9 17 (Tropic.fork q9 16 (fun h => Tropic.Op.sub q9 q6 (q4 + q5 + 1)) fun h => hlog 2) (Tropic.fork q9 18
     (fun h => Tropic.Op.inv q9 (hlog 2)) fun h => hlog (hnatCast (hcard (Feedstock E)))))) (Tropic.fork q9 22 (Tropic.fork q9 20 (fun h => info (Feedstock E) / hlog 2) (Tropic.fork q9 21 (fun h => q16) fun h => Tropic.Step.cost q9 q16))
     (Tropic.fork q9 24 (Tropic.fork q9 23 (fun h => 1 / 2) fun h => Tropic.Op.sub q9 (1 / 2) (hlog 2)) (Tropic.fork q9 25 (fun h => Tropic.Op.sub q9 (max q3 0) q17) fun h => q17)))) }
   have q19 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q9 q18 0 q10 31 rfl rfl)
   have q20 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q13 _ q19) 2
   have q21 := Tropic.spot_intro q9 q18 1 (Q 1401000) 31 rfl rfl
   let q23 := Tropic.Step.two q9
   have q25 := @Nat.le_of_ble_eq_true (Nat.succ 1400000) 1401000 rfl
   have q26 := @Iff.mp _ (¬Tropic.Cmp q9 q13 (Q 1401000) q10) (@Iff.refl _) (Q_gap q25)
   have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q18 _ (@Tropic.Lin.radd q9 q18 _ _ (@Tropic.spot_intro q9 q18 9 _ 31 rfl rfl) q3 _ (@Tropic.spot_intro q9 q18 8 q3 31 rfl rfl) _ _ (@Tropic.spot_intro q9 q18 10 _ 31 rfl rfl)
     (@Tropic.Op.subRow q9 _ q3))) _ (@Tropic.Lin.rzNeg q9 q18 _ (@Tropic.Lin.radd q9 q18 _ _ (@Tropic.spot_intro q9 q18 11 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q9 q18 10 _ 31 rfl rfl) q14 _ (Tropic.spot_intro q9 q18 4 q14 31 rfl rfl)
     (@Tropic.Op.subRow q9 q14 _)))
   have q32 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q18 _ (@Tropic.Lin.radd q9 q18 _ _ (@Tropic.spot_intro q9 q18 7 _ 31 rfl rfl) q13 _ (Tropic.spot_intro q9 q18 6 q13 31 rfl rfl) q3 _ (@Tropic.spot_intro q9 q18 8 q3 31 rfl rfl)
     (@Tropic.Op.subRow q9 q3 q13))) _ q31
   have q33 := Tropic.spot_intro q9 q18 7 (Tropic.Op.sub q9 q3 q13) 31 rfl rfl
   have q34 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q9 q3 q13) aepBatch_cast)
   have q35 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q32) (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q33 q34)
   have q37 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q9 q14 _) (@And.right _ _ (@trop_hsqrt q3)))
   have q38 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (@Tropic.spot_intro q9 q18 11 _ 31 rfl rfl) q37
   have q39 := Tropic.Lin.ofGood _ _ true q13 false _ _ (@Tropic.spot_intro q9 q18 9 _ 31 rfl rfl) (Tropic.Op.maxX q9 q3 q17)
   have q40 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 9)) q39 (Tropic.Pack.spot (Nat.pow 31 11)) q38
   have q43 := fun (q30 : ¬Tropic.Cmp q9 q23 q13 q14) => have q36 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q18 4 q14 31 rfl rfl) q30 :); have q41 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 4))) q36 _ q40 :); (Tropic.Lin.finish q9 q18 true q13 true (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.spot_intro q9 q18 6 q13 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))))) (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Pack.plus
                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.Pack.spot (Nat.pow 31 11))))) (Tropic.Lin.plus _ _ _ _ _ q35 _ q41) 0
                                       (@Tropic.checked q9 q18 _ 31 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q9 q17 q13) (@And.left _ _ (@Q_large _))) :)
   have q44 := @Nat.le_of_ble_eq_true (Nat.succ 1200000) 1400000 rfl
   have q45 := @Iff.mp _ (¬Tropic.Cmp q9 q16 q13 q10) (@Iff.refl _) (Q_gap q44)
   have q47 := fun (q29 : Tropic.Good q9 false false q5) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q43) (Tropic.Step.cmp_z _ _ _ _ q45) (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q9 q5 q14 1 rfl) q29)
   have q48 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q9 q18 3 q5 31 rfl rfl) _ _ (Tropic.spot_intro q9 q18 4 q14 31 rfl rfl) _ rfl q47
   have q49 := Tropic.Mag.ofUnit _ _ q13 _ (Tropic.Mag.negUnit _ _ _ q48)
   have q50 := Tropic.spot_intro q9 q18 5 (Tropic.Step.cost q9 q13) 31 rfl rfl
   have q51 := Tropic.Mag.marked _ _ _ _ _ q50 (Tropic.Mag.rootMark q9 q13)
   have q54 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q9 2)
   have q55 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q9 q18 12 q15 31 rfl rfl) _ _ (Tropic.spot_intro q9 q18 0 q10 31 rfl rfl) _ _ q54
   have q56 := Tropic.Lin.rzPlus _ _ _ q55 _ (@Tropic.Lin.radd q9 q18 q4 _ (@Tropic.spot_intro q9 q18 13 q4 31 rfl rfl) q5 _ (Tropic.spot_intro q9 q18 3 q5 31 rfl rfl) _ _ (@Tropic.spot_intro q9 q18 14 _ 31 rfl rfl) rfl)
   have q57 := Tropic.Lin.rzPlus _ _ _ q56 _ (@Tropic.Lin.rzPlus q9 q18 _ (@Tropic.Lin.radd q9 q18 _ _ (@Tropic.spot_intro q9 q18 14 _ 31 rfl rfl) q10 _ (Tropic.spot_intro q9 q18 0 q10 31 rfl rfl) _ _
     (@Tropic.spot_intro q9 q18 15 _ 31 rfl rfl) rfl) _ (@Tropic.Lin.radd q9 q18 _ _ (@Tropic.spot_intro q9 q18 16 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q9 q18 15 _ 31 rfl rfl) q6 _ (Tropic.spot_intro q9 q18 2 q6 31 rfl rfl)
     (@Tropic.Op.subRow q9 q6 _)))
   have q64 := Tropic.checked q9 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 12)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 31 0)) 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))) 2))) 31 rfl rfl
   have q66 := fun (q61 : ¬Tropic.Cmp q9 q23 q15 q10) => have q62 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q18 0 q10 31 rfl rfl) q61 :); have q63 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q18 _ q15 _
     (@Tropic.Lin.rzNeg q9 q18 _ q55)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))) q62 :);
     (Tropic.Lin.finish q9 q18 true q15 true (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.spot_intro q9 q18 12 q15 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 12)) 2)
        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 0)) 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))) q63 1 q64 (Tropic.Op.scalePos _ _ _ _ q54) :)
   have q69 := fun (q67 : Tropic.Good q9 false false q15) => Tropic.Op.scalePos _ _ _ _ q54 (Tropic.Step.of_zero _ _ true q67)
   have q70 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q18 12 q15 31 rfl rfl) _ _ (Tropic.spot_intro q9 q18 0 q10 31 rfl rfl) (Classical.byContradiction q66) q69 (Tropic.Mag.twoMark q9 q13)
   have q78 := Tropic.spot_intro q9 q18 18 (Tropic.Op.inv q9 (hlog 2)) 31 rfl rfl
   have q80 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q9 q10 2) (Tropic.Op.oneRow q9)
   have q81 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q9 q18 23 (1 / 2) 31 rfl rfl) _ _ (Tropic.spot_intro q9 q18 12 q15 31 rfl rfl) _ _ q80
   have q82 := Tropic.Lin.rzPlus _ _ _ q81 _ (@Tropic.Lin.radd q9 q18 _ _ (@Tropic.spot_intro q9 q18 24 _ 31 rfl rfl) _ _ (Tropic.spot_intro q9 q18 17 (hlog 2) 31 rfl rfl) _ _ (Tropic.spot_intro q9 q18 23 (1 / 2) 31 rfl rfl)
     (@Tropic.Op.subRow q9 _ _))
   have q84 := Tropic.spot_intro q9 q18 24 (Tropic.Op.sub q9 (1 / 2) (hlog 2)) 31 rfl rfl
   have q85 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 (1 / 2) (hlog 2))) (Tropic.Op.leSub q9 (1 / 2) (hlog 2)) (@And.left _ _ hlog_two)
   have q89 := fun (q79 : ¬Tropic.Promo q9 true q15 (hlog 2)) => have q83 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q18 17 (hlog 2) 31 rfl rfl) q79 :); have q86 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 31 17))) q83 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 24))) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q84 q85) :); have q87 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q15 _ q82) _ q86 :);
     (Tropic.Lin.finish q9 q18 true q15 true (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.spot_intro q9 q18 12 q15 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 23)) 1)
        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 12)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 24)) (Tropic.Pack.spot (Nat.pow 31 17))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 31 23))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 24))))) q87 0 (@Tropic.checked q9 q18 _ 31 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q54) :)
   have q90 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q89)
   have q91 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q9 q18 17 (hlog 2) 31 rfl rfl) _ _ q78 rfl (Tropic.Step.cmp_link _ q23 _ _ q90 q69)
   let q92 := Tropic.Mag.join q9 q13 q16
   have q93 := Tropic.Mag.ofUnit _ _ q92 _ (Tropic.Mag.negUnit _ _ _ q91)
   have q96 := Tropic.spot_intro q9 q18 19 (hlog (hnatCast (hcard (Feedstock E)))) 31 rfl rfl
   have q97 := Tropic.Op.divRow q9 (hlog (hnatCast (hcard (Feedstock E)))) (hlog 2)
   have q107 := Tropic.spot_intro q9 q18 22 (Tropic.Step.cost q9 q16) 31 rfl rfl
   have q108 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q9 q92)
   have q113 := fun (q111 : Tropic.Good q9 false false q16) => @Iff.mp (0 < q16) (¬Tropic.Good q9 true true q16) (Tropic.Op.ltNot q9 q17 q16) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q9 q16 true q111)
   have q114 := Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q9 q18 21 q16 31 rfl rfl) _ _ q107 (Tropic.Step.cost_lb q9 q16) q113 (Tropic.Mag.twoMark q9 q92)
   have q115 := Tropic.Mag.plus _ _ _ _ q114 _ (@Tropic.Mag.plus q9 q18 q92 _ (@Tropic.Mag.marked q9 q18 q92 q13 _ q50 (@Tropic.Mag.leftMark q9 q92 q13 q16 (Tropic.Mag.rootMark q9 q92))) _ (@Tropic.Mag.weak q9 q18 q92 q23 q13 _
     (Tropic.spot_intro q9 q18 6 q13 31 rfl rfl) _ _ q50 (@Tropic.Step.cost_lb q9 q13) (Tropic.Step.cmp_z _ _ _ _ q45) (Tropic.Mag.twoMark q9 q92)))
   have q118 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q9 q3 q13) aepBatch_cast)
   have q130 := Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q9 q18 12 q15 31 rfl rfl) _ _ (Tropic.spot_intro q9 q18 17 (hlog 2) 31 rfl rfl) q90 q69 (Tropic.Mag.twoMark q9 q92)
   have q135 := Tropic.checked q9 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 12)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 0)) 1)))
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))) 2)) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))) 1))) 31 rfl rfl
   have q137 := fun (q131 : ¬Tropic.Cmp q9 q23 q10 q15) => have q132 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q18 12 q15 31 rfl rfl) q131 :); have q133 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 12))) q132 2 :); have q134 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q18 _ q10 _ q55) _ q133 :);
     (Tropic.Lin.finish q9 q18 true q10 true (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.spot_intro q9 q18 0 q10 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 12)) 2) (Tropic.Pack.swap
        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 0)) 1))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))) 2)) q134 0 q135 (Tropic.Step.pos_one q9) :)
   have q138 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q18 0 q10 31 rfl rfl) _ _ (Tropic.spot_intro q9 q18 12 q15 31 rfl rfl) (Classical.byContradiction q137) q12 (Tropic.Mag.twoMark q9 q92)
   have q143 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q92 _ q19) _ (@Tropic.Mag.plus q9 q18 q92 _ (@Tropic.Mag.marked q9 q18 q92 q13 _ q50 (@Tropic.Mag.leftMark q9 q92 q13 q16 (Tropic.Mag.rootMark q9 q92))) _
     (@Tropic.Mag.weak q9 q18 q92 q23 q13 _ (Tropic.spot_intro q9 q18 6 q13 31 rfl rfl) _ _ q50 (@Tropic.Step.cost_lb q9 q13) (Tropic.Step.cmp_z _ _ _ _ q45) (Tropic.Mag.twoMark q9 q92)))
   have q144 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q18 0 q10 31 rfl rfl) _ _ (Tropic.spot_intro q9 q18 6 q13 31 rfl rfl) q45 q12 _ q143 (@Tropic.checked q9 q18 _ 31 rfl rfl)
   have q149 := Tropic.spot_intro q9 q18 16 (Tropic.Op.sub q9 q6 (q4 + q5 + 1)) 31 rfl rfl
   have q150 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 q6 (q4 + q5 + 1))) (@Tropic.Op.leSub q9 q6 _) (@ceil_add_one _ p)
   have q161 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q9 q18 _ _ q33 q13 _ (Tropic.spot_intro q9 q18 6 q13 31 rfl rfl) q3 _ (Tropic.spot_intro q9 q18 8 q3 31 rfl rfl) (@Tropic.Op.subRow q9 q3 q13)) _ (@Tropic.Lin.rzPlus q9 q18 _
     (@Tropic.Lin.radd q9 q18 _ _ (@Tropic.spot_intro q9 q18 9 _ 31 rfl rfl) q3 _ (Tropic.spot_intro q9 q18 8 q3 31 rfl rfl) _ _ (@Tropic.spot_intro q9 q18 10 _ 31 rfl rfl) (@Tropic.Op.subRow q9 _ q3)) _ (@Tropic.Lin.radd q9 q18 _ _
     (@Tropic.spot_intro q9 q18 11 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q9 q18 10 _ 31 rfl rfl) q14 _ (Tropic.spot_intro q9 q18 4 q14 31 rfl rfl) (@Tropic.Op.subRow q9 q14 _)))
   have q166 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q18 _ (@Tropic.Lin.radd q9 q18 _ _ (@Tropic.spot_intro q9 q18 9 _ 31 rfl rfl) q3 _ (Tropic.spot_intro q9 q18 8 q3 31 rfl rfl) _ _ (@Tropic.spot_intro q9 q18 10 _ 31 rfl rfl)
     (@Tropic.Op.subRow q9 _ q3))) _ (@Tropic.Lin.radd q9 q18 _ _ (@Tropic.spot_intro q9 q18 25 _ 31 rfl rfl) q17 _ (@Tropic.spot_intro q9 q18 26 q17 31 rfl rfl) _ _ (@Tropic.spot_intro q9 q18 10 _ 31 rfl rfl) (@Tropic.Op.subRow q9 _ q17))
   have q167 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q18 _ (@Tropic.Lin.radd q9 q18 _ _ q33 q13 _ (Tropic.spot_intro q9 q18 6 q13 31 rfl rfl) q3 _ (Tropic.spot_intro q9 q18 8 q3 31 rfl rfl) (@Tropic.Op.subRow q9 q3 q13))) _ q166
   have q168 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) q17)
   have q169 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q9 q18 26 q17 31 rfl rfl) q168
   have q170 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q167) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 26))) q169
   have q175 := fun (q165 : ¬Tropic.Cmp q9 q23 q13 (Tropic.Op.sub q9 (max q3 0) q17)) => have q171 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q9 q18 25 _ 31 rfl rfl) q165 :); have q172 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 31 9)) q39 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 25))) q171 :); have q173 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q33 q34) _ q172 :);
     (Tropic.Lin.finish q9 q18 true q13 true (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.spot_intro q9 q18 6 q13 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 9))
        (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 25)) (Tropic.Pack.spot (Nat.pow 31 26))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 31 10)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 26)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 31 25)))))) (Tropic.Lin.plus _ _ _ _ _ q170 _ q173) 0 (@Tropic.checked q9 q18 _ 31 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q9 q17 q13) (@And.left _ _ (@Q_large _))) :)
   have q177 := fun (q164 : ¬Tropic.Good q9 false false (Tropic.Op.sub q9 (max q3 0) q3)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q175) (Tropic.Step.cmp_z _ _ _ _ q45) (Tropic.Op.maxComp q9 q3 q17 q164)
   have q178 := Tropic.Step.of_zero _ _ true (Classical.byContradiction q177)
   have q179 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro q9 q18 9 _ 31 rfl rfl) q178
   have q180 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q9 q14 _) (@And.right _ _ (@trop_hsqrt q3)))
   have q181 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro q9 q18 11 _ 31 rfl rfl) q180
   have q182 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))) q179 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11))) q181
   have q183 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7))) (@Tropic.Lin.ofGood q9 q18 _ q14 _ _ _ q33 q118) _ q182
   have q187 := fun (q184 : Tropic.Good q9 true true q14) => have q185 := (Tropic.Step.sign_zero _ _ (Tropic.Step.pow_even q9 q5 q14 1 rfl) q184 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q43) (Tropic.Step.cmp_z _ _ _ _ q45) q185 :)
   have q189 := fun (q160 : ¬Tropic.Cmp q9 q23 q14 q13) => have q162 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q18 6 q13 31 rfl rfl) q160 :); have q163 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q14 _ q161) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))) q162 :);
     (Tropic.Lin.finish q9 q18 true q14 true (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.spot_intro q9 q18 4 q14 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 31 7)) (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.Pack.spot (Nat.pow 31 8)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 31 11)))))) (Tropic.Lin.plus _ _ _ _ _ q163 _ q183) 0 (@Tropic.checked q9 q18 _ 31 rfl rfl) q187 :)
   have q190 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q43) (Tropic.Step.cmp_z _ _ _ _ q45)
   have q191 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q18 4 q14 31 rfl rfl) _ _ (Tropic.spot_intro q9 q18 6 q13 31 rfl rfl) (Classical.byContradiction q189) q190 (Tropic.Mag.twoMark q9 q13)
   have q194 := Tropic.checked q9 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 31 0)) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 3)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))))) (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4)))))))) 31 rfl rfl
   have q196 := fun (q1 : ¬Much 2 q6 (Q 1401000)) => have q24 := (fun (q22 : ¬Tropic.Cmp q9 q23 (Q 1401000) q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q22) :); have q27 := (Tropic.Mag.weak _ _ _ _ _ _ q21 _ _
     (Tropic.spot_intro q9 q18 2 q6 31 rfl rfl) (Classical.byContradiction q24) (Tropic.Step.cmp_z _ _ _ _ q26) (Tropic.Mag.twoMark q9 q13) :); have q28 := (Tropic.Mag.plus _ _ _ _ q20 _ (Tropic.Mag.times _ _ _ _ q27 2) :);
     have q52 := (Tropic.Mag.plus _ _ _ _ q28 _ (Tropic.Mag.plus _ _ _ _ q49 _ q51) :); have q59 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q24) (Tropic.Step.cmp_z _ _ _ _ q26) :); have q73 := (fun
     (q58 : Tropic.Cmp q9 q23 q6 q15) => have q60 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q18 2 q6 31 rfl rfl) _ _ (Tropic.spot_intro q9 q18 12 q15 31 rfl rfl) q58 q59 (Tropic.Mag.twoMark q9 q13) :);
     have q71 := (Tropic.Mag.plus _ _ _ _ q27 _ (Tropic.Mag.plus _ _ _ _ q60 _ q70) :); have q72 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q18 0 q10 31 rfl rfl) _ _ q21 q26 q12 _ q71 (@Tropic.checked q9 q18 _ 31 rfl rfl) :);
     (Tropic.Mag.finish _ _ q72 :) :); have q74 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q18 12 q15 31 rfl rfl) q73 :); have q75 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 12))) q74 2 :); have q76 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q57) _ q75 :); have q94 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q9 q18 _ q23 _ _ q21 q6 _
     (Tropic.spot_intro q9 q18 2 q6 31 rfl rfl) (Classical.byContradiction q24) (Tropic.Step.cmp_z _ _ _ _ q26) (@Tropic.Mag.twoMark q9 _)) _ q93 :); have q95 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q9 q18 _ _
     (@Tropic.Mag.ofUnit q9 q18 _ _ q19) 2) _ q94 :); have q146 := (fun (q77 : Tropic.Promo q9 true q6 q4) => have q100 := (fun (q98 : Tropic.Good q9 false false (info (Feedstock E) / hlog 2)) => Tropic.Step.cmp_link _ q23 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q77) q59 (@Tropic.Step.prod_right q9 q3 _ q4 rfl q98) :); have q101 := (Tropic.Mag.ofMul _ _ _ _ q96 _ _ q78 _ _ (@Tropic.spot_intro q9 q18 20 _ 31 rfl rfl) q97 q100 :);
     have q102 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q92 _ q101) _ (@Tropic.Mag.ofUnit q9 q18 q92 _ (@Tropic.Mag.ofMul q9 q18 q3 _ (@Tropic.spot_intro q9 q18 8 q3 31 rfl rfl) _ _ (@Tropic.spot_intro q9 q18 20 _ 31 rfl rfl) q4 _
     (Tropic.spot_intro q9 q18 13 q4 31 rfl rfl) rfl (@Tropic.Step.cmp_link q9 q23 q6 q4 (Tropic.Step.promo_cmp _ _ _ _ q77) q59))) :); have q105 := (fun (q103 : Tropic.Good q9 false false (hlog (hnatCast (hcard (Feedstock E))))) =>
     Tropic.Step.cmp_link _ q23 _ _ (Tropic.Step.promo_cmp _ _ _ _ q77) q59 (@Tropic.Step.prod_right q9 q3 _ q4 rfl (@Tropic.Step.prod_left q9 _ _ _ q97 q103)) :); have q106 := (Tropic.Mag.strong _ _ q92 _ _ _ q96 _ _
     (Tropic.spot_intro q9 q18 21 q16 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@info_stock E)) q105 :); have q109 := (Tropic.Mag.plus _ _ _ _ q106 _ (Tropic.Mag.marked _ _ _ _ _ q107 q108) :); have q110 := (Tropic.Mag.plus _ _ _ _ q95 _
     (Tropic.Mag.plus _ _ _ _ q102 _ q109) :); have q123 := (fun (q121 : Tropic.Good q9 true true q3) => Tropic.Step.cmp_link _ q23 _ _ (Tropic.Step.promo_cmp _ _ _ _ q77) q59 (@Tropic.Step.prod_left q9 q3 _ q4 rfl
     (@Tropic.Step.sign_zero q9 q3 (@trop_hnatCast _) q121)) :); have q125 := (fun (q116 : ¬Tropic.Cmp q9 q23 q3 q13) => have q117 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q18 6 q13 31 rfl rfl) q116 :);
     have q119 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))) q117 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q33 q118) :);
     have q120 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q18 _ q3 _ (@Tropic.Lin.radd q9 q18 _ _ q33 q13 _ (Tropic.spot_intro q9 q18 6 q13 31 rfl rfl) q3 _ (Tropic.spot_intro q9 q18 8 q3 31 rfl rfl)
     (@Tropic.Op.subRow q9 q3 q13))) _ q119 :); (Tropic.Lin.finish q9 q18 true q3 true (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.spot_intro q9 q18 8 q3 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 31 7)) (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 7))))) q120 0 (@Tropic.checked q9 q18 _ 31 rfl rfl) q123 :) :); have q128 := (fun (q126 : Tropic.Good q9 false false q3) => Tropic.Step.cmp_link _ q23 _ _ (Tropic.Step.promo_cmp _ _ _ _ q77) q59
     (@Tropic.Step.prod_left q9 q3 _ q4 rfl q126) :); have q129 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q18 8 q3 31 rfl rfl) _ _ (Tropic.spot_intro q9 q18 6 q13 31 rfl rfl) (Classical.byContradiction q125) q128
     (Tropic.Mag.twoMark q9 q92) :); have q139 := (Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q9 q18 2 q6 31 rfl rfl) _ _ (Tropic.spot_intro q9 q18 13 q4 31 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q77) q59
     (Tropic.Mag.twoMark q9 q92) :); have q140 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q129 _ q130) _ (Tropic.Mag.plus _ _ _ _ q138 _ q139) :); have q141 := (Tropic.Mag.plus _ _ _ _ q110 _
     (Tropic.Mag.plus _ _ _ _ q115 _ q140) :); have q142 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q18 0 q10 31 rfl rfl) _ _ q21 q26 q12 _ q141 (@Tropic.checked q9 q18 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q142 q144) :) :); have q147 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q18 13 q4 31 rfl rfl) q146 :); have q156 := (fun (q153 : Tropic.Good q9 true true q6) =>
     have q154 := (Tropic.Step.sign_zero q9 q6 (@trop_hnatCast _) q153 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q24) (Tropic.Step.cmp_z _ _ _ _ q26) q154 :) :); have q158 := (fun (q53 : ¬Tropic.Cmp q9 q23 q6 q5) =>
     have q148 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q18 3 q5 31 rfl rfl) q53 :); have q151 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))) q148 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 16))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q149 q150) :); have q152 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13))) q147 _ q151 :); (Tropic.Lin.finish q9 q18 true q6 true (Tropic.Pack.spot
     (Nat.pow 31 2)) (Tropic.spot_intro q9 q18 2 q6 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 12)) 2) (Tropic.Pack.swap
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 0)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 14)) (Tropic.Pack.spot (Nat.pow 31 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 31 16)) (Tropic.Pack.spot (Nat.pow 31 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 31 13))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 16)))))) (Tropic.Lin.plus _ _ _ _ _ q76 _ q152) 0
     (@Tropic.checked q9 q18 _ 31 rfl rfl) q156 :) :); have q159 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q18 2 q6 31 rfl rfl) _ _ (Tropic.spot_intro q9 q18 3 q5 31 rfl rfl) (Classical.byContradiction q158) q59
     (Tropic.Mag.twoMark q9 q13) :); have q192 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q159 2) _ q191 :); have q193 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q18 q13 _ (@Tropic.Mag.weak q9 q18 q13 q23 q13 _
     (Tropic.spot_intro q9 q18 6 q13 31 rfl rfl) _ _ q50 (@Tropic.Step.cost_lb q9 q13) (Tropic.Step.cmp_z _ _ _ _ q45) (Tropic.Mag.twoMark q9 q13)) _ (@Tropic.Mag.strong q9 q18 q13 q13 q10 _
     (Tropic.spot_intro q9 q18 0 q10 31 rfl rfl) _ _ q21 q26 q12)) _ q192 :); have q195 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q18 0 q10 31 rfl rfl) _ _ q21 q26 q12 _ (Tropic.Mag.plus _ _ _ _ q52 _ q193) q194 :);
     (Tropic.Mag.finish _ _ q195 :)
   exact Classical.byContradiction q196)

theorem info_reel : info (Radio.Reel E) ≺ Slack 689000000 := by
  have b : info XTR.Bit = hlog 2 := by (suffices q0 : Real.log (Nat.cast (Nat.card Bool)) = Real.log (Nat.cast (nat_lit 2)) from (by
                                           set_option backward.isDefEq.respectTransparency false in
                                           have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                           have q2 := @hnatCast._proof_1 ℝ Real.instNatCast (hcard XTR.Bit)
                                           have q3 := @Transfer.tr_std ShelfModel.Stage.first Type Bool
                                           have q4 := Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ XTR.Bit _ (fun i => Bool) q1 q3
                                           have q5 := Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 XTR.Bit) _ q4
                                           have q6 := Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard XTR.Bit) _ (fun i => Nat.card Bool) q1 q5
                                           have q7 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (hcard XTR.Bit)) _ (fun i => Nat.cast (Nat.card Bool)) q1 (Transfer.Prog.rep_read _ _ _ _ _ q2 _ q6)
                                           have q8 := Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (hnatCast (hcard XTR.Bit))) _ q7
                                           have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                           have q10 := @Transfer.tr_std ShelfModel.Stage.first ℝ (Nat.cast 2)
                                           have q11 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 2 _ (fun i => Nat.cast 2) q1 q10
                                           have q12 := Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 2) _ q11
                                           have q13 := Transfer.tr_eq _ _ (info XTR.Bit) (hlog 2) _ _ q8 q12
                                           exact Transfer.finish _ _ q13 (fun (q14 : ShelfModel.Sample) => q0))); simp
  rw [Radio.Reel, XTR.Lane, info_array, info_prod, XTR.Packet, info_array, b,
    Button, fin_card, fin_card]
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 : (Hy ℝ) := hnatCast replicas
   let q4 := hlog 2
   let q5 := hnatCast (wordLength E) * q4 + q4
   let q6 := q3 * q5
   have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q9 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
   let q10 := Tropic.Step.one q9
   have q12 := fun (q7 : Tropic.Good q9 false false q10) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q7)
   let q14 := Tropic.Step.two q9
   have q16 := @Nat.le_of_ble_eq_true (Nat.succ 689000000) 690000000 rfl
   let q17 := Slack 690000000
   have q18 := @Iff.mp _ (¬Tropic.Cmp q9 q17 (Slack 689000000) q10) (@Iff.refl _) (Slack_gap q16)
   let q20 := Tropic.Op.sub q9 (1 / 2) q4
   let q21 := Tropic.Op.inv q9 2
   let q22 := Q 1401000
   let q23 : (Tropic.Basis q9) := { base := 27, env := Tropic.fork q9 8 (Tropic.fork q9 3 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q10) fun h => Slack 689000000) (Tropic.fork q9 2 (fun h => q3) fun h => q5)) (Tropic.fork q9 5
                                      (Tropic.fork q9 4 (fun h => q6) fun h => Tropic.Step.cost q9 q17) (Tropic.fork q9 6 (fun h => q17) (Tropic.fork q9 7 (fun h => q20) fun h => Tropic.Op.sub q9 q3 q17)))) (Tropic.fork q9 13
     (Tropic.fork q9 10 (Tropic.fork q9 9 (fun h => hnatCast (wordLength E) * q4) fun h => q4) (Tropic.fork q9 11 (fun h => 1 / 2) (Tropic.fork q9 12 (fun h => q21) fun h => hnatCast (wordLength E)))) (Tropic.fork q9 15 (Tropic.fork q9 14
     (fun h => q22) fun h => Tropic.Step.cost q9 q22) (Tropic.fork q9 16 (fun h => Q 509999999) (Tropic.fork q9 17 (fun h => Tropic.Step.cost q9 (Q 509999999)) fun h => Tropic.Op.sub q9 q4 q10)))) }
   have q25 := Tropic.spot_intro q9 q23 1 (Slack 689000000) 27 rfl rfl
   have q27 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q23 5 _ 27 rfl rfl) (Tropic.Mag.rootMark q9 q17)
   let q31 := Tropic.Step.zero q9
   have q33 := fun (q30 : Tropic.Good q9 false false q17) => @Iff.mp (0 < q17) (¬Tropic.Good q9 true true q17) (Tropic.Op.ltNot q9 q31 q17) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q9 q17 true q30)
   have q34 := Tropic.Mag.weak _ _ _ q14 _ _ (Tropic.spot_intro q9 q23 6 q17 27 rfl rfl) _ _ (@Tropic.spot_intro q9 q23 5 _ 27 rfl rfl) (Tropic.Step.cost_lb q9 q17) q33 (Tropic.Mag.twoMark q9 q17)
   have q37 := Tropic.spot_intro q9 q23 8 (Tropic.Op.sub q9 q3 q17) 27 rfl rfl
   have q38 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q9 q3 q17) replicas_cast)
   have q52 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q9 q10 2) (Tropic.Op.oneRow q9)
   have q53 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q9 q23 11 (1 / 2) 27 rfl rfl) _ _ (Tropic.spot_intro q9 q23 12 q21 27 rfl rfl) _ _ q52
   have q54 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q23 7 q20 27 rfl rfl) _ _ (Tropic.spot_intro q9 q23 10 q4 27 rfl rfl) _ _ (Tropic.spot_intro q9 q23 11 (1 / 2) 27 rfl rfl) (Tropic.Op.subRow q9 (1 / 2) q4)
   have q55 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q23 _ (@Tropic.Lin.radd q9 q23 _ _ (@Tropic.spot_intro q9 q23 9 _ 27 rfl rfl) q4 _ (@Tropic.spot_intro q9 q23 10 q4 27 rfl rfl) q5 _
     (Tropic.spot_intro q9 q23 3 q5 27 rfl rfl) rfl)) _ (Tropic.Lin.rzPlus _ _ _ q53 _ q54)
   have q57 := Tropic.spot_intro q9 q23 13 (hnatCast (wordLength E)) 27 rfl rfl
   let q62 := Tropic.Mag.join q9 (Tropic.Mag.join q9 q17 q22) (Q 509999999)
   have q68 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q9 q62 _ _ (@Tropic.Mag.rootMark q9 q62))
   have q69 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q23 15 _ 27 rfl rfl) q68
   have q72 := fun (q70 : Tropic.Good q9 false false q22) => @Iff.mp (0 < q22) (¬Tropic.Good q9 true true q22) (Tropic.Op.ltNot q9 q31 q22) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q9 q22 true q70)
   have q73 := Tropic.Mag.weak _ _ _ q14 _ _ (Tropic.spot_intro q9 q23 14 q22 27 rfl rfl) _ _ (@Tropic.spot_intro q9 q23 15 _ 27 rfl rfl) (Tropic.Step.cost_lb q9 q22) q72 (Tropic.Mag.twoMark q9 q62)
   have q75 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q9 q62 _ _ (@Tropic.Mag.rootMark q9 q62))
   have q76 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q23 5 _ 27 rfl rfl) q75
   have q85 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q9 2)
   have q86 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q9 q23 12 q21 27 rfl rfl) _ _ (Tropic.spot_intro q9 q23 0 q10 27 rfl rfl) _ _ q85
   have q87 := Tropic.Lin.ofZero _ _ true q21 _ (Tropic.Lin.rzNeg _ _ _ q86)
   have q91 := fun (q84 : ¬Tropic.Cmp q9 q14 q21 q10) => have q88 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q23 0 q10 27 rfl rfl) q84 :); have q89 := (Tropic.Lin.plus _ _ _ _ _ q87 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 0))) q88 :); (Tropic.Lin.finish q9 q23 true q21 true (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.spot_intro q9 q23 12 q21 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                 (Nat.pow 27 12)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 0)) 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))) q89 1 (@Tropic.checked q9 q23 _ 27 rfl rfl)
                                 (Tropic.Op.scalePos _ _ _ _ q85) :)
   have q94 := fun (q92 : Tropic.Good q9 false false q21) => Tropic.Op.scalePos _ _ _ _ q85 (Tropic.Step.of_zero _ _ true q92)
   have q95 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q23 12 q21 27 rfl rfl) _ _ (Tropic.spot_intro q9 q23 0 q10 27 rfl rfl) (Classical.byContradiction q91) q94 (Tropic.Mag.twoMark q9 q62)
   have q99 := Tropic.spot_intro q9 q23 16 (Q 509999999) 27 rfl rfl
   have q100 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q9 q23 0 q10 27 rfl rfl)
   have q101 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q23 17 _ 27 rfl rfl) (@Tropic.Mag.rightMark q9 q62 _ _ (@Tropic.Mag.rootMark q9 q62))
   have q102 := @Nat.le_of_ble_eq_true (Nat.succ 1401000) 509999999 rfl
   have q103 := @Iff.mp _ (¬Tropic.Cmp q9 q22 (Q 509999999) q10) (@Iff.refl _) (Q_gap q102)
   have q104 := Tropic.Mag.weak _ _ _ q14 _ _ q99 _ _ (@Tropic.spot_intro q9 q23 17 _ 27 rfl rfl) (Tropic.Step.cost_lb q9 (Q 509999999)) (Tropic.Step.cmp_z _ _ _ _ q103) (Tropic.Mag.twoMark q9 q62)
   have q105 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q62 _ q100) _ (Tropic.Mag.plus _ _ _ _ q101 _ q104)
   have q106 := Tropic.checked q9 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 17))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 17)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 16))))))) 27 rfl rfl
   have q107 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q23 0 q10 27 rfl rfl) _ _ q99 q103 q12 _ q105 q106
   have q108 := @Iff.mp _ (¬Tropic.Cmp q9 (Q 509999999) q17 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
   have q109 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q62 _ q100) _ (@Tropic.Mag.plus q9 q23 q62 _ q76 _ (@Tropic.Mag.weak q9 q23 q62 q14 q17 _ (Tropic.spot_intro q9 q23 6 q17 27 rfl rfl) _ _
     (@Tropic.spot_intro q9 q23 5 _ 27 rfl rfl) (Tropic.Step.cost_lb q9 q17) q33 (Tropic.Mag.twoMark q9 q62)))
   have q110 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q23 0 q10 27 rfl rfl) _ _ (Tropic.spot_intro q9 q23 6 q17 27 rfl rfl) q108 q12 _ q109 (@Tropic.checked q9 q23 _ 27 rfl rfl)
   have q121 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q9 q23 _ q54 2) _ (@Tropic.Lin.rzTimes q9 q23 _ (@Tropic.Lin.radd q9 q23 _ _ (@Tropic.spot_intro q9 q23 18 _ 27 rfl rfl) q10 _ (Tropic.spot_intro q9 q23 0 q10 27 rfl rfl) q4 _
     (Tropic.spot_intro q9 q23 10 q4 27 rfl rfl) (@Tropic.Op.subRow q9 q4 q10)) 2)
   have q122 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q9 q23 _ q86 _ (@Tropic.Lin.rzTimes q9 q23 _ q53 2)) _ q121
   have q124 := Tropic.spot_intro q9 q23 18 (Tropic.Op.sub q9 q4 q10) 27 rfl rfl
   have q125 := @Iff.mp (q4 ≤ 1) (Tropic.Good q9 true true (Tropic.Op.sub q9 q4 q10)) (Tropic.Op.leSub q9 q4 q10) (@And.right _ _ hlog_two)
   have q126 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 18))) (Tropic.Lin.ofGood _ _ _ q20 _ _ _ q124 q125) 2
   have q162 := Tropic.checked q9 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 12)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 27 0)) 1))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 12)) 1))) 2)) (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 27 18)) (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10)))) 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 18))) 2))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 7)) 2))) 27 rfl rfl
   have q169 := Tropic.checked q9 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7)))))))) 27 rfl rfl
   have q171 := fun (q1 : ¬Much 2 q6 (Slack 689000000)) => have q15 := (fun (q13 : ¬Tropic.Cmp q9 q14 (Slack 689000000) q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q13) :); have q19 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q15)
     (Tropic.Step.cmp_z _ _ _ _ q18) :); have q24 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q9 q23 2 q3 27 rfl rfl) _ _ (Tropic.spot_intro q9 q23 3 q5 27 rfl rfl) _ _ (Tropic.spot_intro q9 q23 4 q6 27 rfl rfl) (@Eq.refl (Obj.El
     (fixed ℝ)) q6) q19 :); have q26 := (Tropic.Mag.weak _ _ _ _ _ _ q25 _ _ (Tropic.spot_intro q9 q23 4 q6 27 rfl rfl) (Classical.byContradiction q15) (Tropic.Step.cmp_z _ _ _ _ q18) (Tropic.Mag.twoMark q9 q17) :);
     have q28 := (Tropic.Mag.ofUnit _ _ q17 _ q24 :); have q29 := (Tropic.Mag.plus _ _ _ _ q26 _ q27 :); have q44 := (fun (q41 : Tropic.Good q9 true true q3) => have q42 := (Tropic.Step.sign_zero q9 q3 (trop_hnatCast replicas) q41 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q15) (Tropic.Step.cmp_z _ _ _ _ q18) (Tropic.Step.prod_left q9 q3 q5 q6 rfl q42) :) :); have q46 := (fun (q35 : ¬Tropic.Cmp q9 q14 q3 q17) =>
     have q36 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q23 6 q17 27 rfl rfl) q35 :); have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))) q36 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 8))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q37 q38) :); have q40 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q23 _ q3 _ (@Tropic.Lin.radd q9 q23 _ _ (@Tropic.spot_intro q9 q23 8 _ 27 rfl rfl) q17 _
     (Tropic.spot_intro q9 q23 6 q17 27 rfl rfl) q3 _ (Tropic.spot_intro q9 q23 2 q3 27 rfl rfl) (@Tropic.Op.subRow q9 q3 q17))) _ q39 :); (Tropic.Lin.finish q9 q23 true q3 true (Tropic.Pack.spot (Nat.pow 27 2))
     (Tropic.spot_intro q9 q23 2 q3 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))))) q40 0 (@Tropic.checked q9 q23 _ 27 rfl rfl) q44 :) :); have q49 := (fun
     (q47 : Tropic.Good q9 false false q3) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q15) (Tropic.Step.cmp_z _ _ _ _ q18) (Tropic.Step.prod_left q9 q3 q5 q6 rfl q47) :); have q50 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q9 q23 2 q3 27 rfl rfl) _ _ (Tropic.spot_intro q9 q23 6 q17 27 rfl rfl) (Classical.byContradiction q46) q49 (Tropic.Mag.twoMark q9 q17) :); have q60 := (fun (q58 : Tropic.Good q9 false false q5) =>
     Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q15) (Tropic.Step.cmp_z _ _ _ _ q18) (Tropic.Step.prod_right q9 q3 q5 q6 rfl q58) :); have q77 := (Tropic.Mag.plus _ _ _ _ q76 _ (@Tropic.Mag.plus q9 q23 q62 _
     (@Tropic.Mag.weak q9 q23 q62 q14 q17 _ (Tropic.spot_intro q9 q23 6 q17 27 rfl rfl) _ _ (@Tropic.spot_intro q9 q23 5 _ 27 rfl rfl) (Tropic.Step.cost_lb q9 q17) q33 (Tropic.Mag.twoMark q9 q62)) _ (@Tropic.Mag.weak q9 q23 q62 q14 q3 _
     (Tropic.spot_intro q9 q23 2 q3 27 rfl rfl) q17 _ (Tropic.spot_intro q9 q23 6 q17 27 rfl rfl) (Classical.byContradiction q46) q49 (Tropic.Mag.twoMark q9 q62))) :); have q141 := (fun (q56 : Tropic.Cmp q9 q14 q5 (hnatCast
     (wordLength E) * q4)) => have q61 := (Tropic.Mag.ofMul _ _ _ _ q57 _ _ (Tropic.spot_intro q9 q23 10 q4 27 rfl rfl) _ _ (@Tropic.spot_intro q9 q23 9 _ 27 rfl rfl) rfl (Tropic.Step.cmp_link _ _ _ _ q56 q60) :);
     have q63 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q62 _ q61) _ (@Tropic.Mag.plus q9 q23 q62 _ (@Tropic.Mag.ofUnit q9 q23 q62 _ q24) _ (@Tropic.Mag.weak q9 q23 q62 q14 _ _ q25 q6 _ (Tropic.spot_intro q9 q23 4 q6 27 rfl rfl)
     (Classical.byContradiction q15) (Tropic.Step.cmp_z _ _ _ _ q18) (@Tropic.Mag.twoMark q9 q62))) :); have q66 := (fun (q64 : Tropic.Good q9 false false (hnatCast (wordLength E))) => Tropic.Step.cmp_link _ _ _ _ q56 q60
     (@Tropic.Step.prod_left q9 _ q4 _ rfl q64) :); have q67 := (Tropic.Mag.strong _ _ q62 _ _ _ q57 _ _ (Tropic.spot_intro q9 q23 14 q22 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@wordLength_bound E)) q66 :);
     have q74 := (Tropic.Mag.plus _ _ _ _ q67 _ (Tropic.Mag.plus _ _ _ _ q69 _ q73) :); have q82 := (fun (q80 : Tropic.Good q9 false false q4) => Tropic.Step.cmp_link _ _ _ _ q56 q60 (@Tropic.Step.prod_right q9 _ q4 _ rfl q80) :);
     have q112 := (fun (q79 : Tropic.Cmp q9 q14 q4 q21) => have q83 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q23 10 q4 27 rfl rfl) _ _ (Tropic.spot_intro q9 q23 12 q21 27 rfl rfl) q79 q82 (Tropic.Mag.twoMark q9 q62) :);
     have q96 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q9 q23 q62 q14 q5 _ (Tropic.spot_intro q9 q23 3 q5 27 rfl rfl) _ _ (@Tropic.spot_intro q9 q23 9 _ 27 rfl rfl) q56 q60 (Tropic.Mag.twoMark q9 q62)) _
     (Tropic.Mag.plus _ _ _ _ q83 _ q95) :); have q97 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q63 _ q74) _ (Tropic.Mag.plus _ _ _ _ q77 _ q96) :); have q98 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q9 q23 0 q10 27 rfl rfl) _ _ q25 q18 q12 _ q97 (@Tropic.checked q9 q23 _ 27 rfl rfl) :); have q111 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q98 q107) q110 :); (Tropic.Mag.finish _ _ q111 :) :);
     have q113 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q9 q23 12 q21 27 rfl rfl) q112 :); have q118 := (fun (q78 : ¬Tropic.Cmp q9 q14 q4 q20) => have q114 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q9 q23 7 q20 27 rfl rfl) q78 :); have q115 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))) q113 (Tropic.Pack.spot (Nat.pow 27 7)) q114 :); have q116 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero q9 q23 _ q4 _ (@Tropic.Lin.rzPlus q9 q23 _ (@Tropic.Lin.rzNeg q9 q23 _ q53) _ (@Tropic.Lin.rzNeg q9 q23 _ q54))) _ q115 :); (Tropic.Lin.finish q9 q23 false q4 true (Tropic.Pack.spot (Nat.pow 27 10))
     (Tropic.spot_intro q9 q23 10 q4 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 27 12)) 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11)))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Pack.spot (Nat.pow 27 7)))) q116 0 (@Tropic.checked q9 q23 _ 27 rfl rfl) q82 :) :); have q119 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q23 10 q4 27 rfl rfl) _ _
     (Tropic.spot_intro q9 q23 7 q20 27 rfl rfl) (Classical.byContradiction q118) q82 (Tropic.Mag.twoMark q9 q62) :); have q132 := (fun (q129 : Tropic.Good q9 true false q20) => have q130 := (Tropic.Step.sign_zero _ _ q129 (@Iff.mp _ _
     (@Tropic.Op.leSub q9 _ q4) (@And.left _ _ hlog_two)) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q118) q82 q130 :) :); have q134 := (fun (q120 : ¬Tropic.Cmp q9 q14 q20 q10) =>
     have q123 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q23 0 q10 27 rfl rfl) q120 :); have q127 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) q123 _ q126 :);
     have q128 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q20 _ q122) _ q127 :); (Tropic.Lin.finish q9 q23 true q20 false (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.spot_intro q9 q23 7 q20 27 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 12)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 0)) 1))) (Tropic.Pack.times (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 12)) 1))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 18)) (Tropic.Pack.spot (Nat.pow 27 0)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10)))) 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 18))) 2))) q128 1
     (@Tropic.checked q9 q23 _ 27 rfl rfl) q132 :) :); have q135 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q118) q82 :); have q136 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q23 7 q20 27 rfl rfl) _ _
     (Tropic.spot_intro q9 q23 0 q10 27 rfl rfl) (Classical.byContradiction q134) q135 (Tropic.Mag.twoMark q9 q62) :); have q137 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q9 q23 q62 q14 q5 _
     (Tropic.spot_intro q9 q23 3 q5 27 rfl rfl) _ _ (@Tropic.spot_intro q9 q23 9 _ 27 rfl rfl) q56 q60 (Tropic.Mag.twoMark q9 q62)) _ (Tropic.Mag.plus _ _ _ _ q119 _ q136) :); have q138 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q63 _ q74) _ (Tropic.Mag.plus _ _ _ _ q77 _ q137) :); have q139 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q23 0 q10 27 rfl rfl) _ _ q25 q18 q12 _ q138 (@Tropic.checked q9 q23 _ 27 rfl rfl) :);
     have q140 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q139 q107) q110 :); (Tropic.Mag.finish _ _ q140 :) :); have q142 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (@Tropic.spot_intro q9 q23 9 _ 27 rfl rfl) q141 :);
     have q143 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q5 _ q55) (Tropic.Pack.spot (Nat.pow 27 9)) q142 :); have q147 := (fun (q144 : Tropic.Cmp q9 q14 q5 q21) => have q145 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q28 _ q29) _ (@Tropic.Mag.plus q9 q23 q17 _ (Tropic.Mag.plus _ _ _ _ q34 _ q50) _ (@Tropic.Mag.plus q9 q23 q17 _ (@Tropic.Mag.weak q9 q23 q17 q14 q5 _ (Tropic.spot_intro q9 q23 3 q5 27 rfl rfl) q21 _
     (Tropic.spot_intro q9 q23 12 q21 27 rfl rfl) q144 q60 (Tropic.Mag.twoMark q9 q17)) _ (@Tropic.Mag.weak q9 q23 q17 q14 q21 _ (Tropic.spot_intro q9 q23 12 q21 27 rfl rfl) q10 _ (Tropic.spot_intro q9 q23 0 q10 27 rfl rfl)
     (Classical.byContradiction q91) q94 (Tropic.Mag.twoMark q9 q17)))) :); have q146 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q23 0 q10 27 rfl rfl) _ _ q25 q18 q12 _ q145 (@Tropic.checked q9 q23 _ 27 rfl rfl) :);
     (Tropic.Mag.finish _ _ q146 :) :); have q148 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q23 12 q21 27 rfl rfl) q147 :); have q152 := (fun (q51 : ¬Tropic.Cmp q9 q14 q5 q20) =>
     have q149 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q9 q23 7 q20 27 rfl rfl) q51 :); have q150 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 12)) q148 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 7))) q149 :); (Tropic.Lin.finish q9 q23 false q5 false (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.spot_intro q9 q23 3 q5 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 11)) 1)
     (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 12)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 11)))))) (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))))) (Tropic.Lin.plus _ _ _ _ _ q143 _ q150) 0
     (@Tropic.checked q9 q23 _ 27 rfl rfl) q60 :) :); have q153 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q23 3 q5 27 rfl rfl) _ _ (Tropic.spot_intro q9 q23 7 q20 27 rfl rfl) (Classical.byContradiction q152) q60
     (Tropic.Mag.twoMark q9 q17) :); have q158 := (fun (q155 : Tropic.Good q9 true false q20) => have q156 := (Tropic.Step.sign_zero _ _ q155 (@Iff.mp _ _ (@Tropic.Op.leSub q9 _ q4) (@And.left _ _ hlog_two)) :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q152) q60 q156 :) :); have q164 := (fun (q154 : ¬Tropic.Cmp q9 q14 q20 q10) => have q159 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q9 q23 0 q10 27 rfl rfl) q154 :); have q160 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) q159 _ q126 :); have q161 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q20 _ q122) _ q160 :); (Tropic.Lin.finish q9 q23 true q20 false (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.spot_intro q9 q23 7 q20 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 12)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 0)) 1))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 27 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 12)) 1))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot
     (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 18)) (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 10)))) 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 18))) 2))) q161 1 q162 q158 :) :);
     have q165 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q152) q60 :); have q166 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q23 7 q20 27 rfl rfl) _ _ (Tropic.spot_intro q9 q23 0 q10 27 rfl rfl)
     (Classical.byContradiction q164) q165 (Tropic.Mag.twoMark q9 q17) :); have q167 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q34 _ q50) _ (Tropic.Mag.plus _ _ _ _ q153 _ q166) :); have q168 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q28 _ q29) _ q167 :); have q170 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q23 0 q10 27 rfl rfl) _ _ q25 q18 q12 _ q168 q169 :); (Tropic.Mag.finish _ _ q170 :)
   exact Classical.byContradiction q171)

theorem info_pod : info (Pod E) ≺ Slack 688000000 := by
  rw [show info (Pod E) = info (Dirt ×ᵢ Radio.Reel E) by (suffices q0 : ∀ (capture : Rack) (capture_1 : EC.Job E), Real.log (Nat.cast (Nat.card (Rack.Pod capture capture_1))) = Real.log (Nat.cast (Nat.card (Fin (Nat.cast
                                                            (nat_lit 2) ^ capture.radio.dirty) × (Fin capture.radio.replicas → (Fin (Rack.Radio.wordLength capture capture_1) → Bool) × Bool)))) from (by
                                                             set_option backward.isDefEq.respectTransparency false in
                                                             have q6 := @hnatCast._proof_1 ℝ Real.instNatCast (hcard (Pod E))
                                                             let q7 := GermKit.U.standard Type
                                                             let q16 := ProdObj Dirt (Reel E)
                                                             let q17 := hcard q16
                                                             have q50 := fun (q1 : ShelfModel.Stage) => have q48 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Rack)
                                                               (fixed Rack) _ rack _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 dirty) _
                                                               (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ _))
                                                               (@Transfer.Prog.rep_read q1 _ _ _ _ _ dirty._proof_1 _ q8)) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (2 ^ dirty) _ (fun i =>
                                                               Nat.cast 2 ^ (q2 i).radio.dirty) (@Transfer.Prog.models_empty q1) q18 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q19 :);
                                                               have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ Dirt _ (fun i => Fin (Nat.cast 2 ^ (q2 i).radio.dirty)) (@Transfer.Prog.models_empty q1) q20 :);
                                                               have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (HFin replicas) _ (fun i => Fin (q2 i).radio.replicas) (@Transfer.Prog.models_empty q1)
                                                               (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1)
                                                               (@Transfer.Prog.rep_read q1 _ _ _ _ _ replicas._proof_1 _ q8))) :); have q46 := (fun (q4 : ShelfModel.Sample → EC.Job E) (q5 : Rep q1 (job E) q4) =>
                                                               have q9 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ (job E) _ q4 q8 q5 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                               Rack.Pod ρ.1.2 ρ.2) _ _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (Pod E) _ (fun i => Rack.Pod (q2 i) (q4 i)) (@Transfer.Prog.models_empty q1) q10 :);
                                                               have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (Pod E)) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard (Pod E)) _ (fun i =>
                                                               Nat.card (Rack.Pod (q2 i) (q4 i))) (@Transfer.Prog.models_empty q1) q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (hcard (Pod E))) _
                                                               (fun i => Nat.cast (Nat.card (Rack.Pod (q2 i) (q4 i)))) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q6 _ q13) :);
                                                               have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (hnatCast (hcard (Pod E)))) _ q14 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (wordLength._proof_1 E) _ q9 :);
                                                               have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (wordLength E) _ (fun i => Rack.Radio.wordLength (q2 i) (q4 i)) (@Transfer.Prog.models_empty q1) q23 :);
                                                               have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (Button E) _ (fun i => Fin
                                                               (Rack.Radio.wordLength (q2 i) (q4 i))) (@Transfer.Prog.models_empty q1) q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ XTR.Bit _ (fun i => Bool) q26
                                                               (@Transfer.tr_std q1 Type Bool) :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _
                                                               (XTR.Packet (Button E)) _ (fun i => Fin (Rack.Radio.wordLength (q2 i) (q4 i)) → Bool) (@Transfer.Prog.models_empty q1) q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ =>
                                                               Type) q7 _ XTR.Bit _ (fun i => Bool) q29 (@Transfer.tr_std q1 Type Bool) :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q30 :);
                                                               have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (ProdObj (XTR.Packet (Button E)) XTR.Bit) _ (fun i => (Fin (Rack.Radio.wordLength (q2 i)
                                                               (q4 i)) → Bool) × Bool) q22 q31 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _
                                                               (Reel E) _ (fun i => Fin (q2 i).radio.replicas → (Fin (Rack.Radio.wordLength (q2 i) (q4 i)) → Bool) × Bool) q21 q33 :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                               ρ.1.2 × ρ.2) _ _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q16 _ (fun i => Fin (Nat.cast 2 ^ (q2 i).radio.dirty) × (Fin (q2 i).radio.replicas → (Fin
                                                               (Rack.Radio.wordLength (q2 i) (q4 i)) → Bool) × Bool)) (@Transfer.Prog.models_empty q1) q35 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 q16) _ q36 :);
                                                               have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q17 _ (fun i => Nat.card (Fin (Nat.cast 2 ^ (q2 i).radio.dirty) × (Fin (q2 i).radio.replicas → (Fin
                                                               (Rack.Radio.wordLength (q2 i) (q4 i)) → Bool) × Bool))) (@Transfer.Prog.models_empty q1) q37 :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _
                                                               (@hnatCast._proof_1 ℝ Real.instNatCast q17) _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast q17) _ (fun i => Nat.cast (Nat.card (Fin
                                                               (Nat.cast 2 ^ (q2 i).radio.dirty) × (Fin (q2 i).radio.replicas → (Fin (Rack.Radio.wordLength (q2 i) (q4 i)) → Bool) × Bool)))) (@Transfer.Prog.models_empty q1) q39 :);
                                                               have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (hnatCast q17)) _ q40 :); have q42 := (Transfer.tr_eq _ _ (info (Pod E)) (info q16) _ _ q15 q41 :); have q44 := (fun
                                                               (q43 : ShelfModel.Sample) => q0 (q2 q43) (q4 q43) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q42 q44) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type
                                                               (EC.Job E)) q46 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q48 :)
                                                             exact Transfer.doneClose _ _ q50); intro capture capture); rfl, info_prod,
    Dirt, info_pow_two]
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 : (Hy ℝ) := hnatCast dirty
   let q4 := hlog 2
   let q5 := q3 * q4
   let q6 := q5 + info (Reel E)
   have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q9 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
   let q10 := Tropic.Step.one q9
   have q12 := fun (q7 : Tropic.Good q9 false false q10) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q7)
   let q14 := Tropic.Step.two q9
   have q16 := @Nat.le_of_ble_eq_true (Nat.succ 688000000) 689000000 rfl
   let q17 := Slack 689000000
   have q18 := @Iff.mp _ (¬Tropic.Cmp q9 q17 (Slack 688000000) q10) (@Iff.refl _) (Slack_gap q16)
   let q19 := Q 50000
   let q20 := Tropic.Op.inv q9 2
   let q21 := Tropic.Op.sub q9 q4 q10
   let q22 : (Tropic.Basis q9) := { base := 25, env := Tropic.fork q9 8 (Tropic.fork q9 3 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q10) fun h => Slack 688000000) (Tropic.fork q9 2 (fun h => q6) fun h => hlog (hnatCast (hcard
                                      (Reel E))))) (Tropic.fork q9 5 (Tropic.fork q9 4 (fun h => q17) fun h => Tropic.Step.cost q9 q17) (Tropic.fork q9 6 (fun h => q5) (Tropic.fork q9 7 (fun h => Tropic.Op.sub q9 q3 q19) fun h => q19))))
                                      (Tropic.fork q9 12 (Tropic.fork q9 10 (Tropic.fork q9 9 (fun h => q3) fun h => q20) (Tropic.fork q9 11 (fun h => q4) fun h => Tropic.Step.cost q9 q19)) (Tropic.fork q9 14 (Tropic.fork q9 13 (fun h =>
     Q 509999999) fun h => Tropic.Step.cost q9 (Q 509999999)) (Tropic.fork q9 15 (fun h => q21) (Tropic.fork q9 16 (fun h => 1 / 2) fun h => Tropic.Op.sub q9 (1 / 2) q4)))) }
   have q23 := Tropic.spot_intro q9 q22 1 (Slack 688000000) 25 rfl rfl
   have q25 := Tropic.spot_intro q9 q22 3 (hlog (hnatCast (hcard (Reel E)))) 25 rfl rfl
   have q27 := Tropic.Lin.ofZero _ _ false q6 _ (@Tropic.Lin.rzNeg q9 q22 _ (@Tropic.Lin.radd q9 q22 q5 _ (@Tropic.spot_intro q9 q22 6 q5 25 rfl rfl) _ _ q25 q6 _ (Tropic.spot_intro q9 q22 2 q6 25 rfl rfl) rfl))
   have q33 := Tropic.spot_intro q9 q22 12 (Tropic.Step.cost q9 q19) 25 rfl rfl
   have q34 := Tropic.Mag.rootMark q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 q17 q19) (Q 509999999))
   have q35 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q34)
   let q37 := Tropic.Step.zero q9
   have q39 := fun (q36 : Tropic.Good q9 false false q19) => @Iff.mp (0 < q19) (¬Tropic.Good q9 true true q19) (Tropic.Op.ltNot q9 q37 q19) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q9 q19 true q36)
   have q40 := Tropic.Mag.twoMark q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 q17 q19) (Q 509999999))
   have q41 := Tropic.Mag.weak _ _ _ q14 _ _ (Tropic.spot_intro q9 q22 8 q19 25 rfl rfl) _ _ q33 (Tropic.Step.cost_lb q9 q19) q39 q40
   have q42 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q33 q35) _ q41
   have q45 := Tropic.spot_intro q9 q22 7 (Tropic.Op.sub q9 q3 q19) 25 rfl rfl
   have q46 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q9 q3 q19) dirty_cast)
   have q61 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q9 2)
   have q62 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q9 q22 10 q20 25 rfl rfl) _ _ (Tropic.spot_intro q9 q22 0 q10 25 rfl rfl) _ _ q61
   have q63 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q22 15 q21 25 rfl rfl) _ _ (Tropic.spot_intro q9 q22 0 q10 25 rfl rfl) _ _ (Tropic.spot_intro q9 q22 11 q4 25 rfl rfl) (Tropic.Op.subRow q9 q4 q10)
   have q64 := Tropic.Lin.ofZero _ _ false q4 _ (Tropic.Lin.rzPlus _ _ _ q62 _ q63)
   have q73 := Tropic.checked q9 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 10)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 25 0)) 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))) 2))) 25 rfl rfl
   have q75 := fun (q70 : ¬Tropic.Cmp q9 q14 q20 q10) => have q71 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q22 0 q10 25 rfl rfl) q70 :); have q72 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q22 _ q20 _
     (@Tropic.Lin.rzNeg q9 q22 _ q62)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) q71 :);
     (Tropic.Lin.finish q9 q22 true q20 true (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.spot_intro q9 q22 10 q20 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 10)) 2)
        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 0)) 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) q72 1 q73 (Tropic.Op.scalePos _ _ _ _ q61) :)
   have q78 := fun (q76 : Tropic.Good q9 false false q20) => Tropic.Op.scalePos _ _ _ _ q61 (Tropic.Step.of_zero _ _ true q76)
   have q79 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q22 10 q20 25 rfl rfl) _ _ (Tropic.spot_intro q9 q22 0 q10 25 rfl rfl) (Classical.byContradiction q75) q78 q40
   have q83 := Tropic.spot_intro q9 q22 13 (Q 509999999) 25 rfl rfl
   have q84 := @Nat.le_of_ble_eq_true (Nat.succ 50000) 509999999 rfl
   have q85 := @Iff.mp _ (¬Tropic.Cmp q9 q19 (Q 509999999) q10) (@Iff.refl _) (Q_gap q84)
   have q86 := Tropic.Mag.weak _ _ _ q14 _ _ q83 _ _ (@Tropic.spot_intro q9 q22 14 _ 25 rfl rfl) (Tropic.Step.cost_lb q9 (Q 509999999)) (Tropic.Step.cmp_z _ _ _ _ q85) q40
   have q87 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q9 q22 _ _ _ (@Tropic.spot_intro q9 q22 14 _ 25 rfl rfl) (@Tropic.Mag.rightMark q9 _ _ _ q34)) _ q86
   have q88 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q22 _ _ (@Tropic.Mag.ofOne q9 q22 _ (Tropic.spot_intro q9 q22 0 q10 25 rfl rfl))) _ q87
   have q89 := Tropic.checked q9 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 14))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 13))))))) 25 rfl rfl
   have q90 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q22 0 q10 25 rfl rfl) _ _ q83 q85 q12 _ q88 q89
   have q91 := @Iff.mp _ (¬Tropic.Cmp q9 (Q 509999999) q17 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
   have q94 := fun (q92 : Tropic.Good q9 false false q17) => @Iff.mp (0 < q17) (¬Tropic.Good q9 true true q17) (Tropic.Op.ltNot q9 q37 q17) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q9 q17 true q92)
   have q95 := Tropic.Mag.weak _ _ _ q14 _ _ (Tropic.spot_intro q9 q22 4 q17 25 rfl rfl) _ _ (@Tropic.spot_intro q9 q22 5 _ 25 rfl rfl) (Tropic.Step.cost_lb q9 q17) q94 q40
   have q96 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q9 q22 _ q17 _ (@Tropic.spot_intro q9 q22 5 _ 25 rfl rfl) (@Tropic.Mag.leftMark q9 _ q17 q19 (Tropic.Mag.leftMark _ _ _ _ q34))) _ q95
   have q97 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q22 _ _ (@Tropic.Mag.ofOne q9 q22 _ (Tropic.spot_intro q9 q22 0 q10 25 rfl rfl))) _ q96
   have q98 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q22 0 q10 25 rfl rfl) _ _ (Tropic.spot_intro q9 q22 4 q17 25 rfl rfl) q91 q12 _ q97 (@Tropic.checked q9 q22 _ 25 rfl rfl)
   have q109 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q9 q10 2) (Tropic.Op.oneRow q9)
   have q110 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q9 q22 16 (1 / 2) 25 rfl rfl) _ _ (Tropic.spot_intro q9 q22 10 q20 25 rfl rfl) _ _ q109
   have q111 := Tropic.Lin.rzPlus _ _ _ q62 _ (Tropic.Lin.rzTimes _ _ _ q110 2)
   have q112 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q9 q22 _ (@Tropic.Lin.radd q9 q22 _ _ (@Tropic.spot_intro q9 q22 17 _ 25 rfl rfl) q4 _ (Tropic.spot_intro q9 q22 11 q4 25 rfl rfl) _ _ (Tropic.spot_intro q9 q22 16
     (1 / 2) 25 rfl rfl) (@Tropic.Op.subRow q9 _ q4)) 2) _ (@Tropic.Lin.rzTimes q9 q22 _ q63 2)
   have q113 := Tropic.Lin.ofZero _ _ true q21 _ (Tropic.Lin.rzPlus _ _ _ q111 _ q112)
   have q115 := Tropic.spot_intro q9 q22 17 (Tropic.Op.sub q9 (1 / 2) q4) 25 rfl rfl
   have q116 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 (1 / 2) q4)) (Tropic.Op.leSub q9 (1 / 2) q4) (@And.left _ _ hlog_two)
   have q117 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 17))) (Tropic.Lin.ofGood _ _ _ q21 _ _ _ q115 q116) 2
   have q139 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q22 5 _ 25 rfl rfl) (Tropic.Mag.rootMark q9 q17)
   have q141 := Tropic.checked q9 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 25 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))))))) 25 rfl rfl
   have q143 := fun (q1 : ¬Much 2 q6 (Slack 688000000)) => have q15 := (fun (q13 : ¬Tropic.Cmp q9 q14 (Slack 688000000) q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q13) :); have q24 := (Tropic.Mag.weak _ _ _ _ _ _ q23 _ _
     (Tropic.spot_intro q9 q22 2 q6 25 rfl rfl) (Classical.byContradiction q15) (Tropic.Step.cmp_z _ _ _ _ q18) (Tropic.Mag.twoMark q9 q17) :); have q29 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q15)
     (Tropic.Step.cmp_z _ _ _ _ q18) :); have q131 := (fun (q28 : Tropic.Cmp q9 q14 q6 q5) => have q30 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q9 q22 9 q3 25 rfl rfl) _ _ (Tropic.spot_intro q9 q22 11 q4 25 rfl rfl) _ _
     (Tropic.spot_intro q9 q22 6 q5 25 rfl rfl) rfl (Tropic.Step.cmp_link _ _ _ _ q28 q29) :); have q31 := (Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q9 (Tropic.Mag.join q9 q17 q19) (Q 509999999)) _ q30 :);
     have q32 := (Tropic.Mag.plus _ _ _ _ q31 _ (@Tropic.Mag.weak q9 q22 _ q14 _ _ q23 q6 _ (Tropic.spot_intro q9 q22 2 q6 25 rfl rfl) (Classical.byContradiction q15) (Tropic.Step.cmp_z _ _ _ _ q18) (@Tropic.Mag.twoMark q9 _)) :);
     have q52 := (fun (q49 : Tropic.Good q9 true true q3) => have q50 := (Tropic.Step.sign_zero q9 q3 (trop_hnatCast dirty) q49 :); (Tropic.Step.cmp_link _ _ _ _ q28 q29 (Tropic.Step.prod_left q9 q3 q4 q5 rfl q50) :) :); have q54 := (fun
     (q43 : ¬Tropic.Cmp q9 q14 q3 q19) => have q44 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q22 8 q19 25 rfl rfl) q43 :); have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))) q44
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q45 q46) :); have q48 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q22 _ q3 _ (@Tropic.Lin.radd q9 q22 _ _
     (@Tropic.spot_intro q9 q22 7 _ 25 rfl rfl) q19 _ (Tropic.spot_intro q9 q22 8 q19 25 rfl rfl) q3 _ (Tropic.spot_intro q9 q22 9 q3 25 rfl rfl) (@Tropic.Op.subRow q9 q3 q19))) _ q47 :); (Tropic.Lin.finish q9 q22 true q3 true
     (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.spot_intro q9 q22 9 q3 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))))) q48 0 (@Tropic.checked q9 q22 _ 25 rfl rfl) q52 :) :); have q57 := (fun
     (q55 : Tropic.Good q9 false false q3) => Tropic.Step.cmp_link _ _ _ _ q28 q29 (Tropic.Step.prod_left q9 q3 q4 q5 rfl q55) :); have q58 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q22 9 q3 25 rfl rfl) _ _
     (Tropic.spot_intro q9 q22 8 q19 25 rfl rfl) (Classical.byContradiction q54) q57 q40 :); have q59 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q9 q22 _ q14 q6 _ (Tropic.spot_intro q9 q22 2 q6 25 rfl rfl) q5 _
     (Tropic.spot_intro q9 q22 6 q5 25 rfl rfl) q28 q29 q40) _ q58 :); have q68 := (fun (q66 : Tropic.Good q9 false false q4) => Tropic.Step.cmp_link _ _ _ _ q28 q29 (Tropic.Step.prod_right q9 q3 q4 q5 rfl q66) :); have q100 := (fun
     (q65 : Tropic.Cmp q9 q14 q4 q20) => have q69 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q22 11 q4 25 rfl rfl) _ _ (Tropic.spot_intro q9 q22 10 q20 25 rfl rfl) q65 q68 q40 :); have q80 := (Tropic.Mag.plus _ _ _ _ q59 _
     (Tropic.Mag.plus _ _ _ _ q69 _ q79) :); have q81 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q32 _ q42) _ q80 :); have q82 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q22 0 q10 25 rfl rfl) _ _ q23 q18 q12 _ q81
     (@Tropic.checked q9 q22 _ 25 rfl rfl) :); have q99 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q82 q90) q98 :); (Tropic.Mag.finish _ _ q99 :) :); have q101 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q9 q22 10 q20 25 rfl rfl) q100 :); have q102 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))) q101 2 :); have q106 := (fun (q60 : ¬Tropic.Cmp q9 q14 q4 q21) =>
     have q103 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q9 q22 15 q21 25 rfl rfl) q60 :); have q104 := (Tropic.Lin.plus _ _ _ _ _ q102 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 15))) q103 :);
     (Tropic.Lin.finish q9 q22 false q4 true (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.spot_intro q9 q22 11 q4 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 10)) 2)
     (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 0)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 15)) (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 11))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 15))))) (Tropic.Lin.plus _ _ _ _ _ q64 _ q104) 0
     (@Tropic.checked q9 q22 _ 25 rfl rfl) q68 :) :); have q107 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q22 11 q4 25 rfl rfl) _ _ (Tropic.spot_intro q9 q22 15 q21 25 rfl rfl) (Classical.byContradiction q106) q68 q40 :);
     have q122 := (fun (q119 : Tropic.Good q9 true false q21) => have q120 := (Tropic.Step.sign_zero _ _ q119 (@Iff.mp _ _ (@Tropic.Op.leSub q9 q4 q10) (@And.right _ _ hlog_two)) :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q106) q68 q120 :) :); have q124 := (fun (q108 : ¬Tropic.Cmp q9 q14 q21 q10) => have q114 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q22 0 q10 25 rfl rfl) q108 :);
     have q118 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) q114 _ q117 :); (Tropic.Lin.finish q9 q22 true q21 false (Tropic.Pack.spot (Nat.pow 25 15)) (Tropic.spot_intro q9 q22 15 q21 25 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 10)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 0)) 1))) (Tropic.Pack.times
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 16)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 10)) 1))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 25 17)) (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 16)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 15))
     (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11)))) 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 17))) 2))) (Tropic.Lin.plus _ _ _ _ _ q113 _ q118) 1 (@Tropic.checked q9 q22 _ 25 rfl rfl) q122 :) :); have q125 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q106) q68 :);
     have q126 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q22 15 q21 25 rfl rfl) _ _ (Tropic.spot_intro q9 q22 0 q10 25 rfl rfl) (Classical.byContradiction q124) q125 q40 :); have q127 := (Tropic.Mag.plus _ _ _ _ q59 _
     (Tropic.Mag.plus _ _ _ _ q107 _ q126) :); have q128 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q32 _ q42) _ q127 :); have q129 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q9 q22 0 q10 25 rfl rfl) _ _ q23 q18 q12 _ q128 (@Tropic.checked q9 q22 _ 25 rfl rfl) :); have q130 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q129 q90) q98 :); (Tropic.Mag.finish _ _ q130 :) :);
     have q132 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q22 6 q5 25 rfl rfl) q131 :); have q135 := (fun (q26 : ¬Tropic.Cmp q9 q14 q6 (hlog (hnatCast (hcard (Reel E))))) => have q133 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 25 6)) q132 (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q25 q26) :); (Tropic.Lin.finish q9 q22 false q6 false (Tropic.Pack.spot (Nat.pow 25 2))
     (Tropic.spot_intro q9 q22 2 q6 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.spot (Nat.pow 25 3)))) (Tropic.Lin.plus _ _ _ _ _ q27 _ q133) 0 (@Tropic.checked q9 q22 _ 25 rfl rfl) q29 :) :);
     have q136 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q135) q29 :); have q137 := (Tropic.Mag.strong _ _ q17 _ _ _ q25 _ _ (Tropic.spot_intro q9 q22 4 q17 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@info_reel E)) q136 :);
     have q138 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 _ _ _ (@Tropic.Mag.ofOne q9 _ _ (@Tropic.spot_intro q9 _ 0 q10 25 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q24 _ q137) :); have q140 := (Tropic.Mag.plus _ _ _ _ q139 _
     (@Tropic.Mag.plus q9 q22 q17 _ (@Tropic.Mag.weak q9 q22 q17 q14 q17 _ (Tropic.spot_intro q9 q22 4 q17 25 rfl rfl) _ _ (@Tropic.spot_intro q9 q22 5 _ 25 rfl rfl) (Tropic.Step.cost_lb q9 q17) q94 (Tropic.Mag.twoMark q9 q17)) _
     (@Tropic.Mag.weak q9 q22 q17 q14 q6 _ (Tropic.spot_intro q9 q22 2 q6 25 rfl rfl) _ _ q25 (Classical.byContradiction q135) q29 (Tropic.Mag.twoMark q9 q17))) :); have q142 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q9 q22 0 q10 25 rfl rfl) _ _ q23 q18 q12 _ (Tropic.Mag.plus _ _ _ _ q138 _ q140) q141 :); (Tropic.Mag.finish _ _ q142 :)
   exact Classical.byContradiction q143)

set_option maxHeartbeats 4000000 in
theorem info_registry : info (Registry E) ≺ Q 502 := by
  rw [Registry, GridM, info_array, info_grid, master_cast]
  have axis : (hcard Axis : ℝˢ) = hcard Row * (hcard Col : ℝˢ) := by
    (suffices q0 : ∀ (capture : Rack), Nat.cast (Nat.card ((Fin capture.levels × Bool × Fin capture.copies) × Rack.Col capture)) = HMul.hMul (α := ℝ) (Nat.cast (Nat.card (Fin capture.levels × Bool × Fin capture.copies))) (Nat.cast (Nat.card
       (Rack.Col capture))) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q4 := @hnatCast._proof_1 ℝ Real.instNatCast (hcard Axis)
        let q9 := GermKit.U.standard Type
        have q22 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast (hcard Row)) (hnatCast (hcard Col))
        have q23 := @hnatCast._proof_1 ℝ Real.instNatCast (hcard Row)
        have q27 := @hnatCast._proof_1 ℝ Real.instNatCast (hcard Col)
        have q37 := fun (q1 : ShelfModel.Stage) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ (fixed Bool) _ (fun i => Bool) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Bool) :); have q35 := (fun
          (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q6 := (Transfer.Prog.rep_read _ _ _ _ _ levelCount._proof_1 _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ levelCount _ (fun i => (q2 i).levels) (@Transfer.Prog.models_empty q1) q6 :);
          have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q7 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ Level _ (fun i => Fin (q2 i).levels) (@Transfer.Prog.models_empty q1) q8 :);
          have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ Copy _ (fun i => Fin (q2 i).copies) q11 (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1)
          (@Transfer.Prog.rep_read q1 _ _ _ _ _ copyCount._proof_1 _ q5))) :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ (ProdObj
          (fixed Bool) Copy) _ (fun i => Bool × Fin (q2 i).copies) q10 q13 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ Row _ (fun i => Fin
          (q2 i).levels × Bool × Fin (q2 i).copies) (@Transfer.Prog.models_empty q1) q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ Col _ (fun i => Rack.Col (q2 i)) q16 (@Transfer.Prog.rep_readType q1 _ _ _ _ q5) :);
          have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ Axis _ (fun i => (Fin (q2 i).levels × Bool × Fin (q2 i).copies) × Rack.Col (q2 i))
          (@Transfer.Prog.models_empty q1) q18 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 Axis) _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard Axis) _ (fun i => Nat.card ((Fin
          (q2 i).levels × Bool × Fin (q2 i).copies) × Rack.Col (q2 i))) (@Transfer.Prog.models_empty q1) q20 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 Row) _ q16 :); have q25 := (Transfer.Prog.models_push _ (fun ρ =>
          ℕ) (fixed ℕ) _ (hcard Row) _ (fun i => Nat.card (Fin (q2 i).levels × Bool × Fin (q2 i).copies)) (@Transfer.Prog.models_empty q1) q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (hcard Row)) _
          (fun i => Nat.cast (Nat.card (Fin (q2 i).levels × Bool × Fin (q2 i).copies))) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q23 _ q25) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q9 _ Col _
          (fun i => Rack.Col (q2 i)) (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_readType q1 _ _ _ _ q5) :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 Col) _ q28 :); have q30 := (Transfer.Prog.models_push _
          (fun ρ => ℕ) (fixed ℕ) _ (hcard Col) _ (fun i => Nat.card (Rack.Col (q2 i))) (@Transfer.Prog.models_empty q1) q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (hcard Col)) _ (fun i => Nat.cast
          (Nat.card (Rack.Col (q2 i)))) q26 (Transfer.Prog.rep_read _ _ _ _ _ q27 _ q30) :); have q32 := (Transfer.tr_eq _ _ (hnatCast (hcard Axis)) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q4 _ q21)
          (Transfer.Prog.rep_read _ _ _ _ _ q22 _ q31) :); have q34 := (Transfer.finish _ _ q32 (fun (q33 : ShelfModel.Sample) => q0 (q2 q33)) :); (Transfer.doneBase q1 _ q34 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q35 :)
        exact Transfer.doneClose _ _ q37); intro capture); rw [Nat.card_prod,Nat.cast_mul]
  have rn : 0 ≤ (hcard Row : ℝˢ) := by (suffices q0 : ∀ (capture : Rack), @LE.le ℝ _ 0 (Nat.cast (Nat.card (Fin capture.levels × Bool × Fin capture.copies))) from (by
                                           set_option backward.isDefEq.respectTransparency false in
                                           have q5 := @hnatCast._proof_1 ℝ Real.instNatCast (hcard Row)
                                           have q25 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :);
                                             have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Bool) _ (fun i => Bool) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Bool) :);
                                             have q23 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                             have q7 := (Transfer.Prog.rep_read _ _ _ _ _ levelCount._proof_1 _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ levelCount _ (fun i => (q2 i).levels)
                                             (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                             (GermKit.U.standard Type) _ Level _ (fun i => Fin (q2 i).levels) (@Transfer.Prog.models_empty q1) q9 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                             (GermKit.U.standard Type) _ Copy _ (fun i => Fin (q2 i).copies) q11 (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1)
                                             (@Transfer.Prog.rep_read q1 _ _ _ _ _ copyCount._proof_1 _ q6))) :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q12 :); have q14 := (Transfer.Prog.models_push _
                                             (fun ρ => Type) (GermKit.U.standard Type) _ (ProdObj (fixed Bool) Copy) _ (fun i => Bool × Fin (q2 i).copies) q10 q13 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                             ρ.1.2 × ρ.2) _ _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Row _ (fun i => Fin (q2 i).levels × Bool × Fin (q2 i).copies)
                                             (@Transfer.Prog.models_empty q1) q15 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 Row) _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                             (hcard Row) _ (fun i => Nat.card (Fin (q2 i).levels × Bool × Fin (q2 i).copies)) (@Transfer.Prog.models_empty q1) q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
                                             (hnatCast (hcard Row)) _ (fun i => Nat.cast (Nat.card (Fin (q2 i).levels × Bool × Fin (q2 i).copies))) q4 (Transfer.Prog.rep_read _ _ _ _ _ q5 _ q18) :); have q20 := (Transfer.Prog.tr_readProp _
                                             (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q19 :); have q22 := (Transfer.finish _ _ q20 (fun (q21 : ShelfModel.Sample) => q0 (q2 q21)) :); (Transfer.doneBase q1 _ q22 :) :);
                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q23 :)
                                           exact Transfer.doneClose _ _ q25); intro capture); positivity
  have cn : 0 ≤ (hcard Col : ℝˢ) := by (suffices q0 : ∀ (capture : Rack), @LE.le ℝ _ 0 (Nat.cast (Nat.card (Rack.Col capture))) from (by
                                           set_option backward.isDefEq.respectTransparency false in
                                           have q5 := @hnatCast._proof_1 ℝ Real.instNatCast (hcard Col)
                                           have q17 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :);
                                             have q15 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                             have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Rack.Col ρ.2) _ _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Col _ (fun i => Rack.Col (q2 i))
                                             (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 Col) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard Col) _
                                             (fun i => Nat.card (Rack.Col (q2 i))) (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (hcard Col)) _ (fun i => Nat.cast
                                             (Nat.card (Rack.Col (q2 i)))) q4 (Transfer.Prog.rep_read _ _ _ _ _ q5 _ q10) :); have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q11 :); have q14 := (Transfer.finish _ _ q12
                                             (fun (q13 : ShelfModel.Sample) => q0 (q2 q13)) :); (Transfer.doneBase q1 _ q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q15 :)
                                           exact Transfer.doneClose _ _ q17); intro capture); positivity
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 : (Hy ℝ) := hnatCast (hcard Axis)
   let q4 := 2 * hlog (master E)
   let q5 := q3 * q4
   have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q8 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
   let q9 := Tropic.Step.one q8
   have q11 := fun (q6 : Tropic.Good q8 false false q9) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q6)
   let q13 := Tropic.Step.two q8
   have q15 := Q_gap (@Nat.le_of_ble_eq_true (Nat.succ 501) 502 rfl)
   let q16 := Q 501
   have q17 := @Iff.mp _ (¬Tropic.Cmp q8 q16 (Q 502) q9) (@Iff.refl _) q15
   let q19 : (Hy ℝ) := hnatCast (hcard Row)
   let q20 : (Hy ℝ) := hnatCast (hcard Col)
   let q21 := Q 200
   let q22 := J ^ 8
   let q23 := Q 451
   let q24 : (Tropic.Basis q8) := { base := 63, env := Tropic.fork q8 10 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => Q 502) (Tropic.fork q8 2 (fun h => q3) (Tropic.fork q8 3 (fun h => q4) fun h => q5)))
                                      (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => q19) (Tropic.fork q8 6 (fun h => q20) fun h => q19 * q20)) (Tropic.fork q8 8 (fun h => q21) (Tropic.fork q8 9 (fun h => q22) fun h => primeLog E))))
                                      (Tropic.fork q8 16 (Tropic.fork q8 13 (Tropic.fork q8 11 (fun h => q22 * primeLog E) (Tropic.fork q8 12 (fun h => Tropic.Step.cost q8 q21) fun h => Tropic.Step.cost q8 q23)) (Tropic.fork q8 14 (fun h =>
     q23) (Tropic.fork q8 15 (fun h => Tropic.Step.cost q8 q16) fun h => q16))) (Tropic.fork q8 19 (Tropic.fork q8 17 (fun h => Tropic.Op.sub q8 q3 (q19 * q20)) (Tropic.fork q8 18 (fun h => Tropic.Op.sub q8 q9 (primeLog E)) fun h => hlog
     (master E))) (Tropic.fork q8 20 (fun h => Tropic.Op.sub q8 (hlog (master E)) (q22 * primeLog E)) (Tropic.fork q8 21 (fun h => Tropic.Op.sub q8 q23 q19) fun h => Tropic.Op.sub q8 q16 q20)))) }
   let q26 := Tropic.Mag.join q8 (Tropic.Mag.join q8 q16 q21) q23
   have q30 := Tropic.spot_intro q8 q24 17 (Tropic.Op.sub q8 q3 (q19 * q20)) 63 rfl rfl
   have q31 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q3 _) axis)
   have q48 := fun (q46 : Tropic.Good q8 false false q21) => @Iff.mp (0 < q21) (¬Tropic.Good q8 true true q21) (Tropic.Op.ltNot q8 (Tropic.Step.zero q8) q21) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q8 q21 true q46)
   have q49 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q8 q24 8 q21 63 rfl rfl) _ _ (Tropic.spot_intro q8 q24 9 q22 63 rfl rfl) _ rfl q48
   have q51 := Tropic.spot_intro q8 q24 10 (primeLog E) 63 rfl rfl
   have q55 := fun (q52 : Tropic.Good q8 false false q22) => have q53 := (Tropic.Step.of_zero q8 q21 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q8 q21 q22 7 rfl) q52) :);
     (@Iff.mp (0 < q21) (¬Tropic.Good q8 true true q21) (Tropic.Op.ltNot q8 (Tropic.Step.zero q8) q21) (@And.left _ _ (@Q_large _)) q53 :)
   have q57 := Tropic.spot_intro q8 q24 18 (Tropic.Op.sub q8 q9 (primeLog E)) 63 rfl rfl
   have q58 := @Iff.mp (1 ≤ primeLog E) (Tropic.Good q8 true true (Tropic.Op.sub q8 q9 (primeLog E))) (Tropic.Op.leSub q8 q9 (primeLog E)) (And.left (primeLog_size E))
   have q62 := fun (q56 : ¬Tropic.Promo q8 true q9 (primeLog E)) => have q59 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 10))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q51 q56) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 63 18))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q57 q58) :); have q60 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q24 _ q9 _ (@Tropic.Lin.radd q8 q24 _ _ (@Tropic.spot_intro q8 q24 18 _ 63 rfl rfl) _ _ q51 q9 _
     (Tropic.spot_intro q8 q24 0 q9 63 rfl rfl) (@Tropic.Op.subRow q8 q9 _))) _ q59 :); (Tropic.Lin.finish q8 q24 true q9 true (Tropic.Pack.spot (Nat.pow 63 0)) (Tropic.spot_intro q8 q24 0 q9 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 18)) (Tropic.Pack.spot (Nat.pow 63 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 0))))
                                                                                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 18))))) q60 0
                                                                                           (@Tropic.checked q8 q24 _ 63 rfl rfl) (Tropic.Step.pos_one q8) :)
   have q63 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q62)
   have q64 := Tropic.Step.prod_nz q8 q22 (primeLog E) (q22 * primeLog E) rfl q55 (Tropic.Step.cmp_link _ q13 _ _ q63 q11)
   have q65 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q24 9 q22 63 rfl rfl) _ _ q51 _ _ (@Tropic.spot_intro q8 q24 11 _ 63 rfl rfl) rfl q64
   have q66 := Tropic.Mag.weak _ _ _ q13 _ _ q51 _ _ (Tropic.spot_intro q8 q24 0 q9 63 rfl rfl) (And.right (primeLog_size E)) (Tropic.Step.cmp_link _ q13 _ _ q63 q11) (Tropic.Mag.twoMark q8 q26)
   have q67 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q26 _ q65) _ q66
   have q68 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q8 q26 _ q23 (@Tropic.Mag.rootMark q8 q26))
   have q69 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q24 12 _ 63 rfl rfl) q68
   have q70 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q69 8) _ (@Tropic.Mag.times q8 q24 q26 _ (@Tropic.Mag.weak q8 q24 q26 q13 q21 _ (Tropic.spot_intro q8 q24 8 q21 63 rfl rfl) _ _ (@Tropic.spot_intro q8 q24 12 _ 63 rfl rfl)
     (@Tropic.Step.cost_lb q8 q21) q48 (Tropic.Mag.twoMark q8 q26)) 8)
   have q72 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q24 13 _ 63 rfl rfl) (@Tropic.Mag.rightMark q8 q26 _ q23 (@Tropic.Mag.rootMark q8 q26))
   have q73 := Q_gap (@Nat.le_of_ble_eq_true (Nat.succ 200) 451 rfl)
   have q74 := @Iff.mp _ (¬Tropic.Cmp q8 q21 q23 q9) (@Iff.refl _) q73
   have q75 := Tropic.Mag.weak _ _ _ q13 _ _ (Tropic.spot_intro q8 q24 14 q23 63 rfl rfl) _ _ (@Tropic.spot_intro q8 q24 13 _ 63 rfl rfl) (Tropic.Step.cost_lb q8 q23) (Tropic.Step.cmp_z _ _ _ _ q74) (Tropic.Mag.twoMark q8 q26)
   have q76 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q8 q26 _ q23 (@Tropic.Mag.rootMark q8 q26))
   have q77 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q24 15 _ 63 rfl rfl) q76
   have q78 := Q_gap (@Nat.le_of_ble_eq_true (Nat.succ 451) 501 rfl)
   have q79 := @Iff.mp _ (¬Tropic.Cmp q8 q23 q16 q9) (@Iff.refl _) q78
   have q80 := Tropic.Mag.weak _ _ _ q13 _ _ (Tropic.spot_intro q8 q24 16 q16 63 rfl rfl) _ _ (@Tropic.spot_intro q8 q24 15 _ 63 rfl rfl) (Tropic.Step.cost_lb q8 q16) (Tropic.Step.cmp_z _ _ _ _ q79) (Tropic.Mag.twoMark q8 q26)
   have q81 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q72 _ q75) _ (Tropic.Mag.plus _ _ _ _ q77 _ q80)
   have q83 := Tropic.spot_intro q8 q24 19 (hlog (master E)) 63 rfl rfl
   have q84 := Tropic.Op.scaleMul q8 2 (hlog (master E)) q4 1 2 rfl (Tropic.Op.castRow q8 2)
   have q85 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q8 q24 3 q4 63 rfl rfl) _ _ q83 _ _ q84
   have q86 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q8 q24 _ (@Tropic.Lin.radd q8 q24 _ _ (@Tropic.spot_intro q8 q24 20 _ 63 rfl rfl) _ _ (@Tropic.spot_intro q8 q24 11 _ 63 rfl rfl) _ _ q83 (@Tropic.Op.subRow q8 _ _))) 2
   have q87 := Tropic.Lin.ofZero _ _ false q4 _ (Tropic.Lin.rzPlus _ _ _ q85 _ q86)
   have q90 := Tropic.spot_intro q8 q24 20 (Tropic.Op.sub q8 (hlog (master E)) (q22 * primeLog E)) 63 rfl rfl
   have q91 := @Iff.mp _ (Tropic.Good q8 false false (Tropic.Op.sub q8 (hlog (master E)) (q22 * primeLog E))) (@Tropic.Op.eqSub q8 _ _) (log_master E)
   have q92 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 20)) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q90 q91) 2
   have q102 := Tropic.Lin.ofZero _ _ true q19 _ (@Tropic.Lin.rzNeg q8 q24 _ (@Tropic.Lin.radd q8 q24 _ _ (@Tropic.spot_intro q8 q24 21 _ 63 rfl rfl) q19 _ (Tropic.spot_intro q8 q24 5 q19 63 rfl rfl) q23 _
     (Tropic.spot_intro q8 q24 14 q23 63 rfl rfl) (@Tropic.Op.subRow q8 q23 q19)))
   have q106 := fun (q104 : ¬Tropic.Good q8 true false (Tropic.Op.sub q8 q23 q19)) => Iff.mp (Tropic.Op.ltNot q8 q19 q23) row_card_bound (@Iff.mpr _ _ (@Tropic.Op.leSub q8 q23 q19) (@Tropic.Step.sign_cover q8 _ q104))
   have q107 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (@Tropic.spot_intro q8 q24 21 _ 63 rfl rfl) (Classical.byContradiction q106)
   have q119 := Tropic.Lin.ofZero _ _ true q20 _ (@Tropic.Lin.rzNeg q8 q24 _ (@Tropic.Lin.radd q8 q24 _ _ (@Tropic.spot_intro q8 q24 22 _ 63 rfl rfl) q20 _ (Tropic.spot_intro q8 q24 6 q20 63 rfl rfl) q16 _
     (Tropic.spot_intro q8 q24 16 q16 63 rfl rfl) (@Tropic.Op.subRow q8 q16 q20)))
   have q123 := fun (q121 : ¬Tropic.Good q8 true false (Tropic.Op.sub q8 q16 q20)) => Iff.mp (Tropic.Op.ltNot q8 q20 q16) col_card_bound (@Iff.mpr _ _ (@Tropic.Op.leSub q8 q16 q20) (@Tropic.Step.sign_cover q8 _ q121))
   have q124 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (@Tropic.spot_intro q8 q24 22 _ 63 rfl rfl) (Classical.byContradiction q123)
   have q137 := Tropic.checked q8 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 2)) (Tropic.Pack.spot (Nat.pow 63 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 4)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 63 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 5)) (Tropic.Pack.spot (Nat.pow 63 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 7)))) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 8)) 8) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 9)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 9)) (Tropic.Pack.spot
     (Nat.pow 63 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 11)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 10))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 63 12))) 8) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 8)))) 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 13))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 14))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 15)))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 16)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 7)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 63 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 14)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 63 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 6))))))))) 63 rfl rfl
   have q139 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q24 0 q9 63 rfl rfl) _ _ (Tropic.spot_intro q8 q24 14 q23 63 rfl rfl) q74 q11 _ (@Tropic.Mag.plus q8 q24 q26 _ (@Tropic.Mag.ofUnit q8 q24 q26 _
     (@Tropic.Mag.ofOne q8 q24 _ (Tropic.spot_intro q8 q24 0 q9 63 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q72 _ q75)) (@Tropic.checked q8 q24 _ 63 rfl rfl)
   have q140 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q24 0 q9 63 rfl rfl) _ _ (Tropic.spot_intro q8 q24 16 q16 63 rfl rfl) q79 q11 _ (@Tropic.Mag.plus q8 q24 q26 _ (@Tropic.Mag.ofUnit q8 q24 q26 _
     (@Tropic.Mag.ofOne q8 q24 _ (Tropic.spot_intro q8 q24 0 q9 63 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q77 _ q80)) (@Tropic.checked q8 q24 _ 63 rfl rfl)
   have q142 := fun (q1 : ¬Much 2 q5 (Q 502)) => have q14 := (fun (q12 : ¬Tropic.Cmp q8 q13 (Q 502) q5) => q1 (@Iff.mpr _ _ (@Iff.refl _) q12) :); have q18 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q14)
     (Tropic.Step.cmp_z _ _ _ _ q17) :); have q25 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q24 2 q3 63 rfl rfl) _ _ (Tropic.spot_intro q8 q24 3 q4 63 rfl rfl) _ _ (Tropic.spot_intro q8 q24 4 q5 63 rfl rfl) (@Eq.refl (Obj.El
     (fixed ℝ)) q5) q18 :); have q27 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q24 1 (Q 502) 63 rfl rfl) _ _ (Tropic.spot_intro q8 q24 4 q5 63 rfl rfl) (Classical.byContradiction q14) (Tropic.Step.cmp_z _ _ _ _ q17)
     (Tropic.Mag.twoMark q8 q26) :); have q28 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q26 _ q25) _ q27 :); have q38 := (fun (q35 : Tropic.Good q8 true true q3) => have q36 := (Tropic.Step.sign_zero q8 q3 (trop_hnatCast
     (hcard Axis)) q35 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q14) (Tropic.Step.cmp_z _ _ _ _ q17) (Tropic.Step.prod_left q8 q3 q4 q5 rfl q36) :) :); have q40 := (fun (q29 : ¬Tropic.Cmp q8 q13 q3 (q19 * q20)) =>
     have q32 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q8 q24 7 _ 63 rfl rfl) q29 :); have q33 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 7))) q32 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 63 17))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q30 q31) :); have q34 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q24 _ q3 _ (@Tropic.Lin.radd q8 q24 _ _ (@Tropic.spot_intro q8 q24 17 _ 63 rfl rfl) _ _
     (@Tropic.spot_intro q8 q24 7 _ 63 rfl rfl) q3 _ (Tropic.spot_intro q8 q24 2 q3 63 rfl rfl) (@Tropic.Op.subRow q8 q3 _))) _ q33 :); (Tropic.Lin.finish q8 q24 true q3 true (Tropic.Pack.spot (Nat.pow 63 2))
     (Tropic.spot_intro q8 q24 2 q3 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 17)) (Tropic.Pack.spot (Nat.pow 63 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 2))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 17))))) q34 0 (@Tropic.checked q8 q24 _ 63 rfl rfl) q38 :) :); have q43 := (fun
     (q41 : Tropic.Good q8 false false q3) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q14) (Tropic.Step.cmp_z _ _ _ _ q17) (Tropic.Step.prod_left q8 q3 q4 q5 rfl q41) :); have q44 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q40) q43 :); have q45 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q24 5 q19 63 rfl rfl) _ _ (Tropic.spot_intro q8 q24 6 q20 63 rfl rfl) _ _ (@Tropic.spot_intro q8 q24 7 _ 63 rfl rfl) rfl q44 :);
     have q50 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q26 _ q45) _ (Tropic.Mag.ofUnit _ _ q26 _ q49) :); have q71 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q28 _ q50) _ (Tropic.Mag.plus _ _ _ _ q67 _ q70) :);
     have q96 := (fun (q94 : Tropic.Good q8 false false q4) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q14) (Tropic.Step.cmp_z _ _ _ _ q17) (Tropic.Step.prod_right q8 q3 q4 q5 rfl q94) :); have q98 := (fun
     (q82 : ¬Tropic.Cmp q8 q13 q4 (q22 * primeLog E)) => have q88 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (@Tropic.spot_intro q8 q24 11 _ 63 rfl rfl) q82 :); have q89 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 63 11)) q88 2 :); have q93 := (Tropic.Lin.plus _ _ _ _ _ q87 _ (Tropic.Lin.plus _ _ _ _ _ q89 _ q92) :); (Tropic.Lin.finish q8 q24 false q4 false (Tropic.Pack.spot (Nat.pow 63 3)) (Tropic.spot_intro q8 q24 3 q4 63 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 19)) 2))) (Tropic.Pack.times (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 20)) (Tropic.Pack.spot (Nat.pow 63 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 19))))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 63 11)) 2) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 20)) 2))) q93 0 (@Tropic.checked q8 q24 _ 63 rfl rfl) q96 :) :); have q99 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q24 3 q4 63 rfl rfl) _ _
     (@Tropic.spot_intro q8 q24 11 _ 63 rfl rfl) (Classical.byContradiction q98) q96 (Tropic.Mag.twoMark q8 q26) :); have q100 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q8 q24 q26 q13 q3 _ (Tropic.spot_intro q8 q24 2 q3 63 rfl rfl) _ _
     (@Tropic.spot_intro q8 q24 7 _ 63 rfl rfl) (Classical.byContradiction q40) q43 (Tropic.Mag.twoMark q8 q26)) _ q99 :); have q111 := (fun (q109 : Tropic.Good q8 true true q19) => Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q40) q43 (@Tropic.Step.prod_left q8 q19 q20 _ rfl (@Tropic.Step.sign_zero q8 q19 (@trop_hnatCast _) q109)) :); have q113 := (fun (q101 : ¬Tropic.Cmp q8 q13 q19 q23) =>
     have q103 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q24 14 q23 63 rfl rfl) q101 :); have q108 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 14))) q103 (Tropic.Pack.spot
     (Nat.pow 63 21)) q107 :); (Tropic.Lin.finish q8 q24 true q19 true (Tropic.Pack.spot (Nat.pow 63 5)) (Tropic.spot_intro q8 q24 5 q19 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 63 21)) (Tropic.Pack.spot (Nat.pow 63 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 14))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 14))) (Tropic.Pack.spot (Nat.pow 63 21))))
     (Tropic.Lin.plus _ _ _ _ _ q102 _ q108) 0 (@Tropic.checked q8 q24 _ 63 rfl rfl) q111 :) :); have q116 := (fun (q114 : Tropic.Good q8 false false q19) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q40) q43
     (@Tropic.Step.prod_left q8 q19 q20 _ rfl q114) :); have q117 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q24 5 q19 63 rfl rfl) _ _ (Tropic.spot_intro q8 q24 14 q23 63 rfl rfl) (Classical.byContradiction q113) q116
     (Tropic.Mag.twoMark q8 q26) :); have q128 := (fun (q126 : Tropic.Good q8 true true q20) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q40) q43 (@Tropic.Step.prod_right q8 q19 q20 _ rfl (@Tropic.Step.sign_zero q8 q20
     (@trop_hnatCast _) q126)) :); have q130 := (fun (q118 : ¬Tropic.Cmp q8 q13 q20 q16) => have q120 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q24 16 q16 63 rfl rfl) q118 :); have q125 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 16))) q120 (Tropic.Pack.spot (Nat.pow 63 22)) q124 :); (Tropic.Lin.finish q8 q24 true q20 true (Tropic.Pack.spot (Nat.pow 63 6)) (Tropic.spot_intro q8 q24 6 q20 63 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 22)) (Tropic.Pack.spot (Nat.pow 63 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 16))))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 63 16))) (Tropic.Pack.spot (Nat.pow 63 22)))) (Tropic.Lin.plus _ _ _ _ _ q119 _ q125) 0 (@Tropic.checked q8 q24 _ 63 rfl rfl) q128 :) :); have q133 := (fun (q131 : Tropic.Good q8 false false q20) =>
     Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q40) q43 (@Tropic.Step.prod_right q8 q19 q20 _ rfl q131) :); have q134 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q24 6 q20 63 rfl rfl) _ _
     (Tropic.spot_intro q8 q24 16 q16 63 rfl rfl) (Classical.byContradiction q130) q133 (Tropic.Mag.twoMark q8 q26) :); have q135 := (Tropic.Mag.plus _ _ _ _ q100 _ (Tropic.Mag.plus _ _ _ _ q117 _ q134) :);
     have q136 := (Tropic.Mag.plus _ _ _ _ q71 _ (Tropic.Mag.plus _ _ _ _ q81 _ q135) :); have q138 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q24 0 q9 63 rfl rfl) _ _ (Tropic.spot_intro q8 q24 1
     (Q 502) 63 rfl rfl) q17 q11 _ q136 q137 :); have q141 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q138 q139) q140 :); (Tropic.Mag.finish _ _ q141 :)
   exact Classical.byContradiction q142)

theorem info_cell : info (Cell E) ≺ Slack 687000000 := by
  rw [Cell, info_prod]; (set_option backward.isDefEq.respectTransparency false in
                         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                         let q3 := info (Registry E) + info (Pod E)
                         let q4 := Slack 687000000
                         have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                         let q7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                         let q8 := Tropic.Step.one q7
                         have q10 := fun (q5 : Tropic.Good q7 false false q8) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q5)
                         let q12 := Tropic.Step.two q7
                         have q14 := @Nat.le_of_ble_eq_true (Nat.succ 687000000) 688000000 rfl
                         let q15 := Slack 688000000
                         have q16 := @Iff.mp _ (¬Tropic.Cmp q7 q15 q4 q8) (@Iff.refl _) (Slack_gap q14)
                         let q17 := hlog (hnatCast (hcard (Pod E)))
                         let q18 := hlog (hnatCast (hcard (Registry E)))
                         let q19 := Q 502
                         let q20 := Q 509999999
                         let q21 : (Tropic.Basis q7) := { base := 13, env := Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q4) (Tropic.fork q7 2 (fun h => q3) (Tropic.fork q7 3 (fun h => q17) fun h => q15)))
                                                            (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => Tropic.Step.cost q7 q15) (Tropic.fork q7 6 (fun h => q18) fun h => q19)) (Tropic.fork q7 8 (fun h => Tropic.Step.cost q7 q19)
                           (Tropic.fork q7 9 (fun h => q20) fun h => Tropic.Step.cost q7 q20))) }
                         have q24 := Tropic.Lin.ofZero _ _ false q3 _ (@Tropic.Lin.rzNeg q7 q21 _ (@Tropic.Lin.radd q7 q21 q18 _ (@Tropic.spot_intro q7 q21 6 q18 13 rfl rfl) q17 _ (Tropic.spot_intro q7 q21 3 q17 13 rfl rfl) q3 _
                           (Tropic.spot_intro q7 q21 2 q3 13 rfl rfl) rfl))
                         let q26 := Tropic.Mag.join q7 (Tropic.Mag.join q7 q15 q19) q20
                         have q29 := @Iff.mp _ (¬Tropic.Cmp q7 q12 q19 q18) (@Iff.refl _) (info_registry E)
                         have q32 := Tropic.Mag.leftMark q7 q26 (Tropic.Mag.join q7 q15 q19) q20 (Tropic.Mag.rootMark q7 q26)
                         have q33 := Tropic.spot_intro q7 q21 8 (Tropic.Step.cost q7 q19) 13 rfl rfl
                         have q34 := Tropic.Mag.marked _ _ _ _ _ q33 (Tropic.Mag.rightMark _ _ _ _ q32)
                         let q36 := Tropic.Step.zero q7
                         have q38 := fun (q35 : Tropic.Good q7 false false q19) => @Iff.mp (0 < q19) (¬Tropic.Good q7 true true q19) (Tropic.Op.ltNot q7 q36 q19) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q7 q19 true q35)
                         have q39 := Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q7 q21 7 q19 13 rfl rfl) _ _ q33 (Tropic.Step.cost_lb q7 q19) q38 (Tropic.Mag.twoMark q7 q26)
                         have q43 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q21 0 q8 13 rfl rfl)
                         have q44 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q21 10 _ 13 rfl rfl) (@Tropic.Mag.rightMark q7 q26 _ q20 (Tropic.Mag.rootMark q7 q26))
                         have q45 := @Nat.le_of_ble_eq_true (Nat.succ 502) 509999999 rfl
                         have q46 := @Iff.mp _ (¬Tropic.Cmp q7 q19 q20 q8) (@Iff.refl _) (Q_gap q45)
                         have q47 := Tropic.spot_intro q7 q21 10 (Tropic.Step.cost q7 q20) 13 rfl rfl
                         have q48 := Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q7 q21 9 q20 13 rfl rfl) _ _ q47 (Tropic.Step.cost_lb q7 q20) (Tropic.Step.cmp_z _ _ _ _ q46) (Tropic.Mag.twoMark q7 q26)
                         have q49 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q26 _ q43) _ (Tropic.Mag.plus _ _ _ _ q44 _ q48)
                         have q50 := Tropic.checked q7 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0))
                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 10))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 9))))))) 13 rfl rfl
                         have q51 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q21 0 q8 13 rfl rfl) _ _ (Tropic.spot_intro q7 q21 9 q20 13 rfl rfl) q46 q10 _ q49 q50
                         have q52 := @Iff.mp _ (¬Tropic.Cmp q7 q20 q15 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                         have q53 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q21 5 _ 13 rfl rfl) (Tropic.Mag.leftMark _ _ _ _ q32)
                         have q56 := fun (q54 : Tropic.Good q7 false false q15) => @Iff.mp (0 < q15) (¬Tropic.Good q7 true true q15) (Tropic.Op.ltNot q7 q36 q15) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q7 q15 true q54)
                         have q57 := Tropic.spot_intro q7 q21 5 (Tropic.Step.cost q7 q15) 13 rfl rfl
                         have q58 := Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q7 q21 4 q15 13 rfl rfl) _ _ q57 (Tropic.Step.cost_lb q7 q15) q56 (Tropic.Mag.twoMark q7 q26)
                         have q59 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q26 _ q43) _ (Tropic.Mag.plus _ _ _ _ q53 _ q58)
                         have q60 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q21 0 q8 13 rfl rfl) _ _ (Tropic.spot_intro q7 q21 4 q15 13 rfl rfl) q52 q10 _ q59 (@Tropic.checked q7 q21 _ 13 rfl rfl)
                         have q69 := @Iff.mp _ (¬Tropic.Cmp q7 q12 q15 q17) (@Iff.refl _) (info_pod E)
                         have q73 := Tropic.checked q7 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                           (Nat.pow 13 0)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 13 3)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))))) 13 rfl rfl
                         have q75 := fun (q1 : ¬Much 2 q3 q4) => have q13 := (fun (q11 : ¬Tropic.Cmp q7 q12 q4 q3) => q1 (@Iff.mpr _ _ (@Iff.refl _) q11) :); have q22 := (Tropic.Mag.weak _ _ _ _ _ _
                           (Tropic.spot_intro q7 q21 1 q4 13 rfl rfl) _ _ (Tropic.spot_intro q7 q21 2 q3 13 rfl rfl) (Classical.byContradiction q13) (Tropic.Step.cmp_z _ _ _ _ q16) (Tropic.Mag.twoMark q7 q15) :);
                           have q27 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q21 1 q4 13 rfl rfl) _ _ (Tropic.spot_intro q7 q21 2 q3 13 rfl rfl) (Classical.byContradiction q13) (Tropic.Step.cmp_z _ _ _ _ q16)
                           (Tropic.Mag.twoMark q7 q26) :); have q28 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q13) (Tropic.Step.cmp_z _ _ _ _ q16) :); have q62 := (fun (q25 : Tropic.Cmp q7 q12 q3 q18) =>
                           have q30 := (Tropic.Mag.strong _ _ q26 _ _ _ (Tropic.spot_intro q7 q21 6 q18 13 rfl rfl) _ _ (Tropic.spot_intro q7 q21 7 q19 13 rfl rfl) q29 (Tropic.Step.cmp_link _ _ _ _ q25 q28) :);
                           have q31 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q21 _ _ (@Tropic.Mag.ofOne q7 q21 _ (Tropic.spot_intro q7 q21 0 q8 13 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q27 _ q30) :);
                           have q40 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q21 2 q3 13 rfl rfl) _ _ (Tropic.spot_intro q7 q21 6 q18 13 rfl rfl) q25 q28 (Tropic.Mag.twoMark q7 q26) :);
                           have q41 := (Tropic.Mag.plus _ _ _ _ q34 _ (Tropic.Mag.plus _ _ _ _ q39 _ q40) :); have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q21 0 q8 13 rfl rfl) _ _
                           (Tropic.spot_intro q7 q21 1 q4 13 rfl rfl) q16 q10 _ (Tropic.Mag.plus _ _ _ _ q31 _ q41) (@Tropic.checked q7 q21 _ 13 rfl rfl) :); have q61 := (Tropic.Mag.joinOut _ _ _ _
                           (Tropic.Mag.joinOut _ _ _ _ q42 q51) q60 :); (Tropic.Mag.finish _ _ q61 :) :); have q63 := (Tropic.Lin.ofSmall q7 q21 false q3 false q18 (Tropic.Pack.spot (Nat.pow 13 6))
                           (Tropic.spot_intro q7 q21 6 q18 13 rfl rfl) q62 :); have q67 := (fun (q23 : ¬Tropic.Cmp q7 q12 q3 q17) => have q64 := (Tropic.Lin.ofSmall q7 q21 false q3 false q17 (Tropic.Pack.spot (Nat.pow 13 3))
                           (Tropic.spot_intro q7 q21 3 q17 13 rfl rfl) q23 :); have q65 := (Tropic.Lin.plus q7 q21 false q3 (Tropic.Pack.spot (Nat.pow 13 6)) q63 (Tropic.Pack.spot (Nat.pow 13 3)) q64 :);
                           (Tropic.Lin.finish q7 q21 false q3 false (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q7 q21 2 q3 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                           (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 3))))
                           (Tropic.Lin.plus _ _ _ _ _ q24 _ q65) 0 (@Tropic.checked q7 q21 _ 13 rfl rfl) q28 :) :); have q68 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q67) q28 :);
                           have q70 := (Tropic.Mag.strong _ _ q15 _ _ _ (Tropic.spot_intro q7 q21 3 q17 13 rfl rfl) _ _ (Tropic.spot_intro q7 q21 4 q15 13 rfl rfl) q69 q68 :); have q71 := (Tropic.Mag.plus _ _ _ _
                           (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ (@Tropic.spot_intro q7 _ 0 q8 13 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q22 _ q70) :); have q72 := (Tropic.Mag.plus _ _ _ _ q71 _
                           (@Tropic.Mag.plus q7 q21 q15 _ (@Tropic.Mag.marked q7 q21 q15 q15 _ q57 (@Tropic.Mag.rootMark q7 q15)) _ (@Tropic.Mag.plus q7 q21 q15 _ (@Tropic.Mag.weak q7 q21 q15 q12 q15 _
                           (Tropic.spot_intro q7 q21 4 q15 13 rfl rfl) _ _ q57 (Tropic.Step.cost_lb q7 q15) q56 (Tropic.Mag.twoMark q7 q15)) _ (@Tropic.Mag.weak q7 q21 q15 q12 q3 _ (Tropic.spot_intro q7 q21 2 q3 13 rfl rfl) q17 _
                           (Tropic.spot_intro q7 q21 3 q17 13 rfl rfl) (Classical.byContradiction q67) q28 (Tropic.Mag.twoMark q7 q15)))) :); have q74 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q21 0 q8 13 rfl rfl) _ _
                           (Tropic.spot_intro q7 q21 1 q4 13 rfl rfl) q16 q10 _ q72 q73 :); (Tropic.Mag.finish _ _ q74 :)
                         exact Classical.byContradiction q75)

theorem card_limits_step (i : ℕ) (A : Obj) [fa : HFinite A] [na : Nonempty A]
    (h : info A ≤ Slack i) :
    1 ≤ (hcard A : ℝˢ) ∧ (hcard A : ℝˢ) ≤ Cloud i := by
  unfold Cloud
  (suffices q0 : ∀ (x6 : Type u_1), ∀ [x7 : Finite x6], ∀ [x8 : Nonempty x6], ∀ (capture : ℝ), (Real.log (Nat.cast (Nat.card x6)) ≤ capture) → @And (@LE.le ℝ _ 1 (Nat.cast (Nat.card x6))) (Nat.cast (Nat.card x6) ≤ Real.exp capture) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q11 := fixed ℝ
      have q45 := fun (q1 : ShelfModel.Stage) => have q43 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 A q2) => have q4 := (Transfer.tr_fact (IsHFinite A) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ A _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q42 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q40 := (fun (q7 : Reidx q5.stage)
        (q8 : ∀ (i : ShelfModel.Sample), Nonempty (q2 (q5.run (q7.run i)))) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ A _ (fun i => q2 (q5.run (q7.run i)))
        (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q5) q7) :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 A) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard A) _
        (fun i => Nat.card (q2 (q5.run (q7.run i)))) (@Transfer.Prog.models_empty q7.stage) q13 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hcard A)) _ q14 :);
        have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (hnatCast (hcard A)) _ (fun i => Nat.cast (Nat.card (q2 (q5.run (q7.run i))))) (@Transfer.Prog.models_empty q7.stage) q15 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _
        (hlog._proof_1 (hnatCast (hcard A))) _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (info A) _ (fun i => Real.log (Nat.cast (Nat.card (q2 (q5.run (q7.run i)))))) (@Transfer.Prog.models_empty q7.stage) q17 :);
        have q38 := (fun (q9 : ShelfModel.Sample → ℝ) (q10 : Rep q7.stage (Slack i) q9) => have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (Slack i) _ q9 q18 q10 :); have q20 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q19 :); have q37 := (fun (q21 : Reidx q7.stage) (q22 : ∀ (i : ShelfModel.Sample), Real.log (Nat.cast (Nat.card (q2 (q5.run (q7.run (q21.run i)))))) ≤ q9 (q21.run i)) => have q23 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q11 _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q21.stage) (@Transfer.tr_std q21.stage ℝ 1) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard A) _ (fun i => Nat.card (q2 (q5.run (q7.run
        (q21.run i))))) (@Transfer.Prog.models_empty q21.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (hcard._proof_1 A) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ A _ _ (@Transfer.Prog.models_empty q21.stage) (@Rep.reidx _ _ _ A _
        (Rep.reidx (Rep.reidx q3 q5) q7) q21))) :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hcard A)) _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (hnatCast (hcard A)) _
        (fun i => Nat.cast (Nat.card (q2 (q5.run (q7.run (q21.run i)))))) q23 q25 :); have q27 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (Slack i) _
        (fun i => q9 (q21.run i)) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx q10 q21) :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 (Slack i)) _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _
        (hnatCast (hcard A)) _ (fun i => Nat.cast (Nat.card (q2 (q5.run (q7.run (q21.run i)))))) (@Transfer.Prog.models_empty q21.stage) q25 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (hexp (Slack i)) _ (fun i =>
        Real.exp (q9 (q21.run i))) q30 q29 :); have q32 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q31 :); have q35 := (fun (q33 : ShelfModel.Sample) => @q0 _ (q6 (q7.run (q21.run q33))) (q8 (q21.run q33)) _ (q22 q33) :);
        have q36 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q27 q32) q35 :); (Transfer.doneBase q21.stage _ q36 :) :); (Transfer.dischargeProof _ _ _ h _ q20 q37 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q7.stage Type ℝ) q38 :) :); (Transfer.dischargeProof _ _ _ na _ (Transfer.tr_nonempty _ _ (Rep.reidx q3 q5)) q40 :) :); (Transfer.dischargeProof _ _ _ fa _ q4 q42 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q43 :)
      exact Transfer.doneClose _ _ q45); clear A fa na h; intro A fa na capture h)
  exact ⟨by exact_mod_cast Nat.card_pos (α:=A), (Real.log_le_iff_le_exp
    (Nat.cast_pos.mpr Nat.card_pos)).mp h⟩

theorem info_testable {A : Obj} [HFinite A] [Nonempty A] (h : info A ≤ Slack 1) :
    Testable A := by
  rw [testable_iff_card]; (set_option backward.isDefEq.respectTransparency false in
                           rename_i qi1 qi2
                           let q2 : (Hy ℝ) := hnatCast (hcard A)
                           have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                           let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                           let q6 := Tropic.Step.one q5
                           have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                           let q9 := Cloud 1
                           let q10 := Tropic.Op.sub q5 q2 q9
                           let q11 : (Tropic.Basis q5) := { base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q9)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h =>
                             q9) fun h => horizonH) (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 horizonH) fun h => q10)) }
                           have q12 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q11 0 q6 9 rfl rfl)
                           let q13 := Tropic.Mag.join q5 horizonH q9
                           have q14 := Tropic.Mag.rightMark q5 q13 horizonH q9 (Tropic.Mag.rootMark q5 q13)
                           have q15 := Tropic.spot_intro q5 q11 2 (Tropic.Step.cost q5 q9) 9 rfl rfl
                           have q16 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q13 _ q12) _ (Tropic.Mag.marked _ _ _ _ _ q15 q14)
                           have q17 := @Iff.mp _ (¬Tropic.Cmp q5 (expJ 1000000) q9 q6) (@Iff.refl _) (spire_cloud 1)
                           let q18 := Tropic.Step.two q5
                           have q19 := Tropic.Mag.weak q5 q11 q13 q18 q9 (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.spot_intro q5 q11 3 q9 9 rfl rfl) (Tropic.Step.cost q5 q9) (Tropic.Pack.spot (Nat.pow 9 2)) q15 (Tropic.Step.cost_lb q5 q9)
                             (Tropic.Step.cmp_z _ _ _ _ q17) (Tropic.Mag.twoMark q5 q13)
                           have q22 := @Iff.mp _ (Tropic.Good q5 true true q10) (Tropic.Op.leSub q5 q2 q9) (@And.right _ _ (@card_limits_step _ A qi1 qi2 h))
                           have q23 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q5 q11 6 q10 9 rfl rfl) q22
                           have q33 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                             (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus
                             (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
                           have q35 := @Iff.mp _ (¬Tropic.Cmp q5 q9 horizonH q6) (Iff.refl (¬Grow q9 horizonH 1)) (And.right (And.right (Cloud_growth 1)))
                           have q36 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q13 _ q12) _ (@Tropic.Mag.plus q5 q11 q13 _ (@Tropic.Mag.marked q5 q11 q13 _ _ (@Tropic.spot_intro q5 q11 5 _ 9 rfl rfl) (@Tropic.Mag.leftMark q5 q13 _ q9
                             (Tropic.Mag.rootMark q5 q13))) _ (@Tropic.Mag.weak q5 q11 q13 q18 _ _ (Tropic.spot_intro q5 q11 4 horizonH 9 rfl rfl) _ _ (@Tropic.spot_intro q5 q11 5 _ 9 rfl rfl) (@Tropic.Step.cost_lb q5 _)
                             (@Tropic.Step.cmp_z q5 q9 _ q6 q35) (Tropic.Mag.twoMark q5 q13)))
                           have q37 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q11 0 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q11 4 horizonH 9 rfl rfl) q35 q8 _ q36 (@Tropic.checked q5 q11 _ 9 rfl rfl)
                           have q39 := fun (q1 : ¬Grow horizonH q2 1) => have q28 := (fun (q26 : Tropic.Good q5 true true q2) => have q27 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (hcard A)) q26 :);
                             (Tropic.Step.cmp_z q5 horizonH q2 q6 q1 q27 :) :); have q30 := (fun (q20 : ¬Tropic.Cmp q5 q18 q2 q9) => have q21 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q11 3 q9 9 rfl rfl) q20 :);
                             have q24 := (Tropic.Lin.plus q5 q11 true q2 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) q21 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6))) q23 :); have q25 := (Tropic.Lin.plus _ _ _ _ _
                             (@Tropic.Lin.ofZero q5 q11 _ q2 _ (@Tropic.Lin.radd q5 q11 q10 _ (@Tropic.spot_intro q5 q11 6 q10 9 rfl rfl) q9 _ (Tropic.spot_intro q5 q11 3 q9 9 rfl rfl) q2 _ (Tropic.spot_intro q5 q11 1 q2 9 rfl rfl)
                             (@Tropic.Op.subRow q5 q2 q9))) _ q24 :); (Tropic.Lin.finish q5 q11 true q2 true (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.spot_intro q5 q11 1 q2 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.spot (Nat.pow 9 6)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 9 6))))) q25 0 (@Tropic.checked q5 q11 _ 9 rfl rfl) q28 :) :); have q31 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q11 1 q2 9 rfl rfl) _ _
                             (Tropic.spot_intro q5 q11 3 q9 9 rfl rfl) (Classical.byContradiction q30) (Tropic.Step.cmp_z q5 horizonH q2 q6 q1) (Tropic.Mag.twoMark q5 q13) :); have q32 := (Tropic.Mag.plus _ _ _ _ q16 _
                             (Tropic.Mag.plus _ _ _ _ q19 _ q31) :); have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q11 0 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q11 1 q2 9 rfl rfl) q1 q8 _ q32 q33 :);
                             (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q34 q37) :)
                           exact Classical.byContradiction q39)

instance : Testable (Packet E) :=
  info_testable (by (set_option backward.isDefEq.respectTransparency false in
                     let q2 := Slack 1
                     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                     let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                     let q5 := Q 509999999
                     let q6 := Tropic.Step.one q4
                     have q7 := @Iff.mp _ (¬Tropic.Cmp q4 q5 q2 q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                     have q10 := fun (q8 : Tropic.Good q4 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q8)
                     let q12 := hlog (hnatCast (hcard (Packet E)))
                     let q13 := Q 891
                     let q14 := Tropic.Op.sub q4 q12 q2
                     let q15 : (Tropic.Basis q4) := { base := 11, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q2) (Tropic.fork q4 2 (fun h => q12) fun h => q13)) (Tropic.fork q4 5 (Tropic.fork q4 4
                       (fun h => Tropic.Step.cost q4 q13) fun h => q5) (Tropic.fork q4 6 (fun h => Tropic.Step.cost q4 q5) fun h => q14)) }
                     have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q15 7 q14 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 q2 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 2 q12 11 rfl rfl) (Tropic.Op.subRow q4 q12 q2)
                     have q17 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rzNeg _ _ _ q16)
                     let q28 := Tropic.Step.zero q4
                     have q30 := fun (q27 : Tropic.Good q4 false false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q4 true true q2) (Tropic.Op.ltNot q4 q28 q2) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q4 q2 true q27)
                     let q31 := Tropic.Step.two q4
                     have q32 := @Iff.mp _ (¬Tropic.Cmp q4 q31 q13 q12) (@Iff.refl _) (info_packet_bound E)
                     let q33 := Tropic.Mag.join q4 q5 q13
                     have q36 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q4 q33)
                     have q37 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q4 q15 4 _ 11 rfl rfl) q36
                     have q40 := fun (q38 : Tropic.Good q4 false false q13) => @Iff.mp (0 < q13) (¬Tropic.Good q4 true true q13) (Tropic.Op.ltNot q4 q28 q13) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q4 q13 true q38)
                     have q41 := Tropic.spot_intro q4 q15 4 (Tropic.Step.cost q4 q13) 11 rfl rfl
                     have q42 := Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q4 q15 3 q13 11 rfl rfl) _ _ q41 (Tropic.Step.cost_lb q4 q13) q40 (Tropic.Mag.twoMark q4 q33)
                     have q45 := Tropic.checked q4 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                       (Nat.pow 11 0)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.plus
                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                       (Nat.pow 11 1)))))))) 11 rfl rfl
                     have q47 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q15 0 q6 11 rfl rfl)
                     have q48 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q4 q33)
                     have q49 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q4 q15 6 _ 11 rfl rfl) q48
                     have q50 := @Nat.le_of_ble_eq_true (Nat.succ 891) 509999999 rfl
                     have q51 := @Iff.mp _ (¬Tropic.Cmp q4 q13 q5 q6) (@Iff.refl _) (Q_gap q50)
                     have q52 := Tropic.spot_intro q4 q15 6 (Tropic.Step.cost q4 q5) 11 rfl rfl
                     have q53 := Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q4 q15 5 q5 11 rfl rfl) _ _ q52 (Tropic.Step.cost_lb q4 q5) (Tropic.Step.cmp_z _ _ _ _ q51) (Tropic.Mag.twoMark q4 q33)
                     have q54 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q33 _ q47) _ (Tropic.Mag.plus _ _ _ _ q49 _ q53)
                     have q55 := Tropic.checked q4 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))))) 11 rfl rfl
                     have q56 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 0 q6 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 5 q5 11 rfl rfl) q51 q10 _ q54 q55
                     have q58 := fun (q1 : ¬info (Packet E) ≤ q2) => have q21 := (fun (q19 : ¬Tropic.Good q4 true false q14) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q12 q2) (@Tropic.Step.sign_cover q4 q14 q19)) :);
                       have q22 := (Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q4 q15 7 q14 11 rfl rfl) (Classical.byContradiction q21) :); have q25 := (fun (q11 : ¬Tropic.Promo q4 true q2 q12) =>
                       have q18 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q15 2 q12 11 rfl rfl) q11 :); have q23 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q18 (Tropic.Pack.spot
                       (Nat.pow 11 7)) q22 :); (Tropic.Lin.finish q4 q15 true q2 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q4 _ 1 q2 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                       (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.spot
                       (Nat.pow 11 7)))) (Tropic.Lin.plus _ _ _ _ _ q17 _ q23) 0 (@Tropic.checked q4 q15 _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ q2) (@And.left _ _ (@Slack_growth _))) :) :);
                       have q26 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q25) :); have q34 := (Tropic.Mag.strong _ _ q33 _ _ _ (Tropic.spot_intro q4 q15 2 q12 11 rfl rfl) _ _
                       (Tropic.spot_intro q4 q15 3 q13 11 rfl rfl) q32 (Tropic.Step.cmp_link _ q31 _ _ q26 q30) :); have q35 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _
                       (@Tropic.spot_intro q4 _ 0 q6 11 rfl rfl))) _ q34 :); have q43 := (Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q4 q15 1 q2 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 2 q12 11 rfl rfl) q26 q30
                       (Tropic.Mag.twoMark q4 q33) :); have q44 := (Tropic.Mag.plus _ _ _ _ q37 _ (Tropic.Mag.plus _ _ _ _ q42 _ q43) :); have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 0 q6 11 rfl rfl) _ _
                       (Tropic.spot_intro q4 q15 1 q2 11 rfl rfl) q7 q10 _ (Tropic.Mag.plus _ _ _ _ q35 _ q44) q45 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q46 q56) :)
                     exact Classical.byContradiction q58))

instance : Testable (Marks E) :=
  info_testable (by (set_option backward.isDefEq.respectTransparency false in
                     let q2 := Slack 1
                     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                     let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                     let q5 := Q 509999999
                     let q6 := Tropic.Step.one q4
                     have q7 := @Iff.mp _ (¬Tropic.Cmp q4 q5 q2 q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                     have q10 := fun (q8 : Tropic.Good q4 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q8)
                     have q11 := Q_gap (@Nat.le_of_ble_eq_true (Nat.succ 200) 500 rfl)
                     let q12 := Q 200
                     let q13 := Q 500
                     have q14 := @Iff.mp _ (¬Tropic.Cmp q4 q12 q13 q6) (@Iff.refl _) q11
                     let q15 := q13 ^ 1000
                     let q16 := hlog (master E)
                     let q17 := m * q16
                     let q18 := J ^ 8
                     let q19 := primeLog E
                     let q20 := q18 * q19
                     let q21 := hlog (hnatCast (hcard (Marks E)))
                     let q22 := Tropic.Op.sub q4 q21 q17
                     let q23 := Tropic.Op.sub q4 q6 q19
                     let q24 : (Tropic.Basis q4) := { base := 4049, env := Tropic.fork q4 8 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q2) (Tropic.fork q4 2 (fun h => q13) fun h => q15)) (Tropic.fork q4 5
                                                        (Tropic.fork q4 4 (fun h => q16) fun h => q17) (Tropic.fork q4 6 (fun h => q12) (Tropic.fork q4 7 (fun h => q18) fun h => q19)))) (Tropic.fork q4 13 (Tropic.fork q4 10
                       (Tropic.fork q4 9 (fun h => q20) fun h => Tropic.Step.cost q4 q12) (Tropic.fork q4 11 (fun h => Tropic.Step.cost q4 q13) (Tropic.fork q4 12 (fun h => q5) fun h => Tropic.Step.cost q4 q5))) (Tropic.fork q4 15
                       (Tropic.fork q4 14 (fun h => Tropic.Op.sub q4 q21 q2) fun h => q21) (Tropic.fork q4 16 (fun h => q22) (Tropic.fork q4 17 (fun h => q23) fun h => Tropic.Op.sub q4 q16 q20)))) }
                     have q25 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q4 q24 2 q13 4049 rfl rfl) _ _ (Tropic.spot_intro q4 q24 3 q15 4049 rfl rfl) _ (@Eq.refl (Obj.El (fixed ℝ)) q15) (Tropic.Step.cmp_z _ _ _ _ q14)
                     let q26 := Tropic.Mag.join q4 (Tropic.Mag.join q4 q5 q12) q13
                     have q28 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q24 16 q22 4049 rfl rfl) _ _ (Tropic.spot_intro q4 q24 5 q17 4049 rfl rfl) _ _ (Tropic.spot_intro q4 q24 15 q21 4049 rfl rfl) (Tropic.Op.subRow q4 q21 q17)
                     have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q24 _ (@Tropic.Lin.radd q4 q24 _ _ (@Tropic.spot_intro q4 q24 14 _ 4049 rfl rfl) q2 _ (Tropic.spot_intro q4 q24 1 q2 4049 rfl rfl) q21 _
                       (@Tropic.spot_intro q4 q24 15 q21 4049 rfl rfl) (@Tropic.Op.subRow q4 q21 q2))) _ q28
                     have q36 := @Iff.mp (info (Marks E) = q17) (Tropic.Good q4 false false q22) (Tropic.Op.eqSub q4 q21 q17) (info_marks E)
                     have q37 := Tropic.Lin.ofGood q4 q24 true q2 true q22 (Tropic.Pack.spot (Nat.pow 4049 16)) (Tropic.spot_intro q4 q24 16 q22 4049 rfl rfl) (Tropic.Step.of_zero _ _ true q36)
                     let q43 := Tropic.Step.zero q4
                     have q45 := fun (q42 : Tropic.Good q4 false false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q4 true true q2) (Tropic.Op.ltNot q4 q43 q2) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q4 q2 true q42)
                     let q46 := Tropic.Step.two q4
                     have q51 := fun (q49 : Tropic.Good q4 false false q12) => @Iff.mp (0 < q12) (¬Tropic.Good q4 true true q12) (Tropic.Op.ltNot q4 q43 q12) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q4 q12 true q49)
                     have q52 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q4 q24 6 q12 4049 rfl rfl) _ _ (Tropic.spot_intro q4 q24 7 q18 4049 rfl rfl) _ rfl q51
                     have q56 := fun (q53 : Tropic.Good q4 false false q18) => have q54 := (Tropic.Step.of_zero q4 q12 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 q12 q18 7 rfl) q53) :);
                       (@Iff.mp (0 < q12) (¬Tropic.Good q4 true true q12) (Tropic.Op.ltNot q4 q43 q12) (@And.left _ _ (@Q_large _)) q54 :)
                     have q59 := @Iff.mp (1 ≤ q19) (Tropic.Good q4 true true q23) (Tropic.Op.leSub q4 q6 q19) (And.left (primeLog_size E))
                     have q60 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro q4 q24 17 q23 4049 rfl rfl) q59
                     have q64 := fun (q57 : ¬Tropic.Promo q4 true q6 q19) => have q58 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q24 8 q19 4049 rfl rfl) q57 :); have q61 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                       (Tropic.Pack.spot (Nat.pow 4049 8))) q58 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4049 17))) q60 :); have q62 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q24 _ q6 _ (@Tropic.Lin.radd q4 q24 q23 _
                       (@Tropic.spot_intro q4 q24 17 q23 4049 rfl rfl) q19 _ (Tropic.spot_intro q4 q24 8 q19 4049 rfl rfl) q6 _ (Tropic.spot_intro q4 q24 0 q6 4049 rfl rfl) (@Tropic.Op.subRow q4 q6 q19))) _ q61 :);
                       (Tropic.Lin.finish q4 q24 true q6 true (Tropic.Pack.spot (Nat.pow 4049 0)) (Tropic.spot_intro q4 q24 0 q6 4049 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4049 17))
                          (Tropic.Pack.spot (Nat.pow 4049 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4049 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4049 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                          (Nat.pow 4049 17))))) q62 0 (@Tropic.checked q4 q24 _ 4049 rfl rfl) (Tropic.Step.pos_one q4) :)
                     have q65 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q64)
                     have q66 := Tropic.Step.prod_nz q4 q18 q19 q20 rfl q56 (Tropic.Step.cmp_link _ q46 _ _ q65 q10)
                     have q67 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q4 q24 7 q18 4049 rfl rfl) _ _ (Tropic.spot_intro q4 q24 8 q19 4049 rfl rfl) _ _ (Tropic.spot_intro q4 q24 9 q20 4049 rfl rfl) rfl q66
                     have q68 := Tropic.Mag.weak _ _ _ q46 _ _ (Tropic.spot_intro q4 q24 8 q19 4049 rfl rfl) _ _ (Tropic.spot_intro q4 q24 0 q6 4049 rfl rfl) (And.right (primeLog_size E)) (Tropic.Step.cmp_link _ q46 _ _ q65 q10)
                       (Tropic.Mag.twoMark q4 q26)
                     have q69 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q26 _ q67) _ q68
                     have q70 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q26 _ q52) _ q69
                     have q71 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q4 q26 _ q13 (@Tropic.Mag.rootMark q4 q26))
                     have q72 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q4 q24 10 _ 4049 rfl rfl) q71
                     have q73 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q4 q24 11 _ 4049 rfl rfl) (@Tropic.Mag.rightMark q4 q26 _ q13 (@Tropic.Mag.rootMark q4 q26))
                     have q74 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q4 q24 q26 _ (@Tropic.Mag.weak q4 q24 q26 q46 q12 _ (Tropic.spot_intro q4 q24 6 q12 4049 rfl rfl) _ _ (@Tropic.spot_intro q4 q24 10 _ 4049 rfl rfl)
                       (@Tropic.Step.cost_lb q4 q12) q51 (Tropic.Mag.twoMark q4 q26)) 8) _ (Tropic.Mag.times _ _ _ _ q73 1000)
                     have q75 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q72 8) _ q74
                     have q79 := Tropic.spot_intro q4 q24 18 (Tropic.Op.sub q4 q16 q20) 4049 rfl rfl
                     have q80 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q16 q20) (@log_master E))
                     have q95 := Tropic.checked q4 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4049 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4049 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4049 2)) 1000) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4049 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4049 3))
                       (Tropic.Pack.spot (Nat.pow 4049 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4049 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4049 6)) 8) (Tropic.Pack.swap
                       (Tropic.Pack.spot (Nat.pow 4049 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4049 7)) (Tropic.Pack.spot (Nat.pow 4049 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                       (Nat.pow 4049 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4049 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4049 8))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                       (Tropic.Pack.spot (Nat.pow 4049 10))) 8) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4049 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4049 6)))) 8) (Tropic.Pack.times
                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4049 11))) 1000))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4049 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4049 2)))) 1000)
                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4049 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4049 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4049 9)) (Tropic.Pack.swap (Tropic.Pack.spot
                       (Nat.pow 4049 4))))))))) 4049 rfl rfl
                     have q97 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q24 0 q6 4049 rfl rfl)
                     have q98 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q26 _ q97) _ (@Tropic.Mag.plus q4 q24 q26 _ q73 _ (@Tropic.Mag.weak q4 q24 q26 q46 q13 _ (Tropic.spot_intro q4 q24 2 q13 4049 rfl rfl) _ _
                       (@Tropic.spot_intro q4 q24 11 _ 4049 rfl rfl) (@Tropic.Step.cost_lb q4 q13) (Tropic.Step.cmp_z _ _ _ _ q14) (Tropic.Mag.twoMark q4 q26)))
                     have q99 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q24 0 q6 4049 rfl rfl) _ _ (Tropic.spot_intro q4 q24 2 q13 4049 rfl rfl) q14 q10 _ q98 (@Tropic.checked q4 q24 _ 4049 rfl rfl)
                     have q100 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q4 q26 _ q13 (@Tropic.Mag.rootMark q4 q26))
                     have q101 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q4 q24 13 _ 4049 rfl rfl) q100
                     have q102 := @Nat.le_of_ble_eq_true (Nat.succ 500) 509999999 rfl
                     have q103 := @Iff.mp _ (¬Tropic.Cmp q4 q13 q5 q6) (@Iff.refl _) (Q_gap q102)
                     have q104 := Tropic.Mag.weak _ _ _ q46 _ _ (Tropic.spot_intro q4 q24 12 q5 4049 rfl rfl) _ _ (@Tropic.spot_intro q4 q24 13 _ 4049 rfl rfl) (Tropic.Step.cost_lb q4 q5) (Tropic.Step.cmp_z _ _ _ _ q103)
                       (Tropic.Mag.twoMark q4 q26)
                     have q105 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q26 _ q97) _ (Tropic.Mag.plus _ _ _ _ q101 _ q104)
                     have q106 := Tropic.checked q4 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4049 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4049 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4049 0))
                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4049 13))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4049 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4049 12))))))) 4049 rfl rfl
                     have q107 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q24 0 q6 4049 rfl rfl) _ _ (Tropic.spot_intro q4 q24 12 q5 4049 rfl rfl) q103 q10 _ q105 q106
                     have q109 := fun (q1 : ¬info (Marks E) ≤ q2) => have q32 := (fun (q30 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 q21 q2)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q21 q2) (@Tropic.Step.sign_cover q4 _ q30)) :);
                       have q33 := (Tropic.Lin.ofGood _ _ _ q2 _ _ _ (@Tropic.spot_intro q4 q24 14 _ 4049 rfl rfl) (Classical.byContradiction q32) :); have q34 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q2 _ q29)
                       (Tropic.Pack.spot (Nat.pow 4049 14)) q33 :); have q40 := (fun (q27 : ¬Tropic.Promo q4 true q2 q17) => have q35 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q24 5 q17 4049 rfl rfl) q27 :);
                       have q38 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4049 5))) q35 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4049 16))) q37 :); (Tropic.Lin.finish q4 q24 true q2 true (Tropic.Pack.spot
                       (Nat.pow 4049 1)) (Tropic.spot_intro q4 q24 1 q2 4049 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4049 14))
                       (Tropic.Pack.spot (Nat.pow 4049 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4049 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4049 16)) (Tropic.Pack.spot (Nat.pow 4049 5)))
                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4049 15))))) (Tropic.Pack.spot (Nat.pow 4049 14))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4049 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                       (Nat.pow 4049 16))))) (Tropic.Lin.plus _ _ _ _ _ q34 _ q38) 0 (@Tropic.checked q4 q24 _ 4049 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ q2) (@And.left _ _ (@Slack_growth _))) :) :);
                       have q41 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q40) :); have q47 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q4 q24 3 q15 4049 rfl rfl) _ _ (Tropic.spot_intro q4 q24 4 q16 4049 rfl rfl) _ _
                       (Tropic.spot_intro q4 q24 5 q17 4049 rfl rfl) rfl (Tropic.Step.cmp_link _ q46 _ _ q41 q45) :); have q48 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q26 _ q25) _ (Tropic.Mag.ofUnit _ _ q26 _ q47) :);
                       have q76 := (Tropic.Mag.weak _ _ _ q46 _ _ (Tropic.spot_intro q4 q24 1 q2 4049 rfl rfl) _ _ (Tropic.spot_intro q4 q24 5 q17 4049 rfl rfl) q41 q45 (Tropic.Mag.twoMark q4 q26) :); have q86 := (fun
                       (q83 : Tropic.Good q4 true true q16) => have q84 := (Tropic.Step.prod_sign q4 q15 q16 q17 rfl false true (Tropic.Step.pow_even q4 q13 q15 500 rfl) q83 :); (Tropic.Step.promo_sign _ _ _ _
                       (Classical.byContradiction q40) q84 :) :); have q88 := (fun (q77 : ¬Tropic.Cmp q4 q46 q16 q20) => have q78 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q24 9 q20 4049 rfl rfl) q77 :);
                       have q81 := (Tropic.Lin.plus q4 q24 true q16 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4049 9))) q78 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4049 18))) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q79 q80) :);
                       have q82 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q24 _ q16 _ (@Tropic.Lin.radd q4 q24 _ _ (@Tropic.spot_intro q4 q24 18 _ 4049 rfl rfl) q20 _ (Tropic.spot_intro q4 q24 9 q20 4049 rfl rfl) q16 _
                       (Tropic.spot_intro q4 q24 4 q16 4049 rfl rfl) (@Tropic.Op.subRow q4 q16 q20))) _ q81 :); (Tropic.Lin.finish q4 q24 true q16 true (Tropic.Pack.spot (Nat.pow 4049 4)) (Tropic.spot_intro q4 q24 4 q16 4049 rfl rfl)
                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4049 18)) (Tropic.Pack.spot (Nat.pow 4049 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4049 4)))) (Tropic.Pack.plus
                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4049 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4049 18))))) q82 0 (@Tropic.checked q4 q24 _ 4049 rfl rfl) q86 :) :); have q91 := (fun
                       (q89 : Tropic.Good q4 false false q16) => Tropic.Step.cmp_link _ q46 _ _ q41 q45 (Tropic.Step.prod_right q4 q15 q16 q17 rfl q89) :); have q92 := (Tropic.Mag.weak _ _ _ _ _ _
                       (Tropic.spot_intro q4 q24 4 q16 4049 rfl rfl) _ _ (Tropic.spot_intro q4 q24 9 q20 4049 rfl rfl) (Classical.byContradiction q88) q91 (Tropic.Mag.twoMark q4 q26) :); have q93 := (Tropic.Mag.plus _ _ _ _
                       (@Tropic.Mag.times q4 q24 q26 _ (@Tropic.Mag.weak q4 q24 q26 q46 q13 _ (Tropic.spot_intro q4 q24 2 q13 4049 rfl rfl) _ _ (@Tropic.spot_intro q4 q24 11 _ 4049 rfl rfl) (@Tropic.Step.cost_lb q4 q13)
                       (Tropic.Step.cmp_z _ _ _ _ q14) (Tropic.Mag.twoMark q4 q26)) 1000) _ (Tropic.Mag.plus _ _ _ _ q76 _ q92) :); have q94 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q48 _ q70) _
                       (Tropic.Mag.plus _ _ _ _ q75 _ q93) :); have q96 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q24 0 q6 4049 rfl rfl) _ _ (Tropic.spot_intro q4 q24 1 q2 4049 rfl rfl) q7 q10 _ q94 q95 :);
                       have q108 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q96 q99) q107 :); (Tropic.Mag.finish _ _ q108 :)
                     exact Classical.byContradiction q109))

instance : Testable (Bits E) :=
  info_testable (by (set_option backward.isDefEq.respectTransparency false in
                     let q2 := Slack 1
                     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                     let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                     let q5 := Q 509999999
                     let q6 := Tropic.Step.one q4
                     have q7 := @Iff.mp _ (¬Tropic.Cmp q4 q5 q2 q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                     have q10 := fun (q8 : Tropic.Good q4 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q8)
                     let q12 := Q 500
                     let q13 := Tropic.Step.zero q4
                     have q15 := fun (q11 : Tropic.Good q4 false false q12) => @Iff.mp (0 < q12) (¬Tropic.Good q4 true true q12) (Tropic.Op.ltNot q4 q13 q12) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q4 q12 true q11)
                     let q16 := hlog (hnatCast (hcard (Bits E)))
                     let q17 := Tropic.Op.sub q4 q16 q2
                     let q18 : (Tropic.Basis q4) := { base := 41, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q2) (Tropic.fork q4 2 (fun h => q12) fun h => q12 ^ 8)) (Tropic.fork q4 5 (Tropic.fork q4 4
                       (fun h => q16) fun h => Tropic.Step.cost q4 q12) (Tropic.fork q4 6 (fun h => q5) (Tropic.fork q4 7 (fun h => Tropic.Step.cost q4 q5) fun h => q17))) }
                     have q19 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q4 q18 2 q12 41 rfl rfl) _ _ (Tropic.spot_intro q4 q18 3 (q12 ^ 8) 41 rfl rfl) _ (@Eq.refl (Obj.El (fixed ℝ)) (q12 ^ 8)) q15
                     let q20 := Tropic.Mag.join q4 q5 q12
                     have q22 := Tropic.Lin.radd q4 q18 q17 (Tropic.Pack.spot (Nat.pow 41 8)) (Tropic.spot_intro q4 q18 8 q17 41 rfl rfl) q2 (Tropic.Pack.spot (Nat.pow 41 1)) (Tropic.spot_intro q4 q18 1 q2 41 rfl rfl) q16 (Tropic.Pack.spot
                       (Nat.pow 41 4)) (Tropic.spot_intro q4 q18 4 q16 41 rfl rfl) (Tropic.Op.subRow q4 q16 q2)
                     have q23 := Tropic.Lin.rzNeg q4 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 8)) (Tropic.Pack.spot (Nat.pow 41 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 4)))) q22
                     have q36 := fun (q34 : Tropic.Good q4 false false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q4 true true q2) (Tropic.Op.ltNot q4 q13 q2) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q4 q2 true q34)
                     let q37 := Tropic.Step.two q4
                     have q41 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q4 q20)
                     have q42 := Tropic.spot_intro q4 q18 5 (Tropic.Step.cost q4 q12) 41 rfl rfl
                     have q43 := Tropic.Mag.times q4 q18 q20 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 5))) (Tropic.Mag.marked _ _ _ _ _ q42 q41) 8
                     have q47 := Tropic.checked q4 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                       (Nat.pow 41 0)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 41 2)) 8) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 3))
                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 4)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 5))) 8) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
                       (Tropic.Pack.spot (Nat.pow 41 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 2)))) 8) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 1)))))))) 41 rfl rfl
                     have q49 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q18 0 q6 41 rfl rfl)
                     have q50 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q4 q20)
                     have q51 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q4 q18 7 _ 41 rfl rfl) q50
                     have q52 := @Nat.le_of_ble_eq_true (Nat.succ 500) 509999999 rfl
                     have q53 := @Iff.mp _ (¬Tropic.Cmp q4 q12 q5 q6) (@Iff.refl _) (Q_gap q52)
                     have q54 := Tropic.spot_intro q4 q18 7 (Tropic.Step.cost q4 q5) 41 rfl rfl
                     have q55 := Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q4 q18 6 q5 41 rfl rfl) _ _ q54 (Tropic.Step.cost_lb q4 q5) (Tropic.Step.cmp_z _ _ _ _ q53) (Tropic.Mag.twoMark q4 q20)
                     have q56 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q20 _ q49) _ (Tropic.Mag.plus _ _ _ _ q51 _ q55)
                     have q57 := Tropic.checked q4 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 0))
                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 6))))))) 41 rfl rfl
                     have q58 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q18 0 q6 41 rfl rfl) _ _ (Tropic.spot_intro q4 q18 6 q5 41 rfl rfl) q53 q10 _ q56 q57
                     have q60 := fun (q1 : ¬info (Bits E) ≤ q2) => have q27 := (fun (q25 : ¬Tropic.Good q4 true false q17) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q16 q2) (@Tropic.Step.sign_cover q4 q17 q25)) :);
                       have q28 := (Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q4 q18 8 q17 41 rfl rfl) (Classical.byContradiction q27) :); have q32 := (fun (q21 : ¬Tropic.Promo q4 true q2 q16) =>
                       have q24 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q18 4 q16 41 rfl rfl) q21 :); have q29 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 4))) q24 (Tropic.Pack.spot
                       (Nat.pow 41 8)) q28 :); have q30 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q2 _ q23) _ q29 :); (Tropic.Lin.finish q4 q18 true q2 true (Tropic.Pack.spot (Nat.pow 41 1))
                       (Tropic.spot_intro q4 q18 1 q2 41 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 8)) (Tropic.Pack.spot (Nat.pow 41 1))) (Tropic.Pack.swap
                       (Tropic.Pack.spot (Nat.pow 41 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 4))) (Tropic.Pack.spot (Nat.pow 41 8)))) q30 0 (@Tropic.checked q4 q18 _ 41 rfl rfl) (@Iff.mp _ _
                       (@Tropic.Op.ltNot q4 q13 q2) (@And.left _ _ (@Slack_growth _))) :) :); have q33 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q32) :); have q38 := (Tropic.Mag.strong _ _ q20 _ _ _
                       (Tropic.spot_intro q4 q18 4 q16 41 rfl rfl) _ _ (Tropic.spot_intro q4 q18 3 (q12 ^ 8) 41 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@info_bits_bound E)) (Tropic.Step.cmp_link _ q37 _ _ q33 q36) :);
                       have q39 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q20 _ q19) _ q38 :); have q40 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _
                       (@Tropic.spot_intro q4 _ 0 q6 41 rfl rfl))) _ q39 :); have q44 := (Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q4 q18 1 q2 41 rfl rfl) _ _ (Tropic.spot_intro q4 q18 4 q16 41 rfl rfl) q33 q36
                       (Tropic.Mag.twoMark q4 q20) :); have q45 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q4 q18 q20 _ (@Tropic.Mag.weak q4 q18 q20 q37 q12 _ (Tropic.spot_intro q4 q18 2 q12 41 rfl rfl) _ _ q42
                       (@Tropic.Step.cost_lb q4 q12) q15 (@Tropic.Mag.twoMark q4 q20)) 8) _ q44 :); have q46 := (Tropic.Mag.plus _ _ _ _ q40 _ (Tropic.Mag.plus _ _ _ _ q43 _ q45) :); have q48 := (Tropic.Mag.forceOut _ _ _ _ _ _
                       (Tropic.spot_intro q4 q18 0 q6 41 rfl rfl) _ _ (Tropic.spot_intro q4 q18 1 q2 41 rfl rfl) q7 q10 _ q46 q47 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q48 q58) :)
                     exact Classical.byContradiction q60))

instance : Testable (Letters E) :=
  info_testable (by (set_option backward.isDefEq.respectTransparency false in
                     let q2 := Slack 1
                     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                     let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                     let q5 := Q 509999999
                     let q6 := Tropic.Step.one q4
                     have q7 := @Iff.mp _ (¬Tropic.Cmp q4 q5 q2 q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                     have q10 := fun (q8 : Tropic.Good q4 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q8)
                     let q12 := hlog (hnatCast (hcard (Letters E)))
                     let q13 := Q 451
                     let q14 := Tropic.Op.sub q4 q12 q2
                     let q15 : (Tropic.Basis q4) := { base := 11, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q2) (Tropic.fork q4 2 (fun h => q12) fun h => q13)) (Tropic.fork q4 5 (Tropic.fork q4 4
                       (fun h => Tropic.Step.cost q4 q13) fun h => q5) (Tropic.fork q4 6 (fun h => Tropic.Step.cost q4 q5) fun h => q14)) }
                     have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q15 7 q14 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 q2 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 2 q12 11 rfl rfl) (Tropic.Op.subRow q4 q12 q2)
                     have q17 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rzNeg _ _ _ q16)
                     let q28 := Tropic.Step.zero q4
                     have q30 := fun (q27 : Tropic.Good q4 false false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q4 true true q2) (Tropic.Op.ltNot q4 q28 q2) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q4 q2 true q27)
                     let q31 := Tropic.Step.two q4
                     have q32 := @Iff.mp _ (¬Tropic.Cmp q4 q31 q13 q12) (@Iff.refl _) (info_letters_bound E)
                     let q33 := Tropic.Mag.join q4 q5 q13
                     have q36 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q4 q33)
                     have q37 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q4 q15 4 _ 11 rfl rfl) q36
                     have q40 := fun (q38 : Tropic.Good q4 false false q13) => @Iff.mp (0 < q13) (¬Tropic.Good q4 true true q13) (Tropic.Op.ltNot q4 q28 q13) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q4 q13 true q38)
                     have q41 := Tropic.spot_intro q4 q15 4 (Tropic.Step.cost q4 q13) 11 rfl rfl
                     have q42 := Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q4 q15 3 q13 11 rfl rfl) _ _ q41 (Tropic.Step.cost_lb q4 q13) q40 (Tropic.Mag.twoMark q4 q33)
                     have q45 := Tropic.checked q4 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                       (Nat.pow 11 0)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.plus
                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                       (Nat.pow 11 1)))))))) 11 rfl rfl
                     have q47 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q15 0 q6 11 rfl rfl)
                     have q48 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q4 q33)
                     have q49 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q4 q15 6 _ 11 rfl rfl) q48
                     have q50 := @Nat.le_of_ble_eq_true (Nat.succ 451) 509999999 rfl
                     have q51 := @Iff.mp _ (¬Tropic.Cmp q4 q13 q5 q6) (@Iff.refl _) (Q_gap q50)
                     have q52 := Tropic.spot_intro q4 q15 6 (Tropic.Step.cost q4 q5) 11 rfl rfl
                     have q53 := Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q4 q15 5 q5 11 rfl rfl) _ _ q52 (Tropic.Step.cost_lb q4 q5) (Tropic.Step.cmp_z _ _ _ _ q51) (Tropic.Mag.twoMark q4 q33)
                     have q54 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q33 _ q47) _ (Tropic.Mag.plus _ _ _ _ q49 _ q53)
                     have q55 := Tropic.checked q4 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))))) 11 rfl rfl
                     have q56 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 0 q6 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 5 q5 11 rfl rfl) q51 q10 _ q54 q55
                     have q58 := fun (q1 : ¬info (Letters E) ≤ q2) => have q21 := (fun (q19 : ¬Tropic.Good q4 true false q14) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q12 q2) (@Tropic.Step.sign_cover q4 q14 q19)) :);
                       have q22 := (Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q4 q15 7 q14 11 rfl rfl) (Classical.byContradiction q21) :); have q25 := (fun (q11 : ¬Tropic.Promo q4 true q2 q12) =>
                       have q18 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q15 2 q12 11 rfl rfl) q11 :); have q23 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q18 (Tropic.Pack.spot
                       (Nat.pow 11 7)) q22 :); (Tropic.Lin.finish q4 q15 true q2 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q4 _ 1 q2 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                       (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.spot
                       (Nat.pow 11 7)))) (Tropic.Lin.plus _ _ _ _ _ q17 _ q23) 0 (@Tropic.checked q4 q15 _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ q2) (@And.left _ _ (@Slack_growth _))) :) :);
                       have q26 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q25) :); have q34 := (Tropic.Mag.strong _ _ q33 _ _ _ (Tropic.spot_intro q4 q15 2 q12 11 rfl rfl) _ _
                       (Tropic.spot_intro q4 q15 3 q13 11 rfl rfl) q32 (Tropic.Step.cmp_link _ q31 _ _ q26 q30) :); have q35 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _
                       (@Tropic.spot_intro q4 _ 0 q6 11 rfl rfl))) _ q34 :); have q43 := (Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q4 q15 1 q2 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 2 q12 11 rfl rfl) q26 q30
                       (Tropic.Mag.twoMark q4 q33) :); have q44 := (Tropic.Mag.plus _ _ _ _ q37 _ (Tropic.Mag.plus _ _ _ _ q42 _ q43) :); have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 0 q6 11 rfl rfl) _ _
                       (Tropic.spot_intro q4 q15 1 q2 11 rfl rfl) q7 q10 _ (Tropic.Mag.plus _ _ _ _ q35 _ q44) q45 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q46 q56) :)
                     exact Classical.byContradiction q58))

instance : Testable (Dummy E) :=
  info_testable (by (set_option backward.isDefEq.respectTransparency false in
                     let q2 := Slack 1
                     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                     let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                     let q5 := Q 509999999
                     let q6 := Tropic.Step.one q4
                     have q7 := @Iff.mp _ (¬Tropic.Cmp q4 q5 q2 q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                     have q10 := fun (q8 : Tropic.Good q4 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q8)
                     let q12 := stride E
                     let q13 := primeLog E
                     let q14 := q12 * q13
                     have q15 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 46)
                     let q16 := 48 * hlog (step E)
                     have q17 := Tropic.Op.scaleMul q4 48 (hlog (step E)) q16 1 48 rfl (Tropic.Op.castRow q4 48)
                     let q18 := Q 0
                     let q19 := hlog (hnatCast (hcard (Dummy E)))
                     let q20 := Tropic.Op.sub q4 q19 q16
                     let q21 := Tropic.Op.sub q4 q6 q13
                     let q22 : (Tropic.Basis q4) := { base := 32797, env := Tropic.fork q4 8 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q2) (Tropic.fork q4 2 (fun h => q12) fun h => q13)) (Tropic.fork q4 5
                                                        (Tropic.fork q4 4 (fun h => q14) fun h => q18) (Tropic.fork q4 6 (fun h => U ^ 1024) (Tropic.fork q4 7 (fun h => W ^ 8) fun h => Tropic.Step.cost q4 q18)))) (Tropic.fork q4 13
                       (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => q5) fun h => Tropic.Step.cost q4 q5) (Tropic.fork q4 11 (fun h => Tropic.Op.sub q4 q19 q2) (Tropic.fork q4 12 (fun h => q19) fun h => q16))) (Tropic.fork q4 15
                       (Tropic.fork q4 14 (fun h => hlog (step E)) fun h => q20) (Tropic.fork q4 16 (fun h => Tropic.Op.sub q4 (hlog (step E)) q14) (Tropic.fork q4 17 (fun h => q21) fun h => Tropic.Op.sub q4 q12 (W ^ 8))))) }
                     have q23 := Tropic.spot_intro q4 q22 14 (hlog (step E)) 32797 rfl rfl
                     have q24 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q4 q22 13 q16 32797 rfl rfl) _ _ q23 _ _ q17
                     have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 11 _ 32797 rfl rfl) q2 _ (@Tropic.spot_intro q4 _ 1 q2 32797 rfl rfl) _ _
                       (@Tropic.spot_intro q4 _ 12 _ 32797 rfl rfl) (@Tropic.Op.subRow q4 _ q2))) _ (Tropic.Lin.rzNeg _ _ _ q24)
                     have q26 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q22 15 q20 32797 rfl rfl) _ _ (Tropic.spot_intro q4 q22 13 q16 32797 rfl rfl) _ _ (Tropic.spot_intro q4 q22 12 q19 32797 rfl rfl) (Tropic.Op.subRow q4 q19 q16)
                     have q27 := Tropic.Lin.rzPlus _ _ _ q26 _ (@Tropic.Lin.rzTimes q4 q22 _ (@Tropic.Lin.radd q4 q22 _ _ (@Tropic.spot_intro q4 q22 16 _ 32797 rfl rfl) q14 _ (@Tropic.spot_intro q4 q22 4 q14 32797 rfl rfl) _ _ q23
                       (@Tropic.Op.subRow q4 _ q14)) 48)
                     have q28 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rzPlus _ _ _ q25 _ q27)
                     have q34 := @Iff.mp (info (Dummy E) = q16) (Tropic.Good q4 false false q20) (Tropic.Op.eqSub q4 q19 q16) (info_dummy E)
                     have q35 := Tropic.Lin.ofGood q4 q22 true q2 true q20 (Tropic.Pack.spot (Nat.pow 32797 15)) (Tropic.spot_intro q4 q22 15 q20 32797 rfl rfl) (Tropic.Step.of_zero _ _ true q34)
                     have q38 := Tropic.spot_intro q4 q22 16 (Tropic.Op.sub q4 (hlog (step E)) q14) 32797 rfl rfl
                     have q39 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ q14) (@log_step E))
                     have q40 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32797 16))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q38 q39) 48
                     let q46 := Tropic.Step.zero q4
                     have q48 := fun (q45 : Tropic.Good q4 false false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q4 true true q2) (Tropic.Op.ltNot q4 q46 q2) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q4 q2 true q45)
                     let q49 := Tropic.Step.two q4
                     let q51 := Tropic.Mag.join q4 q5 q18
                     have q52 := Tropic.spot_intro q4 q22 6 (U ^ 1024) 32797 rfl rfl
                     have q55 := fun (q53 : Tropic.Good q4 false false q18) => @Iff.mp (0 < q18) (¬Tropic.Good q4 true true q18) (Tropic.Op.ltNot q4 q46 q18) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q4 q18 true q53)
                     have q56 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q4 q22 5 q18 32797 rfl rfl) _ _ q52 _ rfl q55
                     have q57 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q51 _ q56) 8
                     have q62 := fun (q59 : Tropic.Good q4 false false (U ^ 1024)) => have q60 := (Tropic.Step.of_zero q4 q18 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 q18 _ 1023 rfl) q59) :);
                       (@Iff.mp (0 < q18) (¬Tropic.Good q4 true true q18) (Tropic.Op.ltNot q4 q46 q18) (@And.left _ _ (@Q_large _)) q60 :)
                     have q63 := Tropic.Mag.ofPow _ _ _ _ q52 _ _ (Tropic.spot_intro q4 q22 7 (W ^ 8) 32797 rfl rfl) _ rfl q62
                     have q66 := @Iff.mp (1 ≤ q13) (Tropic.Good q4 true true q21) (Tropic.Op.leSub q4 q6 q13) (And.left (primeLog_size E))
                     have q67 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro q4 q22 17 q21 32797 rfl rfl) q66
                     have q71 := fun (q64 : ¬Tropic.Promo q4 true q6 q13) => have q65 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q22 3 q13 32797 rfl rfl) q64 :); have q68 := (Tropic.Lin.plus q4 q22 true q6 (Tropic.Pack.swap
                       (Tropic.Pack.spot (Nat.pow 32797 3))) q65 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32797 17))) q67 :); have q69 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q22 _ q6 _ (@Tropic.Lin.radd q4 q22 q21 _
                       (@Tropic.spot_intro q4 q22 17 q21 32797 rfl rfl) q13 _ (Tropic.spot_intro q4 q22 3 q13 32797 rfl rfl) q6 _ (Tropic.spot_intro q4 q22 0 q6 32797 rfl rfl) (@Tropic.Op.subRow q4 q6 q13))) _ q68 :);
                       (Tropic.Lin.finish q4 q22 true q6 true (Tropic.Pack.spot (Nat.pow 32797 0)) (Tropic.spot_intro q4 q22 0 q6 32797 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32797 17))
                          (Tropic.Pack.spot (Nat.pow 32797 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32797 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32797 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                          (Nat.pow 32797 17))))) q69 0 (@Tropic.checked q4 q22 _ 32797 rfl rfl) (Tropic.Step.pos_one q4) :)
                     have q72 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q71)
                     have q73 := Tropic.Mag.weak _ _ _ q49 _ _ (Tropic.spot_intro q4 q22 3 q13 32797 rfl rfl) _ _ (Tropic.spot_intro q4 q22 0 q6 32797 rfl rfl) (And.right (primeLog_size E)) (Tropic.Step.cmp_link _ q49 _ _ q72 q10)
                       (Tropic.Mag.twoMark q4 q51)
                     have q74 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q51 _ q63) _ q73
                     have q75 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q4 q51)
                     have q76 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q4 q22 8 _ 32797 rfl rfl) q75
                     have q77 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q76 8192) _ (@Tropic.Mag.times q4 q22 q51 _ (@Tropic.Mag.weak q4 q22 q51 q49 q18 _ (Tropic.spot_intro q4 q22 5 q18 32797 rfl rfl) _ _
                       (@Tropic.spot_intro q4 q22 8 _ 32797 rfl rfl) (@Tropic.Step.cost_lb q4 q18) q55 (Tropic.Mag.twoMark q4 q51)) 8192)
                     have q81 := Tropic.spot_intro q4 q22 18 (Tropic.Op.sub q4 q12 (W ^ 8)) 32797 rfl rfl
                     have q82 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q12 _) (@stride_eq E))
                     have q88 := fun (q86 : ¬Tropic.Good q4 true false q13) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q71) (Tropic.Step.sign_cover _ _ q86)
                     have q100 := Tropic.checked q4 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32797 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32797 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32797 2)) (Tropic.Pack.spot (Nat.pow 32797 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32797 4)))) (Tropic.Pack.times (Tropic.Pack.plus
                       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 32797 5)) 1024) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32797 6)))) 8)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 32797 6)) 8)
                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32797 7)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32797 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32797 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus
                       (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32797 8))) 8192) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32797 8)) (Tropic.Pack.swap (Tropic.Pack.spot
                       (Nat.pow 32797 5)))) 8192)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32797 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32797 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32797 7))
                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32797 2)))))))) 32797 rfl rfl
                     have q102 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q22 0 q6 32797 rfl rfl)
                     have q103 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q4 q51)
                     have q104 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q4 q22 10 _ 32797 rfl rfl) q103
                     have q105 := @Nat.le_of_ble_eq_true (Nat.succ 0) 509999999 rfl
                     have q106 := @Iff.mp _ (¬Tropic.Cmp q4 q18 q5 q6) (@Iff.refl _) (Q_gap q105)
                     have q107 := Tropic.Mag.weak _ _ _ q49 _ _ (Tropic.spot_intro q4 q22 9 q5 32797 rfl rfl) _ _ (@Tropic.spot_intro q4 q22 10 _ 32797 rfl rfl) (Tropic.Step.cost_lb q4 q5) (Tropic.Step.cmp_z _ _ _ _ q106)
                       (Tropic.Mag.twoMark q4 q51)
                     have q108 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q51 _ q102) _ (Tropic.Mag.plus _ _ _ _ q104 _ q107)
                     have q109 := Tropic.checked q4 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32797 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32797 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32797 0))
                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32797 10))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32797 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32797 9))))))) 32797 rfl rfl
                     have q110 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q22 0 q6 32797 rfl rfl) _ _ (Tropic.spot_intro q4 q22 9 q5 32797 rfl rfl) q106 q10 _ q108 q109
                     have q112 := fun (q1 : ¬info (Dummy E) ≤ q2) => have q31 := (fun (q29 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 q19 q2)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q19 q2) (@Tropic.Step.sign_cover q4 _ q29)) :);
                       have q32 := (Tropic.Lin.ofGood _ _ _ q2 _ _ _ (@Tropic.spot_intro q4 q22 11 _ 32797 rfl rfl) (Classical.byContradiction q31) :); have q33 := (Tropic.Lin.plus _ _ _ _ _ q28 (Tropic.Pack.spot (Nat.pow 32797 11)) q32 :);
                       have q43 := (fun (q11 : ¬Tropic.Promo q4 true q2 q14) => have q36 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q22 4 q14 32797 rfl rfl) q11 :); have q37 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                       (Tropic.Pack.spot (Nat.pow 32797 4))) q36 48 :); have q41 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32797 15))) q35 _ (Tropic.Lin.plus _ _ _ _ _ q37 _ q40) :);
                       (Tropic.Lin.finish q4 q22 true q2 true (Tropic.Pack.spot (Nat.pow 32797 1)) (@Tropic.spot_intro q4 _ 1 q2 32797 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32797 11)) (Tropic.Pack.spot (Nat.pow 32797 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32797 12))))) (Tropic.Pack.swap (Tropic.Pack.plus
                       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 32797 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 32797 14)) 48))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                       (Nat.pow 32797 15)) (Tropic.Pack.spot (Nat.pow 32797 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32797 12)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32797 16))
                       (Tropic.Pack.spot (Nat.pow 32797 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32797 14)))) 48))) (Tropic.Pack.spot (Nat.pow 32797 11))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32797 15)))
                       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32797 4))) 48) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32797 16))) 48))))
                       (Tropic.Lin.plus _ _ _ _ _ q33 _ q41) 0 (@Tropic.checked q4 q22 _ 32797 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ q2) (@And.left _ _ (@Slack_growth _))) :) :); have q44 := (Tropic.Step.promo_cmp _ _ _ _
                       (Classical.byContradiction q43) :); have q50 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q4 q22 2 q12 32797 rfl rfl) _ _ (Tropic.spot_intro q4 q22 3 q13 32797 rfl rfl) _ _
                       (Tropic.spot_intro q4 q22 4 q14 32797 rfl rfl) (@Eq.refl (Obj.El (fixed ℝ)) q14) (Tropic.Step.cmp_link _ q49 _ _ q44 q48) :); have q58 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q51 _ q50) _ q57 :);
                       have q78 := (Tropic.Mag.weak _ _ _ q49 _ _ (Tropic.spot_intro q4 q22 1 q2 32797 rfl rfl) _ _ (Tropic.spot_intro q4 q22 4 q14 32797 rfl rfl) q44 q48 (Tropic.Mag.twoMark q4 q51) :); have q91 := (fun
                       (q85 : Tropic.Good q4 true true q12) => have q89 := (Tropic.Step.prod_sign q4 q12 q13 q14 rfl true false q85 (Classical.byContradiction q88) :); (Tropic.Step.promo_sign _ _ _ _
                       (Classical.byContradiction q43) q89 :) :); have q93 := (fun (q79 : ¬Tropic.Cmp q4 q49 q12 (W ^ 8)) => have q80 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q22 7 (W ^ 8) 32797 rfl rfl) q79 :);
                       have q83 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32797 7))) q80 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32797 18))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q81 q82) :);
                       have q84 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q22 _ q12 _ (@Tropic.Lin.radd q4 q22 _ _ (@Tropic.spot_intro q4 q22 18 _ 32797 rfl rfl) _ _ (Tropic.spot_intro q4 q22 7 (W ^ 8) 32797 rfl rfl) q12 _
                       (Tropic.spot_intro q4 q22 2 q12 32797 rfl rfl) (@Tropic.Op.subRow q4 q12 _))) _ q83 :); (Tropic.Lin.finish q4 q22 true q12 true (Tropic.Pack.spot (Nat.pow 32797 2)) (Tropic.spot_intro q4 q22 2 q12 32797 rfl rfl)
                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 32797 18)) (Tropic.Pack.spot (Nat.pow 32797 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32797 2)))) (Tropic.Pack.plus
                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32797 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 32797 18))))) q84 0 (@Tropic.checked q4 q22 _ 32797 rfl rfl) q91 :) :); have q96 := (fun
                       (q94 : Tropic.Good q4 false false q12) => Tropic.Step.cmp_link _ q49 _ _ q44 q48 (Tropic.Step.prod_left q4 q12 q13 q14 rfl q94) :); have q97 := (Tropic.Mag.weak _ _ _ _ _ _
                       (Tropic.spot_intro q4 q22 2 q12 32797 rfl rfl) _ _ (Tropic.spot_intro q4 q22 7 (W ^ 8) 32797 rfl rfl) (Classical.byContradiction q93) q96 (Tropic.Mag.twoMark q4 q51) :); have q98 := (Tropic.Mag.plus _ _ _ _ q77 _
                       (Tropic.Mag.plus _ _ _ _ q78 _ q97) :); have q99 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q58 _ q74) _ q98 :); have q101 := (Tropic.Mag.forceOut _ _ _ _ _ _
                       (Tropic.spot_intro q4 q22 0 q6 32797 rfl rfl) _ _ (Tropic.spot_intro q4 q22 1 q2 32797 rfl rfl) q7 q10 _ q99 q100 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q101 q110) :)
                     exact Classical.byContradiction q112))

instance : Testable (GridM E) :=
  info_testable (by rw [GridM,info_grid,master_cast]; (set_option backward.isDefEq.respectTransparency false in
                                                       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                       let q3 := hlog (master E)
                                                       let q4 := 2 * q3
                                                       let q5 := Slack 1
                                                       have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                       let q7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                       let q8 := Q 509999999
                                                       let q9 := Tropic.Step.one q7
                                                       have q10 := @Iff.mp _ (¬Tropic.Cmp q7 q8 q5 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                                                       have q13 := fun (q11 : Tropic.Good q7 false false q9) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q11)
                                                       let q15 := Q 200
                                                       let q16 := Tropic.Step.zero q7
                                                       have q18 := fun (q14 : Tropic.Good q7 false false q15) => @Iff.mp (0 < q15) (¬Tropic.Good q7 true true q15) (Tropic.Op.ltNot q7 q16 q15) (@And.left _ _ (@Q_large _))
                                                         (Tropic.Step.of_zero q7 q15 true q14)
                                                       let q19 := J ^ 8
                                                       let q20 := primeLog E
                                                       let q21 := q19 * q20
                                                       let q22 := Tropic.Op.sub q7 q9 q20
                                                       let q23 : (Tropic.Basis q7) := { base := 43, env := Tropic.fork q7 6 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => q5) fun h => q15)) (Tropic.fork q7 4
                                                                                          (Tropic.fork q7 3 (fun h => q19) fun h => q20) (Tropic.fork q7 5 (fun h => q21) fun h => Tropic.Step.cost q7 q15))) (Tropic.fork q7 9
                                                         (Tropic.fork q7 7 (fun h => q8) (Tropic.fork q7 8 (fun h => Tropic.Step.cost q7 q8) fun h => q22)) (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => q4) fun h => q3) (Tropic.fork q7 12
                                                         (fun h => Tropic.Op.sub q7 q4 q5) fun h => Tropic.Op.sub q7 q3 q21))) }
                                                       have q24 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q7 q23 2 q15 43 rfl rfl) _ _ (Tropic.spot_intro q7 q23 3 q19 43 rfl rfl) _ (@Eq.refl (Obj.El (fixed ℝ)) q19) q18
                                                       let q25 := Tropic.Mag.join q7 q8 q15
                                                       have q29 := fun (q26 : Tropic.Good q7 false false q19) => have q27 := (Tropic.Step.of_zero q7 q15 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 q15 q19 7 (@Eq.refl (Obj.El
                                                         (fixed ℝ)) q19)) q26) :); (@Iff.mp (0 < q15) (¬Tropic.Good q7 true true q15) (Tropic.Op.ltNot q7 q16 q15) (@And.left _ _ (@Q_large _)) q27 :)
                                                       have q32 := @Iff.mp (1 ≤ q20) (Tropic.Good q7 true true q22) (Tropic.Op.leSub q7 q9 q20) (And.left (primeLog_size E))
                                                       have q33 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q7 q23 9 q22 43 rfl rfl) q32
                                                       have q37 := fun (q30 : ¬Tropic.Promo q7 true q9 q20) => have q31 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q23 4 q20 43 rfl rfl) q30 :);
                                                         have q34 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 4))) q31 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 9))) q33 :);
                                                         have q35 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q23 _ q9 _ (@Tropic.Lin.radd q7 q23 q22 _ (@Tropic.spot_intro q7 q23 9 q22 43 rfl rfl) q20 _
                                                         (Tropic.spot_intro q7 q23 4 q20 43 rfl rfl) q9 _ (Tropic.spot_intro q7 q23 0 q9 43 rfl rfl) (@Tropic.Op.subRow q7 q9 q20))) _ q34 :);
                                                         (Tropic.Lin.finish q7 q23 true q9 true (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.spot_intro q7 q23 0 q9 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                            (Tropic.Pack.spot (Nat.pow 43 9)) (Tropic.Pack.spot (Nat.pow 43 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 43 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 9))))) q35 0 (@Tropic.checked q7 q23 _ 43 rfl rfl) (Tropic.Step.pos_one q7) :)
                                                       have q38 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q37)
                                                       let q39 := Tropic.Step.two q7
                                                       have q40 := Tropic.Step.prod_nz q7 q19 q20 q21 rfl q29 (Tropic.Step.cmp_link _ q39 _ _ q38 q13)
                                                       have q41 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q23 3 q19 43 rfl rfl) _ _ (Tropic.spot_intro q7 q23 4 q20 43 rfl rfl) _ _ (Tropic.spot_intro q7 q23 5 q21 43 rfl rfl) rfl q40
                                                       have q42 := Tropic.Mag.weak _ _ _ q39 _ _ (Tropic.spot_intro q7 q23 4 q20 43 rfl rfl) _ _ (Tropic.spot_intro q7 q23 0 q9 43 rfl rfl) (And.right (primeLog_size E))
                                                         (Tropic.Step.cmp_link _ q39 _ _ q38 q13) (Tropic.Mag.twoMark q7 q25)
                                                       have q43 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q25 _ q41) _ q42
                                                       have q44 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q25 _ q24) _ q43
                                                       have q45 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q7 q25)
                                                       have q46 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q23 6 _ 43 rfl rfl) q45
                                                       have q48 := Tropic.Op.scaleMul q7 2 q3 q4 1 2 rfl (Tropic.Op.castRow q7 2)
                                                       have q49 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q23 10 q4 43 rfl rfl) _ _ (Tropic.spot_intro q7 q23 11 q3 43 rfl rfl) _ _ q48
                                                       have q50 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q23 _ (@Tropic.Lin.radd q7 q23 _ _ (@Tropic.spot_intro q7 q23 12 _ 43 rfl rfl) q5 _
                                                         (Tropic.spot_intro q7 q23 1 q5 43 rfl rfl) q4 _ (Tropic.spot_intro q7 q23 10 q4 43 rfl rfl) (@Tropic.Op.subRow q7 q4 q5))) _ (@Tropic.Lin.rzTimes q7 q23 _ (@Tropic.Lin.radd q7 q23 _ _
                                                         (@Tropic.spot_intro q7 q23 13 _ 43 rfl rfl) q21 _ (Tropic.spot_intro q7 q23 5 q21 43 rfl rfl) q3 _ (Tropic.spot_intro q7 q23 11 q3 43 rfl rfl) (@Tropic.Op.subRow q7 q3 q21)) 2)
                                                       have q51 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q49) _ q50
                                                       have q59 := Tropic.spot_intro q7 q23 13 (Tropic.Op.sub q7 q3 q21) 43 rfl rfl
                                                       have q60 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q3 q21) (@log_master E))
                                                       have q61 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 13))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q59 q60) 2
                                                       have q67 := fun (q65 : Tropic.Good q7 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q7 true true q5) (Tropic.Op.ltNot q7 q16 q5) (@And.left _ _ (@Slack_growth _))
                                                         (Tropic.Step.of_zero q7 q5 true q65)
                                                       have q71 := Tropic.checked q7 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0)))) (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 2)) 8) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 3)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.Pack.spot (Nat.pow 43 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 5)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                         (Nat.pow 43 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 4)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6))) 8) (Tropic.Pack.plus
                                                         (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2)))) 8) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 5))
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1)))))))) 43 rfl rfl
                                                       have q73 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q23 0 q9 43 rfl rfl)
                                                       have q74 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q7 q25)
                                                       have q75 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q23 8 _ 43 rfl rfl) q74
                                                       have q76 := @Nat.le_of_ble_eq_true (Nat.succ 200) 509999999 rfl
                                                       have q77 := @Iff.mp _ (¬Tropic.Cmp q7 q15 q8 q9) (@Iff.refl _) (Q_gap q76)
                                                       have q78 := Tropic.Mag.weak _ _ _ q39 _ _ (Tropic.spot_intro q7 q23 7 q8 43 rfl rfl) _ _ (@Tropic.spot_intro q7 q23 8 _ 43 rfl rfl) (Tropic.Step.cost_lb q7 q8)
                                                         (Tropic.Step.cmp_z _ _ _ _ q77) (Tropic.Mag.twoMark q7 q25)
                                                       have q79 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q25 _ q73) _ (Tropic.Mag.plus _ _ _ _ q75 _ q78)
                                                       have q80 := Tropic.checked q7 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0)))) (Tropic.Pack.plus
                                                         (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 8)) (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 43 7))))))) 43 rfl rfl
                                                       have q81 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q23 0 q9 43 rfl rfl) _ _ (Tropic.spot_intro q7 q23 7 q8 43 rfl rfl) q77 q13 _ q79 q80
                                                       have q83 := fun (q1 : ¬q4 ≤ q5) => have q54 := (fun (q52 : ¬Tropic.Good q7 true false (Tropic.Op.sub q7 q4 q5)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q7 q4 q5)
                                                         (@Tropic.Step.sign_cover q7 _ q52)) :); have q55 := (Tropic.Lin.ofGood _ _ _ q5 _ _ _ (@Tropic.spot_intro q7 q23 12 _ 43 rfl rfl) (Classical.byContradiction q54) :);
                                                         have q56 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q51) (Tropic.Pack.spot (Nat.pow 43 12)) q55 :); have q64 := (fun (q47 : ¬Tropic.Cmp q7 q39 q5 q21) =>
                                                         have q57 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q23 5 q21 43 rfl rfl) q47 :); have q58 := (Tropic.Lin.times q7 q23 true q5 (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 43 5))) q57 2 :); have q62 := (Tropic.Lin.plus _ _ _ _ _ q56 _ (Tropic.Lin.plus _ _ _ _ _ q58 _ q61) :); (Tropic.Lin.finish q7 q23 true q5 true
                                                         (Tropic.Pack.spot (Nat.pow 43 1)) (Tropic.spot_intro q7 q23 1 q5 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                         (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 11)) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 12)) (Tropic.Pack.spot (Nat.pow 43 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 10))))) (Tropic.Pack.times
                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 13)) (Tropic.Pack.spot (Nat.pow 43 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 11)))) 2))) (Tropic.Pack.spot
                                                         (Nat.pow 43 12))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 5))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 43 13))) 2))) q62 0 (@Tropic.checked q7 q23 _ 43 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q7 q16 q5) (@And.left _ _ (@Slack_growth _))) :) :);
                                                         have q68 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q23 1 q5 43 rfl rfl) _ _ (Tropic.spot_intro q7 q23 5 q21 43 rfl rfl) (Classical.byContradiction q64) q67
                                                         (Tropic.Mag.twoMark q7 q25) :); have q69 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 q23 q25 _ (@Tropic.Mag.weak q7 q23 q25 q39 q15 _
                                                         (Tropic.spot_intro q7 q23 2 q15 43 rfl rfl) _ _ (@Tropic.spot_intro q7 q23 6 _ 43 rfl rfl) (@Tropic.Step.cost_lb q7 q15) q18 (Tropic.Mag.twoMark q7 q25)) 8) _ q68 :);
                                                         have q70 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q46 8) _ q69 :); have q72 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q23 0 q9 43 rfl rfl) _ _
                                                         (Tropic.spot_intro q7 q23 1 q5 43 rfl rfl) q10 q13 _ (Tropic.Mag.plus _ _ _ _ q44 _ q70) q71 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q72 q81) :)
                                                       exact Classical.byContradiction q83))

instance : Testable (HZMod (masterN E)) :=
  info_testable (by rw [info_zmod,master_cast]; (set_option backward.isDefEq.respectTransparency false in
                                                 let q2 := Slack 1
                                                 have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                 let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                 let q5 := Q 509999999
                                                 let q6 := Tropic.Step.one q4
                                                 have q7 := @Iff.mp _ (¬Tropic.Cmp q4 q5 q2 q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                                                 have q10 := fun (q8 : Tropic.Good q4 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q8)
                                                 let q12 := Q 200
                                                 let q13 := Tropic.Step.zero q4
                                                 have q15 := fun (q11 : Tropic.Good q4 false false q12) => @Iff.mp (0 < q12) (¬Tropic.Good q4 true true q12) (Tropic.Op.ltNot q4 q13 q12) (@And.left _ _ (@Q_large _))
                                                   (Tropic.Step.of_zero q4 q12 true q11)
                                                 let q16 := J ^ 8
                                                 let q17 := primeLog E
                                                 let q18 := q16 * q17
                                                 let q19 := Tropic.Op.sub q4 q6 q17
                                                 let q20 : (Tropic.Basis q4) := { base := 43, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q2) fun h => q12)) (Tropic.fork q4 3
                                                                                    (fun h => q16) (Tropic.fork q4 4 (fun h => q17) fun h => q18))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => Tropic.Step.cost q4 q12) (Tropic.fork q4 7
                                                   (fun h => q5) fun h => Tropic.Step.cost q4 q5)) (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => q19) fun h => Tropic.Op.sub q4 (hlog (master E)) q2) (Tropic.fork q4 11 (fun h => hlog
                                                   (master E)) fun h => Tropic.Op.sub q4 (hlog (master E)) q18))) }
                                                 have q21 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q4 q20 2 q12 43 rfl rfl) _ _ (Tropic.spot_intro q4 q20 3 q16 43 rfl rfl) _ (@Eq.refl (Obj.El (fixed ℝ)) q16) q15
                                                 let q22 := Tropic.Mag.join q4 q5 q12
                                                 have q26 := fun (q23 : Tropic.Good q4 false false q16) => have q24 := (Tropic.Step.of_zero q4 q12 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 q12 q16 7 (@Eq.refl (Obj.El
                                                   (fixed ℝ)) q16)) q23) :); (@Iff.mp (0 < q12) (¬Tropic.Good q4 true true q12) (Tropic.Op.ltNot q4 q13 q12) (@And.left _ _ (@Q_large _)) q24 :)
                                                 have q29 := @Iff.mp (1 ≤ q17) (Tropic.Good q4 true true q19) (Tropic.Op.leSub q4 q6 q17) (And.left (primeLog_size E))
                                                 have q30 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro q4 q20 9 q19 43 rfl rfl) q29
                                                 have q34 := fun (q27 : ¬Tropic.Promo q4 true q6 q17) => have q28 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q20 4 q17 43 rfl rfl) q27 :); have q31 := (Tropic.Lin.plus _ _ _ _
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 4))) q28 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 9))) q30 :); have q32 := (Tropic.Lin.plus _ _ _ _ _
                                                   (@Tropic.Lin.ofZero q4 q20 _ q6 _ (@Tropic.Lin.radd q4 q20 q19 _ (@Tropic.spot_intro q4 q20 9 q19 43 rfl rfl) q17 _ (Tropic.spot_intro q4 q20 4 q17 43 rfl rfl) q6 _
                                                   (Tropic.spot_intro q4 q20 0 q6 43 rfl rfl) (@Tropic.Op.subRow q4 q6 q17))) _ q31 :);
                                                   (Tropic.Lin.finish q4 q20 true q6 true (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.spot_intro q4 q20 0 q6 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                      (Nat.pow 43 9)) (Tropic.Pack.spot (Nat.pow 43 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 4)))
                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 9))))) q32 0 (@Tropic.checked q4 q20 _ 43 rfl rfl) (Tropic.Step.pos_one q4) :)
                                                 have q35 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q34)
                                                 let q36 := Tropic.Step.two q4
                                                 have q37 := Tropic.Step.prod_nz q4 q16 q17 q18 rfl q26 (Tropic.Step.cmp_link _ q36 _ _ q35 q10)
                                                 have q38 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q4 q20 3 q16 43 rfl rfl) _ _ (Tropic.spot_intro q4 q20 4 q17 43 rfl rfl) _ _ (Tropic.spot_intro q4 q20 5 q18 43 rfl rfl) rfl q37
                                                 have q39 := Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q4 q20 4 q17 43 rfl rfl) _ _ (Tropic.spot_intro q4 q20 0 q6 43 rfl rfl) (And.right (primeLog_size E))
                                                   (Tropic.Step.cmp_link _ q36 _ _ q35 q10) (Tropic.Mag.twoMark q4 q22)
                                                 have q40 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q22 _ q38) _ q39
                                                 have q41 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q22 _ q21) _ q40
                                                 have q42 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q4 q22)
                                                 have q43 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q4 q20 6 _ 43 rfl rfl) q42
                                                 have q45 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q20 _ (@Tropic.Lin.radd q4 q20 _ _ (@Tropic.spot_intro q4 q20 10 _ 43 rfl rfl) q2 _ (Tropic.spot_intro q4 q20 1 q2 43 rfl rfl) _ _
                                                   (@Tropic.spot_intro q4 q20 11 _ 43 rfl rfl) (@Tropic.Op.subRow q4 _ q2))) _ (@Tropic.Lin.radd q4 q20 _ _ (@Tropic.spot_intro q4 q20 12 _ 43 rfl rfl) q18 _
                                                   (Tropic.spot_intro q4 q20 5 q18 43 rfl rfl) _ _ (@Tropic.spot_intro q4 q20 11 _ 43 rfl rfl) (@Tropic.Op.subRow q4 _ q18))
                                                 have q52 := Tropic.spot_intro q4 q20 12 (Tropic.Op.sub q4 (hlog (master E)) q18) 43 rfl rfl
                                                 have q53 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ q18) (@log_master E))
                                                 have q59 := fun (q57 : Tropic.Good q4 false false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q4 true true q2) (Tropic.Op.ltNot q4 q13 q2) (@And.left _ _ (@Slack_growth _))
                                                   (Tropic.Step.of_zero q4 q2 true q57)
                                                 have q63 := Tropic.checked q4 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0)))) (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 2)) 8) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 3)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.Pack.spot (Nat.pow 43 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 5)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                   (Nat.pow 43 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 4)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6))) 8) (Tropic.Pack.plus
                                                   (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2)))) 8) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 5))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1)))))))) 43 rfl rfl
                                                 have q65 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q20 0 q6 43 rfl rfl)
                                                 have q66 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q4 q22)
                                                 have q67 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q4 q20 8 _ 43 rfl rfl) q66
                                                 have q68 := @Nat.le_of_ble_eq_true (Nat.succ 200) 509999999 rfl
                                                 have q69 := @Iff.mp _ (¬Tropic.Cmp q4 q12 q5 q6) (@Iff.refl _) (Q_gap q68)
                                                 have q70 := Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q4 q20 7 q5 43 rfl rfl) _ _ (@Tropic.spot_intro q4 q20 8 _ 43 rfl rfl) (Tropic.Step.cost_lb q4 q5) (Tropic.Step.cmp_z _ _ _ _ q69)
                                                   (Tropic.Mag.twoMark q4 q22)
                                                 have q71 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q22 _ q65) _ (Tropic.Mag.plus _ _ _ _ q67 _ q70)
                                                 have q72 := Tropic.checked q4 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0)))) (Tropic.Pack.plus
                                                   (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 8)) (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 43 7))))))) 43 rfl rfl
                                                 have q73 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q20 0 q6 43 rfl rfl) _ _ (Tropic.spot_intro q4 q20 7 q5 43 rfl rfl) q69 q10 _ q71 q72
                                                 have q75 := fun (q1 : ¬hlog (master E) ≤ q2) => have q48 := (fun (q46 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 (hlog (master E)) q2)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ q2)
                                                   (@Tropic.Step.sign_cover q4 _ q46)) :); have q49 := (Tropic.Lin.ofGood _ _ _ q2 _ _ _ (@Tropic.spot_intro q4 q20 10 _ 43 rfl rfl) (Classical.byContradiction q48) :);
                                                   have q50 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q2 _ q45) (Tropic.Pack.spot (Nat.pow 43 10)) q49 :); have q56 := (fun (q44 : ¬Tropic.Cmp q4 q36 q2 q18) =>
                                                   have q51 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q20 5 q18 43 rfl rfl) q44 :); have q54 := (Tropic.Lin.plus q4 q20 true q2 (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 43 5))) q51 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 12))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q52 q53) :); (Tropic.Lin.finish q4 q20 true q2 true (Tropic.Pack.spot
                                                   (Nat.pow 43 1)) (Tropic.spot_intro q4 q20 1 q2 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                   (Nat.pow 43 10)) (Tropic.Pack.spot (Nat.pow 43 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 12))
                                                   (Tropic.Pack.spot (Nat.pow 43 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 11))))) (Tropic.Pack.spot (Nat.pow 43 10))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 43 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 12))))) (Tropic.Lin.plus _ _ _ _ _ q50 _ q54) 0 (@Tropic.checked q4 q20 _ 43 rfl rfl) (@Iff.mp _ _
                                                   (@Tropic.Op.ltNot q4 q13 q2) (@And.left _ _ (@Slack_growth _))) :) :); have q60 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q20 1 q2 43 rfl rfl) _ _
                                                   (Tropic.spot_intro q4 q20 5 q18 43 rfl rfl) (Classical.byContradiction q56) q59 (Tropic.Mag.twoMark q4 q22) :); have q61 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q4 q20 q22 _
                                                   (@Tropic.Mag.weak q4 q20 q22 q36 q12 _ (Tropic.spot_intro q4 q20 2 q12 43 rfl rfl) _ _ (@Tropic.spot_intro q4 q20 6 _ 43 rfl rfl) (@Tropic.Step.cost_lb q4 q12) q15
                                                   (Tropic.Mag.twoMark q4 q22)) 8) _ q60 :); have q62 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q43 8) _ q61 :); have q64 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                   (Tropic.spot_intro q4 q20 0 q6 43 rfl rfl) _ _ (Tropic.spot_intro q4 q20 1 q2 43 rfl rfl) q7 q10 _ (Tropic.Mag.plus _ _ _ _ q41 _ q62) q63 :);
                                                   (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q64 q73) :)
                                                 exact Classical.byContradiction q75))

instance : Testable (Registry E) :=
  info_testable (by (set_option backward.isDefEq.respectTransparency false in
                     let q2 := Slack 1
                     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                     let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                     let q5 := Q 509999999
                     let q6 := Tropic.Step.one q4
                     have q7 := @Iff.mp _ (¬Tropic.Cmp q4 q5 q2 q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                     have q10 := fun (q8 : Tropic.Good q4 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q8)
                     let q12 := hlog (hnatCast (hcard (Registry E)))
                     let q13 := Q 502
                     let q14 := Tropic.Op.sub q4 q12 q2
                     let q15 : (Tropic.Basis q4) := { base := 11, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q2) (Tropic.fork q4 2 (fun h => q12) fun h => q13)) (Tropic.fork q4 5 (Tropic.fork q4 4
                       (fun h => Tropic.Step.cost q4 q13) fun h => q5) (Tropic.fork q4 6 (fun h => Tropic.Step.cost q4 q5) fun h => q14)) }
                     have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q15 7 q14 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 q2 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 2 q12 11 rfl rfl) (Tropic.Op.subRow q4 q12 q2)
                     have q17 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rzNeg _ _ _ q16)
                     let q28 := Tropic.Step.zero q4
                     have q30 := fun (q27 : Tropic.Good q4 false false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q4 true true q2) (Tropic.Op.ltNot q4 q28 q2) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q4 q2 true q27)
                     let q31 := Tropic.Step.two q4
                     have q32 := @Iff.mp _ (¬Tropic.Cmp q4 q31 q13 q12) (@Iff.refl _) (info_registry E)
                     let q33 := Tropic.Mag.join q4 q5 q13
                     have q36 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q4 q33)
                     have q37 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q4 q15 4 _ 11 rfl rfl) q36
                     have q40 := fun (q38 : Tropic.Good q4 false false q13) => @Iff.mp (0 < q13) (¬Tropic.Good q4 true true q13) (Tropic.Op.ltNot q4 q28 q13) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q4 q13 true q38)
                     have q41 := Tropic.spot_intro q4 q15 4 (Tropic.Step.cost q4 q13) 11 rfl rfl
                     have q42 := Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q4 q15 3 q13 11 rfl rfl) _ _ q41 (Tropic.Step.cost_lb q4 q13) q40 (Tropic.Mag.twoMark q4 q33)
                     have q45 := Tropic.checked q4 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                       (Nat.pow 11 0)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.plus
                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                       (Nat.pow 11 1)))))))) 11 rfl rfl
                     have q47 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q15 0 q6 11 rfl rfl)
                     have q48 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q4 q33)
                     have q49 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q4 q15 6 _ 11 rfl rfl) q48
                     have q50 := @Nat.le_of_ble_eq_true (Nat.succ 502) 509999999 rfl
                     have q51 := @Iff.mp _ (¬Tropic.Cmp q4 q13 q5 q6) (@Iff.refl _) (Q_gap q50)
                     have q52 := Tropic.spot_intro q4 q15 6 (Tropic.Step.cost q4 q5) 11 rfl rfl
                     have q53 := Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q4 q15 5 q5 11 rfl rfl) _ _ q52 (Tropic.Step.cost_lb q4 q5) (Tropic.Step.cmp_z _ _ _ _ q51) (Tropic.Mag.twoMark q4 q33)
                     have q54 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q33 _ q47) _ (Tropic.Mag.plus _ _ _ _ q49 _ q53)
                     have q55 := Tropic.checked q4 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))))) 11 rfl rfl
                     have q56 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 0 q6 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 5 q5 11 rfl rfl) q51 q10 _ q54 q55
                     have q58 := fun (q1 : ¬info (Registry E) ≤ q2) => have q21 := (fun (q19 : ¬Tropic.Good q4 true false q14) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q12 q2) (@Tropic.Step.sign_cover q4 q14 q19)) :);
                       have q22 := (Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q4 q15 7 q14 11 rfl rfl) (Classical.byContradiction q21) :); have q25 := (fun (q11 : ¬Tropic.Promo q4 true q2 q12) =>
                       have q18 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q15 2 q12 11 rfl rfl) q11 :); have q23 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q18 (Tropic.Pack.spot
                       (Nat.pow 11 7)) q22 :); (Tropic.Lin.finish q4 q15 true q2 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q4 _ 1 q2 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                       (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.spot
                       (Nat.pow 11 7)))) (Tropic.Lin.plus _ _ _ _ _ q17 _ q23) 0 (@Tropic.checked q4 q15 _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ q2) (@And.left _ _ (@Slack_growth _))) :) :);
                       have q26 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q25) :); have q34 := (Tropic.Mag.strong _ _ q33 _ _ _ (Tropic.spot_intro q4 q15 2 q12 11 rfl rfl) _ _
                       (Tropic.spot_intro q4 q15 3 q13 11 rfl rfl) q32 (Tropic.Step.cmp_link _ q31 _ _ q26 q30) :); have q35 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _
                       (@Tropic.spot_intro q4 _ 0 q6 11 rfl rfl))) _ q34 :); have q43 := (Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q4 q15 1 q2 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 2 q12 11 rfl rfl) q26 q30
                       (Tropic.Mag.twoMark q4 q33) :); have q44 := (Tropic.Mag.plus _ _ _ _ q37 _ (Tropic.Mag.plus _ _ _ _ q42 _ q43) :); have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 0 q6 11 rfl rfl) _ _
                       (Tropic.spot_intro q4 q15 1 q2 11 rfl rfl) q7 q10 _ (Tropic.Mag.plus _ _ _ _ q35 _ q44) q45 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q46 q56) :)
                     exact Classical.byContradiction q58))

instance : Testable (Pod E) :=
  info_testable (by (set_option backward.isDefEq.respectTransparency false in
                     let q2 := Slack 1
                     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                     let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                     let q6 := Tropic.Step.one q5
                     have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                     let q10 := hlog (hnatCast (hcard (Pod E)))
                     let q11 := Slack 688000000
                     let q12 := Tropic.Op.sub q5 q10 q2
                     let q13 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => q10)) (Tropic.fork q5 3 (fun h => q11) (Tropic.fork q5 4 (fun h =>
                       Tropic.Step.cost q5 q11) fun h => q12)) }
                     have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q13 5 q12 11 rfl rfl) _ _ (Tropic.spot_intro q5 q13 1 q2 11 rfl rfl) _ _ (Tropic.spot_intro q5 q13 2 q10 11 rfl rfl) (Tropic.Op.subRow q5 q10 q2)
                     have q15 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rzNeg _ _ _ q14)
                     have q25 := @Nat.le_of_ble_eq_true (Nat.succ 1) 688000000 rfl
                     have q26 := @Iff.mp _ (¬Tropic.Cmp q5 q11 q2 q6) (@Iff.refl _) (Slack_gap q25)
                     let q27 := Tropic.Step.two q5
                     have q29 := @Iff.mp _ (¬Tropic.Cmp q5 q27 q11 q10) (@Iff.refl _) (info_pod E)
                     have q32 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q13 4 _ 11 rfl rfl) (Tropic.Mag.rootMark q5 q11)
                     have q35 := fun (q33 : Tropic.Good q5 false false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q5 true true q11) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q11) (@And.left _ _ (@Slack_growth _))
                       (Tropic.Step.of_zero q5 q11 true q33)
                     have q36 := Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q5 q13 3 q11 11 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 4 _ 11 rfl rfl) (Tropic.Step.cost_lb q5 q11) q35 (Tropic.Mag.twoMark q5 q11)
                     have q39 := Tropic.checked q5 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                       (Nat.pow 11 0)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.plus
                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                       (Nat.pow 11 1)))))))) 11 rfl rfl
                     have q41 := fun (q1 : ¬info (Pod E) ≤ q2) => have q19 := (fun (q17 : ¬Tropic.Good q5 true false q12) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q10 q2) (@Tropic.Step.sign_cover q5 q12 q17)) :);
                       have q20 := (Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q5 q13 5 q12 11 rfl rfl) (Classical.byContradiction q19) :); have q23 := (fun (q9 : ¬Tropic.Promo q5 true q2 q10) =>
                       have q16 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q13 2 q10 11 rfl rfl) q9 :); have q21 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q16 (Tropic.Pack.spot
                       (Nat.pow 11 5)) q20 :); (Tropic.Lin.finish q5 q13 true q2 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q5 _ 1 q2 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                       (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.spot
                       (Nat.pow 11 5)))) (Tropic.Lin.plus _ _ _ _ _ q15 _ q21) 0 (@Tropic.checked q5 q13 _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q5 _ q2) (@And.left _ _ (@Slack_growth _))) :) :);
                       have q24 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q23) :); have q28 := (Tropic.Step.cmp_link _ q27 _ _ q24 (Tropic.Step.cmp_z _ _ _ _ q26) :); have q30 := (Tropic.Mag.strong _ _ q11 _ _ _
                       (Tropic.spot_intro q5 q13 2 q10 11 rfl rfl) _ _ (Tropic.spot_intro q5 q13 3 q11 11 rfl rfl) q29 q28 :); have q31 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _
                       (@Tropic.spot_intro q5 _ 0 q6 11 rfl rfl))) _ q30 :); have q37 := (Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q5 q13 1 q2 11 rfl rfl) _ _ (Tropic.spot_intro q5 q13 2 q10 11 rfl rfl) q24
                       (Tropic.Step.cmp_z _ _ _ _ q26) (Tropic.Mag.twoMark q5 q11) :); have q38 := (Tropic.Mag.plus _ _ _ _ q32 _ (Tropic.Mag.plus _ _ _ _ q36 _ q37) :); have q40 := (Tropic.Mag.forceOut _ _ _ _ _ _
                       (Tropic.spot_intro q5 q13 0 q6 11 rfl rfl) _ _ (Tropic.spot_intro q5 q13 1 q2 11 rfl rfl) q26 q8 _ (Tropic.Mag.plus _ _ _ _ q31 _ q38) q39 :); (Tropic.Mag.finish _ _ q40 :)
                     exact Classical.byContradiction q41))

instance : Testable Dirt :=
  info_testable (by (set_option backward.isDefEq.respectTransparency false in
                     let q2 := Slack 1
                     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                     let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                     let q5 := Q 509999999
                     let q6 := Tropic.Step.one q4
                     have q7 := @Iff.mp _ (¬Tropic.Cmp q4 q5 q2 q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                     have q10 := fun (q8 : Tropic.Good q4 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q8)
                     let q12 : (Hy ℝ) := hnatCast dirty
                     have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                     let q14 := hlog 2
                     let q15 := q12 * q14
                     let q16 := hlog (hnatCast (hcard Dirt))
                     let q17 := Q 50000
                     let q18 := Tropic.Op.sub q4 q16 q2
                     let q19 := Tropic.Op.sub q4 q16 q15
                     let q20 := Tropic.Op.sub q4 q14 q6
                     let q21 : (Tropic.Basis q4) := { base := 15, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q2) fun h => q12)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => q14)
                                                        fun h => q15) (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 q17) fun h => q17))) (Tropic.fork q4 9 (Tropic.fork q4 7 (fun h => q5) (Tropic.fork q4 8 (fun h => Tropic.Step.cost q4 q5)
                       fun h => q18)) (Tropic.fork q4 11 (Tropic.fork q4 10 (fun h => q16) fun h => q19) (Tropic.fork q4 12 (fun h => Tropic.Op.sub q4 q12 q17) fun h => q20))) }
                     have q22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q21 9 q18 15 rfl rfl) _ _ (Tropic.spot_intro q4 q21 1 q2 15 rfl rfl) _ _ (Tropic.spot_intro q4 q21 10 q16 15 rfl rfl) (Tropic.Op.subRow q4 q16 q2)
                     have q23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q21 11 q19 15 rfl rfl) _ _ (Tropic.spot_intro q4 q21 4 q15 15 rfl rfl) _ _ (Tropic.spot_intro q4 q21 10 q16 15 rfl rfl) (Tropic.Op.subRow q4 q16 q15)
                     have q24 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q22) _ q23
                     have q31 := @Iff.mp (info (HFin (2 ^ dirty)) = q15) (Tropic.Good q4 false false q19) (Tropic.Op.eqSub q4 q16 q15) (info_pow_two dirty)
                     have q32 := Tropic.Lin.ofGood q4 q21 true q2 true q19 (Tropic.Pack.spot (Nat.pow 15 11)) (Tropic.spot_intro q4 q21 11 q19 15 rfl rfl) (Tropic.Step.of_zero _ _ true q31)
                     let q38 := Tropic.Step.zero q4
                     have q40 := fun (q37 : Tropic.Good q4 false false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q4 true true q2) (Tropic.Op.ltNot q4 q38 q2) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q4 q2 true q37)
                     let q41 := Tropic.Step.two q4
                     let q43 := Tropic.Mag.join q4 q5 q17
                     have q44 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q4 q43)
                     have q45 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q4 q21 5 _ 15 rfl rfl) q44
                     have q48 := fun (q46 : Tropic.Good q4 false false q17) => @Iff.mp (0 < q17) (¬Tropic.Good q4 true true q17) (Tropic.Op.ltNot q4 q38 q17) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q4 q17 true q46)
                     have q49 := Tropic.spot_intro q4 q21 5 (Tropic.Step.cost q4 q17) 15 rfl rfl
                     have q50 := Tropic.Mag.weak _ _ _ q41 _ _ (Tropic.spot_intro q4 q21 6 q17 15 rfl rfl) _ _ q49 (Tropic.Step.cost_lb q4 q17) q48 (Tropic.Mag.twoMark q4 q43)
                     have q55 := Tropic.spot_intro q4 q21 12 (Tropic.Op.sub q4 q12 q17) 15 rfl rfl
                     have q56 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q12 q17) dirty_cast)
                     have q71 := @Iff.mp (q14 ≤ 1) (Tropic.Good q4 true true q20) (Tropic.Op.leSub q4 q14 q6) (@And.right _ _ hlog_two)
                     have q72 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q4 q21 13 q20 15 rfl rfl) q71
                     have q86 := Tropic.checked q4 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))
                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                       (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap
                       (Tropic.Pack.spot (Nat.pow 15 3)))))))) 15 rfl rfl
                     have q88 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q21 0 q6 15 rfl rfl)
                     have q89 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q4 q43)
                     have q90 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q4 q21 8 _ 15 rfl rfl) q89
                     have q91 := @Nat.le_of_ble_eq_true (Nat.succ 50000) 509999999 rfl
                     have q92 := @Iff.mp _ (¬Tropic.Cmp q4 q17 q5 q6) (@Iff.refl _) (Q_gap q91)
                     have q93 := Tropic.Mag.weak _ _ _ q41 _ _ (Tropic.spot_intro q4 q21 7 q5 15 rfl rfl) _ _ (@Tropic.spot_intro q4 q21 8 _ 15 rfl rfl) (Tropic.Step.cost_lb q4 q5) (Tropic.Step.cmp_z _ _ _ _ q92) (Tropic.Mag.twoMark q4 q43)
                     have q94 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q43 _ q88) _ (Tropic.Mag.plus _ _ _ _ q90 _ q93)
                     have q95 := Tropic.checked q4 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0))
                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))))))) 15 rfl rfl
                     have q96 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q21 0 q6 15 rfl rfl) _ _ (Tropic.spot_intro q4 q21 7 q5 15 rfl rfl) q92 q10 _ q94 q95
                     have q98 := fun (q1 : ¬info Dirt ≤ q2) => have q27 := (fun (q25 : ¬Tropic.Good q4 true false q18) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q16 q2) (@Tropic.Step.sign_cover q4 q18 q25)) :);
                       have q28 := (Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q4 q21 9 q18 15 rfl rfl) (Classical.byContradiction q27) :); have q29 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q2 _ q24)
                       (Tropic.Pack.spot (Nat.pow 15 9)) q28 :); have q35 := (fun (q11 : ¬Tropic.Promo q4 true q2 q15) => have q30 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q21 4 q15 15 rfl rfl) q11 :);
                       have q33 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) q30 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11))) q32 :); (Tropic.Lin.finish q4 q21 true q2 true (Tropic.Pack.spot
                       (Nat.pow 15 1)) (@Tropic.spot_intro q4 _ 1 q2 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 9)) (Tropic.Pack.spot
                       (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 11)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                       (Nat.pow 15 10))))) (Tropic.Pack.spot (Nat.pow 15 9))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11)))))
                       (Tropic.Lin.plus _ _ _ _ _ q29 _ q33) 0 (@Tropic.checked q4 q21 _ 15 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ q2) (@And.left _ _ (@Slack_growth _))) :) :); have q36 := (Tropic.Step.promo_cmp _ _ _ _
                       (Classical.byContradiction q35) :); have q42 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q4 q21 2 q12 15 rfl rfl) _ _ (Tropic.spot_intro q4 q21 3 q14 15 rfl rfl) _ _ (Tropic.spot_intro q4 q21 4 q15 15 rfl rfl)
                       (@Eq.refl (Obj.El (fixed ℝ)) q15) (Tropic.Step.cmp_link _ q41 _ _ q36 q40) :); have q51 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q43 _ q42) _ (Tropic.Mag.plus _ _ _ _ q45 _ q50) :);
                       have q52 := (Tropic.Mag.weak _ _ _ q41 _ _ (Tropic.spot_intro q4 q21 1 q2 15 rfl rfl) _ _ (Tropic.spot_intro q4 q21 4 q15 15 rfl rfl) q36 q40 (Tropic.Mag.twoMark q4 q43) :); have q62 := (fun
                       (q59 : Tropic.Good q4 true true q12) => have q60 := (Tropic.Step.sign_zero q4 q12 (trop_hnatCast dirty) q59 :); (Tropic.Step.cmp_link _ q41 _ _ q36 q40 (Tropic.Step.prod_left q4 q12 q14 q15 rfl q60) :) :);
                       have q64 := (fun (q53 : ¬Tropic.Cmp q4 q41 q12 q17) => have q54 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q21 6 q17 15 rfl rfl) q53 :); have q57 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                       (Tropic.Pack.spot (Nat.pow 15 6))) q54 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q55 q56) :); have q58 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q21 _ q12 _
                       (@Tropic.Lin.radd q4 q21 _ _ (@Tropic.spot_intro q4 q21 12 _ 15 rfl rfl) q17 _ (Tropic.spot_intro q4 q21 6 q17 15 rfl rfl) q12 _ (Tropic.spot_intro q4 q21 2 q12 15 rfl rfl) (@Tropic.Op.subRow q4 q12 q17))) _ q57 :);
                       (Tropic.Lin.finish q4 q21 true q12 true (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.spot_intro q4 q21 2 q12 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 12))
                       (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                       (Nat.pow 15 12))))) q58 0 (@Tropic.checked q4 q21 _ 15 rfl rfl) q62 :) :); have q67 := (fun (q65 : Tropic.Good q4 false false q12) => Tropic.Step.cmp_link _ q41 _ _ q36 q40
                       (Tropic.Step.prod_left q4 q12 q14 q15 rfl q65) :); have q68 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q21 2 q12 15 rfl rfl) _ _ (Tropic.spot_intro q4 q21 6 q17 15 rfl rfl)
                       (Classical.byContradiction q64) q67 (Tropic.Mag.twoMark q4 q43) :); have q78 := (fun (q75 : Tropic.Good q4 true true q14) => have q76 := (Tropic.Step.prod_sign q4 q12 q14 q15 rfl false true
                       (trop_hnatCast dirty) q75 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q35) q76 :) :); have q80 := (fun (q69 : ¬Tropic.Cmp q4 q41 q14 q6) => have q70 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                       (Tropic.spot_intro q4 q21 0 q6 15 rfl rfl) q69 :); have q73 := (Tropic.Lin.plus q4 q21 true q14 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q70 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))) q72 :);
                       have q74 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q21 _ q14 _ (@Tropic.Lin.radd q4 q21 q20 _ (@Tropic.spot_intro q4 q21 13 q20 15 rfl rfl) q6 _ (Tropic.spot_intro q4 q21 0 q6 15 rfl rfl) q14 _
                       (Tropic.spot_intro q4 q21 3 q14 15 rfl rfl) (@Tropic.Op.subRow q4 q14 q6))) _ q73 :); (Tropic.Lin.finish q4 q21 true q14 true (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.spot_intro q4 q21 3 q14 15 rfl rfl)
                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.swap
                       (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))))) q74 0 (@Tropic.checked q4 q21 _ 15 rfl rfl) q78 :) :); have q83 := (fun (q81 : Tropic.Good q4 false false q14) =>
                       Tropic.Step.cmp_link _ q41 _ _ q36 q40 (Tropic.Step.prod_right q4 q12 q14 q15 rfl q81) :); have q84 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q21 3 q14 15 rfl rfl) _ _
                       (Tropic.spot_intro q4 q21 0 q6 15 rfl rfl) (Classical.byContradiction q80) q83 (Tropic.Mag.twoMark q4 q43) :); have q85 := (Tropic.Mag.plus _ _ _ _ q52 _ (Tropic.Mag.plus _ _ _ _ q68 _ q84) :);
                       have q87 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q21 0 q6 15 rfl rfl) _ _ (Tropic.spot_intro q4 q21 1 q2 15 rfl rfl) q7 q10 _ (Tropic.Mag.plus _ _ _ _ q51 _ q85) q86 :);
                       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q87 q96) :)
                     exact Classical.byContradiction q98))

instance : Testable Coin :=
  info_testable (by (set_option backward.isDefEq.respectTransparency false in
                     let q2 := Slack 1
                     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                     let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                     let q5 := Q 509999999
                     let q6 := Tropic.Step.one q4
                     have q7 := @Iff.mp _ (¬Tropic.Cmp q4 q5 q2 q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                     have q10 := fun (q8 : Tropic.Good q4 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q8)
                     let q12 : (Hy ℝ) := hnatCast flips
                     have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                     let q14 := hlog 2
                     let q15 := q12 * q14
                     let q16 := hlog (hnatCast (hcard Coin))
                     let q17 := Q 975
                     let q18 := Tropic.Op.sub q4 q16 q2
                     let q19 := Tropic.Op.sub q4 q16 q15
                     let q20 := Tropic.Op.sub q4 q14 q6
                     let q21 : (Tropic.Basis q4) := { base := 15, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q2) fun h => q12)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => q14)
                                                        fun h => q15) (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 q17) fun h => q17))) (Tropic.fork q4 9 (Tropic.fork q4 7 (fun h => q5) (Tropic.fork q4 8 (fun h => Tropic.Step.cost q4 q5)
                       fun h => q18)) (Tropic.fork q4 11 (Tropic.fork q4 10 (fun h => q16) fun h => q19) (Tropic.fork q4 12 (fun h => Tropic.Op.sub q4 q12 q17) fun h => q20))) }
                     have q22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q21 9 q18 15 rfl rfl) _ _ (Tropic.spot_intro q4 q21 1 q2 15 rfl rfl) _ _ (Tropic.spot_intro q4 q21 10 q16 15 rfl rfl) (Tropic.Op.subRow q4 q16 q2)
                     have q23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q21 11 q19 15 rfl rfl) _ _ (Tropic.spot_intro q4 q21 4 q15 15 rfl rfl) _ _ (Tropic.spot_intro q4 q21 10 q16 15 rfl rfl) (Tropic.Op.subRow q4 q16 q15)
                     have q24 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q22) _ q23
                     have q31 := @Iff.mp (info (HFin (2 ^ flips)) = q15) (Tropic.Good q4 false false q19) (Tropic.Op.eqSub q4 q16 q15) (info_pow_two flips)
                     have q32 := Tropic.Lin.ofGood q4 q21 true q2 true q19 (Tropic.Pack.spot (Nat.pow 15 11)) (Tropic.spot_intro q4 q21 11 q19 15 rfl rfl) (Tropic.Step.of_zero _ _ true q31)
                     let q38 := Tropic.Step.zero q4
                     have q40 := fun (q37 : Tropic.Good q4 false false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q4 true true q2) (Tropic.Op.ltNot q4 q38 q2) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q4 q2 true q37)
                     let q41 := Tropic.Step.two q4
                     let q43 := Tropic.Mag.join q4 q5 q17
                     have q44 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q4 q43)
                     have q45 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q4 q21 5 _ 15 rfl rfl) q44
                     have q48 := fun (q46 : Tropic.Good q4 false false q17) => @Iff.mp (0 < q17) (¬Tropic.Good q4 true true q17) (Tropic.Op.ltNot q4 q38 q17) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q4 q17 true q46)
                     have q49 := Tropic.spot_intro q4 q21 5 (Tropic.Step.cost q4 q17) 15 rfl rfl
                     have q50 := Tropic.Mag.weak _ _ _ q41 _ _ (Tropic.spot_intro q4 q21 6 q17 15 rfl rfl) _ _ q49 (Tropic.Step.cost_lb q4 q17) q48 (Tropic.Mag.twoMark q4 q43)
                     have q55 := Tropic.spot_intro q4 q21 12 (Tropic.Op.sub q4 q12 q17) 15 rfl rfl
                     have q56 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q12 q17) flips_cast)
                     have q71 := @Iff.mp (q14 ≤ 1) (Tropic.Good q4 true true q20) (Tropic.Op.leSub q4 q14 q6) (@And.right _ _ hlog_two)
                     have q72 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q4 q21 13 q20 15 rfl rfl) q71
                     have q86 := Tropic.checked q4 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))
                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                       (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap
                       (Tropic.Pack.spot (Nat.pow 15 3)))))))) 15 rfl rfl
                     have q88 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q21 0 q6 15 rfl rfl)
                     have q89 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q4 q43)
                     have q90 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q4 q21 8 _ 15 rfl rfl) q89
                     have q91 := @Nat.le_of_ble_eq_true (Nat.succ 975) 509999999 rfl
                     have q92 := @Iff.mp _ (¬Tropic.Cmp q4 q17 q5 q6) (@Iff.refl _) (Q_gap q91)
                     have q93 := Tropic.Mag.weak _ _ _ q41 _ _ (Tropic.spot_intro q4 q21 7 q5 15 rfl rfl) _ _ (@Tropic.spot_intro q4 q21 8 _ 15 rfl rfl) (Tropic.Step.cost_lb q4 q5) (Tropic.Step.cmp_z _ _ _ _ q92) (Tropic.Mag.twoMark q4 q43)
                     have q94 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q43 _ q88) _ (Tropic.Mag.plus _ _ _ _ q90 _ q93)
                     have q95 := Tropic.checked q4 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0))
                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))))))) 15 rfl rfl
                     have q96 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q21 0 q6 15 rfl rfl) _ _ (Tropic.spot_intro q4 q21 7 q5 15 rfl rfl) q92 q10 _ q94 q95
                     have q98 := fun (q1 : ¬info Coin ≤ q2) => have q27 := (fun (q25 : ¬Tropic.Good q4 true false q18) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q16 q2) (@Tropic.Step.sign_cover q4 q18 q25)) :);
                       have q28 := (Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q4 q21 9 q18 15 rfl rfl) (Classical.byContradiction q27) :); have q29 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q2 _ q24)
                       (Tropic.Pack.spot (Nat.pow 15 9)) q28 :); have q35 := (fun (q11 : ¬Tropic.Promo q4 true q2 q15) => have q30 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q21 4 q15 15 rfl rfl) q11 :);
                       have q33 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) q30 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11))) q32 :); (Tropic.Lin.finish q4 q21 true q2 true (Tropic.Pack.spot
                       (Nat.pow 15 1)) (@Tropic.spot_intro q4 _ 1 q2 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 9)) (Tropic.Pack.spot
                       (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 11)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                       (Nat.pow 15 10))))) (Tropic.Pack.spot (Nat.pow 15 9))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11)))))
                       (Tropic.Lin.plus _ _ _ _ _ q29 _ q33) 0 (@Tropic.checked q4 q21 _ 15 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ q2) (@And.left _ _ (@Slack_growth _))) :) :); have q36 := (Tropic.Step.promo_cmp _ _ _ _
                       (Classical.byContradiction q35) :); have q42 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q4 q21 2 q12 15 rfl rfl) _ _ (Tropic.spot_intro q4 q21 3 q14 15 rfl rfl) _ _ (Tropic.spot_intro q4 q21 4 q15 15 rfl rfl)
                       (@Eq.refl (Obj.El (fixed ℝ)) q15) (Tropic.Step.cmp_link _ q41 _ _ q36 q40) :); have q51 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q43 _ q42) _ (Tropic.Mag.plus _ _ _ _ q45 _ q50) :);
                       have q52 := (Tropic.Mag.weak _ _ _ q41 _ _ (Tropic.spot_intro q4 q21 1 q2 15 rfl rfl) _ _ (Tropic.spot_intro q4 q21 4 q15 15 rfl rfl) q36 q40 (Tropic.Mag.twoMark q4 q43) :); have q62 := (fun
                       (q59 : Tropic.Good q4 true true q12) => have q60 := (Tropic.Step.sign_zero q4 q12 (trop_hnatCast flips) q59 :); (Tropic.Step.cmp_link _ q41 _ _ q36 q40 (Tropic.Step.prod_left q4 q12 q14 q15 rfl q60) :) :);
                       have q64 := (fun (q53 : ¬Tropic.Cmp q4 q41 q12 q17) => have q54 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q21 6 q17 15 rfl rfl) q53 :); have q57 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                       (Tropic.Pack.spot (Nat.pow 15 6))) q54 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q55 q56) :); have q58 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q21 _ q12 _
                       (@Tropic.Lin.radd q4 q21 _ _ (@Tropic.spot_intro q4 q21 12 _ 15 rfl rfl) q17 _ (Tropic.spot_intro q4 q21 6 q17 15 rfl rfl) q12 _ (Tropic.spot_intro q4 q21 2 q12 15 rfl rfl) (@Tropic.Op.subRow q4 q12 q17))) _ q57 :);
                       (Tropic.Lin.finish q4 q21 true q12 true (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.spot_intro q4 q21 2 q12 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 12))
                       (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                       (Nat.pow 15 12))))) q58 0 (@Tropic.checked q4 q21 _ 15 rfl rfl) q62 :) :); have q67 := (fun (q65 : Tropic.Good q4 false false q12) => Tropic.Step.cmp_link _ q41 _ _ q36 q40
                       (Tropic.Step.prod_left q4 q12 q14 q15 rfl q65) :); have q68 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q21 2 q12 15 rfl rfl) _ _ (Tropic.spot_intro q4 q21 6 q17 15 rfl rfl)
                       (Classical.byContradiction q64) q67 (Tropic.Mag.twoMark q4 q43) :); have q78 := (fun (q75 : Tropic.Good q4 true true q14) => have q76 := (Tropic.Step.prod_sign q4 q12 q14 q15 rfl false true
                       (trop_hnatCast flips) q75 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q35) q76 :) :); have q80 := (fun (q69 : ¬Tropic.Cmp q4 q41 q14 q6) => have q70 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                       (Tropic.spot_intro q4 q21 0 q6 15 rfl rfl) q69 :); have q73 := (Tropic.Lin.plus q4 q21 true q14 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q70 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))) q72 :);
                       have q74 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q21 _ q14 _ (@Tropic.Lin.radd q4 q21 q20 _ (@Tropic.spot_intro q4 q21 13 q20 15 rfl rfl) q6 _ (Tropic.spot_intro q4 q21 0 q6 15 rfl rfl) q14 _
                       (Tropic.spot_intro q4 q21 3 q14 15 rfl rfl) (@Tropic.Op.subRow q4 q14 q6))) _ q73 :); (Tropic.Lin.finish q4 q21 true q14 true (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.spot_intro q4 q21 3 q14 15 rfl rfl)
                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.swap
                       (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))))) q74 0 (@Tropic.checked q4 q21 _ 15 rfl rfl) q78 :) :); have q83 := (fun (q81 : Tropic.Good q4 false false q14) =>
                       Tropic.Step.cmp_link _ q41 _ _ q36 q40 (Tropic.Step.prod_right q4 q12 q14 q15 rfl q81) :); have q84 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q21 3 q14 15 rfl rfl) _ _
                       (Tropic.spot_intro q4 q21 0 q6 15 rfl rfl) (Classical.byContradiction q80) q83 (Tropic.Mag.twoMark q4 q43) :); have q85 := (Tropic.Mag.plus _ _ _ _ q52 _ (Tropic.Mag.plus _ _ _ _ q68 _ q84) :);
                       have q87 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q21 0 q6 15 rfl rfl) _ _ (Tropic.spot_intro q4 q21 1 q2 15 rfl rfl) q7 q10 _ (Tropic.Mag.plus _ _ _ _ q51 _ q85) q86 :);
                       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q87 q96) :)
                     exact Classical.byContradiction q98))

instance : Testable Bank :=
  info_testable (by (set_option backward.isDefEq.respectTransparency false in
                     let q2 := Slack 1
                     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                     let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                     let q5 := Q 509999999
                     let q6 := Tropic.Step.one q4
                     have q7 := @Iff.mp _ (¬Tropic.Cmp q4 q5 q2 q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                     have q10 := fun (q8 : Tropic.Good q4 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q8)
                     let q12 : (Hy ℝ) := hnatCast flips
                     have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                     let q14 := hlog 2
                     let q15 := q12 * q14
                     have q16 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                     let q17 := q15 * 4
                     have q18 := Tropic.Op.scaleMul _ _ _ _ _ _ (Tropic.Op.flipMul q4 q15 4 q17 rfl) (Tropic.Op.castRow q4 4)
                     let q19 : (Hy ℝ) := hnatCast slips
                     let q20 := q19 * q17
                     let q21 := Q 975
                     let q22 := Q 1100000
                     let q23 := Tropic.Op.sub q4 (hlog (hnatCast (hcard Bank))) q20
                     let q24 := Tropic.Op.sub q4 q14 q6
                     let q25 : (Tropic.Basis q4) := { base := 25, env := Tropic.fork q4 9 (Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q2) (Tropic.fork q4 2 (fun h => q12) (Tropic.fork q4 3 (fun h => q14)
                                                        fun h => q15))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => q19) fun h => q17) (Tropic.fork q4 7 (fun h => q20) (Tropic.fork q4 8 (fun h => Tropic.Step.cost q4 q21) fun h => q21))))
                                                        (Tropic.fork q4 14 (Tropic.fork q4 11 (Tropic.fork q4 10 (fun h => Tropic.Step.cost q4 q22) fun h => q22) (Tropic.fork q4 12 (fun h => q5) (Tropic.fork q4 13 (fun h =>
                       Tropic.Step.cost q4 q5) fun h => Tropic.Op.sub q4 (hlog (hnatCast (hcard Bank))) q2))) (Tropic.fork q4 16 (Tropic.fork q4 15 (fun h => hlog (hnatCast (hcard Bank))) fun h => q23) (Tropic.fork q4 17 (fun h =>
                       Tropic.Op.sub q4 q19 q22) (Tropic.fork q4 18 (fun h => Tropic.Op.sub q4 q12 q21) fun h => q24)))) }
                     have q26 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q4 q25 6 q17 25 rfl rfl) _ _ (Tropic.spot_intro q4 q25 4 q15 25 rfl rfl) _ _ q18
                     have q27 := Tropic.Lin.ofZero _ _ true q17 _ (Tropic.Lin.rzNeg _ _ _ q26)
                     have q32 := Tropic.spot_intro q4 q25 15 (hlog (hnatCast (hcard Bank))) 25 rfl rfl
                     have q33 := Tropic.Op.subRow q4 (hlog (hnatCast (hcard Bank))) q20
                     have q34 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q25 16 q23 25 rfl rfl) _ _ (Tropic.spot_intro q4 q25 7 q20 25 rfl rfl) _ _ q32 q33
                     have q35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q25 _ (@Tropic.Lin.radd q4 q25 _ _ (@Tropic.spot_intro q4 q25 14 _ 25 rfl rfl) q2 _ (Tropic.spot_intro q4 q25 1 q2 25 rfl rfl) _ _
                       (@Tropic.spot_intro q4 q25 15 _ 25 rfl rfl) (@Tropic.Op.subRow q4 _ q2))) _ q34
                     have q42 := Tropic.Op.eqSub q4 (hlog (hnatCast (hcard Bank))) q20
                     have q43 := @Iff.mp (info Bank = q20) (Tropic.Good q4 false false q23) q42 info_bank
                     have q44 := Tropic.Lin.ofGood q4 q25 true q2 true q23 (Tropic.Pack.spot (Nat.pow 25 16)) (Tropic.spot_intro q4 q25 16 q23 25 rfl rfl) (Tropic.Step.of_zero _ _ true q43)
                     let q57 := Tropic.Step.zero q4
                     have q59 := fun (q56 : Tropic.Good q4 false false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q4 true true q2) (Tropic.Op.ltNot q4 q57 q2) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q4 q2 true q56)
                     let q60 := Tropic.Step.two q4
                     let q64 := Tropic.Mag.join q4 (Tropic.Mag.join q4 q5 q21) q22
                     have q66 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q4 q64 _ q22 (@Tropic.Mag.rootMark q4 q64))
                     have q67 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q4 q25 8 _ 25 rfl rfl) q66
                     have q70 := fun (q68 : Tropic.Good q4 false false q21) => @Iff.mp (0 < q21) (¬Tropic.Good q4 true true q21) (Tropic.Op.ltNot q4 q57 q21) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q4 q21 true q68)
                     have q71 := Tropic.Mag.weak _ _ _ q60 _ _ (Tropic.spot_intro q4 q25 9 q21 25 rfl rfl) _ _ (@Tropic.spot_intro q4 q25 8 _ 25 rfl rfl) (Tropic.Step.cost_lb q4 q21) q70 (Tropic.Mag.twoMark q4 q64)
                     have q72 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q4 q25 10 _ 25 rfl rfl) (@Tropic.Mag.rightMark q4 q64 _ q22 (@Tropic.Mag.rootMark q4 q64))
                     have q73 := Tropic.Mag.plus _ _ _ _ q67 _ (Tropic.Mag.plus _ _ _ _ q71 _ q72)
                     have q74 := @Nat.le_of_ble_eq_true (Nat.succ 975) 1100000 rfl
                     have q75 := @Iff.mp _ (¬Tropic.Cmp q4 q21 q22 q6) (@Iff.refl _) (Q_gap q74)
                     have q76 := Tropic.Mag.weak _ _ _ q60 _ _ (Tropic.spot_intro q4 q25 11 q22 25 rfl rfl) _ _ (@Tropic.spot_intro q4 q25 10 _ 25 rfl rfl) (Tropic.Step.cost_lb q4 q22) (Tropic.Step.cmp_z _ _ _ _ q75)
                       (Tropic.Mag.twoMark q4 q64)
                     have q80 := Tropic.spot_intro q4 q25 17 (Tropic.Op.sub q4 q19 q22) 25 rfl rfl
                     have q81 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q19 q22) slips_cast)
                     have q98 := Tropic.spot_intro q4 q25 18 (Tropic.Op.sub q4 q12 q21) 25 rfl rfl
                     have q99 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q12 q21) flips_cast)
                     have q114 := @Iff.mp (q14 ≤ 1) (Tropic.Good q4 true true q24) (Tropic.Op.leSub q4 q14 q6) (@And.right _ _ hlog_two)
                     have q115 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q4 q25 19 q24 25 rfl rfl) q114
                     have q130 := Tropic.checked q4 q25 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                       (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.plus (Tropic.Pack.plus
                       (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                       (Nat.pow 25 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.plus
                       (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))
                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                       (Nat.pow 25 3))))))))) 25 rfl rfl
                     have q132 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q25 0 q6 25 rfl rfl) _ _ (Tropic.spot_intro q4 q25 11 q22 25 rfl rfl) q75 q10 _ (@Tropic.Mag.plus q4 q25 q64 _ (@Tropic.Mag.ofUnit q4 q25 q64 _
                       (@Tropic.Mag.ofOne q4 q25 _ (Tropic.spot_intro q4 q25 0 q6 25 rfl rfl))) _ (@Tropic.Mag.plus q4 q25 q64 _ q72 _ q76)) (@Tropic.checked q4 q25 _ 25 rfl rfl)
                     have q133 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q25 0 q6 25 rfl rfl)
                     have q134 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q4 q64 _ q22 (@Tropic.Mag.rootMark q4 q64))
                     have q135 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q4 q25 13 _ 25 rfl rfl) q134
                     have q136 := @Nat.le_of_ble_eq_true (Nat.succ 1100000) 509999999 rfl
                     have q137 := @Iff.mp _ (¬Tropic.Cmp q4 q22 q5 q6) (@Iff.refl _) (Q_gap q136)
                     have q138 := Tropic.Mag.weak _ _ _ q60 _ _ (Tropic.spot_intro q4 q25 12 q5 25 rfl rfl) _ _ (@Tropic.spot_intro q4 q25 13 _ 25 rfl rfl) (Tropic.Step.cost_lb q4 q5) (Tropic.Step.cmp_z _ _ _ _ q137)
                       (Tropic.Mag.twoMark q4 q64)
                     have q139 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q64 _ q133) _ (Tropic.Mag.plus _ _ _ _ q135 _ q138)
                     have q140 := Tropic.checked q4 q25 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0))
                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 13))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12))))))) 25 rfl rfl
                     have q141 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q25 0 q6 25 rfl rfl) _ _ (Tropic.spot_intro q4 q25 12 q5 25 rfl rfl) q137 q10 _ q139 q140
                     have q143 := fun (q1 : ¬info Bank ≤ q2) => have q38 := (fun (q36 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 (hlog (hnatCast (hcard Bank))) q2)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ q2)
                       (@Tropic.Step.sign_cover q4 _ q36)) :); have q39 := (Tropic.Lin.ofGood _ _ _ q2 _ _ _ (@Tropic.spot_intro q4 q25 14 _ 25 rfl rfl) (Classical.byContradiction q38) :); have q40 := (Tropic.Lin.plus _ _ _ _ _
                       (Tropic.Lin.ofZero _ _ true q2 _ q35) (Tropic.Pack.spot (Nat.pow 25 14)) q39 :); have q47 := (fun (q31 : ¬Tropic.Promo q4 true q2 q20) => have q41 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                       (Tropic.spot_intro q4 q25 7 q20 25 rfl rfl) q31 :); have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))) q41 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 16))) q44 :);
                       (Tropic.Lin.finish q4 q25 true q2 true (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.spot_intro q4 q25 1 q2 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 14)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 16))
                       (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 15))))) (Tropic.Pack.spot (Nat.pow 25 14))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap
                       (Tropic.Pack.spot (Nat.pow 25 16))))) (Tropic.Lin.plus _ _ _ _ _ q40 _ q45) 0 (@Tropic.checked q4 q25 _ 25 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ q2) (@And.left _ _ (@Slack_growth _))) :) :); have q50 := (fun
                       (q30 : Tropic.Good q4 true true q17) => have q48 := (Tropic.Step.prod_sign q4 q19 q17 q20 rfl false true (trop_hnatCast slips) q30 :); (Tropic.Step.promo_sign q4 q2 q20 true (Classical.byContradiction q47) q48 :) :);
                       have q52 := (fun (q11 : ¬Tropic.Promo q4 true q17 q15) => have q28 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q25 4 q15 25 rfl rfl) q11 :); have q29 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                       (Tropic.Pack.spot (Nat.pow 25 4))) q28 4 :); (Tropic.Lin.finish q4 q25 true q17 true (Tropic.Pack.spot (Nat.pow 25 6)) (@Tropic.spot_intro q4 _ 6 q17 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 4)) 4)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))) 4))
                       (Tropic.Lin.plus _ _ _ _ _ q27 _ q29) 0 (@Tropic.checked q4 q25 _ 25 rfl rfl) q50 :) :); have q53 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q52) :); have q55 := (Tropic.Step.promo_cmp _ _ _ _
                       (Classical.byContradiction q47) :); have q62 := (fun (q54 : Tropic.Good q4 false false q17) => Tropic.Step.cmp_link _ q60 _ _ q55 q59 (Tropic.Step.prod_right q4 q19 q17 q20 rfl q54) :);
                       have q63 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q4 q25 2 q12 25 rfl rfl) _ _ (Tropic.spot_intro q4 q25 3 q14 25 rfl rfl) _ _ (Tropic.spot_intro q4 q25 4 q15 25 rfl rfl) (@Eq.refl (Obj.El (fixed ℝ)) q15)
                       (Tropic.Step.cmp_link _ q60 _ _ q53 q62) :); have q65 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q64 _ q63) _ (@Tropic.Mag.ofUnit q4 q25 q64 _ (@Tropic.Mag.ofMul q4 q25 q19 _
                       (@Tropic.spot_intro q4 q25 5 q19 25 rfl rfl) q17 _ (Tropic.spot_intro q4 q25 6 q17 25 rfl rfl) q20 _ (Tropic.spot_intro q4 q25 7 q20 25 rfl rfl) rfl (@Tropic.Step.cmp_link q4 q60 q2 q20 q55 q59))) :);
                       have q77 := (Tropic.Mag.weak _ _ _ q60 _ _ (Tropic.spot_intro q4 q25 1 q2 25 rfl rfl) _ _ (Tropic.spot_intro q4 q25 7 q20 25 rfl rfl) q55 q59 (Tropic.Mag.twoMark q4 q64) :); have q87 := (fun
                       (q84 : Tropic.Good q4 true true q19) => have q85 := (Tropic.Step.sign_zero q4 q19 (trop_hnatCast slips) q84 :); (Tropic.Step.cmp_link _ q60 _ _ q55 q59 (Tropic.Step.prod_left q4 q19 q17 q20 rfl q85) :) :);
                       have q89 := (fun (q78 : ¬Tropic.Cmp q4 q60 q19 q22) => have q79 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q25 11 q22 25 rfl rfl) q78 :); have q82 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                       (Tropic.Pack.spot (Nat.pow 25 11))) q79 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 17))) (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q80 q81) :); have q83 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q25 _ q19 _
                       (@Tropic.Lin.radd q4 q25 _ _ (@Tropic.spot_intro q4 q25 17 _ 25 rfl rfl) q22 _ (Tropic.spot_intro q4 q25 11 q22 25 rfl rfl) q19 _ (Tropic.spot_intro q4 q25 5 q19 25 rfl rfl) (@Tropic.Op.subRow q4 q19 q22))) _ q82 :);
                       (Tropic.Lin.finish q4 q25 true q19 true (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.spot_intro q4 q25 5 q19 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 17))
                       (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.swap (Tropic.Pack.spot
                       (Nat.pow 25 17))))) q83 0 (@Tropic.checked q4 q25 _ 25 rfl rfl) q87 :) :); have q92 := (fun (q90 : Tropic.Good q4 false false q19) => Tropic.Step.cmp_link _ q60 _ _ q55 q59
                       (Tropic.Step.prod_left q4 q19 q17 q20 rfl q90) :); have q93 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q25 5 q19 25 rfl rfl) _ _ (Tropic.spot_intro q4 q25 11 q22 25 rfl rfl)
                       (Classical.byContradiction q89) q92 (Tropic.Mag.twoMark q4 q64) :); have q94 := (Tropic.Mag.plus _ _ _ _ q76 _ (Tropic.Mag.plus _ _ _ _ q77 _ q93) :); have q95 := (Tropic.Mag.weak _ _ _ q60 _ _
                       (Tropic.spot_intro q4 q25 6 q17 25 rfl rfl) _ _ (Tropic.spot_intro q4 q25 4 q15 25 rfl rfl) q53 q62 (Tropic.Mag.twoMark q4 q64) :); have q105 := (fun (q102 : Tropic.Good q4 true true q12) =>
                       have q103 := (Tropic.Step.sign_zero q4 q12 (trop_hnatCast flips) q102 :); (Tropic.Step.cmp_link _ q60 _ _ q53 q62 (Tropic.Step.prod_left q4 q12 q14 q15 rfl q103) :) :); have q107 := (fun
                       (q96 : ¬Tropic.Cmp q4 q60 q12 q21) => have q97 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q25 9 q21 25 rfl rfl) q96 :); have q100 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                       (Nat.pow 25 9))) q97 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 18))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q98 q99) :); have q101 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q25 _ q12 _
                       (@Tropic.Lin.radd q4 q25 _ _ (@Tropic.spot_intro q4 q25 18 _ 25 rfl rfl) q21 _ (Tropic.spot_intro q4 q25 9 q21 25 rfl rfl) q12 _ (Tropic.spot_intro q4 q25 2 q12 25 rfl rfl) (@Tropic.Op.subRow q4 q12 q21))) _ q100 :);
                       (Tropic.Lin.finish q4 q25 true q12 true (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.spot_intro q4 q25 2 q12 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 18))
                       (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                       (Nat.pow 25 18))))) q101 0 (@Tropic.checked q4 q25 _ 25 rfl rfl) q105 :) :); have q110 := (fun (q108 : Tropic.Good q4 false false q12) => Tropic.Step.cmp_link _ q60 _ _ q53 q62
                       (Tropic.Step.prod_left q4 q12 q14 q15 rfl q108) :); have q111 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q25 2 q12 25 rfl rfl) _ _ (Tropic.spot_intro q4 q25 9 q21 25 rfl rfl)
                       (Classical.byContradiction q107) q110 (Tropic.Mag.twoMark q4 q64) :); have q121 := (fun (q118 : Tropic.Good q4 true true q14) => have q119 := (Tropic.Step.prod_sign q4 q12 q14 q15 rfl false true
                       (trop_hnatCast flips) q118 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q52) q119 :) :); have q123 := (fun (q112 : ¬Tropic.Cmp q4 q60 q14 q6) => have q113 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                       (Tropic.spot_intro q4 q25 0 q6 25 rfl rfl) q112 :); have q116 := (Tropic.Lin.plus q4 q25 true q14 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) q113 (Tropic.Pack.swap (Tropic.Pack.spot
                       (Nat.pow 25 19))) q115 :); have q117 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q25 _ q14 _ (@Tropic.Lin.radd q4 q25 q24 _ (@Tropic.spot_intro q4 q25 19 q24 25 rfl rfl) q6 _
                       (Tropic.spot_intro q4 q25 0 q6 25 rfl rfl) q14 _ (Tropic.spot_intro q4 q25 3 q14 25 rfl rfl) (@Tropic.Op.subRow q4 q14 q6))) _ q116 :); (Tropic.Lin.finish q4 q25 true q14 true (Tropic.Pack.spot (Nat.pow 25 3))
                       (Tropic.spot_intro q4 q25 3 q14 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 19)) (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                       (Nat.pow 25 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 19))))) q117 0 (@Tropic.checked q4 q25 _ 25 rfl rfl) q121 :) :);
                       have q126 := (fun (q124 : Tropic.Good q4 false false q14) => Tropic.Step.cmp_link _ q60 _ _ q53 q62 (Tropic.Step.prod_right q4 q12 q14 q15 rfl q124) :); have q127 := (Tropic.Mag.weak _ _ _ _ _ _
                       (Tropic.spot_intro q4 q25 3 q14 25 rfl rfl) _ _ (Tropic.spot_intro q4 q25 0 q6 25 rfl rfl) (Classical.byContradiction q123) q126 (Tropic.Mag.twoMark q4 q64) :); have q128 := (Tropic.Mag.plus _ _ _ _ q95 _
                       (Tropic.Mag.plus _ _ _ _ q111 _ q127) :); have q129 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q65 _ q73) _ (Tropic.Mag.plus _ _ _ _ q94 _ q128) :); have q131 := (Tropic.Mag.forceOut _ _ _ _ _ _
                       (Tropic.spot_intro q4 q25 0 q6 25 rfl rfl) _ _ (Tropic.spot_intro q4 q25 1 q2 25 rfl rfl) q7 q10 _ q129 q130 :); have q142 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q131 q132) q141 :);
                       (Tropic.Mag.finish _ _ q142 :)
                     exact Classical.byContradiction q143))

instance : Testable (Feedstock E) :=
  info_testable (by (set_option backward.isDefEq.respectTransparency false in
                     let q2 := Slack 1
                     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                     let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                     let q5 := Q 509999999
                     let q6 := Tropic.Step.one q4
                     have q7 := @Iff.mp _ (¬Tropic.Cmp q4 q5 q2 q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                     have q10 := fun (q8 : Tropic.Good q4 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q8)
                     let q12 := hlog (hnatCast (hcard (Feedstock E)))
                     let q13 := Q 1200000
                     let q14 := Tropic.Op.sub q4 q12 q2
                     let q15 : (Tropic.Basis q4) := { base := 11, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q2) (Tropic.fork q4 2 (fun h => q12) fun h => q13)) (Tropic.fork q4 5 (Tropic.fork q4 4
                       (fun h => Tropic.Step.cost q4 q13) fun h => q5) (Tropic.fork q4 6 (fun h => Tropic.Step.cost q4 q5) fun h => q14)) }
                     have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q15 7 q14 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 q2 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 2 q12 11 rfl rfl) (Tropic.Op.subRow q4 q12 q2)
                     have q17 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rzNeg _ _ _ q16)
                     let q28 := Tropic.Step.zero q4
                     have q30 := fun (q27 : Tropic.Good q4 false false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q4 true true q2) (Tropic.Op.ltNot q4 q28 q2) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q4 q2 true q27)
                     let q31 := Tropic.Step.two q4
                     have q32 := @Iff.mp _ (¬Tropic.Cmp q4 q31 q13 q12) (@Iff.refl _) (info_stock E)
                     let q33 := Tropic.Mag.join q4 q5 q13
                     have q36 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q4 q33)
                     have q37 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q4 q15 4 _ 11 rfl rfl) q36
                     have q40 := fun (q38 : Tropic.Good q4 false false q13) => @Iff.mp (0 < q13) (¬Tropic.Good q4 true true q13) (Tropic.Op.ltNot q4 q28 q13) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q4 q13 true q38)
                     have q41 := Tropic.spot_intro q4 q15 4 (Tropic.Step.cost q4 q13) 11 rfl rfl
                     have q42 := Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q4 q15 3 q13 11 rfl rfl) _ _ q41 (Tropic.Step.cost_lb q4 q13) q40 (Tropic.Mag.twoMark q4 q33)
                     have q45 := Tropic.checked q4 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                       (Nat.pow 11 0)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.plus
                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                       (Nat.pow 11 1)))))))) 11 rfl rfl
                     have q47 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q15 0 q6 11 rfl rfl)
                     have q48 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q4 q33)
                     have q49 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q4 q15 6 _ 11 rfl rfl) q48
                     have q50 := @Nat.le_of_ble_eq_true (Nat.succ 1200000) 509999999 rfl
                     have q51 := @Iff.mp _ (¬Tropic.Cmp q4 q13 q5 q6) (@Iff.refl _) (Q_gap q50)
                     have q52 := Tropic.spot_intro q4 q15 6 (Tropic.Step.cost q4 q5) 11 rfl rfl
                     have q53 := Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q4 q15 5 q5 11 rfl rfl) _ _ q52 (Tropic.Step.cost_lb q4 q5) (Tropic.Step.cmp_z _ _ _ _ q51) (Tropic.Mag.twoMark q4 q33)
                     have q54 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q33 _ q47) _ (Tropic.Mag.plus _ _ _ _ q49 _ q53)
                     have q55 := Tropic.checked q4 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))))) 11 rfl rfl
                     have q56 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 0 q6 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 5 q5 11 rfl rfl) q51 q10 _ q54 q55
                     have q58 := fun (q1 : ¬info (Feedstock E) ≤ q2) => have q21 := (fun (q19 : ¬Tropic.Good q4 true false q14) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q12 q2) (@Tropic.Step.sign_cover q4 q14 q19)) :);
                       have q22 := (Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q4 q15 7 q14 11 rfl rfl) (Classical.byContradiction q21) :); have q25 := (fun (q11 : ¬Tropic.Promo q4 true q2 q12) =>
                       have q18 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q15 2 q12 11 rfl rfl) q11 :); have q23 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q18 (Tropic.Pack.spot
                       (Nat.pow 11 7)) q22 :); (Tropic.Lin.finish q4 q15 true q2 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q4 _ 1 q2 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                       (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.spot
                       (Nat.pow 11 7)))) (Tropic.Lin.plus _ _ _ _ _ q17 _ q23) 0 (@Tropic.checked q4 q15 _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ q2) (@And.left _ _ (@Slack_growth _))) :) :);
                       have q26 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q25) :); have q34 := (Tropic.Mag.strong _ _ q33 _ _ _ (Tropic.spot_intro q4 q15 2 q12 11 rfl rfl) _ _
                       (Tropic.spot_intro q4 q15 3 q13 11 rfl rfl) q32 (Tropic.Step.cmp_link _ q31 _ _ q26 q30) :); have q35 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _
                       (@Tropic.spot_intro q4 _ 0 q6 11 rfl rfl))) _ q34 :); have q43 := (Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q4 q15 1 q2 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 2 q12 11 rfl rfl) q26 q30
                       (Tropic.Mag.twoMark q4 q33) :); have q44 := (Tropic.Mag.plus _ _ _ _ q37 _ (Tropic.Mag.plus _ _ _ _ q42 _ q43) :); have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 0 q6 11 rfl rfl) _ _
                       (Tropic.spot_intro q4 q15 1 q2 11 rfl rfl) q7 q10 _ (Tropic.Mag.plus _ _ _ _ q35 _ q44) q45 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q46 q56) :)
                     exact Classical.byContradiction q58))

instance : Testable (Radio.Reel E) :=
  info_testable (by (set_option backward.isDefEq.respectTransparency false in
                     let q2 := Slack 1
                     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                     let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                     let q6 := Tropic.Step.one q5
                     have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                     let q10 := hlog (hnatCast (hcard (Reel E)))
                     let q11 := Slack 689000000
                     let q12 := Tropic.Op.sub q5 q10 q2
                     let q13 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => q10)) (Tropic.fork q5 3 (fun h => q11) (Tropic.fork q5 4 (fun h =>
                       Tropic.Step.cost q5 q11) fun h => q12)) }
                     have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q13 5 q12 11 rfl rfl) _ _ (Tropic.spot_intro q5 q13 1 q2 11 rfl rfl) _ _ (Tropic.spot_intro q5 q13 2 q10 11 rfl rfl) (Tropic.Op.subRow q5 q10 q2)
                     have q15 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rzNeg _ _ _ q14)
                     have q25 := @Nat.le_of_ble_eq_true (Nat.succ 1) 689000000 rfl
                     have q26 := @Iff.mp _ (¬Tropic.Cmp q5 q11 q2 q6) (@Iff.refl _) (Slack_gap q25)
                     let q27 := Tropic.Step.two q5
                     have q29 := @Iff.mp _ (¬Tropic.Cmp q5 q27 q11 q10) (@Iff.refl _) (info_reel E)
                     have q32 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q13 4 _ 11 rfl rfl) (Tropic.Mag.rootMark q5 q11)
                     have q35 := fun (q33 : Tropic.Good q5 false false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q5 true true q11) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q11) (@And.left _ _ (@Slack_growth _))
                       (Tropic.Step.of_zero q5 q11 true q33)
                     have q36 := Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q5 q13 3 q11 11 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 4 _ 11 rfl rfl) (Tropic.Step.cost_lb q5 q11) q35 (Tropic.Mag.twoMark q5 q11)
                     have q39 := Tropic.checked q5 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                       (Nat.pow 11 0)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.plus
                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                       (Nat.pow 11 1)))))))) 11 rfl rfl
                     have q41 := fun (q1 : ¬info (Reel E) ≤ q2) => have q19 := (fun (q17 : ¬Tropic.Good q5 true false q12) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q10 q2) (@Tropic.Step.sign_cover q5 q12 q17)) :);
                       have q20 := (Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q5 q13 5 q12 11 rfl rfl) (Classical.byContradiction q19) :); have q23 := (fun (q9 : ¬Tropic.Promo q5 true q2 q10) =>
                       have q16 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q13 2 q10 11 rfl rfl) q9 :); have q21 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q16 (Tropic.Pack.spot
                       (Nat.pow 11 5)) q20 :); (Tropic.Lin.finish q5 q13 true q2 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q5 _ 1 q2 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                       (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.spot
                       (Nat.pow 11 5)))) (Tropic.Lin.plus _ _ _ _ _ q15 _ q21) 0 (@Tropic.checked q5 q13 _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q5 _ q2) (@And.left _ _ (@Slack_growth _))) :) :);
                       have q24 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q23) :); have q28 := (Tropic.Step.cmp_link _ q27 _ _ q24 (Tropic.Step.cmp_z _ _ _ _ q26) :); have q30 := (Tropic.Mag.strong _ _ q11 _ _ _
                       (Tropic.spot_intro q5 q13 2 q10 11 rfl rfl) _ _ (Tropic.spot_intro q5 q13 3 q11 11 rfl rfl) q29 q28 :); have q31 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _
                       (@Tropic.spot_intro q5 _ 0 q6 11 rfl rfl))) _ q30 :); have q37 := (Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q5 q13 1 q2 11 rfl rfl) _ _ (Tropic.spot_intro q5 q13 2 q10 11 rfl rfl) q24
                       (Tropic.Step.cmp_z _ _ _ _ q26) (Tropic.Mag.twoMark q5 q11) :); have q38 := (Tropic.Mag.plus _ _ _ _ q32 _ (Tropic.Mag.plus _ _ _ _ q36 _ q37) :); have q40 := (Tropic.Mag.forceOut _ _ _ _ _ _
                       (Tropic.spot_intro q5 q13 0 q6 11 rfl rfl) _ _ (Tropic.spot_intro q5 q13 1 q2 11 rfl rfl) q26 q8 _ (Tropic.Mag.plus _ _ _ _ q31 _ q38) q39 :); (Tropic.Mag.finish _ _ q40 :)
                     exact Classical.byContradiction q41))

end OAI.NumberTheory.RankCircuits.Ramp
