-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Lens.Depth
public import OAI.NumberTheory.RankCircuits.Rectangle.Lens.Measure
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Course

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

namespace Boat
open Params
set_option linter.unusedSectionVars false
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime}

abbrev Hinge (s t : Slot) (p k) := z.Pairing s t p k

abbrev LensOnAir (s t : Slot) (p) := ∃ k, z.Hinge s t p k

lemma legal_LensOnAir : Legal z.LensOnAir := by
  have e : z.LensOnAir = fun s t p =>
      z.Live s ∧ z.Live t ∧ z.Has p ∧
      (Transfer.Prog.readProp ((_ : (_ : (_ : PUnit.{1}) × Stamp) × Nat.Primes) × Stamp) (fun ρ => ∃ k, 0 < k ∧ (delta% (delta% (delta% ρ.1).1).2).a = Nat.cast
         (delta% (delta% ρ.1).2).val ^ k * (delta% ρ.2).a ∧ (delta% (delta% (delta% ρ.1).1).2).b = Nat.cast (delta% (delta% ρ.1).2).val ^ k * (delta% ρ.2).b) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Stamp) × Nat.Primes) (fun ρ => Stamp)
        (fixed Stamp) (Transfer.Prog.push ((_ : PUnit.{1}) × Stamp) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => Stamp) (fixed Stamp) Transfer.Prog.empty t) p) s)) := by
    funext s t p
    simp only [LensOnAir, Hinge, Pairing, exists_and_left]
    apply propext; (suffices q0 : ∀ (x7 : Stamp), ∀ (capture : ℝ), ∀ (x9 : Stamp), ∀ (x10 : Finset Nat.Primes), ∀ (x11 : Nat.Primes), @Iff (@And (x7.b ≤ capture ∧ x7.a⁻¹ ≤ capture ∧ x7.t ≤ capture) (@And
                      (x9.b ≤ capture ∧ x9.a⁻¹ ≤ capture ∧ x9.t ≤ capture) (@And (x11 ∈ x10) (@Exists ℕ (fun (x : ℕ) => @And (@LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) x)
                      (x9.a = Nat.cast x11.val ^ x * x7.a ∧ x9.b = Nat.cast x11.val ^ x * x7.b))))))
                      ((x7.b ≤ capture ∧ x7.a⁻¹ ≤ capture ∧ x7.t ≤ capture) ∧ (x9.b ≤ capture ∧ x9.a⁻¹ ≤ capture ∧ x9.t ≤ capture) ∧ x11 ∈ x10 ∧ ∃ k, 0 < k ∧ x9.a = Nat.cast x11.val ^ k * x7.a ∧ x9.b = Nat.cast x11.val ^ k * x7.b) from (by
                       set_option backward.isDefEq.respectTransparency false in
                       rename_i qi1 _
                       let q6 := fixed ℝ
                       let q7 := z.toParams
                       let q8 := slotCap q7
                       have q66 := @hnatCast._proof_1 ℝ Real.instNatCast (HPrime.nat p)
                       have q103 := fun (q1 : ShelfModel.Stage) => have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ hPrimes _ (fun i => Nat.Primes) (@Transfer.Prog.models_empty q1)
                         (@Transfer.tr_std q1 Type Nat.Primes) :); have q101 := (fun (q2 : ShelfModel.Sample → Stamp) (q3 : Rep q1 s q2) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ q2
                         (@Transfer.Prog.models_empty q1) q3 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 s) _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ (Slot.I s) _ (fun i =>
                         (q2 i).toBand) (@Transfer.Prog.models_empty q1) q16 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.b._proof_1 (Slot.I s)) _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (Slot.b s) _
                         (fun i => (q2 i).b) (@Transfer.Prog.models_empty q1) q18 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.a._proof_1 (Slot.I s)) _ q17 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (Slot.a s) _
                         (fun i => (q2 i).a) (@Transfer.Prog.models_empty q1) q22 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@instInvHy._proof_1 ℝ Real.instInv (Slot.a s)) _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ =>
                         ℝ) q6 _ ((Slot.a s)⁻¹) _ (fun i => (q2 i).a⁻¹) (@Transfer.Prog.models_empty q1) q24 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.t._proof_1 s) _ q15 :); have q29 := (Transfer.Prog.models_push _ (fun ρ =>
                         ℝ) q6 _ (Slot.t s) _ (fun i => (q2 i).t) (@Transfer.Prog.models_empty q1) q28 :); have q99 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 q8 q4) => have q20 := (Transfer.Prog.models_push _ (fun ρ =>
                         ℝ) q6 _ q8 _ q4 q19 q5 :); have q21 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q20 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q8 _ q4 q25 q5 :);
                         have q27 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q26 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q8 _ q4 q29 q5 :); have q31 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                         ρ.1.2 ≤ ρ.2) _ _ q30 :); have q32 := (Transfer.tr_and _ _ _ _ q21 (Transfer.tr_and _ _ _ _ q27 q31) :); have q97 := (fun (q9 : ShelfModel.Sample → Stamp) (q10 : Rep q1 t q9) =>
                         have q33 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ t _ q9 (@Transfer.Prog.models_empty q1) q10 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 t) _ q33 :);
                         have q35 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ (Slot.I t) _ (fun i => (q9 i).toBand) (@Transfer.Prog.models_empty q1) q34 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.b._proof_1
                         (Slot.I t)) _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (Slot.b t) _ (fun i => (q9 i).b) (@Transfer.Prog.models_empty q1) q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ =>
                         ℝ) q6 _ q8 _ q4 q37 q5 :); have q39 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q38 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.a._proof_1 (Slot.I t)) _ q35 :);
                         have q41 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (Slot.a t) _ (fun i => (q9 i).a) (@Transfer.Prog.models_empty q1) q40 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (@instInvHy._proof_1 ℝ Real.instInv
                         (Slot.a t)) _ q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ ((Slot.a t)⁻¹) _ (fun i => (q9 i).a⁻¹) (@Transfer.Prog.models_empty q1) q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ =>
                         ℝ) q6 _ q8 _ q4 q43 q5 :); have q45 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q44 :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.t._proof_1 t) _ q33 :);
                         have q47 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (Slot.t t) _ (fun i => (q9 i).t) (@Transfer.Prog.models_empty q1) q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q8 _ q4 q47 q5 :);
                         have q49 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q48 :); have q50 := (Transfer.tr_and _ _ _ _ q39 (Transfer.tr_and _ _ _ _ q45 q49) :); have q95 := (fun
                         (q11 : ShelfModel.Sample → Finset Nat.Primes) (q12 : Rep q1 q7.primes q11) => have q52 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset hPrimes) _ q7.primes _ q11 q51 q12 :); have q93 := (fun
                         (q13 : ShelfModel.Sample → Nat.Primes) (q14 : Rep q1 p q13) => have q53 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) hPrimes _ p _ q13 q52 q14 :); have q54 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                         ρ.2 ∈ ρ.1.2) _ _ q53 :); have q81 := (fun (q55 : Obj.El (fixed ℕ)) (q56 : Reidx q1) (q57 : ShelfModel.Sample → ℕ) (q58 : Rep q56.stage q55 q57) => have q59 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                         (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q56.stage) (@Transfer.tr_std q56.stage ℕ 0) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q55 _ q57 q59 q58 :);
                         have q61 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ (Slot.I t) _ (fun i => (q9 (q56.run i)).toBand)
                         (@Transfer.Prog.models_empty q56.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (Slot.I._proof_1 t) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ t _ _ (@Transfer.Prog.models_empty q56.stage)
                         (@Rep.reidx q1 _ _ t q9 q10 q56))) :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.a._proof_1 (Slot.I t)) _ q62 :); have q64 := (@instMulHy._proof_1 ℝ Real.instMul (HPrime.num p ^ q55 :) (Slot.a s) :);
                         have q65 := (@instPowHy._proof_1 ℝ ℕ NPow.toPow (HPrime.num p) q55 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q13 (q56.run i)) (@Transfer.Prog.models_empty q56.stage)
                         (Rep.reidx q14 q56) :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (HPrime.nat._proof_1 p) _ q67 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HPrime.nat p) _ (fun i => (q13
                         (q56.run i)).val) (@Transfer.Prog.models_empty q56.stage) q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (HPrime.num p) _ (fun i => Nat.cast (q13 (q56.run i)).val)
                         (@Transfer.Prog.models_empty q56.stage) (Transfer.Prog.rep_read _ _ _ _ _ q66 _ q69) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q55 _ q57 q70 q58 :);
                         have q72 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (HPrime.num p ^ q55 :) _ ((fun i => Nat.cast (q13 (q56.run i)).val ^ q57 i : (ShelfModel.Sample → ℝ)) :) (@Transfer.Prog.models_empty q56.stage)
                         (Transfer.Prog.rep_read _ _ _ _ _ q65 _ q71) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ (Slot.I s) _ (fun i => (q2 (q56.run i)).toBand) (@Transfer.Prog.models_empty q56.stage)
                         (@Transfer.Prog.rep_read _ _ _ _ _ _ (Slot.I._proof_1 s) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty q56.stage) (@Rep.reidx q1 _ _ s q2 q3 q56))) :);
                         have q74 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.a._proof_1 (Slot.I s)) _ q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (Slot.a s) _ (fun i => (q2 (q56.run i)).a) q72 q74 :);
                         have q76 := (Transfer.tr_eq _ _ (Slot.a t) _ _ _ q63 (Transfer.Prog.rep_read _ _ _ _ _ q64 _ q75) :); have q77 := (@instMulHy._proof_1 ℝ Real.instMul (HPrime.num p ^ q55 :) (Slot.b s) :);
                         have q78 := (Transfer.Prog.rep_read _ _ _ _ _ q77 _ (@Transfer.Prog.models_push _ _ _ q6 _ _ _ _ q72 (@Transfer.Prog.rep_read _ _ _ _ _ q6 (HB.b._proof_1 (Slot.I s)) _ q73)) :); have q79 := (Transfer.tr_eq _ _
                         (Slot.b t) _ _ _ (@Transfer.Prog.rep_read _ _ _ _ _ q6 (HB.b._proof_1 (Slot.I t)) _ q62) q78 :); (Transfer.tr_and _ _ _ _ q61 (Transfer.tr_and _ _ _ _ q76 q79) :) :); have q82 := (Transfer.tr_ex _ _ ((fun x =>
                         0 < x ∧ Slot.a t = HPrime.num p ^ x * Slot.a s ∧ Slot.b t = HPrime.num p ^ x * Slot.b s : (Obj.El (fixed ℕ) → Prop)) :) (fun i x => 0 < x ∧ (q9 i).a = Nat.cast (q13 i).val ^ x * (q2 i).a ∧ (q9 i).b = Nat.cast
                         (q13 i).val ^ x * (q2 i).b :) (@Transfer.tr_std q1 Type ℕ) q81 :); have q83 := (Transfer.tr_and (Live q7 t) _ _ _ q50 (Transfer.tr_and _ _ _ _ q54 q82) :); have q84 := (Transfer.Prog.models_push _ (fun ρ =>
                         Nat.Primes) hPrimes _ p _ q13 q33 q14 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ q2 q84 q3 :); have q86 := (Transfer.Prog.tr_readProp _ ((fun ρ =>
                         ∃ k, 0 < k ∧ ρ.1.1.2.a = Nat.cast ρ.1.2.val ^ k * ρ.2.a ∧ ρ.1.1.2.b = Nat.cast ρ.1.2.val ^ k * ρ.2.b : ((_ : (_ : (_ : PUnit.{1}) × Stamp) × Nat.Primes) × Stamp → Prop)) :) _ _ q85 :); have q87 := (Transfer.tr_and
                         (Live q7 t) _ _ _ q50 (Transfer.tr_and _ _ _ _ q54 q86) :); have q88 := (Transfer.tr_iff _ _ _ _ (Transfer.tr_and (Live q7 s) _ _ _ q32 q83) (Transfer.tr_and (Live q7 s) _ _ _ q32 q87) :); have q91 := (fun
                         (q89 : ShelfModel.Sample) => q0 (q2 q89) (q4 q89) (q9 q89) (q11 q89) (q13 q89) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q88 q91) :) :); (Transfer.dischargeFixed _ _ _ _ _
                         (@Transfer.tr_std q1 Type Nat.Primes) q93 :) :); (Transfer.dischargeFixed _ _ (HFinset hPrimes) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _
                         (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type _))) q95 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stamp) q97 :) :); (Transfer.dischargeFixed _ _ _ _ _
                         (@Transfer.tr_std q1 Type ℝ) q99 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stamp) q101 :)
                       exact Transfer.doneClose _ _ q103); clear s t p; intro s capture t capture p); rfl
  rw [e]
  exact fun I =>
          plot_fun fun J r x a =>
            plot_fun fun J_1 r x_1 a =>
              plot_fun fun J_2 r_1 x_2 a =>
                Plot.app
                  (Plot.app (legal_and J_2)
                    (Plot.app
                      (Plot.app (legal_and J_2)
                        (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ρ.1.2 ≤ ρ.2)
                          (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
                            (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ)
                              (legal_auto Transfer.Prog.empty J_2)
                              (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Band) (fun ρ => ℝ)
                                (fun ρ => ρ.2.b)
                                (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band)
                                  (legal_auto Transfer.Prog.empty J_2)
                                  (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => Band)
                                    (fun ρ => ρ.2.toBand)
                                    (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp)
                                      (legal_auto Transfer.Prog.empty J_2)
                                      (Plot.app (Plot.asLegal ‹NSA.Plot x› J_2)
                                        (Plot.app (legal_ieval_const r J_2)
                                          (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))))))
                            (legal_auto (slotCap z.toParams) J_2))))
                      (Plot.app
                        (Plot.app (legal_and J_2)
                          (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ)
                            (fun ρ => ρ.1.2 ≤ ρ.2)
                            (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
                              (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ)
                                (legal_auto Transfer.Prog.empty J_2)
                                (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.2⁻¹)
                                  (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ)
                                    (legal_auto Transfer.Prog.empty J_2)
                                    (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Band) (fun ρ => ℝ)
                                      (fun ρ => ρ.2.a)
                                      (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band)
                                        (legal_auto Transfer.Prog.empty J_2)
                                        (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => Band)
                                          (fun ρ => ρ.2.toBand)
                                          (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp)
                                            (legal_auto Transfer.Prog.empty J_2)
                                            (Plot.app (Plot.asLegal ‹NSA.Plot x› J_2)
                                              (Plot.app (legal_ieval_const r J_2)
                                                (Plot.app (legal_ieval_const r_1 J_2)
                                                  (plot_id J_2)))))))))))
                              (legal_auto (slotCap z.toParams) J_2))))
                        (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ρ.1.2 ≤ ρ.2)
                          (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
                            (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ)
                              (legal_auto Transfer.Prog.empty J_2)
                              (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => ℝ)
                                (fun ρ => ρ.2.t)
                                (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp)
                                  (legal_auto Transfer.Prog.empty J_2)
                                  (Plot.app (Plot.asLegal ‹NSA.Plot x› J_2)
                                    (Plot.app (legal_ieval_const r J_2)
                                      (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))))
                            (legal_auto (slotCap z.toParams) J_2))))))
                  (Plot.app
                    (Plot.app (legal_and J_2)
                      (Plot.app
                        (Plot.app (legal_and J_2)
                          (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ)
                            (fun ρ => ρ.1.2 ≤ ρ.2)
                            (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
                              (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ)
                                (legal_auto Transfer.Prog.empty J_2)
                                (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Band) (fun ρ => ℝ)
                                  (fun ρ => ρ.2.b)
                                  (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band)
                                    (legal_auto Transfer.Prog.empty J_2)
                                    (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => Band)
                                      (fun ρ => ρ.2.toBand)
                                      (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp)
                                        (legal_auto Transfer.Prog.empty J_2)
                                        (Plot.app (Plot.asLegal ‹NSA.Plot x_1› J_2)
                                          (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))))))
                              (legal_auto (slotCap z.toParams) J_2))))
                        (Plot.app
                          (Plot.app (legal_and J_2)
                            (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ)
                              (fun ρ => ρ.1.2 ≤ ρ.2)
                              (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
                                (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ)
                                  (legal_auto Transfer.Prog.empty J_2)
                                  (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
                                    (fun ρ => ρ.2⁻¹)
                                    (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ)
                                      (legal_auto Transfer.Prog.empty J_2)
                                      (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Band) (fun ρ => ℝ)
                                        (fun ρ => ρ.2.a)
                                        (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band)
                                          (legal_auto Transfer.Prog.empty J_2)
                                          (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => Band)
                                            (fun ρ => ρ.2.toBand)
                                            (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp)
                                              (legal_auto Transfer.Prog.empty J_2)
                                              (Plot.app (Plot.asLegal ‹NSA.Plot x_1› J_2)
                                                (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))))))))
                                (legal_auto (slotCap z.toParams) J_2))))
                          (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ)
                            (fun ρ => ρ.1.2 ≤ ρ.2)
                            (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
                              (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ)
                                (legal_auto Transfer.Prog.empty J_2)
                                (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => ℝ)
                                  (fun ρ => ρ.2.t)
                                  (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp)
                                    (legal_auto Transfer.Prog.empty J_2)
                                    (Plot.app (Plot.asLegal ‹NSA.Plot x_1› J_2)
                                      (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))))
                              (legal_auto (slotCap z.toParams) J_2))))))
                    (Plot.app
                      (Plot.app (legal_and J_2)
                        (Transfer.Prog.plot_readProp
                          ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) × ρ.1.2) (fun ρ => ρ.2 ∈ ρ.1.2)
                          (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2)
                            (fun ρ => ρ.1.2)
                            (legal_auto
                              (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2)
                                (HFinset hPrimes)
                                (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type)
                                  Transfer.Prog.empty hPrimes)
                                z.primes)
                              J_2)
                            ‹NSA.Plot x_2›)))
                      (Transfer.Prog.plot_readProp
                        ((_ : (_ : (_ : PUnit.{1}) × Stamp) × Nat.Primes) × Stamp)
                        (fun ρ =>
                          ∃ k, 0 < k ∧ ρ.1.1.2.a = ↑↑ρ.1.2 ^ k * ρ.2.a ∧ ρ.1.1.2.b = ↑↑ρ.1.2 ^ k * ρ.2.b)
                        (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Stamp) × Nat.Primes)
                          (fun ρ => Stamp)
                          (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Stamp) (fun ρ => Nat.Primes)
                            (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp)
                              (legal_auto Transfer.Prog.empty J_2)
                              (Plot.app (Plot.asLegal ‹NSA.Plot x_1› J_2)
                                (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))
                            ‹NSA.Plot x_2›)
                          (Plot.app (Plot.asLegal ‹NSA.Plot x› J_2)
                            (Plot.app (legal_ieval_const r J_2)
                              (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))))))

abbrev rimLens (s t : Slot) : z.soil p :=
  z.stroke 2 ◃ z.joint s t

abbrev ovalLens (s t : Slot) : z.soil p :=
  z.stroke 2 ◃ z.freejoint s t

lemma rim_swap (s t) : z.rimLens (p := p) s t = z.rimLens t s := by
  rw [rimLens,z.joint_swap]

lemma oval_swap (s t) : z.ovalLens (p := p) s t = z.ovalLens t s := by
  rw [ovalLens,z.freejoint_swap]

open HX

/-- Lens by joint discrepancy: interval between `joint` and
`freejoint` after common stroke. -/
def glass (s t : Slot) (p : HPrime) : z.Stage :=
  z.theater (z.rimLens (p := p) s t) (z.ovalLens s t)

theorem legal_glass : Legal z.glass := by unfold glass; (set_option backward.isDefEq.respectTransparency false in
                                                                  rename_i qi1 qi2
                                                                  let q6 := internalSpace Dyn
                                                                  let q16 := z.toParams
                                                                  let q17 := q16.toSettings
                                                                  let q18 := q17.L
                                                                  let q21 := fun (ρ : PUnit.{1}) => StationField
                                                                  let q28 := fun (ρ : (_ : (_ : (_ : Sigma q21) × Nat.Primes) × ℕ) × ℝ) => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2
                                                                  let q44 := fun (ρ : (_ : (_ : Sigma q28) × Type) × Type) => Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2
                                                                  let q75 := (Chassis.H z.toChassis).zoneSpace
                                                                  let q76 := Space.prod q75 q75
                                                                  let q79 := Space.hom q6 q76
                                                                  exact fun (q1 : Probe) => have q81 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Slot) (q5 : NSA.Plot q4) => have q78 := (fun
                                                                    (q7 : Probe) (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : NSA.Obj.El q7.obj → Slot) (q10 : NSA.Plot q9) => have q74 := (fun (q11 : Probe) (q12 : NSA.Obj.El
                                                                    (Arr q11.obj q7.obj)) (q13 : NSA.Obj.El q11.obj → HPrime) (q14 : NSA.Plot q13) => have q20 := (fun (q15 : NSA.Obj.El q11.obj) => @Rod.send._proof_1 qi1 q16
                                                                    (q13 q15) q18 q18 (Wind.pen (stroke q16 2)) (joint q16 (q4 (ieval q8 (ieval q12 q15))) (q9 (ieval q12 q15))) :); have q22 := (@legal_auto _ _ _ (instAllLegalEl (fixed
                                                                    (Option (Sigma q21)))) (Transfer.Prog.push PUnit.{1} q21 (fixed StationField) Transfer.Prog.empty q16.k) q11 :); have q23 := (Transfer.Prog.plot_push _ (fun ρ =>
                                                                    Nat.Primes) q22 q14 :); have q24 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℕ)) q17.n q11 :); have q25 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℝ)) q17.bar q11 :);
                                                                    have q26 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) (Transfer.Prog.plot_push _ (fun ρ => ℕ) q23 q24) q25 :); have q27 := (@legal_auto _ _ _ (@instAllLegalEl _)
                                                                    (maps q16) q11 :); have q29 := (@legal_auto _ _ _ (instAllLegalEl (GermKit.U.standard Type)) q18 q11 :); have q30 := (Transfer.Prog.plot_push _ (fun ρ => Type)
                                                                    (Transfer.Prog.plot_push _ q28 q26 q27) q29 :); have q31 := (Transfer.Prog.plot_push _ (fun ρ => Type) q30 q29 :); have q34 := (fun (q32 : NSA.Obj.El q11.obj) =>
                                                                    @Wind.pen._proof_1 qi1 q16 (q13 q32) (stroke q16 2) :); have q36 := (fun (q35 : NSA.Obj.El q11.obj) => @gust._proof_1 qi1 q16 (q13 q35) (rhythm q16 2) :); have q38 := (fun
                                                                    (q37 : NSA.Obj.El q11.obj) => @rhythm._proof_1 qi1 q16 (q13 q37) 2 :); have q39 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℕ)) 2 q11 :);
                                                                    have q40 := (Transfer.Prog.plot_push _ (fun ρ => ℕ) (Transfer.Prog.plot_push _ q28 q26 q27) q39 :); have q41 := (@Transfer.Prog.plot_push _ _ (fun ρ => Atlas.Chip
                                                                    (ρ.2 ρ.1.1.1.2) → ℕ) _ _ (fun i => rhythm q16 2) (Transfer.Prog.plot_push _ q28 q26 q27) (@Transfer.Prog.plot_read _ _ _ _ _ _ q38 q40) :);
                                                                    have q42 := (Transfer.Prog.plot_push _ (fun ρ => Type) (Transfer.Prog.plot_push _ q28 q26 q27) q29 :); have q43 := (@Transfer.Prog.plot_push _ _ (fun ρ => Atlas.Wind
                                                                    (ρ.1.2 ρ.1.1.1.1.2)) _ _ (fun i => stroke q16 2) q42 (@Transfer.Prog.plot_read _ _ _ _ _ _ q36 q41) :); have q45 := (@Transfer.Prog.plot_push _ _ q44 _ _ (fun i => Wind.pen
                                                                    (stroke q16 2)) q31 (@Transfer.Prog.plot_read _ _ _ _ _ _ q34 q43) :); have q48 := (fun (q46 : NSA.Obj.El q11.obj) => @joint._proof_1 qi1 q16 (q13 q46) (q4 (ieval q8
                                                                    (ieval q12 q46))) (q9 (ieval q12 q46)) :); have q49 := (Plot.app (@legal_ieval_const q11.obj q7.obj q12 q11) (plot_id q11) :); have q50 := (Plot.app
                                                                    (@legal_ieval_const q7.obj q2.obj q8 q11) q49 :); have q51 := (Transfer.Prog.plot_push _ (fun ρ => Stamp) q42 (Plot.app (Plot.asLegal q5 q11) q50) :);
                                                                    have q52 := (Transfer.Prog.plot_push _ (fun ρ => Stamp) q51 (Plot.app (Plot.asLegal q10 q11) q49) :); have q53 := (@Transfer.Prog.plot_push _ _ (fun ρ => Atlas.Land
                                                                    (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.1.2) _ _ (fun i => joint q16 (q4 (ieval q8 (ieval q12 i))) (q9 (ieval q12 i))) q45 (@Transfer.Prog.plot_read _ _ _ _ _ _ q48 q52) :);
                                                                    have q54 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_theater qi1 _ qi2 q11) q14) (fun i => rimLens z (q4 (ieval q8 (ieval q12 i))) (q9 (ieval q12 i)))
                                                                    (@Transfer.Prog.plot_read _ _ _ _ _ _ q20 q53) :); have q57 := (fun (q55 : NSA.Obj.El q11.obj) => @Rod.send._proof_1 qi1 q16 (q13 q55) q18 q18 (Wind.pen (stroke q16 2))
                                                                    (freejoint q16 (q4 (ieval q8 (ieval q12 q55))) (q9 (ieval q12 q55))) :); have q60 := (fun (q58 : NSA.Obj.El q11.obj) => @instMinLand._proof_1 qi1 q16 (q13 q58) q18
                                                                    (plain q16 (q4 (ieval q8 (ieval q12 q58)))) (plain q16 (q9 (ieval q12 q58))) :); have q63 := (fun (q61 : NSA.Obj.El q11.obj) => @berth._proof_1 qi1 q16 (q13 q61) (q4
                                                                    (ieval q8 (ieval q12 q61))) Mode.canon :); have q64 := (@legal_auto _ _ _ (instAllLegalEl (fixed Gauge)) Mode.canon q11 :); have q65 := (Transfer.Prog.plot_push _ (fun ρ =>
                                                                    Gauge) q51 q64 :); have q66 := (@Transfer.Prog.plot_push _ _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ (fun i => plain q16 (q4 (ieval q8 (ieval q12 i)))) q30
                                                                    (@Transfer.Prog.plot_read _ _ _ _ _ _ q63 q65) :); have q69 := (fun (q67 : NSA.Obj.El q11.obj) => @berth._proof_1 qi1 q16 (q13 q67) (q9 (ieval q12 q67)) Mode.canon :);
                                                                    have q70 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q69 (@Transfer.Prog.plot_push q11 _ _ _ _ _ (@Transfer.Prog.plot_push q11 _ _ _ _ _ q42 (Plot.app
                                                                    (Plot.asLegal q10 q11) q49)) q64) :); have q71 := (@Transfer.Prog.plot_push _ _ (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) _ _ (fun i => plain q16 (q9
                                                                    (ieval q12 i))) q66 q70 :); have q72 := (Transfer.Prog.plot_push _ (fun ρ => Atlas.Land (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.1.2) q45
                                                                    (@Transfer.Prog.plot_read _ _ _ _ _ _ q60 q71) :); (@Plot.app _ _ _ _ _ _ _ _ q54 (fun i => ovalLens z (q4 (ieval q8 (ieval q12 i))) (q9 (ieval q12 i)))
                                                                    (@Transfer.Prog.plot_read _ _ _ _ _ _ q57 q72) :) :); (@plot_fun q7 (fun i => HPrime) (fun i x => Stage z) q6 q76 (fun i => instLawElInternalSpaceDyn hPrimes) (fun i x =>
                                                                    Stage.instLawProdZoneSpaceH) (fun (i : NSA.Obj.El q7.obj) (p : HPrime) => theater z (p := p) (rimLens z (q4 (ieval q8 i)) (q9 i)) (ovalLens z (q4 (ieval q8 i))
                                                                    (q9 i))) q74 :) :); (@plot_fun q2 (fun i => Slot) (fun i x => HPrime → Stage z) q6 q79 (fun i => instLawElInternalSpaceDyn (fixed Stamp)) (fun i x => instLawForallHom) (fun
                                                                    (i : NSA.Obj.El q2.obj) (t : Slot) (p : HPrime) => theater z (p := p) (rimLens z (q4 i) t) (ovalLens z (q4 i) t)) q78 :) :);
                                                                    (@plot_fun q1 (fun i => Slot) (fun i x => Slot → HPrime → Stage z) q6 (Space.hom q6 q79) (fun i => instLawElInternalSpaceDyn (fixed Stamp)) (fun i x => instLawForallHom)
                                                                       (fun (i : NSA.Obj.El q1.obj) (s t : Slot) (p : HPrime) => theater z (p := p) (rimLens z s t) (ovalLens z s t)) q81 :))
variable {z} {s t : Slot} {k : ℕˢ}

lemma Hinge.air (h : z.Hinge s t p k) : z.LensOnAir s t p := ⟨_,h⟩

lemma LensOnAir.glass (h : z.LensOnAir s t p) :
    Model (z.glass s t p) (z.rimLens (p := p) s t) (z.ovalLens s t) := by
  obtain ⟨_,h⟩ := h
  exact z.theater_model h.has (h.joint_sea (by norm_num))
    ((z.stroke 2).mono (z.joint_le ..)) h.stroke_roof

lemma LensOnAir.glass' (h : z.LensOnAir s t p) :
    Model (z.glass s t p) (z.rimLens (p := p) t s) (z.ovalLens t s) := by
  rw [rim_swap,oval_swap]
  exact h.glass

lemma Hinge.glass_dim (h : z.Hinge s t p k) :
    (z.glass s t p).dim = z.unit * z.G.res (s.t * t.nu * p.log) := by
  have l := h.air.glass.size
  rw [rimLens,ovalLens,Wind.vol] at l
  have := l.trans h.vol_joint
  rw [mul_comm,← div_eq_iff z.unit_pos.ne']
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 _
   let q2 := z.toSettings
   let q3 := q2.G
   let q4 := Stage.dim (glass z s t p)
   let q5 := Chassis.unit z.toChassis
   let q6 := q4 / q5
   let q7 := Slot.t s * Slot.nu t * HPrime.log p
   let q8 := Scale.res q3 q7
   have q10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q11 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q10 }
   let q12 := Tropic.Step.two q11
   let q13 := Scale.R.val (q4 / q5) - q7
   let q14 := Tropic.Step.one q11
   let q15 := Scale.R.val q4 / Scale.R.val q5
   let q16 := Scale.R.val q8
   let q17 := q7 - q16
   let q18 := Tropic.Op.sub q11 q15 q16
   let q19 : (Tropic.Basis q11) := { base := 13, env := Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q13) (Tropic.fork q11 1 (fun h => q14) fun h => q7)) (Tropic.fork q11 4 (Tropic.fork q11 3 (fun h => q15) fun h => q17)
     (Tropic.fork q11 5 (fun h => q18) fun h => q16)) }
   have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q19 0 q13 13 rfl rfl) _ _ (Tropic.spot_intro q11 q19 2 q7 13 rfl rfl) _ _ (Tropic.spot_intro q11 q19 3 q15 13 rfl rfl) (Tropic.Op.subRow q11 q15 q7)
   have q21 := Tropic.Lin.ofZero _ _ false q7 _ (Tropic.Lin.rzNeg _ _ _ q20)
   let q24 := Scale.v q3
   have q27 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q19 5 q18 13 rfl rfl) _ _ (Tropic.spot_intro q11 q19 6 q16 13 rfl rfl) _ _ (Tropic.spot_intro q11 q19 3 q15 13 rfl rfl) (Tropic.Op.subRow q11 q15 q16)
   have q28 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q20) _ (@Tropic.Lin.rzNeg q11 q19 _ (@Tropic.Lin.radd q11 q19 q17 _ (Tropic.spot_intro q11 q19 4 q17 13 rfl rfl) q16 _ (Tropic.spot_intro q11 q19 6 q16 13 rfl rfl) q7 _
     (Tropic.spot_intro q11 q19 2 q7 13 rfl rfl) (@Tropic.Op.subRow q11 q7 q16)))
   have q29 := Tropic.Lin.ofZero _ _ false q18 _ (Tropic.Lin.rzPlus _ _ _ q27 _ q28)
   let q36 := Scale.R.val q6
   have q41 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
   let q42 := q2.bar
   have q43 := @Iff.mp _ (¬Tropic.Cmp q11 (Scale.v q2.u) q42 q14) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
   have q44 := Tropic.Step.cmp_link q11 (Scale.v q2.r) q42 q14 (And.left q41) (Tropic.Step.cmp_z _ _ _ _ q43)
   have q70 := @Iff.mp _ (¬Tropic.Cmp q11 q24 q14 q13) (@Iff.refl _) this
   have q73 := Tropic.checked q11 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))) 13 rfl rfl
   have q75 := fun (q1 : ¬q6 = q8) => have q33 := (fun (q31 : Tropic.Good q11 false false q18) => q1 (@Iff.mpr _ _ (@RTrop.eq q3 q6 q8) (@Iff.mpr _ _ (@Tropic.Op.eqSub q11 q15 q16) q31)) :); have q37 := (fun (q35 : q36 = q16) => q1
     (@Iff.mpr _ _ (@RTrop.eq q3 q6 q8) q35) :); have q38 := (Tropic.Op.impApp _ _ (@Scale.R.gap q3 q6 q8) (Iff.mpr (@Iff.refl _) q37) :); have q40 := (fun (q34 : ¬Tropic.Cmp q11 q24 q14 q18) => @Iff.mp _ (¬¬Grow q24 1 (q36 - q16))
     (@Iff.refl _) q38 (@Iff.mpr _ _ (@Iff.refl _) q34) :); have q45 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q19 1 q14 13 rfl rfl) _ _ (Tropic.spot_intro q11 q19 5 q18 13 rfl rfl) (Classical.byContradiction q40) q44
     (Tropic.Mag.rootMark q11 q24) :); have q48 := (fun (q30 : Tropic.Cmp q11 q12 q18 q13) => have q46 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q19 5 q18 13 rfl rfl) _ _ (Tropic.spot_intro q11 q19 0 q13 13 rfl rfl) q30 q33
     (Tropic.Mag.twoMark q11 q24) :); have q47 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q19 0 q13 13 rfl rfl) _ _ (Tropic.spot_intro q11 q19 1 q14 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) this)
     (Tropic.Step.cmp_link _ _ _ _ q30 q33) _ (Tropic.Mag.plus _ _ _ _ q45 _ q46) (@Tropic.checked q11 q19 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q47 :) :); have q49 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q11 q19 0 q13 13 rfl rfl) q48 :); have q53 := (fun (q26 : ¬Tropic.Cmp q11 q12 q18 q17) => have q50 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q11 q19 4 q17 13 rfl rfl) q26 :);
     have q51 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 0)) q49 (Tropic.Pack.spot (Nat.pow 13 4)) q50 :); (Tropic.Lin.finish q11 q19 false q18 false (Tropic.Pack.spot (Nat.pow 13 5))
     (Tropic.spot_intro q11 q19 5 q18 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot
     (Nat.pow 13 4)))) (Tropic.Lin.plus _ _ _ _ _ q29 _ q51) 0 (@Tropic.checked q11 q19 _ 13 rfl rfl) q33 :) :); have q54 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q53) q33 :); have q56 := (fun
     (q25 : ¬Tropic.Cmp q11 q24 q14 q17) => have q55 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q19 4 q17 13 rfl rfl) _ _ (Tropic.spot_intro q11 q19 1 q14 13 rfl rfl) q25 q54 _ (@Tropic.Mag.plus q11 q19 q24 _ q45 _
     (@Tropic.Mag.weak q11 q19 q24 q12 q18 _ (Tropic.spot_intro q11 q19 5 q18 13 rfl rfl) q17 _ (Tropic.spot_intro q11 q19 4 q17 13 rfl rfl) (Classical.byContradiction q53) q33 (Tropic.Mag.twoMark q11 q24)))
     (@Tropic.checked q11 q19 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q55 :) :); have q58 := (fun (q23 : Tropic.Cmp q11 q24 q7 q14) => @Iff.mp _ (¬Tropic.Cmp q11 q24 q14 q17) (@Iff.refl _) (@Tropic.Op.impApp _ _
     (@Scale.res_approx q3 q7) q23) (Classical.byContradiction q56) :); have q63 := (fun (q22 : Tropic.Cmp q11 q12 q7 q15) => have q59 := (Tropic.Step.cmp_link _ _ _ _ q22 (Tropic.Step.cmp_z _ _ _ _ q58) :);
     have q60 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q19 3 q15 13 rfl rfl) _ _ (Tropic.spot_intro q11 q19 1 q14 13 rfl rfl) (@Scale.R.mod q3 (q4 / q5)) q59 (Tropic.Mag.rootMark q11 q24) :);
     have q61 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q19 2 q7 13 rfl rfl) _ _ (Tropic.spot_intro q11 q19 3 q15 13 rfl rfl) q22 (Tropic.Step.cmp_z _ _ _ _ q58) (Tropic.Mag.twoMark q11 q24) :);
     have q62 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q19 1 q14 13 rfl rfl) _ _ (Tropic.spot_intro q11 q19 2 q7 13 rfl rfl) q58 q44 _ (Tropic.Mag.plus _ _ _ _ q60 _ q61) (@Tropic.checked q11 q19 _ 13 rfl rfl) :);
     (Tropic.Mag.finish _ _ q62 :) :); have q64 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q11 q19 3 q15 13 rfl rfl) q63 :); have q68 := (fun (q9 : ¬Tropic.Cmp q11 q12 q7 q13) =>
     have q65 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q11 q19 0 q13 13 rfl rfl) q9 :); have q66 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) q64 (Tropic.Pack.spot
     (Nat.pow 13 0)) q65 :); (Tropic.Lin.finish q11 q19 false q7 true (Tropic.Pack.spot (Nat.pow 13 2)) (@Tropic.spot_intro q11 _ 2 q7 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.spot (Nat.pow 13 0))))
     (Tropic.Lin.plus _ _ _ _ _ q21 _ q66) 0 (@Tropic.checked q11 q19 _ 13 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q58) :) :); have q69 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q68) (Tropic.Step.cmp_z _ _ _ _ q58) :);
     have q71 := (Tropic.Mag.strong _ _ q24 _ _ _ (Tropic.spot_intro q11 q19 1 q14 13 rfl rfl) _ _ (Tropic.spot_intro q11 q19 2 q7 13 rfl rfl) q58 q44 :); have q72 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q11 q19 2 q7 13 rfl rfl) _ _ (Tropic.spot_intro q11 q19 0 q13 13 rfl rfl) (Classical.byContradiction q68) (Tropic.Step.cmp_z _ _ _ _ q58) (Tropic.Mag.twoMark q11 q24) :); have q74 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q11 q19 0 q13 13 rfl rfl) _ _ (Tropic.spot_intro q11 q19 1 q14 13 rfl rfl) q70 q69 _ (Tropic.Mag.plus _ _ _ _ q71 _ q72) q73 :); (Tropic.Mag.finish _ _ q74 :)
   exact Classical.byContradiction q75)

variable (z)

/-- Render a lens arrow from a pen. -/
def refract (s t r u : Slot) (p : HPrime) (a : z.Pen p) :
    (z.glass s t p).obj ⟶ₕ (z.glass r u p).obj :=
  render (z.LensOnAir s t p ∧ z.LensOnAir r u p) _ _ _ _ _ _ a
    (fun h _ => ⟨h.1.glass.fits,h.2.glass⟩)

set_option maxRecDepth 100000 in
theorem legal_refract : Legal z.refract := by unfold refract; (set_option backward.isDefEq.respectTransparency false in
                                                                        rename_i qi1 qi2
                                                                        let q6 := internalSpace Dyn
                                                                        let q26 := z.toParams
                                                                        let q28 := q26.toSettings
                                                                        let q29 := q28.L
                                                                        let q50 := fun (ρ : PUnit.{1}) => StationField
                                                                        let q57 := fun (ρ : (_ : (_ : (_ : Sigma q50) × Nat.Primes) × ℕ) × ℝ) => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2
                                                                        let q79 := fun (ρ : (ρ : (_ : (_ : Sigma q57) × Type) × Type) × Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) => Atlas.Land (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.1.2
                                                                        let q94 := fun (ρ : (_ : Sigma q57) × Type) => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2
                                                                        let q140 := (Chassis.H z.toChassis).zoneSpace
                                                                        have q150 := fun (q141 : Slot) (q142 : Slot) (q143 : Slot) (q144 : Slot) (q145 : HPrime) (q146 : LensOnAir z q141 q142 q145 ∧ LensOnAir z q143 q144 q145)
                                                                          (q147 : Settings.Has q28 q145) => have q148 := (@Model.fits qi1 _ _ _ _ _ (@LensOnAir.glass qi1 _ qi2 _ _ _ (And.left q146)) :);
                                                                          have q149 := (@LensOnAir.glass qi1 _ qi2 _ _ _ (And.right q146) :); (And.intro q148 q149 :)
                                                                        let q153 := Space.hom q6 q140
                                                                        let q156 := Space.hom q6 q153
                                                                        let q159 := Space.hom q6 q156
                                                                        let q162 := Space.hom q6 q159
                                                                        exact fun (q1 : Probe) => have q164 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Slot) (q5 : NSA.Plot q4) => have q161 := (fun
                                                                          (q7 : Probe) (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : NSA.Obj.El q7.obj → Slot) (q10 : NSA.Plot q9) => have q158 := (fun (q11 : Probe) (q12 : NSA.Obj.El
                                                                          (Arr q11.obj q7.obj)) (q13 : NSA.Obj.El q11.obj → Slot) (q14 : NSA.Plot q13) => have q155 := (fun (q15 : Probe) (q16 : NSA.Obj.El (Arr q15.obj q11.obj))
                                                                          (q17 : NSA.Obj.El q15.obj → Slot) (q18 : NSA.Plot q17) => have q152 := (fun (q19 : Probe) (q20 : NSA.Obj.El (Arr q19.obj q15.obj)) (q21 : NSA.Obj.El q19.obj → HPrime)
                                                                          (q22 : NSA.Plot q21) => have q139 := (fun (q23 : Probe) (q24 : NSA.Obj.El (Arr q23.obj q19.obj)) (q25 : (j : NSA.Obj.El q23.obj) → Pen q26 (q21 (ieval q24 j)))
                                                                          (q27 : NSA.Plot q25) => have q30 := (Plot.app (@legal_ieval_const q23.obj q19.obj q24 q23) (plot_id q23) :); have q31 := (Plot.app (@legal_render qi1 _ qi2 q23)
                                                                          (Plot.app (Plot.asLegal q22 q23) q30) :); have q32 := (Plot.app (@legal_ieval_const q19.obj q15.obj q20 q23) q30 :); have q33 := (Plot.app
                                                                          (@legal_ieval_const q15.obj q11.obj q16 q23) q32 :); have q34 := (Plot.app (@legal_ieval_const q11.obj q7.obj q12 q23) q33 :); have q35 := (Plot.app
                                                                          (@legal_ieval_const q7.obj q2.obj q8 q23) q34 :); have q36 := (Plot.app (@legal_LensOnAir qi1 _ qi2 q23) (Plot.app (Plot.asLegal q5 q23) q35) :);
                                                                          have q37 := (Plot.app q36 (Plot.app (Plot.asLegal q10 q23) q34) :); have q38 := (Plot.app q37 (Plot.app (Plot.asLegal q22 q23) q30) :); have q39 := (Plot.app
                                                                          (@legal_LensOnAir qi1 _ qi2 q23) (Plot.app (Plot.asLegal q14 q23) q33) :); have q40 := (Plot.app q39 (Plot.app (Plot.asLegal q18 q23) q32) :);
                                                                          have q41 := (Plot.app q40 (Plot.app (Plot.asLegal q22 q23) q30) :); have q42 := (Plot.app q31 (Plot.app (Plot.app (legal_and q23) q38) q41) :); have q43 := (Plot.app
                                                                          (@legal_glass qi1 _ qi2 q23) (Plot.app (Plot.asLegal q5 q23) q35) :); have q44 := (Plot.app q43 (Plot.app (Plot.asLegal q10 q23) q34) :); have q45 := (Plot.app q44
                                                                          (Plot.app (Plot.asLegal q22 q23) q30) :); have q46 := (Plot.app (Plot.app q42 q45) (@Plot.app q23 _ _ q6 _ _ _ _ (@Plot.app q23 _ _ q6 _ _ _ _
                                                                          (@Plot.app q23 _ _ q6 _ _ _ _ (@legal_glass qi1 _ qi2 q23) _ (Plot.app (Plot.asLegal q14 q23) q33)) _ (Plot.app (Plot.asLegal q18 q23) q32)) _ (Plot.app
                                                                          (Plot.asLegal q22 q23) q30)) :); have q49 := (fun (q47 : NSA.Obj.El q23.obj) => @Rod.send._proof_1 qi1 q26 (q21 (ieval q24 q47)) q29 q29 (Wind.pen (stroke q26 2))
                                                                          (joint q26 (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q20 (ieval q24 q47)))))) (q9 (ieval q12 (ieval q16 (ieval q20 (ieval q24 q47)))))) :);
                                                                          have q51 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option (Sigma q50)))) (Transfer.Prog.push PUnit.{1} q50 (fixed StationField) Transfer.Prog.empty q26.k) q23 :);
                                                                          have q52 := (Transfer.Prog.plot_push _ (fun ρ => Nat.Primes) q51 (Plot.app (Plot.asLegal q22 q23) q30) :); have q53 := (@legal_auto _ _ _ (instAllLegalEl
                                                                          (fixed ℕ)) q28.n q23 :); have q54 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℝ)) q28.bar q23 :); have q55 := (Transfer.Prog.plot_push _ (fun ρ => ℝ)
                                                                          (Transfer.Prog.plot_push _ (fun ρ => ℕ) q52 q53) q54 :); have q56 := (@legal_auto _ _ _ (@instAllLegalEl _) (maps q26) q23 :); have q58 := (@legal_auto _ _ _
                                                                          (instAllLegalEl (GermKit.U.standard Type)) q29 q23 :); have q59 := (Transfer.Prog.plot_push _ (fun ρ => Type) (Transfer.Prog.plot_push _ q57 q55 q56) q58 :);
                                                                          have q60 := (Transfer.Prog.plot_push _ (fun ρ => Type) q59 q58 :); have q63 := (fun (q61 : NSA.Obj.El q23.obj) => @Wind.pen._proof_1 qi1 q26 (q21 (ieval q24 q61))
                                                                          (stroke q26 2) :); have q66 := (fun (q64 : NSA.Obj.El q23.obj) => @gust._proof_1 qi1 q26 (q21 (ieval q24 q64)) (rhythm q26 2) :); have q68 := (fun
                                                                          (q67 : NSA.Obj.El q23.obj) => @rhythm._proof_1 qi1 q26 (q21 (ieval q24 q67)) 2 :); have q69 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℕ)) 2 q23 :);
                                                                          have q70 := (Transfer.Prog.plot_push _ (fun ρ => ℕ) (Transfer.Prog.plot_push _ q57 q55 q56) q69 :); have q71 := (@Transfer.Prog.plot_push _ _ (fun ρ => Atlas.Chip
                                                                          (ρ.2 ρ.1.1.1.2) → ℕ) _ _ (fun i => rhythm q26 2) (Transfer.Prog.plot_push _ q57 q55 q56) (@Transfer.Prog.plot_read _ _ _ _ _ _ q68 q70) :);
                                                                          have q72 := (Transfer.Prog.plot_push _ (fun ρ => Type) (Transfer.Prog.plot_push _ q57 q55 q56) q58 :); have q73 := (@Transfer.Prog.plot_push _ _ (fun ρ => Atlas.Wind
                                                                          (ρ.1.2 ρ.1.1.1.1.2)) _ _ (fun i => stroke q26 2) q72 (@Transfer.Prog.plot_read _ _ _ _ _ _ q66 q71) :); have q74 := (@Transfer.Prog.plot_push _ _ (fun ρ => Atlas.Rod
                                                                          (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) _ _ (fun i => Wind.pen (stroke q26 2)) q60 (@Transfer.Prog.plot_read _ _ _ _ _ _ q63 q73) :); have q77 := (fun
                                                                          (q75 : NSA.Obj.El q23.obj) => @joint._proof_1 qi1 q26 (q21 (ieval q24 q75)) (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q20 (ieval q24 q75)))))) (q9 (ieval q12
                                                                          (ieval q16 (ieval q20 (ieval q24 q75))))) :); have q78 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q77 (@Transfer.Prog.plot_push q23 _ _ _ _ _
                                                                          (@Transfer.Prog.plot_push q23 _ _ _ _ _ q72 (Plot.app (Plot.asLegal q5 q23) q35)) (Plot.app (Plot.asLegal q10 q23) q34)) :);
                                                                          have q80 := (@Transfer.Prog.plot_push _ _ q79 _ _ (fun i => joint q26 (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q20 (ieval q24 i)))))) (q9 (ieval q12 (ieval q16
                                                                          (ieval q20 (ieval q24 i)))))) q74 q78 :); have q81 := (@Plot.app _ _ _ _ _ _ _ _ q46 (fun i => rimLens z (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q20
                                                                          (ieval q24 i)))))) (q9 (ieval q12 (ieval q16 (ieval q20 (ieval q24 i)))))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q49 q80) :); have q84 := (fun
                                                                          (q82 : NSA.Obj.El q23.obj) => @Rod.send._proof_1 qi1 q26 (q21 (ieval q24 q82)) q29 q29 (Wind.pen (stroke q26 2)) (freejoint q26 (q4 (ieval q8 (ieval q12 (ieval q16
                                                                          (ieval q20 (ieval q24 q82)))))) (q9 (ieval q12 (ieval q16 (ieval q20 (ieval q24 q82)))))) :); have q87 := (fun (q85 : NSA.Obj.El q23.obj) =>
                                                                          @instMinLand._proof_1 qi1 q26 (q21 (ieval q24 q85)) q29 (plain q26 (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q20 (ieval q24 q85))))))) (plain q26 (q9 (ieval q12
                                                                          (ieval q16 (ieval q20 (ieval q24 q85)))))) :); have q90 := (fun (q88 : NSA.Obj.El q23.obj) => @berth._proof_1 qi1 q26 (q21 (ieval q24 q88)) (q4 (ieval q8 (ieval q12
                                                                          (ieval q16 (ieval q20 (ieval q24 q88)))))) Mode.canon :); have q91 := (@legal_auto _ _ _ (instAllLegalEl (fixed Gauge)) Mode.canon q23 :);
                                                                          have q92 := (Transfer.Prog.plot_push _ (fun ρ => Stamp) q72 (Plot.app (Plot.asLegal q5 q23) q35) :); have q93 := (Transfer.Prog.plot_push _ (fun ρ =>
                                                                          Gauge) q92 q91 :); have q95 := (@Transfer.Prog.plot_push _ _ q94 _ _ (fun i => plain q26 (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q20 (ieval q24 i))))))) q59
                                                                          (@Transfer.Prog.plot_read _ _ _ _ _ _ q90 q93) :); have q98 := (fun (q96 : NSA.Obj.El q23.obj) => @berth._proof_1 qi1 q26 (q21 (ieval q24 q96)) (q9 (ieval q12
                                                                          (ieval q16 (ieval q20 (ieval q24 q96))))) Mode.canon :); have q99 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q98 (@Transfer.Prog.plot_push q23 _ _ _ _ _
                                                                          (@Transfer.Prog.plot_push q23 _ _ _ _ _ q72 (Plot.app (Plot.asLegal q10 q23) q34)) q91) :); have q100 := (@Transfer.Prog.plot_push _ _ (fun ρ => Atlas.Land
                                                                          (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) _ _ (fun i => plain q26 (q9 (ieval q12 (ieval q16 (ieval q20 (ieval q24 i)))))) q95 q99 :);
                                                                          have q101 := (Transfer.Prog.plot_push _ q79 q74 (@Transfer.Prog.plot_read _ _ _ _ _ _ q87 q100) :); have q102 := (@Plot.app _ _ _ _ _ _ _ _ q81 (fun i => ovalLens z
                                                                          (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q20 (ieval q24 i)))))) (q9 (ieval q12 (ieval q16 (ieval q20 (ieval q24 i))))))
                                                                          (@Transfer.Prog.plot_read _ _ _ _ _ _ q84 q101) :); have q105 := (fun (q103 : NSA.Obj.El q23.obj) => @Rod.send._proof_1 qi1 q26 (q21 (ieval q24 q103)) q29 q29
                                                                          (Wind.pen (stroke q26 2)) (joint q26 (q13 (ieval q16 (ieval q20 (ieval q24 q103)))) (q17 (ieval q20 (ieval q24 q103)))) :); have q108 := (fun
                                                                          (q106 : NSA.Obj.El q23.obj) => @joint._proof_1 qi1 q26 (q21 (ieval q24 q106)) (q13 (ieval q16 (ieval q20 (ieval q24 q106)))) (q17 (ieval q20 (ieval q24 q106))) :);
                                                                          have q109 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q108 (@Transfer.Prog.plot_push q23 _ _ _ _ _ (@Transfer.Prog.plot_push q23 _ _ _ _ _ q72 (Plot.app
                                                                          (Plot.asLegal q14 q23) q33)) (Plot.app (Plot.asLegal q18 q23) q32)) :); have q110 := (@Transfer.Prog.plot_push _ _ q79 _ _ (fun i => joint q26 (q13 (ieval q16
                                                                          (ieval q20 (ieval q24 i)))) (q17 (ieval q20 (ieval q24 i)))) q74 q109 :); have q111 := (@Plot.app _ _ _ _ _ _ _ _ q102 (fun i => rimLens z (q13 (ieval q16 (ieval q20
                                                                          (ieval q24 i)))) (q17 (ieval q20 (ieval q24 i)))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q105 q110) :); have q114 := (fun (q112 : NSA.Obj.El q23.obj) =>
                                                                          @Rod.send._proof_1 qi1 q26 (q21 (ieval q24 q112)) q29 q29 (Wind.pen (stroke q26 2)) (freejoint q26 (q13 (ieval q16 (ieval q20 (ieval q24 q112)))) (q17 (ieval q20
                                                                          (ieval q24 q112)))) :); have q117 := (fun (q115 : NSA.Obj.El q23.obj) => @instMinLand._proof_1 qi1 q26 (q21 (ieval q24 q115)) q29 (plain q26 (q13 (ieval q16
                                                                          (ieval q20 (ieval q24 q115))))) (plain q26 (q17 (ieval q20 (ieval q24 q115)))) :); have q120 := (fun (q118 : NSA.Obj.El q23.obj) => @berth._proof_1 qi1 q26 (q21
                                                                          (ieval q24 q118)) (q13 (ieval q16 (ieval q20 (ieval q24 q118)))) Mode.canon :); have q121 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q120
                                                                          (@Transfer.Prog.plot_push q23 _ _ _ _ _ (@Transfer.Prog.plot_push q23 _ _ _ _ _ q72 (Plot.app (Plot.asLegal q14 q23) q33)) q91) :);
                                                                          have q122 := (@Transfer.Prog.plot_push _ _ q94 _ _ (fun i => plain q26 (q13 (ieval q16 (ieval q20 (ieval q24 i))))) q59 q121 :); have q125 := (fun
                                                                          (q123 : NSA.Obj.El q23.obj) => @berth._proof_1 qi1 q26 (q21 (ieval q24 q123)) (q17 (ieval q20 (ieval q24 q123))) Mode.canon :);
                                                                          have q126 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q125 (@Transfer.Prog.plot_push q23 _ _ _ _ _ (@Transfer.Prog.plot_push q23 _ _ _ _ _ q72 (Plot.app
                                                                          (Plot.asLegal q18 q23) q32)) q91) :); have q127 := (@Transfer.Prog.plot_push _ _ (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) _ _ (fun i => plain q26 (q17
                                                                          (ieval q20 (ieval q24 i)))) q122 q126 :); have q128 := (Transfer.Prog.plot_push _ q79 q74 (@Transfer.Prog.plot_read _ _ _ _ _ _ q117 q127) :);
                                                                          have q129 := (@Plot.app _ _ _ _ _ _ _ _ q111 (fun i => ovalLens z (q13 (ieval q16 (ieval q20 (ieval q24 i)))) (q17 (ieval q20 (ieval q24 i))))
                                                                          (@Transfer.Prog.plot_read _ _ _ _ _ _ q114 q128) :); have q137 : (∀ (q130 : NSA.Obj.El q23.obj), LensOnAir z (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q20
                                                                                                                                 (ieval q24 q130)))))) (q9 (ieval q12 (ieval q16 (ieval q20 (ieval q24 q130))))) (q21
                                                                                                                                 (ieval q24 q130)) ∧ LensOnAir z (q13 (ieval q16 (ieval q20 (ieval q24 q130)))) (q17 (ieval q20
                                                                                                                                 (ieval q24 q130))) (q21 (ieval q24 q130)) → Settings.Has q28 (q21 (ieval q24 q130)) → Fits (p := q21
                                                                                                                                 (ieval q24 q130)) (glass z (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q20 (ieval q24 q130)))))) (q9 (ieval q12
                                                                                                                                 (ieval q16 (ieval q20 (ieval q24 q130))))) (q21 (ieval q24 q130))) (rimLens z (q4 (ieval q8 (ieval q12
                                                                                                                                 (ieval q16 (ieval q20 (ieval q24 q130)))))) (q9 (ieval q12 (ieval q16 (ieval q20 (ieval q24 q130))))))
                                                                                                                                 (ovalLens z (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q20 (ieval q24 q130)))))) (q9 (ieval q12 (ieval q16
                                                                                                                                 (ieval q20 (ieval q24 q130)))))) ∧ Model (p := q21 (ieval q24 q130)) (glass z (q13 (ieval q16 (ieval q20
                                                                                                                                 (ieval q24 q130)))) (q17 (ieval q20 (ieval q24 q130))) (q21 (ieval q24 q130))) (rimLens z (q13 (ieval q16
                                                                                                                                 (ieval q20 (ieval q24 q130)))) (q17 (ieval q20 (ieval q24 q130)))) (ovalLens z (q13 (ieval q16 (ieval q20
                                                                                                                                 (ieval q24 q130)))) (q17 (ieval q20 (ieval q24 q130))))) := (fun (q130 : NSA.Obj.El q23.obj) =>
                                                                          let q132 := (ieval q16 (ieval q20 (ieval q24 q130)) :); (fun (q131 : LensOnAir z (q4 (ieval q8 (ieval q12 q132))) (q9 (ieval q12 q132)) (q21
                                                                          (ieval q24 q130)) ∧ LensOnAir z (q13 q132) (q17 (ieval q20 (ieval q24 q130))) (q21 (ieval q24 q130))) (q133 : Settings.Has q28 (q21 (ieval q24 q130))) =>
                                                                          have q134 := (@LensOnAir.glass qi1 _ qi2 _ _ _ (@And.right _ _ q131) :); (And.intro (@Model.fits qi1 z _ _ _ _ (@LensOnAir.glass qi1 z qi2 _ _ _
                                                                          (@And.left _ _ q131))) q134 :) :) :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q129 q27) q137 (@plot_proof q23 _ q137) :) :); (@plot_fun q19 (fun i => Pen q26 (q21 i))
                                                                          (fun i x => Hom (Stage.obj (glass z (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q20 i))))) (q9 (ieval q12 (ieval q16 (ieval q20 i)))) (q21 i))) (Stage.obj (glass z
                                                                          (q13 (ieval q16 (ieval q20 i))) (q17 (ieval q20 i)) (q21 i)))) q6 q140 (fun i => instLawElInternalSpaceDyn (rods q26 (q21 i) q29 q29)) (fun i x =>
                                                                          Hom.instLawZoneSpace) (fun i a => render (LensOnAir z (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q20 i))))) (q9 (ieval q12 (ieval q16 (ieval q20 i))))
                                                                          (q21 i) ∧ LensOnAir z (q13 (ieval q16 (ieval q20 i))) (q17 (ieval q20 i)) (q21 i)) (glass z (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q20 i))))) (q9 (ieval q12
                                                                          (ieval q16 (ieval q20 i)))) (q21 i)) (glass z (q13 (ieval q16 (ieval q20 i))) (q17 (ieval q20 i)) (q21 i)) (rimLens z (q4 (ieval q8 (ieval q12 (ieval q16
                                                                          (ieval q20 i))))) (q9 (ieval q12 (ieval q16 (ieval q20 i))))) (ovalLens z (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q20 i))))) (q9 (ieval q12 (ieval q16
                                                                          (ieval q20 i))))) (rimLens z (q13 (ieval q16 (ieval q20 i))) (q17 (ieval q20 i))) (ovalLens z (q13 (ieval q16 (ieval q20 i))) (q17 (ieval q20 i))) a (q150 (q4
                                                                          (ieval q8 (ieval q12 (ieval q16 (ieval q20 i))))) (q9 (ieval q12 (ieval q16 (ieval q20 i)))) (q13 (ieval q16 (ieval q20 i))) (q17 (ieval q20 i)) (q21 i))) q139 :) :);
                                                                          (@plot_fun q15 (fun i => HPrime) (fun i x => Pen q26 x → Hom (Stage.obj (glass z (q4 (ieval q8 (ieval q12 (ieval q16 i)))) (q9 (ieval q12 (ieval q16 i))) x))
                                                                          (Stage.obj (glass z (q13 (ieval q16 i)) (q17 i) x))) q6 q153 (fun i => instLawElInternalSpaceDyn hPrimes) (fun i x => instLawForallHom) (fun i p a => render
                                                                          (LensOnAir z (q4 (ieval q8 (ieval q12 (ieval q16 i)))) (q9 (ieval q12 (ieval q16 i))) p ∧ LensOnAir z (q13 (ieval q16 i)) (q17 i) p) (glass z (q4 (ieval q8 (ieval q12
                                                                          (ieval q16 i)))) (q9 (ieval q12 (ieval q16 i))) p) (glass z (q13 (ieval q16 i)) (q17 i) p) (rimLens z (q4 (ieval q8 (ieval q12 (ieval q16 i)))) (q9 (ieval q12
                                                                          (ieval q16 i)))) (ovalLens z (q4 (ieval q8 (ieval q12 (ieval q16 i)))) (q9 (ieval q12 (ieval q16 i)))) (rimLens z (q13 (ieval q16 i)) (q17 i)) (ovalLens z (q13
                                                                          (ieval q16 i)) (q17 i)) a (q150 (q4 (ieval q8 (ieval q12 (ieval q16 i)))) (q9 (ieval q12 (ieval q16 i))) (q13 (ieval q16 i)) (q17 i) p)) q152 :) :); (@plot_fun q11
                                                                          (fun i => Slot) (fun i x => (p : HPrime) → Pen q26 p → Hom (Stage.obj (glass z (q4 (ieval q8 (ieval q12 i))) (q9 (ieval q12 i)) p)) (Stage.obj (glass z
                                                                          (q13 i) x p))) q6 q156 (fun i => instLawElInternalSpaceDyn (fixed Stamp)) (fun i x => instLawForallHom) (fun i u p a => render (LensOnAir z (q4 (ieval q8
                                                                          (ieval q12 i))) (q9 (ieval q12 i)) p ∧ LensOnAir z (q13 i) u p) (glass z (q4 (ieval q8 (ieval q12 i))) (q9 (ieval q12 i)) p) (glass z (q13 i) u p) (rimLens z (q4
                                                                          (ieval q8 (ieval q12 i))) (q9 (ieval q12 i))) (ovalLens z (q4 (ieval q8 (ieval q12 i))) (q9 (ieval q12 i))) (rimLens z (q13 i) u) (ovalLens z (q13 i) u) a (q150 (q4
                                                                          (ieval q8 (ieval q12 i))) (q9 (ieval q12 i)) (q13 i) u p)) q155 :) :); (@plot_fun q7 (fun i => Slot) (fun i x => (u : Slot) → (p : HPrime) → Pen q26 p → Hom
                                                                          (Stage.obj (glass z (q4 (ieval q8 i)) (q9 i) p)) (Stage.obj (glass z x u p))) q6 q159 (fun i => instLawElInternalSpaceDyn (fixed Stamp)) (fun i x => instLawForallHom)
                                                                          (fun i r u p a => render (LensOnAir z (q4 (ieval q8 i)) (q9 i) p ∧ LensOnAir z r u p) (glass z (q4 (ieval q8 i)) (q9 i) p) (glass z r u p) (rimLens z (q4
                                                                          (ieval q8 i)) (q9 i)) (ovalLens z (q4 (ieval q8 i)) (q9 i)) (rimLens z r u) (ovalLens z r u) a (q150 (q4 (ieval q8 i)) (q9 i) r u p)) q158 :) :); (@plot_fun q2
                                                                          (fun i => Slot) (fun i x => (r u : Slot) → (p : HPrime) → Pen q26 p → Hom (Stage.obj (glass z (q4 i) x p)) (Stage.obj (glass z r u p))) q6 q162 (fun i =>
                                                                          instLawElInternalSpaceDyn (fixed Stamp)) (fun i x => instLawForallHom) (fun i t r u p a => render (LensOnAir z (q4 i) t p ∧ LensOnAir z r u p) (glass z (q4 i) t p)
                                                                          (glass z r u p) (rimLens z (q4 i) t) (ovalLens z (q4 i) t) (rimLens z r u) (ovalLens z r u) a (q150 (q4 i) t r u p)) q161 :) :);
                                                                          (@plot_fun q1 (fun i => Slot) (fun i x => (t r u : Slot) → (p : HPrime) → Pen q26 p → Hom (Stage.obj (glass z x t p)) (Stage.obj (glass z r u p))) q6
                                                                             (Space.hom q6 q162) (fun i => instLawElInternalSpaceDyn (fixed Stamp)) (fun i x => instLawForallHom) (fun i s t r u p a => render
                                                                             (LensOnAir z s t p ∧ LensOnAir z r u p) (glass z s t p) (glass z r u p) (rimLens z s t) (ovalLens z s t) (rimLens z r u) (ovalLens z r u) a
                                                                             (q150 s t r u p)) q164 :))

variable {z}

lemma Hinge.refract {r u} {a : z.Pen p}
    (h : z.Hinge s t p k) (g : z.Hinge r u p k)
    (low : a.Sends (z.joint s t) (z.joint r u))
    (high : a.Sends (z.freejoint s t) (z.freejoint r u)) :
    Plot _ _ (z.refract s t r u p a)
      (z.rimLens s t) (z.ovalLens s t) (z.rimLens r u) (z.ovalLens r u) a :=
  plot_render ⟨h.air,g.air⟩ h.has ((Wind.sends ..).mpr low) ((Wind.sends ..).mpr high)

end Boat
end OAI.NumberTheory.RankCircuits.Square
