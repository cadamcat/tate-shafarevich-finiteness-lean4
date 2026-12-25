-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.SAM.Tone
public import OAI.NumberTheory.RankCircuits.HX.DimPi
public import OAI.NumberTheory.EllipticRank.HX.Peel

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

variable {c : Clock G} {X Z : C.Obj}
open Hom

namespace Beat
variable (u : Beat c X)

/-- Time into frequency. -/
def pulse (t : c.Time) : X ⟶ₕ Stage X c.N :=
  Hom.pi fun z => u.w (zval z * zval t)

theorem legal_pulse : Legal u.pulse := by unfold pulse; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_pi J) (legal_auto (HFin (Clock.N c)) J)) (plot_proof fun i => Clock.small_Time c))
                                            (legal_auto X J)) (plot_fun fun J_1 r x a => legal_auto X J_1)) (plot_fun fun J_1 r x_1 a => Plot.app (u.legal_w J_1) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ℤ)
  (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℤ) (fun ρ =>
  ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ)
  (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (Clock.N c)) J_1) ‹Plot x_1›))))) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℤ) (fun ρ => ↑ρ.2)
  (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ =>
  Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (Clock.N c)) J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))))))))

theorem read_pulse (z t : c.Time) :
    (Hom.eval _ z).comp (u.pulse t) = u.w (zval z * zval t) :=
  eval_comp_pi (hA := by exact fun I => plot_fun fun J r x a => legal_auto X J) (hf := by exact fun I => plot_fun fun J r x a => Plot.app (u.legal_w J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ℤ) (fun ρ =>
    ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℤ) (fun ρ => ↑ρ.2)
    (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ =>
    Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (Clock.N c)) J) ‹Plot x›))))) (legal_auto (zval t) J)))) ..

def fourier := Hom.copi u.pulse

theorem fourier_single (t : c.Time) :
    u.fourier.comp (Hom.single _ t) = u.pulse t :=
  copi_comp_single (hA := by exact fun I => plot_fun fun J r x a => legal_auto X J) (hf := by exact fun I => legal_pulse u I) ..

def pick (t : c.Time) : Stage X c.N ⟶ₕ X :=
  Hom.copi fun z => u.w (-(zval z * zval t))

theorem legal_pick : Legal u.pick := by unfold pick; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_copi J) (legal_auto (HFin (Clock.N c)) J)) (plot_proof fun i => Clock.small_Time c))
                                          (legal_auto X J)) (plot_fun fun J_1 r x a => legal_auto X J_1)) (plot_fun fun J_1 r x_1 a => Plot.app (u.legal_w J_1) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (fun ρ => -ρ.2)
  (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ℤ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ)
  (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℤ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ)
  (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto
  (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (Clock.N c)) J_1) ‹Plot x_1›))))) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℤ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ)
  (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto
  (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (Clock.N c)) J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))))))))))

theorem pick_pulse (t v : c.Time) :
    (u.pick t).comp (u.pulse v) =
    ∑ₕ z : c.Time, u.w (zval z * (zval v - zval t)) := by
  unfold pick pulse
  rw [copi_comp_pi (hA := by exact fun I => plot_fun fun J r x a => legal_auto X J) (hf := by exact fun I => plot_fun fun J r x a => Plot.app (u.legal_w J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (fun ρ => -ρ.2)
    (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ℤ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ)
    (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℤ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ)
    (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto
    (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (Clock.N c)) J) ‹Plot x›))))) (legal_auto (zval t) J)))))) (hg := by exact fun I => plot_fun fun J r x a => Plot.app (u.legal_w J) (Transfer.Prog.plot_read
    ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ℤ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read
    ((_ : PUnit.{1}) × ℕ) (fun ρ => ℤ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2)
    (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (Clock.N c)) J) ‹Plot x›))))) (legal_auto (zval v) J))))]
  apply Hom.sum_congr; intro z
  rw [←u.add]; congr 1
  (suffices q0 : ∀ (capture : ℕ) (z t v : Fin capture), -(Nat.cast z.val * Nat.cast t.val) + Nat.cast z.val * Nat.cast v.val = Nat.cast z.val * (Nat.cast v.val - Nat.cast t.val) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q15 := zval z * zval t
      have q16 := @instAddHy._proof_1 ℤ Int.instAdd (-q15) (zval z * zval v)
      have q17 := @instMulHy._proof_1 ℤ Int.instMul (zval z) (zval t)
      have q29 := @instMulHy._proof_1 ℤ Int.instMul (zval z) (zval v)
      have q37 := @instMulHy._proof_1 ℤ Int.instMul (zval z) (zval v - zval t)
      have q38 := @instSubHy._proof_1 ℤ Int.instSub (zval v) (zval t)
      have q54 := fun (q1 : ShelfModel.Stage) => have q52 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (Clock.N c) q2) => have q50 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fin (q2 (q4.run i))) (q6 : Rep q4.stage z q5) =>
        have q48 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Fin (q2 (q4.run (q7.run i)))) (q9 : Rep q7.stage t q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.N c) _ (fun i => q2 (q4.run
        (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q10 :); have q46 := (fun (q12 : Reidx q7.stage)
        (q13 : (i : ShelfModel.Sample) → Fin (q2 (q4.run (q7.run (q12.run i))))) (q14 : Rep q12.stage v q13) => have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 (Clock.N c) z) _ (@Transfer.Prog.models_push _ _ _ _ _ z _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q12.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q4) q7) q12)) (@Rep.reidx _ _ _ z _ (@Rep.reidx _ _ _ z q5 q6 q7) q12)) :);
        have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval z) _ (fun i => (q5 (q7.run (q12.run i))).val) (@Transfer.Prog.models_empty q12.stage) q18 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℤ instNatCastInt (hval z)) _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (zval z) _ (fun i => Nat.cast (q5 (q7.run (q12.run i))).val) (@Transfer.Prog.models_empty q12.stage) q20 :);
        have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 (Clock.N c) t) _ (@Transfer.Prog.models_push _ _ _ _ _ t _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q12.stage)
        (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q4) q7) q12)) (@Rep.reidx _ _ _ t q8 q9 q12)) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval t) _ (fun i => (q8 (q12.run i)).val)
        (@Transfer.Prog.models_empty q12.stage) q22 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt (hval t)) _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (zval t) _
        (fun i => Nat.cast (q8 (q12.run i)).val) q21 q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q15 _ (fun i => Nat.cast (q5 (q7.run (q12.run i))).val * Nat.cast (q8 (q12.run i)).val)
        (@Transfer.Prog.models_empty q12.stage) (Transfer.Prog.rep_read _ _ _ _ _ q17 _ q25) :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@instNegHy._proof_1 ℤ Int.instNegInt q15) _ q26 :); have q28 := (Transfer.Prog.models_push _
        (fun ρ => ℤ) (fixed ℤ) _ (-q15) _ (fun i => -(Nat.cast (q5 (q7.run (q12.run i))).val * Nat.cast (q8 (q12.run i)).val)) (@Transfer.Prog.models_empty q12.stage) q27 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
        (Clock.N c) _ (fun i => q2 (q4.run (q7.run (q12.run i)))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q12) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin
        (Clock.N c)) _ v _ q13 q30 q14 :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 (Clock.N c) v) _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval v) _ (fun i => (q13 i).val)
        (@Transfer.Prog.models_empty q12.stage) q32 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt (hval v)) _ q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (zval v) _
        (fun i => Nat.cast (q13 i).val) q21 q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (zval z * zval v) _ (fun i => Nat.cast (q5 (q7.run (q12.run i))).val * Nat.cast (q13 i).val) q28
        (Transfer.Prog.rep_read _ _ _ _ _ q29 _ q35) :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ q38 _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty q12.stage) q34) q24) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (zval v - zval t) _ (fun i => Nat.cast (q13 i).val - Nat.cast (q8 (q12.run i)).val) q21 q39 :);
        have q41 := (Transfer.tr_eq _ _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q16 _ q36) (Transfer.Prog.rep_read _ _ _ _ _ q37 _ q40) :); have q44 := (fun (q42 : ShelfModel.Sample) => q0 (q2 (q4.run (q7.run (q12.run q42)))) (q5 (q7.run
        (q12.run q42))) (q8 (q12.run q42)) (q13 q42) :); (Transfer.doneBase q12.stage _ (Transfer.finish _ _ q41 q44) :) :); (Transfer.discharge _ _ (Clock.Time c) _ _ q11 q46 :) :); (Transfer.discharge _ _ (Clock.Time c) _ _
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q4))) q48 :) :); (Transfer.discharge _ _ (HFin (Clock.N c)) _ _
        (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q50 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q52 :)
      exact Transfer.doneClose _ _ q54); clear t v z; intro capture z t v); ring

theorem pick_pulse_ker (t : c.Time) :
    ((u.pick t).comp (u.pulse t)).ker = ⊥ := by
  have e : (u.pick t).comp (u.pulse t) = ∑ₕ _ : c.Time, Hom.id X := by
    rw [pick_pulse]
    apply Hom.sum_congr; intro z
    rw [show zval z * (zval t-zval t) = (0:ℤˢ) by (suffices q0 : ∀ (capture : ℕ) (z t : Fin capture), Nat.cast z.val * HSub.hSub (α := ℤ) (Nat.cast t.val) (Nat.cast t.val) = OfNat.ofNat (nat_lit 0) from (by
                                                      set_option backward.isDefEq.respectTransparency false in
                                                      have q10 := @instMulHy._proof_1 ℤ Int.instMul (zval z) (zval t - zval t)
                                                      have q17 := @instSubHy._proof_1 ℤ Int.instSub (zval t) (zval t)
                                                      have q36 := fun (q1 : ShelfModel.Stage) => have q34 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (Clock.N c) q2) => have q32 := (fun (q4 : Reidx q1)
                                                        (q5 : (i : ShelfModel.Sample) → Fin (q2 (q4.run i))) (q6 : Rep q4.stage z q5) => have q30 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Fin (q2 (q4.run (q7.run i))))
                                                        (q9 : Rep q7.stage t q8) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.N c) _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage)
                                                        (Rep.reidx (Rep.reidx q3 q4) q7) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin (Clock.N c)) _ z _ (fun i => q5 (q7.run i)) q11 (Rep.reidx q6 q7) :);
                                                        have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 (Clock.N c) z) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval z) _ (fun i => (q5
                                                        (q7.run i)).val) (@Transfer.Prog.models_empty q7.stage) q13 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt (hval z)) _ q14 :);
                                                        have q16 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (zval z) _ (fun i => Nat.cast (q5 (q7.run i)).val) (@Transfer.Prog.models_empty q7.stage) q15 :);
                                                        have q18 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin (Clock.N c)) _ t _ q8 q11 q9 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1
                                                        (Clock.N c) t) _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval t) _ (fun i => (q8 i).val) (@Transfer.Prog.models_empty q7.stage) q19 :);
                                                        have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt (hval t)) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (zval t) _
                                                        (fun i => Nat.cast (q8 i).val) (@Transfer.Prog.models_empty q7.stage) q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (zval t) _ (fun i => Nat.cast
                                                        (q8 i).val) q22 q21 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (zval t - zval t) _ (fun i => Nat.cast (q8 i).val - Nat.cast (q8 i).val) q16
                                                        (Transfer.Prog.rep_read _ _ _ _ _ q17 _ q23) :); have q25 := (Transfer.tr_eq _ _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q10 _ q24) (@Transfer.tr_std q7.stage ℤ 0) :);
                                                        have q28 := (fun (q26 : ShelfModel.Sample) => q0 (q2 (q4.run (q7.run q26))) (q5 (q7.run q26)) (q8 q26) :); (Transfer.doneBase q7.stage _ (Transfer.finish _ _ q25 q28) :) :);
                                                        (Transfer.discharge _ _ (Clock.Time c) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _)
                                                        (@Rep.reidx q1 _ _ _ q2 q3 q4))) q30 :) :); (Transfer.discharge _ _ (Clock.Time c) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2
                                                        (@Transfer.Prog.models_empty q1) q3)) q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q34 :)
                                                      exact Transfer.doneClose _ _ q36); clear t z; intro capture z t); ring, u.zero]
  rw [e]
  have : G.Small (HFin (2^(c.L*c.g^3))) := c.small_Time
  have k : (∑ₕ _ : c.Time, Hom.id X).ker = (Hom.id X).ker :=
    copies_two_ker u.two_ker (Hom.id X) (c.L*c.g^3)
  rw [k]; ext; simp

theorem pick_pulse_other {t v : c.Time} (h : t ≠ v) :
    (u.pick t).comp (u.pulse v) = 0 := by
  rw [pick_pulse]
  apply u.orthogonal <;> (first
                          | (suffices q0 : ∀ (capture : ℕ) {t v : Fin capture}, ¬t = v → -Nat.cast capture < Nat.cast v.val - Nat.cast t.val from (by
                                set_option backward.isDefEq.respectTransparency false in
                                have q13 := @instNegHy._proof_1 ℤ Int.instNegInt (hnatCast (Clock.N c))
                                have q18 := @instSubHy._proof_1 ℤ Int.instSub (zval v) (zval t)
                                have q38 := fun (q1 : ShelfModel.Stage) => have q36 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (Clock.N c) q2) => have q34 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fin (q2 (q4.run i)))
                                  (q6 : Rep q4.stage t q5) => have q32 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Fin (q2 (q4.run (q7.run i)))) (q9 : Rep q7.stage v q8) => have q10 := (Transfer.tr_not _ _
                                  (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx q6 q7) q9) :); have q31 := (fun (q11 : Reidx q7.stage) (q12 : ∀ (i : ShelfModel.Sample), ¬q5 (q7.run (q11.run i)) = q8 (q11.run i)) =>
                                  have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.N c) _ (fun i => q2 (q4.run (q7.run (q11.run i)))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx
                                  (Rep.reidx q3 q4) q7) q11) :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt (Clock.N c)) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _
                                  (hnatCast (Clock.N c)) _ (fun i => Nat.cast (q2 (q4.run (q7.run (q11.run i))))) (@Transfer.Prog.models_empty q11.stage) q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (-hnatCast
                                  (Clock.N c)) _ (fun i => -Nat.cast (q2 (q4.run (q7.run (q11.run i))))) (@Transfer.Prog.models_empty q11.stage) (Transfer.Prog.rep_read _ _ _ _ _ q13 _ q16) :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _
                                  (@hval._proof_1 (Clock.N c) v) _ (@Transfer.Prog.models_push _ _ _ _ _ v _ _ q14 (@Rep.reidx _ _ _ v q8 q9 q11)) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval v) _ (fun i =>
                                  (q8 (q11.run i)).val) (@Transfer.Prog.models_empty q11.stage) q19 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt (hval v)) _ q20 :);
                                  have q22 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (zval v) _ (fun i => Nat.cast (q8 (q11.run i)).val) (@Transfer.Prog.models_empty q11.stage) q21 :);
                                  have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 (Clock.N c) t) _ (@Transfer.Prog.models_push _ _ _ _ _ t _ _ q14 (@Rep.reidx _ _ _ t _ (Rep.reidx q6 q7) q11)) :);
                                  have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval t) _ (fun i => (q5 (q7.run (q11.run i))).val) (@Transfer.Prog.models_empty q11.stage) q23 :);
                                  have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt (hval t)) _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (zval t) _ (fun i => Nat.cast (q5
                                  (q7.run (q11.run i))).val) q22 q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (zval v - zval t) _ (fun i => Nat.cast (q8 (q11.run i)).val - Nat.cast (q5 (q7.run
                                  (q11.run i))).val) q17 (Transfer.Prog.rep_read _ _ _ _ _ q18 _ q26) :); have q28 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q27 :); have q30 := (Transfer.finish _ _ q28 (fun
                                  (q29 : ShelfModel.Sample) => q0 _ (q12 q29)) :); (Transfer.doneBase q11.stage _ q30 :) :); (Transfer.dischargeProof _ _ _ h _ q10 q31 :) :); (Transfer.discharge _ _ (Clock.Time c) _ _
                                  (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q4))) q32 :) :); (Transfer.discharge _ _
                                  (Clock.Time c) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q34 :) :);
                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q36 :)
                                exact Transfer.doneClose _ _ q38); clear t v h; intro capture t v h)
                          | (suffices q0 : ∀ (capture : ℕ) {t v : Fin capture}, ¬t = v → HSub.hSub (α := ℤ) (Nat.cast v.val) (Nat.cast t.val) < Nat.cast capture from (by
                                set_option backward.isDefEq.respectTransparency false in
                                have q13 := @instSubHy._proof_1 ℤ Int.instSub (zval v) (zval t)
                                have q37 := fun (q1 : ShelfModel.Stage) => have q35 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (Clock.N c) q2) => have q33 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fin (q2 (q4.run i)))
                                  (q6 : Rep q4.stage t q5) => have q31 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Fin (q2 (q4.run (q7.run i)))) (q9 : Rep q7.stage v q8) => have q10 := (Transfer.tr_not _ _
                                  (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx q6 q7) q9) :); have q30 := (fun (q11 : Reidx q7.stage) (q12 : ∀ (i : ShelfModel.Sample), ¬q5 (q7.run (q11.run i)) = q8 (q11.run i)) =>
                                  have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.N c) _ (fun i => q2 (q4.run (q7.run (q11.run i)))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx
                                  (Rep.reidx q3 q4) q7) q11) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin (Clock.N c)) _ v _ (fun i => q8 (q11.run i)) q14 (Rep.reidx q9 q11) :);
                                  have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 (Clock.N c) v) _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval v) _ (fun i => (q8 (q11.run i)).val)
                                  (@Transfer.Prog.models_empty q11.stage) q16 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt (hval v)) _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℤ)
                                  (fixed ℤ) _ (zval v) _ (fun i => Nat.cast (q8 (q11.run i)).val) (@Transfer.Prog.models_empty q11.stage) q18 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 (Clock.N c) t) _
                                  (@Transfer.Prog.models_push _ _ _ _ _ t _ _ q14 (@Rep.reidx _ _ _ t _ (Rep.reidx q6 q7) q11)) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval t) _ (fun i => (q5 (q7.run
                                  (q11.run i))).val) (@Transfer.Prog.models_empty q11.stage) q20 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt (hval t)) _ q21 :);
                                  have q23 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (zval t) _ (fun i => Nat.cast (q5 (q7.run (q11.run i))).val) q19 q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _
                                  (zval v - zval t) _ (fun i => Nat.cast (q8 (q11.run i)).val - Nat.cast (q5 (q7.run (q11.run i))).val) (@Transfer.Prog.models_empty q11.stage) (Transfer.Prog.rep_read _ _ _ _ _ q13 _ q23) :);
                                  have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt (Clock.N c)) _ q14 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hnatCast (Clock.N c)) _ (fun i =>
                                  Nat.cast (q2 (q4.run (q7.run (q11.run i))))) q24 q25 :); have q27 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q26 :); have q29 := (Transfer.finish _ _ q27 (fun (q28 : ShelfModel.Sample) =>
                                  q0 _ (q12 q28)) :); (Transfer.doneBase q11.stage _ q29 :) :); (Transfer.dischargeProof _ _ _ h _ q10 q30 :) :); (Transfer.discharge _ _ (Clock.Time c) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
                                  (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q4))) q31 :) :); (Transfer.discharge _ _ (Clock.Time c) _ _
                                  (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q33 :) :);
                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q35 :)
                                exact Transfer.doneClose _ _ q37); clear t v h; intro capture t v h)
                          | (suffices q0 : ∀ (capture : ℕ) {t v : Fin capture}, ¬t = v → ¬HSub.hSub (α := ℤ) (Nat.cast v.val) (Nat.cast t.val) = OfNat.ofNat (nat_lit 0) from (by
                                set_option backward.isDefEq.respectTransparency false in
                                have q13 := @instSubHy._proof_1 ℤ Int.instSub (zval v) (zval t)
                                have q34 := fun (q1 : ShelfModel.Stage) => have q32 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (Clock.N c) q2) => have q30 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fin (q2 (q4.run i)))
                                  (q6 : Rep q4.stage t q5) => have q28 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Fin (q2 (q4.run (q7.run i)))) (q9 : Rep q7.stage v q8) => have q10 := (Transfer.tr_not _ _
                                  (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx q6 q7) q9) :); have q27 := (fun (q11 : Reidx q7.stage) (q12 : ∀ (i : ShelfModel.Sample), ¬q5 (q7.run (q11.run i)) = q8 (q11.run i)) =>
                                  have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.N c) _ (fun i => q2 (q4.run (q7.run (q11.run i)))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx
                                  (Rep.reidx q3 q4) q7) q11) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin (Clock.N c)) _ v _ (fun i => q8 (q11.run i)) q14 (Rep.reidx q9 q11) :);
                                  have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 (Clock.N c) v) _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval v) _ (fun i => (q8 (q11.run i)).val)
                                  (@Transfer.Prog.models_empty q11.stage) q16 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt (hval v)) _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℤ)
                                  (fixed ℤ) _ (zval v) _ (fun i => Nat.cast (q8 (q11.run i)).val) (@Transfer.Prog.models_empty q11.stage) q18 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 (Clock.N c) t) _
                                  (@Transfer.Prog.models_push _ _ _ _ _ t _ _ q14 (@Rep.reidx _ _ _ t _ (Rep.reidx q6 q7) q11)) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval t) _ (fun i => (q5 (q7.run
                                  (q11.run i))).val) (@Transfer.Prog.models_empty q11.stage) q20 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt (hval t)) _ q21 :);
                                  have q23 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (zval t) _ (fun i => Nat.cast (q5 (q7.run (q11.run i))).val) q19 q22 :); have q24 := (Transfer.tr_eq _ _ _ _ _ _
                                  (Transfer.Prog.rep_read _ _ _ _ _ q13 _ q23) (@Transfer.tr_std q11.stage ℤ 0) :); have q26 := (Transfer.finish _ _ (Transfer.tr_not _ _ q24) (fun (q25 : ShelfModel.Sample) => q0 _ (q12 q25)) :);
                                  (Transfer.doneBase q11.stage _ q26 :) :); (Transfer.dischargeProof _ _ _ h _ q10 q27 :) :); (Transfer.discharge _ _ (Clock.Time c) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                  (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q4))) q28 :) :); (Transfer.discharge _ _ (Clock.Time c) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
                                  (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q32 :)
                                exact Transfer.doneClose _ _ q34); clear t v h; intro capture t v h)) <;> omega

theorem fourier_ker : u.fourier.ker = ⊥ := by
  have diag (t : c.Time) : ((u.pick t).comp (u.pulse t)).rank = X.dim := by
    simpa [rank,u.pick_pulse_ker] using ((u.pick t).comp (u.pulse t)).dim_ker_add_range
  have pulse (t : c.Time) : (u.pulse t).range ≤ u.fourier.range := by
    rw [← fourier_single,range,image_comp]
    exact Hom.image_mono _ le_top
  have e := Sub.triangular_rank (hw := by exact fun I => plot_fun fun J r x a => legal_auto 0 J) (hA := by exact fun I => plot_fun fun J r x a => legal_auto X J) (hB := by exact fun I => plot_fun fun J r x a => legal_auto X J)
    (ha := by exact fun I => legal_pulse u I) (hb := by exact fun I => legal_pick u I) (fun _ : c.Time => 0) u.fourier.range u.pulse u.pick
    pulse (fun _ _ h _ => pick_pulse_other u h)

  simp only [diag] at e
  have m : (Stage X c.N).dim ≤ u.fourier.range.dim :=
    (Obj.dim_pi (hA := by exact fun I => plot_fun fun J r x a => legal_auto X J) _).le.trans e
  rw [← Sub.dim_eq_zero]
  linarith only [u.fourier.dim_ker_add_range,m,u.fourier.ker.dim_nonneg]

end Beat

namespace Clock
variable (c : Clock G)
open scoped Clock

/-- Number of inputs in a short convolution. -/
def T : ℕˢ := c.N - c.M^2

set_option maxHeartbeats 4000000 in
theorem T_trigger : (c.T : ℝˢ) = c.N - (c.M:ℝˢ)^2 := by
  have le : c.M^2 ≤ c.N := by (set_option backward.isDefEq.respectTransparency false in
                               have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                               let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                               let q5 := Tropic.Step.two q4
                               have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                               let q7 := Tropic.Step.one q4
                               have q9 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
                               have q10 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q9 rfl
                               have q11 := Tropic.X.NF.scale q4 q7 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨2, 0, 0⟩)
                                 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) 0 2 1 0 rfl (Tropic.Op.castRow q4 2) (Tropic.X.NF.one q4) q10
                               have q14 := fun (q2 : ¬Tropic.Cmp q4 q5 2 q7) => have q8 := (Tropic.X.D.small _ false _ false q7 _ (Tropic.X.NF.one q4) q2 :); have q12 := (Tropic.X.D.donePos _ _ _ _
                                 (Tropic.X.D.scale _ _ _ _ _ _ _ _ q8 q10) q11 :); (Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q4 2) (Tropic.Step.of_zero _ _ true q12) :)
                               have q17 := fun (q15 : Tropic.Good q4 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q4 2) (Tropic.Step.of_zero _ _ true q15)
                               have q18 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q14) q17
                               let q19 : (Hy ℝ) := hnatCast (M c)
                               have q20 := @Iff.mp _ (¬Tropic.Cmp q4 (hnatCast (S c)) q19 q7) (@Iff.refl _) (@And.right _ _ (@M_trigger G c))
                               let q21 : (Hy ℝ) := hnatCast (N c)
                               let q22 := q19 ^ 2
                               let q23 : (Tropic.Basis q4) := { base := 15, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q7) fun h => q19) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q19) (Tropic.fork q4 3 (fun h => q21) fun h =>
                                 q22)) }
                               have q24 := Tropic.spot_intro q4 q23 2 (Tropic.Step.cost q4 q19) 15 rfl rfl
                               let q25 := Tropic.Mag.join q4 (hnatCast (S c)) q19
                               have q26 := Tropic.Mag.weak _ _ _ q5 _ _ (Tropic.spot_intro q4 q23 1 q19 15 rfl rfl) _ _ q24 (Tropic.Step.cost_lb q4 q19) (Tropic.Step.cmp_z _ _ _ _ q20) (Tropic.Mag.twoMark q4 q25)
                               have q27 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 2 _ 15 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ _ (@Tropic.Mag.rootMark q4 _))) _ q26
                               have q28 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 q7 15 rfl rfl))) _ q27
                               have q29 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 15 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@M_trigger G c))) q18 _ q28
                                 (@Tropic.checked q4 q23 _ 15 rfl rfl)
                               have q30 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q23 0 q7 15 rfl rfl)
                               have q31 := Tropic.Step.prod_nz q4 q19 q19 q22 (Tropic.Op.powTwo q4 q19) (Tropic.Step.cmp_z _ _ _ _ q20) (Tropic.Step.cmp_z _ _ _ _ q20)
                               have q32 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q4 q23 1 q19 15 rfl rfl) _ _ (Tropic.spot_intro q4 q23 1 q19 15 rfl rfl) _ _ (Tropic.spot_intro q4 q23 4 q22 15 rfl rfl) (Tropic.Op.powTwo q4 q19) q31
                               have q33 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q25 _ q30) _ (Tropic.Mag.ofUnit _ _ q25 _ q32)
                               have q34 := Tropic.Mag.rightMark q4 q25 (hnatCast (S c)) q19 (Tropic.Mag.rootMark q4 q25)
                               have q35 := Tropic.Mag.marked q4 q23 q25 q19 (Tropic.Pack.spot (Nat.pow 15 2)) q24 q34
                               have q36 := Tropic.Mag.times q4 q23 q25 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) q35 2
                               have q38 := @Cash.Proof.preB _ (Tropic.X.NF.setup q4) q19 _ _ _ 1 1 q9
                               have q39 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q38 rfl
                               have q40 := Tropic.X.NF.mul _ q19 q19 q22 _ _ _ (Tropic.Op.powTwo q4 q19) (Tropic.X.NF.atom q4 q19) (Tropic.X.NF.atom q4 q19) q39
                               let q41 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q19 2 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
                               let q42 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q41
                               have q44 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q41 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               let q45 : (Hy ℝ) := hnatCast (M c ^ 2)
                               have q46 := Tropic.Op.aliasEq q4 q45 q22 (Cash.NSARules.nat_pow (M c) 2)
                               have q47 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q4) q41
                               have q48 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q47 rfl
                               have q49 := Tropic.X.NF.scale q4 q22 q45 q42 q42 0 1 0 0 rfl q46 q40 q48
                               have q50 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q21 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                               have q51 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) q42
                               have q52 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q50 q51
                               have q53 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q45 q21) q49 (Tropic.X.NF.atom q4 q21) q52
                               have q58 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q41 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                               have q59 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q21 1 (@Cash.Proof.eps (Hy ℝ)
                                 (Tropic.X.NF.setup q4))))
                               have q60 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q58 q59
                               have q64 := @Iff.mp _ (¬Tropic.Cmp q4 q19 q21 q7) (@Iff.refl _) (@And.right _ _ (@N_trigger G c))
                               have q71 := fun (q1 : ¬M c ^ 2 ≤ N c) => have q56 := (fun (q54 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 q45 q21)) => q1 (@Iff.mpr _ _ (@Tropic.X.Map.weak q4 _ _ _ _)
                                 (@Tropic.Step.sign_cover q4 _ q54)) :); have q57 := (Tropic.X.D.good _ _ q21 _ _ _ q53 (Classical.byContradiction q56) :); have q65 := (fun (q37 : ¬Tropic.Cmp q4 q5 q21 q22) =>
                                 have q43 := (Tropic.X.D.small q4 true q21 true q22 q42 q40 q37 :); have q61 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q43 q44) q57 q60 :); have q62 := (Tropic.X.D.doneNeg _ _ _ _ _ q61
                                 (Tropic.X.NF.atom q4 q21) q50 :); have q63 := (Tropic.Step.sign_zero q4 q21 (Cash.NSARules.nat_nonneg (N c)) q62 :); (Tropic.Step.cmp_z _ _ _ _ q64 q63 :) :); have q66 := (Tropic.Mag.weak q4 q23 q25 q5 q21
                                 (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.spot_intro q4 q23 3 q21 15 rfl rfl) q22 (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.spot_intro q4 q23 4 q22 15 rfl rfl) (Classical.byContradiction q65)
                                 (Tropic.Step.cmp_z _ _ _ _ q64) (Tropic.Mag.twoMark q4 q25) :); have q67 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q4 q23 q25 _ q26 2) _ q66 :); have q68 := (Tropic.Mag.plus _ _ _ _ q33 _
                                 (Tropic.Mag.plus _ _ _ _ q36 _ q67) :); have q69 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q23 0 q7 15 rfl rfl) _ _ (Tropic.spot_intro q4 q23 3 q21 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                 (@And.right _ _ (@N_trigger G c))) q18 _ q68 (@Tropic.checked q4 q23 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q29 q69) :)
                               exact Classical.byContradiction q71)
  unfold T
  generalize c.N = n, c.M = m at *
  (suffices q0 : ∀ (m n : ℕ), m ^ OfNat.ofNat (nat_lit 2) ≤ n → Nat.cast (n - m ^ OfNat.ofNat (nat_lit 2)) = Nat.cast n - HPow.hPow (α := ℝ) (Nat.cast m) (OfNat.ofNat (nat_lit 2)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q8 := m ^ 2
      let q14 := n - q8
      have q22 := @instSubHy._proof_1 ℝ Real.instSub (hnatCast n) (hnatCast m ^ 2)
      have q25 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 2 (hnatCast m)
      have q38 := fun (q1 : ShelfModel.Stage) => have q36 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 m q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (@instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow 2 m) _ q6 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q8 _ (fun i => q2 i ^ 2)
        (@Transfer.Prog.models_empty q1) q7 :); have q34 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q4 q9 q5 :); have q11 := (Transfer.Prog.tr_readProp _
        (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q10 :); have q33 := (fun (q12 : Reidx q1) (q13 : ∀ (i : ShelfModel.Sample), q2 (q12.run i) ^ 2 ≤ q4 (q12.run i)) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4
        (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q5 q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q2 (q12.run i)) (@Transfer.Prog.models_empty q12.stage)
        (Rep.reidx q3 q12) :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow 2 m) _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q8 _ (fun i => q2
        (q12.run i) ^ 2) q15 q17 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat n q8) _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14 _ (fun i => q4 (q12.run i) - q2
        (q12.run i) ^ 2) (@Transfer.Prog.models_empty q12.stage) q19 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q14) _ q20 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q15 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast n) _ (fun i => Nat.cast (q4 (q12.run i))) (@Transfer.Prog.models_empty q12.stage) q23 :);
        have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast m) _ q16 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast m) _ (fun i => Nat.cast (q2 (q12.run i)))
        (@Transfer.Prog.models_empty q12.stage) q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast m ^ 2) _ (fun i => Nat.cast (q2 (q12.run i)) ^ 2) q24 (Transfer.Prog.rep_read _ _ _ _ _ q25 _ q27) :);
        have q29 := (Transfer.tr_eq _ _ (hnatCast q14) _ _ _ q21 (Transfer.Prog.rep_read _ _ _ _ _ q22 _ q28) :); have q31 := (fun (q30 : ShelfModel.Sample) => q0 _ _ (q13 q30) :); (Transfer.doneBase q12.stage _
        (Transfer.finish _ _ q29 q31) :) :); (Transfer.dischargeProof _ _ _ le _ q11 q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q34 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q36 :)
      exact Transfer.doneClose _ _ q38); clear n m le; intro m n le)
  rw [Nat.cast_sub le,Nat.cast_pow]

instance : G.Small (HFin c.T) := Scale.small_hFin (by (set_option backward.isDefEq.respectTransparency false in
                                                       let q2 : (Hy ℝ) := hnatCast (T c)
                                                       have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                       let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                       let q5 : (Hy ℝ) := hnatCast (N c)
                                                       let q6 := Tropic.Step.one q4
                                                       have q7 := @Iff.mp _ (¬Tropic.Cmp q4 (hnatCast (M c)) q5 q6) (@Iff.refl _) (@And.right _ _ (@N_trigger G c))
                                                       have q8 := Tropic.Step.cmp_link q4 (Scale.v G) q5 q6 (@And.left _ _ (@N_trigger G c)) (Tropic.Step.cmp_z _ _ _ _ q7)
                                                       let q10 : (Hy ℝ) := hnatCast (M c) ^ 2
                                                       let q11 := q5 - q10
                                                       let q12 : (Tropic.Basis q4) := { base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q2) fun h => q5)) (Tropic.fork q4 3 (fun h => q11)
                                                         (Tropic.fork q4 4 (fun h => q10) fun h => Tropic.Op.sub q4 q2 q11)) }
                                                       have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q12 3 q11 11 rfl rfl) _ _ (Tropic.spot_intro q4 q12 4 q10 11 rfl rfl) _ _ (Tropic.spot_intro q4 q12 2 q5 11 rfl rfl)
                                                         (Tropic.Op.subRow q4 q5 q10)
                                                       have q14 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q4 q12 5 _ 11 rfl rfl) _ _ (Tropic.spot_intro q4 q12 3 q11 11 rfl rfl) _ _ (Tropic.spot_intro q4 q12 1 q2 11 rfl rfl)
                                                         (Tropic.Op.subRow q4 q2 q11)
                                                       have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ q14
                                                       have q18 := Tropic.Step.pow_even q4 (hnatCast (M c)) q10 1 rfl
                                                       have q19 := Tropic.Lin.ofGood _ _ true q2 false _ _ (Tropic.spot_intro q4 q12 4 q10 11 rfl rfl) q18
                                                       have q20 := Tropic.spot_intro q4 q12 5 (Tropic.Op.sub q4 q2 q11) 11 rfl rfl
                                                       have q21 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q2 q11) (@T_trigger G c))
                                                       have q22 := Tropic.Lin.plus q4 q12 true q2 (Tropic.Pack.spot (Nat.pow 11 4)) q19 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q20 q21)
                                                       have q29 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q12 2 q5 11 rfl rfl) _ _ (Tropic.spot_intro q4 q12 0 q6 11 rfl rfl) (@And.left _ _ (@N_trigger G c))
                                                         (Tropic.Step.cmp_z _ _ _ _ q7) (Tropic.Mag.rootMark q4 (Scale.v G))
                                                       have q30 := Tropic.checked q4 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 11 1)))))) 11 rfl rfl
                                                       have q32 := fun (q1 : ¬Scale.Mod G q2) => have q25 := (fun (q23 : Tropic.Good q4 true true q2) => have q24 := (Tropic.Step.sign_zero q4 q2 (trop_hnatCast (T c)) q23 :);
                                                         (Tropic.Step.cmp_z q4 (Scale.v G) q2 q6 q1 q24 :) :); have q27 := (fun (q9 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) q2 q5) => have q16 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                         (Tropic.spot_intro q4 q12 2 q5 11 rfl rfl) q9 :); have q17 := (Tropic.Lin.plus q4 q12 true q2 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                         (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5))
                                                         (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Lin.ofZero _ _ true q2 _ q15) (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 11 2))) q16 :); (Tropic.Lin.finish q4 q12 true q2 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q4 _ 1 q2 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))))
                                                         (Tropic.Lin.plus _ _ _ _ _ q17 _ q22) 0 (@Tropic.checked q4 q12 _ 11 rfl rfl) q25 :) :); have q28 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q12 1 q2 11 rfl rfl) _ _
                                                         (Tropic.spot_intro q4 q12 2 q5 11 rfl rfl) (Classical.byContradiction q27) (Tropic.Step.cmp_z q4 (Scale.v G) q2 q6 q1) (Tropic.Mag.twoMark q4 (Scale.v G)) :);
                                                         have q31 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q12 0 q6 11 rfl rfl) _ _ (Tropic.spot_intro q4 q12 1 q2 11 rfl rfl) q1 q8 _
                                                         (Tropic.Mag.plus _ _ _ _ q29 _ q28) q30 :); (Tropic.Mag.finish _ _ q31 :)
                                                       exact Classical.byContradiction q32))

abbrev Lane := HFin c.T

/-- Encode a time. -/
def fin (n t : ℕˢ) (h : 0 < n) : HFin n :=
  @Transfer.Prog.read (@Subtype ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => @LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) (delta% (delta% ρ.1).2))) (fun ρ => Fin (delta% (delta% (delta% ρ.1).1).2))
    (fun ρ => ⟨(delta% (delta% ρ.1).2) % (delta% (delta% (delta% ρ.1).1).2), ((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       have q1 := @Subtype.property ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => 0 < ρ.1.2) hpb0
       exact Nat.mod_lt hpb0.val.snd q1))) : ∀ (ρ : @Subtype ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => @LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) (delta% (delta% ρ.1).2))), (delta% (delta% ρ.1).2) % (delta% (delta% (delta% ρ.1).1).2) < (delta% (delta% (delta% ρ.1).1).2)) ρ⟩) (@Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => @LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) (delta% (delta% ρ.1).2)) (0 < n) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) t) h) (HFin n) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q21 := fun (q1 : ShelfModel.Stage) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :); have q19 := (fun (q2 : ShelfModel.Sample → ℕ)
         (q3 : Rep q1 t q2) => have q17 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q4 q6 q5 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ =>
         ρ.1.2 < ρ.2) _ _ q7 :); have q16 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), 0 < q4 (q9.run i)) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q9.run i))
         (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q5 q9) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q2 (q9.run i)) q11 (Rep.reidx q3 q9) :);
         have q13 := (@Transfer.Prog.models_assumeProof q9.stage ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => 0 < ρ.1.2) _ (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
         (fixed ℕ) Transfer.Prog.empty n) t) h (fun i => ⟨⟨PUnit.unit, q4 (q9.run i)⟩, q2 (q9.run i)⟩) q10 q12 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q11 :); have q15 := (@Transfer.Prog.fits q9.stage
         ({ ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ // OfNat.ofNat (nat_lit 0) < ρ.1.2 }) (fun ρ => Fin ρ.1.1.2) (fun ρ => ⟨ρ.1.2 % ρ.1.1.2, Nat.mod_lt ρ.1.2 ρ.2⟩) (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => 0 < ρ.1.2)
         (0 < n) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) t) h) (HFin n) (fun i => ⟨⟨⟨PUnit.unit, q4 (q9.run i)⟩, q2
         (q9.run i)⟩, q10 i⟩) q13 q14 :); (Transfer.doneBase q9.stage _ q15 :) :); (Transfer.dischargeProof _ _ _ h _ q8 q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q17 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q19 :)
       exact Transfer.doneClose _ _ q21))

def encode (t : ℕˢ) : c.Time :=
  fin c.N t (by (set_option backward.isDefEq.respectTransparency false in
                 have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                 let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                 have q4 := Tropic.X.Map.strict q3 (NSA.Obj.El (fixed ℕ)) Cash.NSARules.instEmbeddingElFixedNatReal (N c) 0
                 let q6 : (Hy ℝ) := hnatCast (N c)
                 let q7 := Tropic.Op.sub q3 q6 (hnatCast 0)
                 have q8 := Tropic.Op.aliasEq q3 (hnatCast 0) (Tropic.Step.zero q3) Cash.NSARules.nat_zero
                 have q9 := @Cash.Proof.mzr (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3)))
                 have q10 := Tropic.X.NF.scale q3 (Tropic.Step.zero q3) (hnatCast 0) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q3)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q3)) 0 1 0 0 rfl q8 rfl q9
                 have q11 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q6 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))))
                 have q12 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q3 q6 (hnatCast 0)) (Tropic.X.NF.atom q3 q6) q10 q11
                 have q13 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q6 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have q15 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q6 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 have q18 := @Iff.mp _ (¬Tropic.Cmp q3 (hnatCast (M c)) q6 (Tropic.Step.one q3)) (@Iff.refl _) (@And.right _ _ (@N_trigger G c))
                 have q19 := fun (q5 : Tropic.Good q3 true true q7) => have q14 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q6 _ _ _ q12 q5) q13 :); have q16 := (Tropic.X.D.doneNeg _ _ _ _ _ q14 (Tropic.X.NF.atom q3 q6) q15 :);
                   have q17 := (Tropic.Step.sign_zero q3 q6 (Cash.NSARules.nat_nonneg (N c)) q16 :); (Tropic.Step.cmp_z _ _ _ _ q18 q17 :)
                 have q21 := fun (q1 : ¬0 < N c) => q1 (@Iff.mpr _ (¬Tropic.Good q3 true true q7) q4 q19)
                 exact Classical.byContradiction q21))

theorem legal_encode : Legal c.encode := by unfold encode; exact fun (I : Probe) => plot_fun fun (J : Probe) (r : NSA.Obj.El (↑J ⟶ᵢ ↑I)) (x : NSA.Obj.El ↑J → NSA.Obj.El (fixed ℕ)) (a : Plot x) =>
                                              Transfer.Prog.plot_read { ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ // 0 < ρ.1.2 } (fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ // 0 < ρ.1.2 }) => Fin ρ.1.1.2) (fun
                                              (ρ : { ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ // 0 < ρ.1.2 }) => ⟨ρ.1.2 % ρ.1.1.2, (fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ // 0 < ρ.1.2 }) => Nat.mod_lt ρ.1.2 ρ.2) ρ⟩)
                                              (Transfer.Prog.plot_assumeProof ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => 0 < ρ.1.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun
  (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty (N c)) J) ‹Plot x›))

theorem val_encode {t} (h : t < c.N) : hval (c.encode t) = t := by
  unfold encode
  (suffices q0 : ∀ {t : ℕ} (capture : ℕ), t < capture → ∀ (capture_1 : OfNat.ofNat (nat_lit 0) < capture), Fin.val (n := capture) (⟨t % capture, fin._proof_1 (⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun
     (ρ : PUnit.{1}) => ℕ) PUnit.unit capture) t, capture_1⟩ : { ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ // OfNat.ofNat (nat_lit 0) < ρ.1.2 })⟩ : Fin capture) = t from (by
      set_option backward.isDefEq.respectTransparency false in
      have q12 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
      let q13 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q12 }
      have q14 := Tropic.X.Map.strict q13 (NSA.Obj.El (fixed ℕ)) Cash.NSARules.instEmbeddingElFixedNatReal (N c) 0
      let q16 : (Hy ℝ) := hnatCast (N c)
      let q17 := Tropic.Op.sub q13 q16 (hnatCast 0)
      let q18 := Tropic.Step.zero q13
      have q19 := Tropic.Op.aliasEq q13 (hnatCast 0) q18 Cash.NSARules.nat_zero
      have q20 := @Cash.Proof.mzr (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13)))
      have q21 := Tropic.X.NF.scale q13 q18 (hnatCast 0) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) 0 1 0 0 rfl q19 rfl q20
      let q22 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q16 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))
      have q23 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q22)
      have q24 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q13 q16 (hnatCast 0)) (Tropic.X.NF.atom q13 q16) q21 q23
      have q25 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
      have q27 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q22 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
      have q30 := @Iff.mp _ (¬Tropic.Cmp q13 (hnatCast (M c)) q16 (Tropic.Step.one q13)) (@Iff.refl _) (@And.right _ _ (@N_trigger G c))
      have q31 := fun (q15 : Tropic.Good q13 true true q17) => have q26 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q16 _ _ _ q24 q15) q25 :); have q28 := (Tropic.X.D.doneNeg _ _ _ _ _ q26 (Tropic.X.NF.atom q13 q16) q27 :);
        have q29 := (Tropic.Step.sign_zero q13 q16 (Cash.NSARules.nat_nonneg (N c)) q28 :); (Tropic.Step.cmp_z _ _ _ _ q30 q29 :)
      have q32 := @Iff.mpr _ (¬Tropic.Good q13 true true q17) q14 q31
      have q33 := Classical.byContradiction (fun (q11 : ¬0 < N c) => q11 q32)
      let q39 := fin (N c) t q33
      let q51 := Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (N c)) t
      have q59 := fun (q41 : ShelfModel.Stage) => have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q41) (@Transfer.tr_std q41 ℕ 0) :); have q57 := (fun
        (q42 : ShelfModel.Sample → ℕ) (q43 : Rep q41 t q42) => have q55 := (fun (q44 : ShelfModel.Sample → ℕ) (q45 : Rep q41 (N c) q44) => have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (N c) _ q44 q46 q45 :);
        have q48 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q47 :); have q54 := (fun (q49 : Reidx q41) (q50 : ∀ (i : ShelfModel.Sample), 0 < q44 (q49.run i)) => have q52 := (@Transfer.Prog.models_assumeProof q49.stage
        ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => 0 < ρ.1.2) _ q51 q33 (fun i => ⟨⟨PUnit.unit, q44 (q49.run i)⟩, q42 (q49.run i)⟩) q50 (@Transfer.Prog.models_push _ _ _ _ _ t _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx q41 _ _ _ q44 q45 q49)) (@Rep.reidx q41 _ _ t q42 q43 q49)) :); have q53 := (Transfer.Prog.fits _ (fun ρ => Fin ρ.1.1.2) (fun ρ => ⟨ρ.1.2 % ρ.1.1.2, Nat.mod_lt ρ.1.2 ρ.2⟩) _ (HFin
        (N c)) _ q52 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q41 _ _ _ q44 q45 q49))) :); (Transfer.doneBase q49.stage _ q53 :) :);
        (Transfer.dischargeProof _ _ _ q33 _ q48 q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q41 Type ℕ) q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q41 Type ℕ) q57 :)
      have q75 := fun (q1 : ShelfModel.Stage) => have q73 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 t q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q71 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 (N c) q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (N c) _ q4 q6 q5 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :);
        have q70 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) < q4 (q9.run i)) => have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q9.stage)
        (@Transfer.tr_std q9.stage ℕ 0) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (N c) _ (fun i => q4 (q9.run i)) q34 (Rep.reidx q5 q9) :); have q36 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 < ρ.2) _ _ q35 :); have q68 := (fun (q37 : Reidx q9.stage) (q38 : ∀ (i : ShelfModel.Sample), 0 < q4 (q9.run (q37.run i))) => have q40 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (N c) _ (fun i => q4 (q9.run
        (q37.run i))) (@Transfer.Prog.models_empty q37.stage) (Rep.reidx (Rep.reidx q5 q9) q37) :); have q60 := (@Transfer.Prog.models_assumeProof q37.stage ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => 0 < ρ.1.2) _ q51 q33 (fun i =>
        ⟨⟨PUnit.unit, q4 (q9.run (q37.run i))⟩, q2 (q9.run (q37.run i))⟩) q38 (@Transfer.Prog.models_push _ _ _ _ _ t _ _ q40 (@Rep.reidx _ _ _ t _ (@Rep.reidx q1 _ _ t q2 q3 q9) q37)) :); have q61 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q59) _ q60 :); have q62 := (@Transfer.Prog.models_push q37.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (HFin (N c)) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (N c)) q39
        (fun i => ⟨PUnit.unit, q4 (q9.run (q37.run i))⟩) (fun (i : ShelfModel.Sample) => @Fin.mk (q4 (q9.run (q37.run i))) (q2 (q9.run (q37.run i)) % q4 (q9.run (q37.run i))) (@Nat.mod_lt ((@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) =>
        @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.1.2) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q4 (@Reidx.run q1 q9 (@Reidx.run (@Reidx.stage q1 q9) q37 i)))) (q2 (@Reidx.run q1 q9 (@Reidx.run (@Reidx.stage q1 q9) q37 i))))
        (q38 i)).1.2) ((@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.1.2) (@Sigma.mk (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q4 (@Reidx.run q1 q9 (@Reidx.run (@Reidx.stage q1 q9) q37 i)))) (q2
        (@Reidx.run q1 q9 (@Reidx.run (@Reidx.stage q1 q9) q37 i)))) (q38 i)).1.1.2) ((@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat
        (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.1.2) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
        Nat) PUnit.unit (q4 (@Reidx.run q1 q9 (@Reidx.run (@Reidx.stage q1 q9) q37 i)))) (q2 (@Reidx.run q1 q9 (@Reidx.run (@Reidx.stage q1 q9) q37 i)))) (q38 i)).2))) q40 q61 :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hval._proof_1 (N c) q39) _ q62 :); have q64 := (Transfer.tr_eq _ _ (hval q39) _ _ _ q63 (Rep.reidx (Rep.reidx q3 q9) q37) :); have q66 := (fun (q65 : ShelfModel.Sample) => q0 _ (q10 (q37.run q65)) (q38 q65) :);
        (Transfer.doneBase q37.stage _ (Transfer.finish _ _ q64 q66) :) :); (Transfer.dischargeProof _ _ _ (_root_.id q33) _ q36 q68 :) :); (Transfer.dischargeProof _ _ _ h _ q8 q70 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type ℕ) q71 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q73 :)
      exact Transfer.doneClose _ _ q75); clear t h; intro t capture h capture)
  exact Nat.mod_eq_of_lt h

theorem lane_bound (t : c.Lane) {m} (h : m ≤ c.M^2) : hval t + m < c.N := by
  revert t; unfold Lane T; (suffices q0 : ∀ {m : ℕ} (capture : ℕ), m ≤ capture ^ 2 → ∀ (capture_1 : ℕ) (t : Fin (capture_1 - capture ^ 2)), t.val + m < capture_1 from (by
                               set_option backward.isDefEq.respectTransparency false in
                               have q7 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow 2 (M c)
                               let q9 := M c ^ 2
                               let q19 := N c - q9
                               let q23 := HFin q19
                               have q52 := fun (q1 : ShelfModel.Stage) => have q50 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 m q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q2
                                 (@Transfer.Prog.models_empty q1) q3 :); have q48 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 (M c) q4) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (M c) _ q4
                                 (@Transfer.Prog.models_empty q1) q5 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ (fun i => q4 i ^ 2) q6 (Transfer.Prog.rep_read _ _ _ _ _ q7 _ q8) :);
                                 have q11 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q10 :); have q47 := (fun (q12 : Reidx q1) (q13 : ∀ (i : ShelfModel.Sample), q2 (q12.run i) ≤ q4 (q12.run i) ^ 2) => have q45 := (fun
                                 (q14 : ShelfModel.Sample → ℕ) (q15 : Rep q12.stage (N c) q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (N c) _ q14 (@Transfer.Prog.models_empty q12.stage) q15 :);
                                 have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ (fun i => q4 (q12.run i) ^ 2) q16 (@Transfer.Prog.rep_read _ _ _ _ _ _ q7 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                 (@Transfer.Prog.models_empty q12.stage) (@Rep.reidx q1 _ _ _ q4 q5 q12))) :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat (N c) q9) _ q17 :);
                                 have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q19 _ (fun i => q14 i - q4 (q12.run i) ^ 2) (@Transfer.Prog.models_empty q12.stage) q18 :); have q21 := (Transfer.Prog.rep_readType _
                                 (fun ρ => Fin ρ.2) _ _ q20 :); have q40 := (fun (q22 : NSA.Obj.El q23) (q24 : Reidx q12.stage) (q25 : (i : ShelfModel.Sample) → Fin (q14 (q24.run i) - q4 (q12.run (q24.run i)) ^ 2))
                                 (q26 : Rep q24.stage q22 q25) => have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (N c) _ (fun i => q14 (q24.run i)) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx q15 q24) :);
                                 have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (M c) _ (fun i => q4 (q12.run (q24.run i))) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx q5 q12) q24) :);
                                 have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ (fun i => q4 (q12.run (q24.run i)) ^ 2) q27 (Transfer.Prog.rep_read _ _ _ _ _ q7 _ q28) :);
                                 have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat (N c) q9) _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q19 _ (fun i => q14 (q24.run i) - q4
                                 (q12.run (q24.run i)) ^ 2) (@Transfer.Prog.models_empty q24.stage) q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) q23 _ q22 _ q25 q31 q26 :);
                                 have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q19 q22) _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval q22) _ (fun i => (q25 i).val)
                                 (@Transfer.Prog.models_empty q24.stage) q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q2 (q12.run (q24.run i))) q34 (Rep.reidx (Rep.reidx q3 q12) q24) :);
                                 have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (hval q22) m) _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval q22 + m) _ (fun i =>
                                 (q25 i).val + q2 (q12.run (q24.run i))) (@Transfer.Prog.models_empty q24.stage) q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (N c) _ (fun i => q14 (q24.run i)) q37
                                 (Rep.reidx q15 q24) :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q38 :) :); have q41 := (@Transfer.tr_all q12.stage q23 (fun i => Fin (q14 i - q4 (q12.run i) ^ 2)) (fun t => hval t + m < N c)
                                 (fun i t => t.val + q2 (q12.run i) < q14 i) q21 q40 :); have q43 := (fun (q42 : ShelfModel.Sample) => q0 _ (q13 q42) (q14 q42) :); (Transfer.doneBase q12.stage _ (Transfer.finish _ _ q41 q43) :) :);
                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12.stage Type ℕ) q45 :) :); (Transfer.dischargeProof _ _ _ h _ q11 q47 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q48 :) :);
                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q50 :)
                               exact Transfer.doneClose _ _ q52); clear m h; intro m capture h capture)
  intro t; omega

end Clock

namespace Convolution

variable {I : NSA.Obj.{0}} [G.Small I]
variable (c : Clock G) (d : I → ℕˢ) (f : I → (X ⟶ₕ Z))

def ray (t : c.Lane) : X ⟶ₕ Stage Z c.N :=
  ∑ₕ i, (Hom.single _ (c.encode (hval t + d i))).comp (f i)

/-- Time convolution, taps `f i` at delays `d i`. -/
def conv : Stage X c.T ⟶ₕ Stage Z c.N :=
  Hom.copi (ray c d f)

theorem legal_ray : Legal (ray (X:=X) (Z:=Z) (I:=I) c) := by unfold ray; exact fun I_1 => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_sum J_2)
                                                               (legal_auto I J_2)) (plot_proof fun i => ‹Scale.Small G I›)) (legal_auto X J_2)) (legal_auto (Stage Z (Clock.N c)) J_2)) (plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.app
  (Plot.app (Plot.app (Plot.app (legal_comp J_3) (legal_auto X J_3)) (legal_auto Z J_3)) (legal_auto (Πₕ (j : NSA.Obj.El (Clock.Time c)), Z) J_3)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_single J_3) (legal_auto (Clock.Time c) J_3))
  (plot_proof fun i => Clock.small_Time c)) (plot_fun fun J r x a => legal_auto Z J)) (Plot.app (Clock.legal_encode c J_3) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push
  ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_3) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push
  ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (Clock.T c)) J_3) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3)
  (plot_id J_3)))))) (Plot.app (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) ‹Plot x_3›)))))) (Plot.app (Plot.app
  (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) ‹Plot x_3›))
theorem legal_conv : Legal (conv (X:=X) (Z:=Z) (I:=I) c) := by unfold conv; exact fun I_1 => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_copi J_1) (legal_auto (HFin (Clock.T c)) J_1)) (plot_proof fun i => Clock.instSmallHFinT c)) (legal_auto (Stage Z (Clock.N c)) J_1)) (plot_fun fun J r x a => legal_auto X J)) (Plot.app
  (Plot.app (legal_ray c J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)

/-- Frequency response. -/
def tuned (v : Beat c Z) (d : I → ℕˢ) (f : I → (X ⟶ₕ Z)) (z : c.Time) : X ⟶ₕ Z :=
  ∑ₕ i, (v.w (zval z * d i)).comp (f i)

theorem legal_tuned (v : Beat c Z) :
    Legal (tuned (X:=X) (I:=I) c v) := by unfold tuned; exact fun I_1 => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_sum J_2) (legal_auto I J_2))
                                            (plot_proof fun i => ‹Scale.Small G I›)) (legal_auto X J_2)) (legal_auto Z J_2)) (plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp J_3)
      (legal_auto X J_3)) (legal_auto Z J_3)) (legal_auto Z J_3)) (Plot.app (v.legal_w J_3) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ℤ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℤ)
      (fun ρ => ℤ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J_3) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℤ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ)
      (legal_auto Transfer.Prog.empty J_3) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto
      (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (Clock.N c)) J_3) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))))) (Transfer.Prog.plot_read
      ((_ : PUnit.{1}) × ℕ) (fun ρ => ℤ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_3) (Plot.app (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app
      (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) ‹Plot x_3›))))))) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
      (plot_id J_3)))) ‹Plot x_3›))

structure Good (u : Beat c X) (v : Beat c Z) : Prop where
  bound (i) : d i ≤ c.M^2
  lock (i) : u.Locks v (f i)
  ld : Legal d
  lf : Legal f

namespace Good

variable {c d f} {u : Beat c X} {v : Beat c Z}
variable (h : Good c d f u v)
include h

set_option maxHeartbeats 4000000 in
theorem read_ray (z : c.Time) (t : c.Lane) :
    (Hom.eval _ z).comp (v.fourier.comp (ray c d f t)) =
    (tuned c v d f z).comp (u.w (zval z * zval t)) := by
  have ld := h.ld
  have := h.lf
  unfold ray tuned
  rw [comp_sum (hf := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp J) (legal_auto X J)) (legal_auto Z J)) (legal_auto (Πₕ (j : NSA.Obj.El (Clock.Time c)), Z) J)) (Plot.app
                           (Plot.app (Plot.app (Plot.app (legal_single J) (legal_auto (Clock.Time c) J)) (plot_proof fun i => Clock.small_Time c)) (plot_fun fun J_1 r x a => legal_auto Z J_1)) (Plot.app (Clock.legal_encode c J)
                           (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
                           (fixed ℕ) Transfer.Prog.empty (hval t)) J) (Plot.app (ld J) ‹Plot x›)))))) (Plot.app (this J) ‹Plot x›)),comp_sum
    (hf := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp J) (legal_auto X J)) (legal_auto (Πₕ (i : NSA.Obj.El (Clock.Time c)), Z) J)) (legal_auto (Stage Z (Clock.N c)) J))
                (legal_auto (Beat.fourier v) J)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp J) (legal_auto X J)) (legal_auto Z J)) (legal_auto (Πₕ (i : NSA.Obj.El (Clock.Time c)), Z) J)) (Plot.app (Plot.app (Plot.app
    (Plot.app (legal_single J) (legal_auto (Clock.Time c) J)) (plot_proof fun i => Clock.small_Time c)) (plot_fun fun J_1 r x a => legal_auto Z J_1)) (Plot.app (Clock.legal_encode c J) (Transfer.Prog.plot_read
    ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (hval t)) J) (Plot.app
    (ld J) ‹Plot x›)))))) (Plot.app (this J) ‹Plot x›))),sum_comp (hf := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp J) (legal_auto X J)) (legal_auto Z J)) (legal_auto Z J))
                                                                              (Plot.app (v.legal_w J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ℤ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push
                                                                              ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty (zval z)) J) (Transfer.Prog.plot_read
                                                                              ((_ : PUnit.{1}) × ℕ) (fun ρ => ℤ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J) (Plot.app
                                                                              (ld J) ‹Plot x›))))))) (Plot.app (this J) ‹Plot x›))]
  apply Hom.sum_congr; intro i
  rw [← Hom.comp_assoc v.fourier, v.fourier_single, ← Hom.comp_assoc, v.read_pulse]
  have e (m : ℕˢ) (hm : m ≤ c.M^2) :
      zval z * zval (c.encode (hval t + m)) = zval z * m + zval z * zval t := by
    unfold zval; rw [c.val_encode (c.lane_bound t hm)]
    (suffices q0 : ∀ (capture : ℕ) (z : Fin capture) (capture_1 : ℕ) (t : Fin capture_1) (m : ℕ), HMul.hMul (α := ℤ) (Nat.cast z.val) (Nat.cast (t.val + m)) = HMul.hMul (α := ℤ) (Nat.cast z.val) (Nat.cast m) + HMul.hMul (α := ℤ)
       (Nat.cast z.val) (Nat.cast t.val) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q14 : (Hy ℤ) := hnatCast (hval z)
        let q15 := hval t + m
        have q16 := @instMulHy._proof_1 ℤ Int.instMul q14 (hnatCast q15)
        have q32 := @instAddHy._proof_1 ℤ Int.instAdd (q14 * hnatCast m) (q14 * hnatCast (hval t))
        have q33 := @instMulHy._proof_1 ℤ Int.instMul q14 (hnatCast m)
        have q38 := @instMulHy._proof_1 ℤ Int.instMul q14 (hnatCast (hval t))
        have q57 := fun (q1 : ShelfModel.Stage) => have q55 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (Clock.N c) q2) => have q53 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fin (q2 (q4.run i)))
          (q6 : Rep q4.stage z q5) => have q51 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q4.stage (Clock.T c) q7) => have q49 := (fun (q9 : Reidx q4.stage) (q10 : (i : ShelfModel.Sample) → Fin (q7 (q9.run i)))
          (q11 : Rep q9.stage t q10) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.N c) _ (fun i => q2 (q4.run (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q3 q4) q9) :);
          have q18 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin (Clock.N c)) _ z _ (fun i => q5 (q9.run i)) q17 (Rep.reidx q6 q9) :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 (Clock.N c) z) _ q18 :);
          have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval z) _ (fun i => (q5 (q9.run i)).val) (@Transfer.Prog.models_empty q9.stage) q19 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _
          (@hnatCast._proof_1 ℤ instNatCastInt (hval z)) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q14 _ (fun i => Nat.cast (q5 (q9.run i)).val) (@Transfer.Prog.models_empty q9.stage) q21 :);
          have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.T c) _ (fun i => q7 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q8 q9) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2)
          (HFin (Clock.T c)) _ t _ q10 q23 q11 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 (Clock.T c) t) _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval t) _ (fun i => (q10 i).val)
          (@Transfer.Prog.models_empty q9.stage) q25 :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt (hval t)) _ q26 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hnatCast
          (hval t)) _ (fun i => Nat.cast (q10 i).val) q22 q39 :); have q47 := (fun (q12 : ShelfModel.Sample → ℕ) (q13 : Rep q9.stage m q12) => have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q12 q26 q13 :);
          have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (hval t) m) _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q15 _ (fun i => (q10 i).val + q12 i)
          (@Transfer.Prog.models_empty q9.stage) q28 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt q15) _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hnatCast q15) _
          (fun i => Nat.cast ((q10 i).val + q12 i)) q22 q30 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q12 (@Transfer.Prog.models_empty q9.stage) q13 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _
          (@hnatCast._proof_1 ℤ instNatCastInt m) _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hnatCast m) _ (fun i => Nat.cast (q12 i)) q22 q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℤ)
          (fixed ℤ) _ (q14 * hnatCast m) _ (fun i => Nat.cast (q5 (q9.run i)).val * Nat.cast (q12 i)) (@Transfer.Prog.models_empty q9.stage) (Transfer.Prog.rep_read _ _ _ _ _ q33 _ q36) :); have q41 := (Transfer.Prog.models_push _ (fun ρ =>
          ℤ) (fixed ℤ) _ (q14 * hnatCast (hval t)) _ (fun i => Nat.cast (q5 (q9.run i)).val * Nat.cast (q10 i).val) q37 (Transfer.Prog.rep_read _ _ _ _ _ q38 _ q40) :); have q42 := (Transfer.tr_eq _ _ _ _ _ _
          (Transfer.Prog.rep_read _ _ _ _ _ q16 _ q31) (Transfer.Prog.rep_read _ _ _ _ _ q32 _ q41) :); have q45 := (fun (q43 : ShelfModel.Sample) => q0 (q2 (q4.run (q9.run q43))) (q5 (q9.run q43)) (q7 (q9.run q43)) (q10 q43) (q12 q43) :);
          (Transfer.doneBase q9.stage _ (Transfer.finish _ _ q42 q45) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage Type ℕ) q47 :) :); (Transfer.discharge _ _ (Clock.Lane c) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ q7 (@Transfer.Prog.models_empty _) q8)) q49 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage Type ℕ) q51 :) :); (Transfer.discharge _ _ (Clock.Time c) _ _
          (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q55 :)
        exact Transfer.doneClose _ _ q57); clear z t m hm; intro capture z capture t m); push_cast; ring
  rw [e _ (h.bound i), v.add, Hom.comp_assoc, Hom.comp_assoc, h.lock]

/-- Bound convolution rank from above using Fourier. Shifted application
later in Twist; unshifted with triangular bound in Lead. -/
theorem bound_dim (U : X.Sub) (hu : u.Stable U) :
    ((conv c d f).image (Sub.pi fun _ => U)).dim ≤
      Scale.sum fun z => ((tuned c v d f z).image U).dim := by
  have ld := h.ld
  have lf := h.lf
  have e := v.fourier.dim_inf_ker_add_image ((conv c d f).image (Sub.pi fun _ => U))
  rw [v.fourier_ker, inf_bot_eq, Sub.dim_bot, zero_add] at e
  rw [← e, ← Sub.dim_pi (hA := by exact fun I => plot_fun fun J r x a => legal_auto Z J) (hU := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (legal_image J) (legal_auto X J)) (legal_auto Z J)) (Plot.app
                                                                                                     (Plot.app (Plot.app (legal_tuned c v J) (ld J)) (lf J)) ‹Plot x›)) (legal_auto U J)) _]
  apply Sub.dim_mono
  rw [conv, image_copi_pi (hA := by exact fun I => plot_fun fun J r x a => legal_auto X J) (hf := by exact fun I_1 => Plot.app (Plot.app (legal_ray c I_1) (ld I_1)) (lf I_1)) (hU := by exact fun I => plot_fun fun J r x a => legal_auto U J), Hom.image_le]
  refine Sub.join_le (hU := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (legal_image J) (legal_auto X J)) (legal_auto (Stage Z (Clock.N c)) J)) (Plot.app (Plot.app (Plot.app (legal_ray c J) (ld J))
                                 (lf J)) ‹Plot x›)) (legal_auto U J)) ?_
  intro t
  rw [← Hom.image_le, ← image_comp, Hom.image_le]
  refine Sub.le_iff.mpr fun x hx => ?_
  rw [Hom.mem_preimage, Sub.mem_pi (hA := by exact fun I => plot_fun fun J r x a => legal_auto Z J)
    (hU := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (legal_image J) (legal_auto X J)) (legal_auto Z J)) (Plot.app (Plot.app (Plot.app (legal_tuned c v J) (ld J)) (lf J)) ‹Plot x›))
                (legal_auto U J))]
  intro z
  rw [← Hom.eval_apply, ← Hom.comp_apply, h.read_ray, Hom.comp_apply]
  exact Hom.mem_image_of_mem _ (hu _ (Hom.mem_image_of_mem _ hx))

end Good
end Convolution
end OAI.NumberTheory.EllipticRank.SAM
