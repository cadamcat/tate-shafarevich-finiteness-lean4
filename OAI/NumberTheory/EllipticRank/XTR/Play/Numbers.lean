-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Play.Gain

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C}
open Gain

def ones : Weights := Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin (delta% ρ.2) → ℤ) (fun ρ x => 1) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 506000000)) Weights (by
                          (set_option backward.isDefEq.respectTransparency false in
                           have q13 := fun (q1 : ShelfModel.Stage) => have q11 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (QN 506000000) q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 506000000) _ q2
                             (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ =>
                             Fin ρ.2) _ _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bank _ (fun i => Fin (q2 i)) (@Transfer.Prog.models_empty q1) q6 :);
                             have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i => ℤ) q7 (@Transfer.tr_std q1 Type ℤ) :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ =>
                             ρ.1.2 → ρ.2) _ _ q8 :); have q10 := (@Transfer.Prog.fits q1 ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2 → ℤ) (fun ρ x => 1) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty
                             (QN 506000000)) Weights (fun i => ⟨PUnit.unit, q2 i⟩) q4 q9 :); (Transfer.doneBase q1 _ q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q11 :)
                           exact Transfer.doneClose _ _ q13))
@[simp] theorem ones_apply (i) : ones i = 1 := by (suffices q0 : ∀ (capture : ℕ), ∀ (x3 : Fin capture), @Eq ℤ ((fun x => 1) x3) (@OfNat.ofNat ℤ (nat_lit 1) One.toOfNat1) from (by
                                                      set_option backward.isDefEq.respectTransparency false in
                                                      let q4 := QN 506000000
                                                      have q22 := fun (q10 : ShelfModel.Stage) => have q20 := (fun (q11 : ShelfModel.Sample → ℕ) (q12 : Rep q10 q4 q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                        (fixed ℕ) _ q4 _ q11 (@Transfer.Prog.models_empty q10) q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q11 (@Transfer.Prog.models_empty q10) q12 :);
                                                        have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bank _ (fun i => Fin
                                                        (q11 i)) (@Transfer.Prog.models_empty q10) q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i => ℤ) q16
                                                        (@Transfer.tr_std q10 Type ℤ) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q17 :); have q19 := (@Transfer.Prog.fits q10 ((_ : PUnit.{1}) × ℕ) (fun ρ =>
                                                        Fin ρ.2 → ℤ) (fun ρ x => 1) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q4) Weights (fun i => ⟨PUnit.unit, q11 i⟩) q13 q18 :);
                                                        (Transfer.doneBase q10 _ q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 Type ℕ) q20 :)
                                                      have q36 := fun (q1 : ShelfModel.Stage) => have q34 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q32 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Fin (q2
                                                        (q5.run i))) (q7 : Rep q5.stage i q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bank _ (fun i => Fin (q2 (q5.run i)))
                                                        (@Transfer.Prog.models_empty q5.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q5.stage)
                                                        (@Rep.reidx q1 _ _ q4 q2 q3 q5))) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i => ℤ) q8
                                                        (@Transfer.tr_std q5.stage Type ℤ) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage)
                                                        (Rep.reidx q3 q5) :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q22) _ q23 :); have q25 := (@Transfer.Prog.models_push q5.stage
                                                        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Bank (fixed ℤ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                                                        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Bank) (fixed ℤ)) ones (fun i => ⟨⟨PUnit.unit, Fin (q2 (q5.run i))⟩, ℤ⟩) (fun i x =>
                                                        1) q9 q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Bank _ i _ q6 q25 q7 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Bank
                                                        (fixed ℤ) ones i) _ q26 :); have q28 := (Transfer.tr_eq _ _ (ieval ones i) _ _ _ q27 (@Transfer.tr_std q5.stage ℤ 1) :); have q30 := (fun (q29 : ShelfModel.Sample) => q0 (q2
                                                        (q5.run q29)) (q6 q29) :); (Transfer.doneBase q5.stage _ (Transfer.finish _ _ q28 q30) :) :); (Transfer.discharge _ _ Bank _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
                                                        (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q34 :)
                                                      exact Transfer.doneClose _ _ q36); clear i; intro capture i); rfl

namespace Deck
variable (d : Deck E)

/-- Base variable (divided by K). -/
def Y (r : Reads) (s : Bit) := cool.on (d.base r s)
theorem legal_Y : Legal d.Y := by unfold Y; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (legal_on J_1) (legal_auto cool J_1)) (Plot.app (Plot.app (legal_base d J_1) (Plot.app
  (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)
theorem Y_beam (r s) :
    d.bay.Beam (d.Y r s) (d.Y r (rev s)) :=
  cool.beam (d.base_wave ..).beam

/-- Singleton. -/
def X (u : Pairing) (s : Bit) := cool.on (d.x u s)
theorem legal_X : Legal d.X := by unfold X; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (legal_on J_1) (legal_auto cool J_1)) (Plot.app (Plot.app (legal_x d J_1) (Plot.app
  (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)
theorem X_beam (u s) :
    d.bay.Beam (d.X u s) (d.X u (rev s)) :=
  cool.beam (d.x_wave ..).beam

/-- Variance rescore of singleton. -/
def Wind (u : Pairing) (s : Bit) := dry.on (d.a u variance s)
theorem legal_Wind : Legal d.Wind := by unfold Wind; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (legal_on J_1) (legal_auto dry J_1)) (Plot.app (Plot.app (Plot.app (legal_a d J_1) (Plot.app
  (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (legal_auto variance J_1)) ‹Plot x_1›)
theorem Wind_beam (u s) :
    d.bay.Beam (d.Wind u s) (d.Wind u (rev s)) :=
  dry.beam (d.a_wave ..).beam

/-- Linear program sum through prefix (coefficients intended Valid). -/
def run (b : Bit) (v : Weights) (s : Bit) (j : ℕˢ) := cool.on (d.path b (linear v) s j)
theorem legal_run : Legal d.run := by unfold run; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.app (legal_on J_3) (legal_auto cool J_3))
                                        (Plot.app (Plot.app (Plot.app (Plot.app (legal_path d J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
  (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × (Fin ρ.1.2 → ℤ)) (fun ρ => Fin ρ.1.1.2 → Fin (ρ.1.2 + ρ.1.2 + 1 + 1)) (fun ρ i => ⟨min (Int.toNat (ρ.2 i + ↑ρ.1.2))
  (ρ.1.2 + ρ.1.2), linear._proof_1 ρ i⟩) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin ρ.1.2 → ℤ) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ =>
  ℕ) (fixed ℕ) Transfer.Prog.empty (QN 506000000)) (QN 503600000)) J_3) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))))) (Plot.app
  (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) ‹Plot x_3›)
theorem run_beam (b v s j) :
    d.bay.Beam (d.run b v s j) (d.run b v (rev s) j) :=
  cool.beam (d.path_wave ..).beam

/-- Empirical mean of singletons. -/
def M (b s : Bit) := (pool*cool).on (d.path b (linear ones) s N)
theorem legal_M : Legal d.M := by unfold M; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (legal_on J_1) (legal_auto (pool * cool) J_1)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_path d J_1)
  (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (legal_auto (linear ones) J_1)) ‹Plot x_1›) (legal_auto N J_1))
theorem M_beam (b s) :
    d.bay.Beam (d.M b s) (d.M b (rev s)) :=
  (pool*cool).beam (d.path_wave ..).beam

/-- Mean of Wind on one bank: empirical variance proxy. -/
def Vane (b s : Bit) := (pool*dry).on (d.path b spread s N)
theorem legal_Vane : Legal d.Vane := by unfold Vane; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (legal_on J_1) (legal_auto (pool * dry) J_1)) (Plot.app (Plot.app (Plot.app (Plot.app
  (legal_path d J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (legal_auto spread J_1)) ‹Plot x_1›) (legal_auto N J_1))
theorem Vane_beam (b s) :
    d.bay.Beam (d.Vane b s) (d.Vane b (rev s)) :=
  (pool*dry).beam (d.path_wave ..).beam

set_option maxHeartbeats 4000000 in
theorem bank_avg (f : Bank → G.R) (l : Legal f) :
    ravg f = pool.cash G * Scale.sum f := by
  rw [ravg,rexpect_unif l,div_eq_inv_mul]; congr 1; (set_option backward.isDefEq.respectTransparency false in
                                                     rename_i qi1
                                                     let q2 : (Hy ℝ) := hnatCast (hcard Bank)
                                                     let q3 := Scale.res G q2
                                                     have q4 := @Nat.le_of_ble_eq_true (Nat.succ 506000000) 509000000 rfl
                                                     have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                     let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                     let q7 := Q 506000000
                                                     let q8 := Q 509000000
                                                     let q9 := Tropic.Step.one q6
                                                     have q10 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q8 q9) (@Iff.refl _) (Q_gap q4)
                                                     have q11 := Tropic.Step.cmp_link q6 (Scale.v polish) q8 q9 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10)
                                                     have q12 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
                                                     have q13 := @Iff.mp _ (¬Tropic.Cmp q6 q8 (Q 510000000) q9) (@Iff.refl _) (Q_gap q12)
                                                     let q14 := Scale.R.val q3
                                                     let q15 := q2 - q14
                                                     let q16 := pool.val
                                                     let q17 := Scale.R.val (Scale.res G q16)
                                                     let q18 := q16 - q17
                                                     let q19 := q14⁻¹
                                                     let q20 := Tropic.Op.sub q6 q19 q17
                                                     let q21 := Tropic.Op.mul q6 q14 q20
                                                     let q22 := Tropic.Op.mul q6 q14 q18
                                                     let q23 := Tropic.Step.cost q6 (Scale.v polish)
                                                     let q24 := Tropic.Op.mul q6 q17 q15
                                                     let q25 := Tropic.Op.mul q6 q15 q18
                                                     let q26 : (Tropic.Basis q6) := { base := 19, env := Tropic.fork q6 8 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => Q 510000000) (Tropic.fork q6 2 (fun h =>
                                                                                        q15) fun h => q7)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q8) fun h => Tropic.Step.cost q6 q8) (Tropic.fork q6 6 (fun h => q2) (Tropic.fork q6 7
                                                                                        (fun h => Tropic.Step.cost q6 q7) fun h => q18)))) (Tropic.fork q6 13 (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h => q20) fun h => q14)
                                                       (Tropic.fork q6 11 (fun h => q21) (Tropic.fork q6 12 (fun h => q22) fun h => q23))) (Tropic.fork q6 15 (Tropic.fork q6 14 (fun h => Scale.v polish) fun h => q16) (Tropic.fork q6 16
                                                       (fun h => q17) (Tropic.fork q6 17 (fun h => q24) fun h => q25)))) }
                                                     have q27 := Tropic.spot_intro q6 q26 1 (Q 510000000) 19 rfl rfl
                                                     let q28 := Tropic.Step.two q6
                                                     let q29 := Tropic.Mag.join q6 q28 (Scale.v G)
                                                     have q30 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q6 q29)
                                                     have q31 := Tropic.Mag.weak _ _ _ _ _ _ q27 _ _ (Tropic.spot_intro q6 q26 0 q9 19 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q13) q30
                                                     have q32 := @Iff.mp _ (¬Tropic.Cmp q6 q28 (Q 510000000) q9) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                                     have q33 := Tropic.checked q6 q26 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus
                                                       (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))) 19 rfl rfl
                                                     have q34 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 0 q9 19 rfl rfl) _ _ q27 q32 q11 _ q31 q33
                                                     let q36 : (Hy ℝ) := hnatCast N
                                                     let q37 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q36 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                                                     have q38 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q37 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                     let q39 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                                                     let q40 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q39
                                                     have q41 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q40
                                                     have q42 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q38 q41
                                                     have q43 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q2 q36) (Tropic.X.NF.atom q6 q2) (Tropic.X.NF.atom q6 q36) q42
                                                     have q44 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q2 q36) (@card_fin_cast _))
                                                     have q45 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q46 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6))
                                                     have q47 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q45 q38 q46
                                                     have q48 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q2 _ _ _ q43 q44) q47
                                                     have q50 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q28 q7) q8) (Scale.v G))
                                                     have q51 := Tropic.Mag.weak _ _ _ _ _ _ q27 _ _ (Tropic.spot_intro q6 q26 0 q9 19 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q13) (Tropic.Mag.rightMark _ _ _ _ q50)
                                                     have q52 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 0 q9 19 rfl rfl) _ _ q27 q32 q11 _ q51 q33
                                                     have q53 := Tropic.spot_intro q6 q26 5 (Tropic.Step.cost q6 q8) 19 rfl rfl
                                                     have q54 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q6 _ _ q8 (@Tropic.Mag.leftMark q6 _ _ _ q50))
                                                     have q55 := Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q6 q26 4 q8 19 rfl rfl) _ _ q53 (Tropic.Step.cost_lb q6 q8) (Tropic.Step.cmp_z _ _ _ _ q10) q54
                                                     have q56 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q26 _ q8 _ (@Tropic.spot_intro q6 q26 5 _ 19 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ q8
                                                       (@Tropic.Mag.leftMark q6 _ _ _ q50))) _ q55
                                                     have q57 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q26 _ _ (@Tropic.Mag.ofOne q6 q26 _ (Tropic.spot_intro q6 q26 0 q9 19 rfl rfl))) _ q56
                                                     have q58 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 0 q9 19 rfl rfl) _ _ (Tropic.spot_intro q6 q26 4 q8 19 rfl rfl) q10 q11 _ q57 (@Tropic.checked q6 q26 _ 19 rfl rfl)
                                                     have q59 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q52 q58) (@Tropic.Mag.forceOut q6 q26 _ q8 q9 _ (Tropic.spot_intro q6 q26 0 q9 19 rfl rfl) _ _ q27 q13 q11 _ q51 q33)
                                                     have q60 := Tropic.spot_intro q6 q26 7 (Tropic.Step.cost q6 q7) 19 rfl rfl
                                                     have q61 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q6 _ _ q8 (@Tropic.Mag.leftMark q6 _ _ _ q50))
                                                     have q62 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q26 _ _ (@Tropic.Mag.ofOne q6 q26 _ (Tropic.spot_intro q6 q26 0 q9 19 rfl rfl))) _ (Tropic.Mag.marked _ _ _ _ _ q60 q61)
                                                     have q65 := fun (q63 : Tropic.Good q6 false false q7) => @Iff.mp (0 < q7) (¬Tropic.Good q6 true true q7) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q7) (@And.left _ _ (@Q_large _))
                                                       (Tropic.Step.of_zero q6 q7 true q63)
                                                     have q66 := Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q6 q26 3 q7 19 rfl rfl) _ _ q60 (Tropic.Step.cost_lb q6 q7) q65 q54
                                                     let q71 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q7 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                                                     have q73 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q71 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q74 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q71 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                     let q75 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q37
                                                     have q76 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q75
                                                     have q77 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q74 q76
                                                     have q78 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q36 q7) (Tropic.X.NF.atom q6 q36) (Tropic.X.NF.atom q6 q7) q77
                                                     have q79 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q36 q7) (@QN_cast _))
                                                     have q80 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q37 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q81 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q80 q74 q46
                                                     have q82 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q2 _ _ _ q78 q79) q81
                                                     let q83 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q37
                                                     have q84 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q83
                                                     have q85 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q74 q84
                                                     have q87 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q39)
                                                     have q88 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q80 q87
                                                     have q89 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q39 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                     have q92 := fun (q35 : ¬Tropic.Cmp q6 (Scale.v G) q2 q9) => have q70 := (fun (q49 : Tropic.Cmp q6 q28 q2 q7) => have q67 := (Tropic.Mag.plus _ _ _ _ q66 _
                                                       (@Tropic.Mag.weak q6 q26 _ q28 q2 _ (Tropic.spot_intro q6 q26 6 q2 19 rfl rfl) q7 _ (Tropic.spot_intro q6 q26 3 q7 19 rfl rfl) q49 (@Tropic.Step.cmp_z q6 _ q2 q9 q35) q54) :);
                                                       have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 0 q9 19 rfl rfl) _ _ (Tropic.spot_intro q6 q26 6 q2 19 rfl rfl) q35 q11 _ (Tropic.Mag.plus _ _ _ _ q62 _ q67)
                                                       (@Tropic.checked q6 q26 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q59 q68) :) :); have q72 := (Tropic.X.D.small q6 true q2 true q7 (@Cash.Proof.leaf (Hy ℝ)
                                                       (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q71) (Tropic.X.NF.atom q6 q7) q70 :); have q86 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q72 q73) q82 q85 :);
                                                       have q90 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q48 q86 q88) (Tropic.X.NF.atom q6 q2) q89 :); have q91 := (Tropic.Step.sign_zero q6 q2 (trop_hnatCast (hcard
                                                       (HFin N))) q90 :); (Tropic.Step.cmp_z _ _ _ _ q35 q91 :)
                                                     have q93 := Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q92)
                                                     have q94 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q9 q15) (@Iff.refl _) q93
                                                     let q103 := q36⁻¹
                                                     let q104 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q103 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                                                     have q105 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) q104
                                                     have q106 := @Cash.Proof.preL _ (Tropic.X.NF.setup q6) q2 _ _ _ 1 q105
                                                     have q107 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q106 rfl
                                                     have q108 := @Cash.Proof.preL _ (Tropic.X.NF.setup q6) q36 _ _ _ 1 q105
                                                     have q109 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q108 rfl
                                                     let q110 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q2 (nat_lit 1) q104
                                                     let q111 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q110
                                                     let q112 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q36 (nat_lit 1) q104
                                                     let q113 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q112
                                                     have q114 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q111 q113
                                                     have q115 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ q107 q109 q114
                                                     have q116 := Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q43 (Tropic.X.NF.atom q6 q103) q115
                                                     have q117 := Tropic.X.D.good _ false q21 true _ _ q116 (@Tropic.Step.prod_left q6 _ q103 _ rfl (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q2 q36) (@card_fin_cast _)))
                                                     have q118 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q110 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q119 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q112 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                     let q120 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q110
                                                     let q121 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q112
                                                     have q122 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q6) q111 q113 q120 q121 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) (@Cash.Proof.z
                                                       (Hy ℝ) (Tropic.X.NF.setup q6)) q118 q119 q46
                                                     let q123 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                                                     have q124 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) q123
                                                     have q125 := @Cash.Proof.preL _ (Tropic.X.NF.setup q6) q14 _ _ _ 1 q124
                                                     have q126 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q125 rfl
                                                     let q127 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q17 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                                                     have q128 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) q127
                                                     have q129 := @Cash.Proof.preL _ (Tropic.X.NF.setup q6) q14 _ _ _ 1 q128
                                                     have q130 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q129 (@Eq.refl Bool true)
                                                     let q131 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q14 (nat_lit 1) q123
                                                     let q132 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q131
                                                     let q133 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q14 (nat_lit 1) q127
                                                     let q134 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q133
                                                     have q135 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q132 q134
                                                     have q136 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ q126 q130 q135
                                                     have q137 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q127 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                     let q138 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q123
                                                     have q139 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q138
                                                     have q140 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q137 q139
                                                     have q141 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q16 q17) (Tropic.X.NF.atom q6 q16) (Tropic.X.NF.atom q6 q17) q140
                                                     have q142 := Tropic.X.NF.mul _ q14 q18 q22 _ _ _ (@Eq.refl (Hy ℝ) q22) (Tropic.X.NF.atom q6 q14) q141 q136
                                                     have q145 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q28 q8) (Scale.v G))
                                                     have q146 := Tropic.Mag.weak _ _ _ _ _ _ q27 _ _ (Tropic.spot_intro q6 q26 0 q9 19 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q13) (Tropic.Mag.rightMark _ _ _ _ q145)
                                                     have q147 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 0 q9 19 rfl rfl) _ _ q27 q32 q11 _ q146 q33
                                                     have q148 := Tropic.Mag.joinOut _ _ _ _ q147 (@Tropic.Mag.forceOut q6 q26 _ q8 q9 _ (Tropic.spot_intro q6 q26 0 q9 19 rfl rfl) _ _ q27 q13 q11 _ q146 q33)
                                                     have q149 := Tropic.spot_intro q6 q26 14 (Scale.v polish) 19 rfl rfl
                                                     have q151 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q26 _ q7 _ q60 (@Tropic.Mag.rightMark q6 _ q28 q7 (@Tropic.Mag.rootMark q6 _))) _ (@Tropic.Mag.weak q6 q26 _ q28 q7 _
                                                       (Tropic.spot_intro q6 q26 3 q7 19 rfl rfl) _ _ q60 (Tropic.Step.cost_lb q6 q7) q65 (@Tropic.Mag.leftMark q6 _ q28 q7 (@Tropic.Mag.rootMark q6 _)))
                                                     have q152 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q26 _ _ (@Tropic.Mag.ofOne q6 q26 _ (Tropic.spot_intro q6 q26 0 q9 19 rfl rfl))) _ q151
                                                     have q153 := @Iff.mp _ (¬Tropic.Cmp q6 q28 q7 q9) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                                     have q154 := Tropic.checked q6 q26 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus
                                                       (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 19 3))))))) 19 rfl rfl
                                                     have q155 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 0 q9 19 rfl rfl) _ _ (Tropic.spot_intro q6 q26 3 q7 19 rfl rfl) q153 q11 _ q152 q154
                                                     have q158 := fun (q156 : Tropic.Good q6 false false q23) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q156)
                                                     have q165 := fun (q150 : Tropic.Cmp q6 q28 q23 q9) => have q159 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q26 13 q23 19 rfl rfl) _ _
                                                       (Tropic.spot_intro q6 q26 0 q9 19 rfl rfl) q150 q158 (@Tropic.Mag.leftMark q6 _ q28 q7 (@Tropic.Mag.rootMark q6 _)) :); have q160 := (Tropic.Mag.plus _ _ _ _ q159 _
                                                       (@Tropic.Mag.strong q6 q26 _ q28 q9 _ (Tropic.spot_intro q6 q26 0 q9 19 rfl rfl) q7 _ (Tropic.spot_intro q6 q26 3 q7 19 rfl rfl) q153 q11) :);
                                                       have q161 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q26 13 q23 19 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q160 _ q151) (@Tropic.checked q6 q26 _ 19 rfl
                                                       (@Eq.refl Bool true)) :); have q162 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q26 4 q8 19 rfl rfl) _ _ (Tropic.spot_intro q6 q26 0 q9 19 rfl rfl) (@And.right _ _
                                                       (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10) q161 :); have q163 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 0 q9 19 rfl rfl) _ _
                                                       (Tropic.spot_intro q6 q26 4 q8 19 rfl rfl) q10 q11 _ q162 (@Tropic.checked q6 q26 _ 19 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q155 q163) :)
                                                     have q166 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q6 _ _ _ q145)
                                                     have q167 := Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q6 q26 13 q23 19 rfl rfl) _ _ q149 (Tropic.Step.cost_ub _ _ q165) q158 q166
                                                     have q168 := Tropic.Mag.plus _ _ _ _ q167 _ (@Tropic.Mag.weak q6 q26 _ q8 _ _ q149 q9 _ (Tropic.spot_intro q6 q26 0 q9 19 rfl rfl) (@And.left _ _ (@QS_cmp _))
                                                       (@Tropic.Step.cmp_link q6 q28 q23 _ (Tropic.Step.cost_ub _ _ q165) q158) (@Tropic.Mag.rightMark q6 _ q28 q8 (@Tropic.Mag.leftMark q6 _ _ _ q145)))
                                                     have q169 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q26 _ _ (@Tropic.Mag.negUnit q6 q26 _ (@Tropic.Mag.ofOne q6 q26 _ (Tropic.spot_intro q6 q26 0 q9 19 rfl rfl)))) _ q168
                                                     have q170 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q26 13 q23 19 rfl rfl) _ q169 (@Tropic.checked q6 q26 _ 19 rfl (@Eq.refl Bool true))
                                                     have q174 := fun (q144 : ¬Tropic.Cmp q6 (Scale.v G) q16 q9) => have q171 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q26 15 q16 19 rfl rfl) _ _
                                                       (Tropic.spot_intro q6 q26 0 q9 19 rfl rfl) (And.right (cost pool)) (Tropic.Step.cmp_z _ _ _ _ q144) q170 :); have q172 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                       (Tropic.spot_intro q6 q26 0 q9 19 rfl rfl) _ _ (Tropic.spot_intro q6 q26 15 q16 19 rfl rfl) q144 q11 _ q171 (@Tropic.checked q6 q26 _ 19 rfl (@Eq.refl Bool true)) :);
                                                       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q148 q172) :)
                                                     have q175 := Tropic.Op.impApp _ _ (@Scale.res_approx G q16) (Classical.byContradiction q174)
                                                     have q176 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q9 q18) (@Iff.refl _) q175
                                                     have q180 := Tropic.X.G.sub _ _ q19 _ _ (XRTrop.val G (q3⁻¹)) (XRTrop.val G (Scale.res G q16)) (Tropic.Op.subRow q6 q19 q17)
                                                     have q181 := Tropic.spot_intro q6 q26 0 q9 19 rfl rfl
                                                     have q182 := Tropic.spot_intro q6 q26 9 q20 19 rfl rfl
                                                     have q186 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q29)
                                                     have q195 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) q39
                                                     have q196 := @Cash.Proof.preL _ (Tropic.X.NF.setup q6) q17 _ _ _ 1 q195
                                                     have q197 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q196 rfl
                                                     have q198 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q6) q127
                                                     have q199 := @Cash.Proof.preR _ (Tropic.X.NF.setup q6) q14 _ _ _ 1 q198
                                                     have q200 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q199 rfl
                                                     let q201 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q17 (nat_lit 1) q39
                                                     let q202 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q201
                                                     have q203 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q6) q202 q134
                                                     have q204 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ q197 q200 q203
                                                     let q205 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q14 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                                                     have q206 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q205 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                     have q207 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q206 q41
                                                     have q208 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q2 q14) (Tropic.X.NF.atom q6 q2) (Tropic.X.NF.atom q6 q14) q207
                                                     have q209 := Tropic.X.NF.mul _ q17 q15 q24 _ _ _ (@Eq.refl (Hy ℝ) q24) (Tropic.X.NF.atom q6 q17) q208 q204
                                                     have q214 := Tropic.X.G.upper _ _ _ (XRTrop.val G (Scale.res G q16)) rfl
                                                     have q219 := Tropic.Mag.strong _ _ q29 _ _ _ q181 _ _ (Tropic.spot_intro q6 q26 3 q7 19 rfl rfl) q153 q11
                                                     have q226 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q133 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                                     let q227 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 2, 0⟩) q133
                                                     have q228 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q132 q227
                                                     have q229 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q226 q228
                                                     have q230 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q132 q227) q202
                                                     have q231 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q229 q230
                                                     have q233 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q6) q121 q202
                                                     have q234 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q120 q132
                                                     let q235 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q120 q132
                                                     have q236 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q235 q227
                                                     have q237 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q234 q236
                                                     let q238 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q235 q227
                                                     let q239 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q202 q121
                                                     have q240 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q238 q239
                                                     have q241 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q237 q233 q240
                                                     have q243 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q6) q39
                                                     have q244 := @Cash.Proof.preR _ (Tropic.X.NF.setup q6) q17 _ _ _ 1 q243
                                                     have q245 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q244 rfl
                                                     have q246 := @Cash.Proof.preL _ (Tropic.X.NF.setup q6) q2 _ _ _ 1 q124
                                                     have q247 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q246 rfl
                                                     let q248 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q2 (nat_lit 1) q123
                                                     let q249 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q248
                                                     let q250 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q201
                                                     have q251 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q6) q249 q250
                                                     have q252 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ q247 q245 q251
                                                     have q253 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q125 rfl
                                                     have q254 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q129 rfl
                                                     let q255 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q131
                                                     let q256 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q133
                                                     have q257 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q255 q256
                                                     have q258 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ q253 q254 q257
                                                     have q259 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q250 q249) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q255 q256)
                                                     have q260 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ q252 q258 q259
                                                     have q261 := Tropic.X.NF.mul _ _ _ q25 _ _ _ rfl q208 q141 q260
                                                     let q262 := Tropic.Op.mul q6 q2 (Tropic.Op.sub q6 q16 q103)
                                                     have q263 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q104 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                     have q264 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q138
                                                     have q265 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q104) q138 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6)
                                                       (⟨1, 0, 0⟩) q104) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q138 q263 q264
                                                     have q266 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q16 q103) (Tropic.X.NF.atom q6 q16) (Tropic.X.NF.atom q6 q103) q265
                                                     have q267 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q106 rfl
                                                     have q268 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q120 q249
                                                     have q269 := @Cash.Proof.mulR (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q104) q138 q40 q120 q249 (@Cash.Proof.node (Hy ℝ)
                                                       (Tropic.X.NF.setup q6) q120 q249) q267 q247 q268
                                                     have q270 := Tropic.X.NF.mul _ q2 _ q262 _ _ _ (@Eq.refl (Hy ℝ) q262) (Tropic.X.NF.atom q6 q2) q266 q269
                                                     have q271 := Tropic.X.D.good _ false q21 true _ _ q270 (@Tropic.Step.prod_right q6 q2 _ q262 (@Eq.refl (Hy ℝ) q262) (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q16 q103) pool_val))
                                                     have q272 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q110 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                     have q273 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q248 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     let q274 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q248
                                                     have q275 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q6) q120 q249 q111 q274 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) (@Cash.Proof.z
                                                       (Hy ℝ) (Tropic.X.NF.setup q6)) q272 q273 q46
                                                     have q276 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q250
                                                     have q277 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q6) q250 q249 q274 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q250 q273 q276
                                                     have q278 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q6) q255 q111
                                                     let q279 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q111 q255
                                                     have q280 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q279 q256
                                                     have q281 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q278 q280
                                                     let q282 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q279 q256
                                                     have q283 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q282 q250
                                                     have q284 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q281 q277 q283
                                                     let q286 := Tropic.Op.mul q6 q14 q19
                                                     let q287 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                                                     have q288 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) q287
                                                     have q289 := @Cash.Proof.preL _ (Tropic.X.NF.setup q6) q14 _ _ _ 1 q288
                                                     have q290 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q289 (@Eq.refl Bool true)
                                                     let q291 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q205
                                                     let q292 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q287
                                                     let q293 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q14 (nat_lit 1) q287
                                                     let q294 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q293
                                                     have q295 := Tropic.X.NF.mul q6 q14 q19 q286 q291 q292 q294 (@Eq.refl (Hy ℝ) q286) (Tropic.X.NF.atom q6 q14) (Tropic.X.NF.atom q6 q19) q290
                                                     have q296 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                     have q297 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q294
                                                     let q298 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                                                     let q299 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                                                     have q300 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q6) q298 q294 q299 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q294 q296 q297
                                                     have q301 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q286 q9) q295 (Tropic.X.NF.one q6) q300
                                                     have q302 := @Eq.refl (Hy ℝ) (Tropic.Op.mul q6 (Tropic.Op.sub q6 q286 q9) q299)
                                                     have q303 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                                                     have q304 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q303 rfl
                                                     have q305 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q6) q293
                                                     have q306 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q305 (@Eq.refl Bool true)
                                                     have q307 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q298 q294
                                                     have q308 := @Cash.Proof.mulL (Hy ℝ) (Tropic.X.NF.setup q6) q298 q294 q299 q298 q294 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q298 q294) q304 q306 q307
                                                     have q309 := Tropic.X.NF.mul _ _ _ _ _ _ _ q302 q301 (@Eq.refl (Hy ℝ) q299) q308
                                                     let q311 := Tropic.Op.mul q6 q36 q103
                                                     have q312 := @Eq.refl (Hy ℝ) (Tropic.Op.mul q6 (Tropic.Op.sub q6 q311 q9) q299)
                                                     have q313 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q121
                                                     have q314 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q6) q298 q121 q299 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q121 q296 q313
                                                     have q315 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q108 rfl
                                                     have q316 := Tropic.X.NF.mul q6 q36 q103 q311 q75 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q104) q121 (@Eq.refl (Hy ℝ) q311) (Tropic.X.NF.atom q6 q36)
                                                       (Tropic.X.NF.atom q6 q103) q315
                                                     have q317 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q311 q9) q316 (Tropic.X.NF.one q6) q314
                                                     have q318 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q6) q112
                                                     have q319 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q318 (@Eq.refl Bool true)
                                                     have q320 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q298 q121
                                                     let q321 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q298 q121
                                                     have q322 := @Cash.Proof.mulL (Hy ℝ) (Tropic.X.NF.setup q6) q298 q121 q299 q298 q121 q321 q304 q319 q320
                                                     have q323 := Tropic.X.NF.mul _ _ _ _ _ _ _ q312 q317 (@Eq.refl (Hy ℝ) q299) q322
                                                     have q326 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q36 q7) (@QN_cast _))
                                                     let q327 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q71
                                                     have q328 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q327
                                                     have q329 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q38 q328
                                                     have q333 := fun (q324 : ¬Tropic.Cmp q6 q28 q7 q36) => have q325 := (Tropic.X.D.small q6 true q7 true q36 q75 (Tropic.X.NF.atom q6 q36) q324 :); have q330 := (Tropic.X.D.plus _ _ _ _ _ _
                                                       (Tropic.X.D.negate q6 true q7 q75 q83 q325 q80) (Tropic.X.D.good _ _ q7 _ _ _ q78 q326) q329 :); have q331 := (Tropic.X.D.doneNeg _ _ _ _ _ q330 (Tropic.X.NF.atom q6 q7) q74 :);
                                                       (@Iff.mp (0 < q7) (¬Tropic.Good q6 true true q7) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q7) (@And.left _ _ (@Q_large _)) q331 :)
                                                     have q334 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q333) q65
                                                     have q335 := Tropic.X.D.good _ false q21 true _ _ q323 (Tropic.X.clearEq q6 q36 q103 q299 rfl q334)
                                                     have q336 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q112 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q337 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q6) q298 q121 q299 q113 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) (@Cash.Proof.z
                                                       (Hy ℝ) (Tropic.X.NF.setup q6)) q296 q336 q46
                                                     have q338 := Tropic.X.D.negate q6 false q21 q321 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q299 q113) q335 q337
                                                     have q339 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q294 q113
                                                     let q340 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q294 q113
                                                     have q341 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q340
                                                     have q342 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q296 q339 q341
                                                     have q343 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q250 q340
                                                     let q344 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q250 q340
                                                     have q345 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q282 q344
                                                     have q346 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q343 q345
                                                     have q348 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q131 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q349 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q272 q348 q46
                                                     have q350 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q133 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q351 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q134
                                                     have q352 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q6) q235 q227 q279 q256 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q134 q134 q349 q350 q351
                                                     have q353 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q201 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q354 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q294
                                                     have q355 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q6) q294 q113 q121 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q294 q336 q354
                                                     have q356 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q6) q202 q121 q250 q340 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q294 q294 q353 q355 q297
                                                     have q357 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q134 q294
                                                     let q358 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q134 q294
                                                     have q359 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q6) q238 q239 q282 q344 q134 q294 q358 q352 q356 q357
                                                     have q360 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q292
                                                     let q361 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q127
                                                     have q362 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q6) q292 q361 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q127) (@Cash.Proof.z (Hy ℝ)
                                                       (Tropic.X.NF.setup q6)) q292 q137 q360
                                                     have q363 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q19 q17) (Tropic.X.NF.atom q6 q19) (Tropic.X.NF.atom q6 q17) q362
                                                     have q364 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q6) q294 q134
                                                     have q365 := @Cash.Proof.mulR (Hy ℝ) (Tropic.X.NF.setup q6) q292 q361 q291 q294 q134 q358 q290 q130 q364
                                                     have q366 := Tropic.X.NF.mul _ q14 _ q21 _ _ _ (@Eq.refl (Hy ℝ) q21) (Tropic.X.NF.atom q6 q14) q363 q365
                                                     have q383 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q205 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have q384 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q45 q206 q46
                                                     have q386 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q206 q87
                                                     have q388 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q2 q36) (@card_fin_cast _))
                                                     have q389 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q40 q327
                                                     have q390 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q6) q40 q83 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q75 q327) q327 (@Cash.Proof.node (Hy ℝ)
                                                       (Tropic.X.NF.setup q6) q40 q327) q329 q389
                                                     have q391 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.good _ _ q7 _ _ _ q43 q388) (Tropic.X.D.good _ _ q7 _ _ _ q78 q326) q390
                                                     have q392 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q89 q328
                                                     have q399 := fun (q1 : ¬q3⁻¹ = cash pool G) => have q102 := (fun (q100 : Tropic.Good q6 false false q20) => q1 (@Iff.mpr _ _ (@RTrop.eq G _ _) (@Iff.mpr _ _
                                                       (@Tropic.Op.eqSub q6 q19 q17) q100)) :); have q183 := (Tropic.X.G.lower _ _ _ q180 rfl q102 :); have q184 := (Tropic.Mag.weak q6 q26 q29 (Scale.v G) q9 (Tropic.Pack.spot
                                                       (Nat.pow 19 0)) q181 q20 (Tropic.Pack.spot (Nat.pow 19 9)) q182 q183 q11 q30 :); have q381 := (fun (q96 : Tropic.Promo q6 true q7 q14) => have q99 := (Tropic.Step.cmp_link _ q28 _ _
                                                       (Tropic.Step.promo_cmp _ _ _ _ q96) q65 :); have q185 := (Tropic.Mag.ofUnit _ _ q29 _ (@Tropic.Mag.negUnit q6 q26 _ (@Tropic.Mag.ofMul q6 q26 q14 _
                                                       (@Tropic.spot_intro q6 q26 10 q14 19 rfl rfl) q20 _ q182 q21 _ (@Tropic.spot_intro q6 q26 11 q21 19 rfl rfl) rfl (Tropic.Step.prod_nz _ q14 _ q21 rfl q99 q102))) :); have q194 := (fun
                                                       (q143 : Tropic.Cmp q6 q28 q21 q22) => have q179 := (fun (q177 : Tropic.Good q6 false false q18) => Tropic.Step.cmp_link _ _ _ _ q143 (Tropic.Step.prod_nz _ q14 _ q21 rfl q99 q102)
                                                       (Tropic.Step.prod_right q6 q14 q18 q22 rfl q177) :); have q187 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q26 11 q21 19 rfl rfl) _ _
                                                       (Tropic.spot_intro q6 q26 12 q22 19 rfl rfl) q143 (Tropic.Step.prod_nz _ q14 _ q21 rfl q99 q102) q186 :); have q188 := (Tropic.Step.cmp_link _ _ _ _ q143
                                                       (Tropic.Step.prod_nz _ q14 _ q21 rfl q99 q102) :); have q189 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q26 10 q14 19 rfl rfl) _ _
                                                       (Tropic.spot_intro q6 q26 8 q18 19 rfl rfl) _ _ (Tropic.spot_intro q6 q26 12 q22 19 rfl rfl) (@Eq.refl (Hy ℝ) q22) q188 :); have q190 := (Tropic.Mag.ofUnit q6 q26 q29 (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12)))) q189 :);
                                                       have q191 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q184 _ q185) _ (Tropic.Mag.plus _ _ _ _ q190 _ q187) :); have q192 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                       (Tropic.spot_intro q6 q26 8 q18 19 rfl rfl) _ _ (Tropic.spot_intro q6 q26 0 q9 19 rfl rfl) q176 q179 _ q191 (@Tropic.checked q6 q26 _ 19 rfl (@Eq.refl Bool true)) :);
                                                       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q34 q192) :) :); have q225 := (fun (q210 : Tropic.Cmp q6 q28 q21 q24) => have q213 := (fun (q211 : Tropic.Good q6 false false q15) =>
                                                       Tropic.Step.cmp_link _ _ _ _ q210 (Tropic.Step.prod_nz _ q14 _ q21 rfl q99 q102) (Tropic.Step.prod_right q6 q17 q15 q24 rfl q211) :); have q217 := (fun
                                                       (q215 : Tropic.Good q6 false false q17) => Tropic.Step.cmp_link _ _ _ _ q210 (Tropic.Step.prod_nz _ q14 _ q21 rfl q99 q102) (Tropic.Step.prod_left q6 q17 q15 q24 rfl q215) :);
                                                       have q218 := (@Tropic.Mag.weak.{0} q6 q26 q29 (Scale.v G) q17 (Tropic.Pack.spot (Nat.pow 19 16)) (Tropic.spot_intro q6 q26 16 q17 19 rfl rfl) q9 (Tropic.Pack.spot
                                                       (Nat.pow 19 0)) q181 q214 q217 q30 :); have q220 := (Tropic.Mag.plus _ _ _ _ q184 _ (Tropic.Mag.plus _ _ _ _ q218 _ q219) :); have q221 := (Tropic.Mag.plus _ _ _ _ q185 _
                                                       (@Tropic.Mag.ofUnit q6 q26 q29 _ (@Tropic.Mag.ofMul q6 q26 q17 _ (Tropic.spot_intro q6 q26 16 q17 19 rfl rfl) q15 _ (Tropic.spot_intro q6 q26 2 q15 19 rfl rfl) q24 _
                                                       (@Tropic.spot_intro q6 q26 17 q24 19 (@Eq.refl (Hy ℝ) q24) rfl) (@Eq.refl (Hy ℝ) q24) (@Tropic.Step.cmp_link q6 q28 q21 q24 q210 (Tropic.Step.prod_nz _ q14 _ q21 rfl q99 q102)))) :);
                                                       have q222 := (Tropic.Mag.plus _ _ _ _ q221 _ (@Tropic.Mag.plus q6 q26 q29 _ (@Tropic.Mag.weak q6 q26 q29 q28 q7 _ (Tropic.spot_intro q6 q26 3 q7 19 rfl rfl) q14 _
                                                       (Tropic.spot_intro q6 q26 10 q14 19 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q96) q65 q186) _ (@Tropic.Mag.weak q6 q26 q29 q28 q21 _ (Tropic.spot_intro q6 q26 11 q21 19 rfl rfl) q24 _
                                                       (@Tropic.spot_intro q6 q26 17 q24 19 (@Eq.refl (Hy ℝ) q24) rfl) q210 (Tropic.Step.prod_nz _ q14 _ q21 rfl q99 q102) q186)) :); have q223 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                       (Tropic.spot_intro q6 q26 2 q15 19 rfl rfl) _ _ q181 q94 q213 _ (Tropic.Mag.plus _ _ _ _ q220 _ q222) (@Tropic.checked q6 q26 _ 19 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _
                                                       (Tropic.Mag.joinOut _ _ _ _ q34 q223) :) :); have q232 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q142 q194)
                                                       (Tropic.X.D.small _ false _ false _ _ q209 q225) q231 :); have q242 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q117 q122) q232 q241 :);
                                                       have q310 := (Tropic.X.D.good _ _ q21 _ _ _ q309 (Tropic.X.clearEq q6 q14 q19 q299 rfl q99) :); have q369 := (fun (q98 : ¬Tropic.Cmp q6 q28 q21 q25) =>
                                                       have q285 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q261 q98) (Tropic.X.D.negate _ _ _ _ _ q271 q275) q284 :); have q347 := (Tropic.X.D.plus _ _ _ _ _ _ q285
                                                       (Tropic.X.D.plus _ _ _ _ _ _ q310 q338 q342) q346 :); have q367 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q242 q347 q359) q366 :); (Tropic.Step.prod_nz _ q14 _ _
                                                       (@Eq.refl (Hy ℝ) q21) q99 q102 q367 :) :); have q371 := (fun (q97 : Tropic.Good q6 false false q15) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q369)
                                                       (Tropic.Step.prod_nz _ q14 _ q21 rfl q99 q102) (Tropic.Step.prod_left q6 q15 q18 q25 rfl q97) :); have q374 := (fun (q372 : Tropic.Good q6 false false q18) =>
                                                       Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q369) (Tropic.Step.prod_nz _ q14 _ q21 rfl q99 q102) (Tropic.Step.prod_right q6 q15 q18 q25 rfl q372) :);
                                                       have q375 := (Tropic.Mag.strong _ _ q29 _ _ _ (Tropic.spot_intro q6 q26 8 q18 19 rfl rfl) _ _ q181 q176 q374 :); have q376 := (Tropic.Mag.plus _ _ _ _ q184 _
                                                       (Tropic.Mag.plus _ _ _ _ q375 _ q219) :); have q377 := (Tropic.Mag.plus _ _ _ _ q185 _ (@Tropic.Mag.ofUnit q6 q26 q29 _ (@Tropic.Mag.ofMul q6 q26 q15 _
                                                       (Tropic.spot_intro q6 q26 2 q15 19 rfl rfl) q18 _ (Tropic.spot_intro q6 q26 8 q18 19 rfl rfl) q25 _ (@Tropic.spot_intro q6 q26 18 q25 19 rfl rfl) rfl
                                                       (@Tropic.Step.cmp_link q6 q28 q21 q25 (Classical.byContradiction q369) (Tropic.Step.prod_nz _ q14 _ q21 rfl q99 q102)))) :); have q378 := (Tropic.Mag.plus _ _ _ _ q377 _
                                                       (@Tropic.Mag.plus q6 q26 q29 _ (@Tropic.Mag.weak q6 q26 q29 q28 q7 _ (Tropic.spot_intro q6 q26 3 q7 19 rfl rfl) q14 _ (Tropic.spot_intro q6 q26 10 q14 19 rfl rfl)
                                                       (Tropic.Step.promo_cmp _ _ _ _ q96) q65 q186) _ (@Tropic.Mag.weak q6 q26 q29 q28 q21 _ (Tropic.spot_intro q6 q26 11 q21 19 rfl rfl) q25 _ (@Tropic.spot_intro q6 q26 18 q25 19 rfl rfl)
                                                       (Classical.byContradiction q369) (Tropic.Step.prod_nz _ q14 _ q21 rfl q99 q102) q186)) :); have q379 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 2 q15 19 rfl rfl) _ _
                                                       (Tropic.spot_intro q6 q26 0 q9 19 rfl rfl) q94 q371 _ (Tropic.Mag.plus _ _ _ _ q376 _ q378) (@Tropic.checked q6 q26 _ 19 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _
                                                       (Tropic.Mag.joinOut _ _ _ _ q34 q379) :) :); have q382 := (Tropic.X.D.lack q6 q7 true q14 q291 (Tropic.X.NF.atom q6 q14) q381 :); have q395 := (fun
                                                       (q95 : ¬Tropic.Promo q6 true q7 q15) => have q385 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q208 q95) q384 :); have q387 := (Tropic.X.D.plus _ _ _ _ _ _
                                                       (Tropic.X.D.negate _ _ _ _ _ q382 q383) q385 q386 :); have q393 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q387 q391 q392) (Tropic.X.NF.atom q6 q7) q74 :); (@Iff.mp
                                                       (0 < q7) (¬Tropic.Good q6 true true q7) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q7) (@And.left _ _ (@Q_large _)) q393 :) :); have q396 := (Tropic.Step.promo_cmp _ _ _ _
                                                       (Classical.byContradiction q395) :); have q397 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 2 q15 19 rfl rfl) _ _ (Tropic.spot_intro q6 q26 0 q9 19 rfl rfl) q94
                                                       (Tropic.Step.cmp_link _ q28 _ _ q396 q65) _ (@Tropic.Mag.plus q6 q26 q29 _ q219 _ (@Tropic.Mag.weak q6 q26 q29 q28 q7 _ (Tropic.spot_intro q6 q26 3 q7 19 rfl rfl) q15 _
                                                       (Tropic.spot_intro q6 q26 2 q15 19 rfl rfl) q396 q65 q186)) (@Tropic.checked q6 q26 _ 19 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q34 q397) :)
                                                     exact Classical.byContradiction q399)

variable {d} {Z : E.Ray}

set_option maxHeartbeats 4000000 in
theorem Plays.avg (p : d.Plays) (b q s) (g : Gain) (z : d.bay.Cal Z) :
    ((pool*g).on (d.path b q s N)).pair Z =ₐ[peak G]
      ravg (fun i => (g.on (d.atom b q s i)).pair Z) := by
  have score := (g.fold (p.fold b q s)).score smallCard
    (fun i => g.span (d.atom_wave b q s i).beam.span)
  rw [Gain.mul_on,Gain.pair,bank_avg _ (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Ray.legal_pair J) (Plot.app (Plot.app (legal_on J) (legal_auto g J)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_atom d J)
                                             (legal_auto b J)) (legal_auto q J)) (legal_auto s J)) ‹Plot x›))) (legal_auto Z J))]
  have low : pool.cash G ≼ₐ[peak G] 1 := by (set_option backward.isDefEq.respectTransparency false in
                                             rename_i qqi1
                                             let qq2 := pool.val
                                             have qq4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                             let qq5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq4 }
                                             let qq6 := Tropic.Step.one qq5
                                             have qq7 := @Nat.le_of_ble_eq_true (Nat.succ 506000000) 509000000 rfl
                                             let qq8 := Q 506000000
                                             have qq9 := @Iff.mp _ (¬Tropic.Cmp qq5 qq8 (Q 509000000) qq6) (@Iff.refl _) (Q_gap qq7)
                                             have qq10 := Tropic.Step.cmp_link qq5 (Scale.v polish) (Q 509000000) qq6 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ qq9)
                                             let qq11 := Scale.R.val (Scale.res G qq2)
                                             let qq12 := qq2 - qq11
                                             let qq13 : (Hy ℝ) := (hnatCast N)⁻¹
                                             let qq14 : (Tropic.Basis qq5) := { base := 15, env := Tropic.fork qq5 3 (Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => qq12) fun h => qq6) (Tropic.fork qq5 2 (fun h => qq11) fun h => qq2))
                                                                                  (Tropic.fork qq5 5 (Tropic.fork qq5 4 (fun h => hnatCast N) fun h => qq13) (Tropic.fork qq5 6 (fun h => qq8) (Tropic.fork qq5 7 (fun h => Tropic.Op.sub qq5
                                               (hnatCast N) qq8) fun h => Tropic.Op.sub qq5 qq2 qq13))) }
                                             have qq15 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq5 qq14 1 qq6 15 rfl rfl)
                                             have qq16 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ qq15) 2
                                             have qq17 := Tropic.spot_intro qq5 qq14 4 (hnatCast N) 15 rfl rfl
                                             let qq19 := Tropic.Step.two qq5
                                             have qq20 := Tropic.Lin.ofZero _ _ true qq8 _ (@Tropic.Lin.rzNeg qq5 qq14 _ (@Tropic.Lin.radd qq5 qq14 _ _ (@Tropic.spot_intro qq5 qq14 7 _ 15 rfl rfl) qq8 _
                                               (Tropic.spot_intro qq5 qq14 6 qq8 15 rfl rfl) _ _ qq17 (@Tropic.Op.subRow qq5 _ qq8)))
                                             have qq21 := Tropic.spot_intro qq5 qq14 7 (Tropic.Op.sub qq5 (hnatCast N) qq8) 15 rfl rfl
                                             have qq22 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub qq5 _ qq8) (@QN_cast _))
                                             have qq25 := fun (qq18 : ¬Tropic.Cmp qq5 qq19 qq8 (hnatCast N)) => have qq23 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))
                                               (Tropic.Lin.ofSmall _ _ true _ true _ _ qq17 qq18) (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Lin.ofGood _ _ _ qq8 _ _ _ qq21 qq22) :);
                                               (Tropic.Lin.finish qq5 qq14 true qq8 true (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.spot_intro qq5 qq14 6 qq8 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                  (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 15 4))) (Tropic.Pack.spot (Nat.pow 15 7)))) (Tropic.Lin.plus _ _ _ _ _ qq20 _ qq23) 0 (@Tropic.checked qq5 qq14 _ 15 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot qq5 _ qq8)
                                               (@And.left _ _ (@Q_large _))) :)
                                             have qq28 := fun (qq26 : Tropic.Good qq5 false false qq8) => @Iff.mp (0 < qq8) (¬Tropic.Good qq5 true true qq8) (Tropic.Op.ltNot qq5 (Tropic.Step.zero qq5) qq8) (@And.left _ _ (@Q_large _))
                                               (Tropic.Step.of_zero qq5 qq8 true qq26)
                                             have qq29 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq25) qq28
                                             have qq30 := Tropic.Mag.ofInv _ _ _ _ qq17 _ _ (Tropic.spot_intro qq5 qq14 5 qq13 15 rfl rfl) rfl qq29
                                             have qq31 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ qq30)
                                             have qq32 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro qq5 qq14 1 qq6 15 rfl rfl) _ _ (Tropic.spot_intro qq5 qq14 6 qq8 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                               (@Q_large _))) qq10
                                             have qq35 := Tropic.spot_intro qq5 qq14 8 (Tropic.Op.sub qq5 qq2 qq13) 15 rfl rfl
                                             have qq36 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub qq5 qq2 qq13) pool_val)
                                             have qq41 := Tropic.Lin.ofZero _ _ true qq13 _ (@Tropic.Lin.rzNeg qq5 qq14 _ (@Tropic.Lin.radd qq5 qq14 _ _ qq35 qq13 _ (Tropic.spot_intro qq5 qq14 5 qq13 15 rfl rfl) qq2 _
                                               (Tropic.spot_intro qq5 qq14 3 qq2 15 rfl rfl) (@Tropic.Op.subRow qq5 qq2 qq13)))
                                             have qq43 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub qq5 qq2 qq13) pool_val)
                                             have qq46 := Tropic.Step.inv_good qq5 (hnatCast N) qq13 rfl false false
                                             have qq47 := Tropic.Step.inv_good qq5 (hnatCast N) qq13 rfl true false
                                             have qq50 := fun (qq45 : Tropic.Good qq5 true true qq13) => have qq48 := (Tropic.Step.sign_zero _ _ (Iff.mpr qq47 (trop_hnatCast (QN 506000000))) qq45 :);
                                               (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq25) qq28 (Iff.mp qq46 qq48) :)
                                             have qq52 := fun (qq40 : ¬Tropic.Cmp qq5 qq19 qq13 qq2) => have qq42 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq5 qq14 3 qq2 15 rfl rfl) qq40 :);
                                               have qq44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) qq42 (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Lin.ofGood _ _ _ qq13 _ _ _ qq35 qq43) :);
                                               (Tropic.Lin.finish qq5 qq14 true qq13 true (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.spot_intro qq5 qq14 5 qq13 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                  (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.spot (Nat.pow 15 8)))) (Tropic.Lin.plus _ _ _ _ _ qq41 _ qq44) 0 (@Tropic.checked qq5 qq14 _ 15 rfl rfl) qq50 :)
                                             have qq55 := fun (qq53 : Tropic.Good qq5 false false qq13) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq25) qq28 (@Iff.mp _ _ qq46 qq53)
                                             have qq58 := fun (qq39 : Tropic.Good qq5 true true qq2) => have qq56 := (Tropic.Step.sign_zero qq5 qq2 (And.left (cost pool)) qq39 :);
                                               (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq52) qq55 qq56 :)
                                             have qq60 := fun (qq33 : ¬Tropic.Cmp qq5 qq19 qq2 qq13) => have qq34 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq5 qq14 5 qq13 15 rfl rfl) qq33 :);
                                               have qq37 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) qq34 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8)))
                                               (Tropic.Lin.ofGood _ _ _ qq2 _ _ _ qq35 qq36) :); have qq38 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq5 qq14 _ qq2 _ (@Tropic.Lin.radd qq5 qq14 _ _
                                               (@Tropic.spot_intro qq5 qq14 8 _ 15 rfl rfl) qq13 _ (Tropic.spot_intro qq5 qq14 5 qq13 15 rfl rfl) qq2 _ (Tropic.spot_intro qq5 qq14 3 qq2 15 rfl rfl)
                                               (@Tropic.Op.subRow qq5 qq2 qq13))) _ qq37 :); (Tropic.Lin.finish qq5 qq14 true qq2 true (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.spot_intro qq5 qq14 3 qq2 15 rfl rfl) (Tropic.Pack.plus
                                                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                (Nat.pow 15 8))))) qq38 0 (@Tropic.checked qq5 qq14 _ 15 rfl rfl) qq58 :)
                                             have qq61 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq52) qq55
                                             have qq62 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq5 qq14 3 qq2 15 rfl rfl) _ _ (Tropic.spot_intro qq5 qq14 5 qq13 15 rfl rfl) (Classical.byContradiction qq60) qq61
                                               (Tropic.Mag.twoMark qq5 (Scale.v G))
                                             have qq63 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq5 qq14 6 qq8 15 rfl rfl) _ _ qq17 (Classical.byContradiction qq25) qq28 (Tropic.Mag.twoMark qq5 (Scale.v G))
                                             have qq64 := Tropic.Mag.plus _ _ _ _ qq32 _ (Tropic.Mag.plus _ _ _ _ qq62 _ qq63)
                                             have qq65 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq16 _ qq31) _ qq64
                                             have qq67 := fun (qq3 : ¬Tropic.Cmp qq5 (Scale.v G) qq2 qq6) => have qq66 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro qq5 _ 1 qq6 15 rfl rfl) _ _
                                               (@Tropic.spot_intro qq5 _ 3 qq2 15 rfl rfl) qq3 qq10 _ qq65 (@Tropic.checked qq5 qq14 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ qq66 :)
                                             have qq68 := Tropic.Op.impApp _ _ (@Scale.res_approx G qq2) (Classical.byContradiction qq67)
                                             have qq69 := @Iff.mp _ (¬Tropic.Cmp qq5 (Scale.v G) qq6 qq12) (@Iff.refl _) qq68
                                             have qq71 := Tropic.Lin.ofZero _ _ false qq11 _ (@Tropic.Lin.rzNeg qq5 qq14 _ (@Tropic.Lin.radd qq5 qq14 qq12 _ (@Tropic.spot_intro qq5 qq14 0 qq12 15 rfl rfl) qq11 _
                                               (Tropic.spot_intro qq5 qq14 2 qq11 15 rfl rfl) qq2 _ (Tropic.spot_intro qq5 qq14 3 qq2 15 rfl rfl) (@Tropic.Op.subRow qq5 qq2 qq11)))
                                             let qq75 := Scale.R.val (Scale.res G (Scale.v polish))
                                             have qq77 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ qq75 _ qq15) 2
                                             have qq84 := Tropic.Mag.strong _ _ qq75 _ _ _ (Tropic.spot_intro qq5 qq14 1 qq6 15 rfl rfl) _ _ (Tropic.spot_intro qq5 qq14 6 qq8 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                               (@Q_large _))) qq10
                                             have qq106 := fun (qq1 : ¬Grow (peak G) (cash pool G) 1) => have qq76 := (fun (qq74 : Tropic.Cmp qq5 qq75 qq11 qq6) => qq1 (@Iff.mpr _ _ (@RTrop.grow G _ _ _) qq74) :); have qq98 := (fun
                                               (qq72 : Tropic.Cmp qq5 qq19 qq11 qq2) => have qq79 := (Tropic.Step.cmp_link _ _ _ _ qq72 (Tropic.Step.cmp_z _ _ _ _ qq76) :); have qq86 := (Tropic.Mag.weak _ _ _ _ _ _
                                               (Tropic.spot_intro qq5 qq14 2 qq11 15 rfl rfl) _ _ (Tropic.spot_intro qq5 qq14 3 qq2 15 rfl rfl) qq72 (Tropic.Step.cmp_z _ _ _ _ qq76) (Tropic.Mag.twoMark qq5 qq75) :); have qq89 := (fun
                                               (qq73 : Tropic.Cmp qq5 qq19 qq2 qq13) => have qq81 := (fun (qq78 : Tropic.Good qq5 false false (hnatCast N)) => Tropic.Step.cmp_link _ _ _ _ qq73 qq79 (@Iff.mpr _ _ qq46 qq78) :);
                                               have qq82 := (Tropic.Mag.ofInv _ _ _ _ qq17 _ _ (Tropic.spot_intro qq5 qq14 5 qq13 15 rfl rfl) rfl qq81 :); have qq83 := (Tropic.Mag.ofUnit _ _ qq75 _ (Tropic.Mag.negUnit _ _ _ qq82) :);
                                               have qq85 := (Tropic.Mag.plus _ _ _ _ qq77 _ (Tropic.Mag.plus _ _ _ _ qq83 _ qq84) :); have qq87 := (Tropic.Mag.plus _ _ _ _ qq86 _ (@Tropic.Mag.plus qq5 qq14 qq75 _
                                               (@Tropic.Mag.weak qq5 qq14 qq75 qq19 qq2 _ (Tropic.spot_intro qq5 qq14 3 qq2 15 rfl rfl) qq13 _ (Tropic.spot_intro qq5 qq14 5 qq13 15 rfl rfl) qq73 qq79 (Tropic.Mag.twoMark qq5 qq75)) _
                                               (@Tropic.Mag.weak qq5 qq14 qq75 qq19 qq8 _ (Tropic.spot_intro qq5 qq14 6 qq8 15 rfl rfl) _ _ qq17 (Classical.byContradiction qq25) qq28 (Tropic.Mag.twoMark qq5 qq75))) :);
                                               have qq88 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq5 qq14 1 qq6 15 rfl rfl) _ _ (Tropic.spot_intro qq5 qq14 2 qq11 15 rfl rfl) qq76 qq10 _ (Tropic.Mag.plus _ _ _ _ qq85 _ qq87)
                                               (@Tropic.checked qq5 qq14 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ qq88 :) :); have qq90 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq5 qq14 5 qq13 15 rfl rfl) qq89 :);
                                               have qq91 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) qq90 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8)))
                                               (Tropic.Lin.ofGood _ _ _ qq2 _ _ _ qq35 qq36) :); have qq92 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq5 qq14 _ qq2 _ (@Tropic.Lin.radd qq5 qq14 _ _ qq35 qq13 _
                                               (Tropic.spot_intro qq5 qq14 5 qq13 15 rfl rfl) qq2 _ (Tropic.spot_intro qq5 qq14 3 qq2 15 rfl rfl) (@Tropic.Op.subRow qq5 qq2 qq13))) _ qq91 :); have qq96 := (fun
                                               (qq93 : Tropic.Good qq5 true true qq2) => have qq94 := (Tropic.Step.sign_zero qq5 qq2 (And.left (cost pool)) qq93 :); (Tropic.Step.cmp_link _ _ _ _ qq72
                                               (Tropic.Step.cmp_z _ _ _ _ qq76) qq94 :) :); (Tropic.Lin.finish qq5 qq14 true qq2 true (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.spot_intro qq5 qq14 3 qq2 15 rfl rfl) (Tropic.Pack.plus
                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))))) qq92 0 (@Tropic.checked qq5 qq14 _ 15 rfl rfl) qq96 :) :);
                                               have qq99 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro qq5 qq14 3 qq2 15 rfl rfl) qq98 :); have qq103 := (fun (qq70 : ¬Tropic.Cmp qq5 qq19 qq11 qq12) =>
                                               have qq100 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq5 qq14 0 qq12 15 rfl rfl) qq70 :); have qq101 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 15 3))) qq99 (Tropic.Pack.spot (Nat.pow 15 0)) qq100 :); (Tropic.Lin.finish qq5 qq14 false qq11 true (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.spot_intro qq5 qq14 2 qq11 15 rfl rfl)
                                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 15 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Lin.plus _ _ _ _ _ qq71 _ qq101) 0
                                               (@Tropic.checked qq5 qq14 _ 15 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ qq76) :) :); have qq104 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq103)
                                               (Tropic.Step.cmp_z _ _ _ _ qq76) :); have qq105 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 15 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 15 rfl rfl) qq69 qq104 _
                                               (@Tropic.Mag.plus qq5 qq14 _ _ (@Tropic.Mag.strong qq5 qq14 _ qq75 qq6 _ (Tropic.spot_intro qq5 qq14 1 qq6 15 rfl rfl) qq11 _ (Tropic.spot_intro qq5 qq14 2 qq11 15 rfl rfl) qq76 qq10) _
                                               (@Tropic.Mag.weak qq5 qq14 _ qq19 qq11 _ (Tropic.spot_intro qq5 qq14 2 qq11 15 rfl rfl) qq12 _ (Tropic.spot_intro qq5 qq14 0 qq12 15 rfl rfl) (Classical.byContradiction qq103)
                                               (Tropic.Step.cmp_z _ _ _ _ qq76) (Tropic.Mag.twoMark qq5 (Scale.v G)))) (@Tropic.checked qq5 qq14 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ qq105 :)
                                             exact Classical.byContradiction qq106)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qqi1
   let qq2 := Ray.pair (on g (path d b q s N)) Z
   let qq3 := cash pool G * qq2
   have qq4 := @instSmallBankOfDeep _ qqi1
   let qq5 := Scale.sum fun i => Ray.pair (on g (atom d b q s i)) Z
   let qq6 := cash pool G * qq5
   have qq8 := @Scale.instIsStrictOrderedRingR G
   let qq9 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := qq8 }
   let qq10 := qq2 - Scale.sum fun i => Ray.pair (on g (atom d b q s i)) Z
   let qq12 := qq3 - qq6
   let qq13 := Scale.res G pool.val
   let qq14 := Tropic.Op.mul qq9 qq13 qq10
   let qq16 := Scale.res G (Scale.v polish)
   let qq17 := Tropic.Step.one qq9
   have qq19 := @Iff.mp _ (¬Tropic.Cmp qq9 qq16 qq17 qq10) (@Iff.refl _) (@Bay.Score.eq _ _ _ _ _ _ _ qq4 _ _ score _ z)
   let qq20 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup qq9) qq2 (nat_lit 1) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup qq9))
   have qq21 := @Cash.Proof.epsL (Scale.R G) (Tropic.X.NF.setup qq9) qq20
   have qq22 := @Cash.Proof.preL _ (Tropic.X.NF.setup qq9) qq13 _ _ _ 1 qq21
   have qq23 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq9) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq22 (@Eq.refl Bool true)
   let qq24 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup qq9) qq5 (nat_lit 1) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup qq9))
   have qq25 := @Cash.Proof.epsL (Scale.R G) (Tropic.X.NF.setup qq9) qq24
   have qq26 := @Cash.Proof.preL _ (Tropic.X.NF.setup qq9) qq13 _ _ _ 1 qq25
   have qq27 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq9) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq26 (@Eq.refl Bool true)
   let qq28 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup qq9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup qq9) qq13 (nat_lit 1) qq20)
   let qq29 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup qq9) qq13 (nat_lit 1) qq24
   have qq30 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup qq9) qq28 (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup qq9) (⟨0, 1, 0⟩) qq29)
   have qq31 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq9) _ _ _ _ _ _ qq23 qq27 qq30
   have qq32 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup qq9) qq24 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let qq33 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup qq9) (⟨1, 0, 0⟩) qq20
   have qq34 := @Cash.Proof.azr (Scale.R G) (Tropic.X.NF.setup qq9) qq33
   have qq35 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq9) _ _ _ _ _ qq32 qq34
   have qq36 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq9 qq2 qq5) (Tropic.X.NF.atom qq9 qq2) (Tropic.X.NF.atom qq9 qq5) qq35
   have qq37 := Tropic.X.NF.mul _ qq13 qq10 qq14 _ _ _ (@Eq.refl (Scale.R G) qq14) (Tropic.X.NF.atom qq9 qq13) qq36 qq31
   let qq38 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup qq9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup qq9) qq13 (nat_lit 1) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup qq9)))
   have qq39 := Tropic.X.NF.mul qq9 qq13 qq2 qq3 qq38 qq33 qq28 rfl (Tropic.X.NF.atom qq9 qq13) (Tropic.X.NF.atom qq9 qq2) qq23
   have qq40 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq9) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq26 rfl
   have qq41 := Tropic.X.NF.mul qq9 qq13 qq5 qq6 qq38 (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup qq9) (⟨1, 0, 0⟩) qq24) (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup qq9) (⟨1, 0, 0⟩) qq29) rfl (Tropic.X.NF.atom qq9 qq13)
     (Tropic.X.NF.atom qq9 qq5) qq40
   have qq42 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup qq9) qq29 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq43 := @Cash.Proof.azr (Scale.R G) (Tropic.X.NF.setup qq9) qq28
   have qq44 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq9) _ _ _ _ _ qq42 qq43
   have qq45 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq9 qq3 qq6) qq39 qq41 qq44
   let qq53 : (Tropic.Basis qq9) := { base := 13, env := Tropic.fork qq9 1 (Tropic.fork qq9 0 (fun h => qq10) fun h => qq17) (Tropic.fork qq9 2 (fun h => qq12) (Tropic.fork qq9 3 (fun h => qq13) fun h => qq14)) }
   have qq54 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq9 qq53 1 qq17 13 rfl rfl)
   have qq55 := Tropic.Mag.ofUnit _ _ qq16 _ (Tropic.Mag.negUnit _ _ _ qq54)
   have qq68 := Tropic.checked qq9 qq53 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 1))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))))) 13 rfl rfl
   have qq70 := fun (qq1 : ¬AlmostEq (peak G) qq3 qq6) => have qq18 := (fun (qq15 : ¬Tropic.Cmp qq9 qq16 qq17 qq12) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq15) :); have qq48 := (fun (qq11 : ¬Tropic.Cmp qq9 (Tropic.Step.two qq9) qq12 qq14) =>
     have qq46 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.small _ false _ false _ _ qq37 qq11) qq45 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq18) (Tropic.Step.cmp_z _ _ _ _ qq19) qq46 :) :);
     have qq49 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq18) (Tropic.Step.cmp_z _ _ _ _ qq19) :); have qq52 := (fun (qq7 : Tropic.Good qq9 false false qq10) =>
     have qq50 := (Tropic.Step.prod_right qq9 qq13 qq10 qq14 rfl qq7 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq48) qq49 qq50 :) :); have qq56 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro qq9 qq53 1 qq17 13 rfl rfl) _ _ (Tropic.spot_intro qq9 qq53 2 qq12 13 rfl rfl) (Classical.byContradiction qq18) (Tropic.Step.cmp_z _ _ _ _ qq19) (Tropic.Mag.rootMark qq9 qq16) :); have qq60 := (fun
     (qq57 : Tropic.Good qq9 false false qq13) => have qq58 := (Tropic.Step.prod_left qq9 qq13 qq10 qq14 rfl qq57 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq48) qq49 qq58 :) :); have qq61 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro qq9 qq53 3 qq13 13 rfl rfl) _ _ (Tropic.spot_intro qq9 qq53 1 qq17 13 rfl rfl) low qq60 (Tropic.Mag.rootMark qq9 qq16) :); have qq62 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq9 qq53 2 qq12 13 rfl rfl) _ _
     (Tropic.spot_intro qq9 qq53 4 qq14 13 rfl rfl) (Classical.byContradiction qq48) qq49 (Tropic.Mag.twoMark qq9 qq16) :); have qq63 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq48) qq49 :);
     have qq64 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq9 qq53 3 qq13 13 rfl rfl) _ _ (Tropic.spot_intro qq9 qq53 0 qq10 13 rfl rfl) _ _ (Tropic.spot_intro qq9 qq53 4 qq14 13 rfl rfl) (@Eq.refl (Scale.R G) qq14) qq63 :);
     have qq65 := (Tropic.Mag.ofUnit qq9 qq53 qq16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) qq64 :);
     have qq66 := (Tropic.Mag.plus _ _ _ _ qq61 _ (Tropic.Mag.plus _ _ _ _ qq65 _ qq62) :); have qq67 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq55 _ qq56) _ qq66 :); have qq69 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro qq9 qq53 0 qq10 13 rfl rfl) _ _ (Tropic.spot_intro qq9 qq53 1 qq17 13 rfl rfl) qq19 qq52 _ qq67 qq68 :); (Tropic.Mag.finish _ _ qq69 :)
   exact Classical.byContradiction qq70)

theorem Plays.V_pair (p : d.Plays) (b s) (z : d.bay.Cal Z) :
    (d.Vane b s).pair Z =ₐ[peak G] ravg (fun i => (d.Wind (ipair b i) s).pair Z) := by
  simpa [Vane,atom,Wind] using p.avg b spread s dry z

variable (d)

theorem a_zero (u s) : d.a u (entr 0) s = 0 := by
  unfold a
  set R := d.x _ _
  (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), Obj.Flag.rescore (R.val w) (dial G (entr 0) s).run (dial G (entr 0) s).mono (dial G (entr 0) s).mod (dial G (entr 0) s).legal = 0 from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      have q1 := @id (∀ (w : NSA.Obj.El E.Ω), (Ray.bend R (dial G (entr 0) s)).val w = Ray.val 0 w) q0
      exact Ray.pilot_eq _ _ q1)); intro w; (suffices q0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → (dial G (entr 0) s).run x = 0 from (by
                                                set_option backward.isDefEq.respectTransparency false in
                                                rename_i qi1
                                                have q1 := @Obj.Stage.Eval.x G κ C (E.V w) (R.val w) (R.val w) (Obj.stageOf (R.val w) (R.val w))
                                                have q2 := Obj.Stage.Eval.rescore q1 _ (@Curve.mono G (dial G (entr 0) s)) (@Curve.mod G (dial G (entr 0) s)) (@Curve.legal G (dial G (entr 0) s))
                                                have q3 := @Obj.Stage.Eval.zero G κ C (E.V w) (R.val w) (R.val w) (Obj.stageOf (R.val w) (R.val w))
                                                exact Obj.Stage.finish _ (Obj.Stage.Two.goal (Obj.Stage.Eval.eq_iff q2 q3)) q0))
  intros; simp [dial,effect,val_entr (x:=0) (by (set_option backward.isDefEq.respectTransparency false in
                                                 let q3 := fixed ℝ
                                                 have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                 let q5 : Tropic.Kit := { K := NSA.Obj.El q3, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                 let q6 := Q 503600000
                                                 let q7 : (Hy ℝ) := hintCast 0
                                                 let q8 := |q7|
                                                 let q9 := Tropic.Op.sub q5 q8 q7
                                                 let q10 := Tropic.Step.zero q5
                                                 have q11 := Tropic.Op.aliasEq q5 q7 q10 Cash.NSARules.int_zero
                                                 have q12 := @Cash.Proof.mzr (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q3)
                                                   (Tropic.X.NF.setup q5)))
                                                 have q13 := Tropic.X.NF.scale q5 q10 q7 (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5)) (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5)) 0 1 0 0 rfl q11 rfl q12
                                                 let q14 := @Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q8 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q5))
                                                 let q15 := @Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q14
                                                 have q16 := @Cash.Proof.azr (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q15
                                                 have q17 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q8 q7) (Tropic.X.NF.atom q5 q8) q13 q16
                                                 have q18 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 let q20 : (Hy ℝ) := hintCast |0|
                                                 let q21 : (Hy ℝ) := hintCast (hnatCast cap)
                                                 have q22 := Tropic.Op.aliasEq q5 q20 q8 (Cash.NSARules.int_abs 0)
                                                 have q23 := @Cash.Proof.epsL (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q14
                                                 have q24 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q23 rfl
                                                 have q25 := Tropic.X.NF.scale q5 q8 q20 q15 q15 0 1 0 0 rfl q22 (Tropic.X.NF.atom q5 q8) q24
                                                 let q26 : (Hy ℝ) := hnatCast (QN 503600000)
                                                 have q27 := Tropic.Op.aliasEq q5 q21 q26 (Cash.NSARules.int_nat cap)
                                                 let q28 := @Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q26 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q5))
                                                 have q29 := @Cash.Proof.epsL (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q28
                                                 have q30 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q29 (@Eq.refl Bool true)
                                                 let q31 := @Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q28
                                                 have q32 := Tropic.X.NF.scale q5 q26 q21 q31 q31 0 1 0 0 (@Eq.refl Bool true) q27 (Tropic.X.NF.atom q5 q26) q30
                                                 have q33 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q28 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                 have q34 := @Cash.Proof.azl (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q15
                                                 have q35 := @Cash.Proof.left0 (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q28) q15 q31 (@Cash.Proof.z (NSA.Obj.El q3)
                                                   (Tropic.X.NF.setup q5)) q15 q33 q34
                                                 have q36 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q20 q21) q25 q32 q35
                                                 have q41 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q6 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3)
                                                   (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                 have q42 := @Cash.Proof.azr (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q31
                                                 let q43 := @Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q6 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3)
                                                   (Tropic.X.NF.setup q5)))
                                                 have q44 := @Cash.Proof.left1 (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q31 q43 (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q3)
                                                   (Tropic.X.NF.setup q5) q6 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q3) (Tropic.X.NF.setup q5)))) (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5)) q31 q41 q42
                                                 have q45 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q26 q6) (Tropic.X.NF.atom q5 q26) (Tropic.X.NF.atom q5 q6) q44
                                                 have q46 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q26 q6) (@QN_cast _))
                                                 have q47 := @Cash.Proof.ajs (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q15 q43
                                                 have q48 := @Cash.Proof.azl (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (@Cash.Proof.node (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q43 q15)
                                                 have q49 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q33 q47 q48
                                                 have q51 := @Cash.Proof.cLeaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                 have q52 := @Cash.Proof.azr (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q43
                                                 have q53 := @Cash.Proof.right1 (NSA.Obj.El q3) (Tropic.X.NF.setup q5) q43 q15 (@Cash.Proof.leaf (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q14) (@Cash.Proof.z (NSA.Obj.El q3)
                                                   (Tropic.X.NF.setup q5)) q43 q51 q52
                                                 have q59 := fun (q57 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 q10 q6) (@And.left _ _ (@Q_large _))
                                                   (Tropic.Step.of_zero q5 q6 true q57)
                                                 let q60 := Tropic.Op.neg q5 q7
                                                 have q61 := @Cash.Proof.azl (NSA.Obj.El q3) (Tropic.X.NF.setup q5) (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5))
                                                 have q62 := Tropic.X.NF.sub _ q10 _ _ (@Cash.Proof.z (NSA.Obj.El q3) (Tropic.X.NF.setup q5)) _ _ (Tropic.Op.negRow q5 q7) rfl q13 q61
                                                 have q63 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q8 q60) (Tropic.X.NF.atom q5 q8) q62 q16
                                                 have q64 := Tropic.X.D.good _ true q9 false _ _ q63 (Tropic.Op.maxY q5 q7 q60)
                                                 have q70 := fun (q1 : @Not (@LE.le (Hy ℤ) _ (|0|) (hnatCast cap))) => have q39 := (fun (q37 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 q20 q21)) => q1 (@Iff.mpr _ _
                                                   (@Tropic.X.Map.weak q5 _ _ _ _) (@Tropic.Step.sign_cover q5 _ q37)) :); have q40 := (Tropic.X.D.good _ _ q6 _ _ _ q36 (Classical.byContradiction q39) :);
                                                   have q50 := (Tropic.X.D.plus _ _ _ _ _ _ q40 (Tropic.X.D.good _ _ q6 _ _ _ q45 q46) q49 :); have q56 := (fun (q2 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q6 q9) =>
                                                   have q19 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q17 q2) q18 :); have q54 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q19 q50 q53)
                                                   (Tropic.X.NF.atom q5 q6) q41 :); (@Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 q10 q6) (@And.left _ _ (@Q_large _)) q54 :) :);
                                                   have q65 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q56) q59 :); have q66 := (Tropic.Step.of_zero _ (Tropic.Op.sub q5 q8 q60) true (Tropic.Op.maxComp q5 q7 q60 q65) :);
                                                   have q67 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q9 _ _ _ q63 q66) q18 :); have q68 := (Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ q64 q17)
                                                   (Tropic.X.D.doneNeg _ _ _ _ _ q67 q17 q51) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q56) q59 q68 :)
                                                 exact Classical.byContradiction q70))]

set_option maxHeartbeats 4000000 in
theorem a_one (u s) : d.a u (entr 1) s = d.x u s := by
  have v := val_entr (x:=1) (by (set_option backward.isDefEq.respectTransparency false in
                                 let q2 := fixed ℝ
                                 have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                 let q4 : Tropic.Kit := { K := NSA.Obj.El q2, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                 let q5 := Tropic.Step.zero q4
                                 let q6 := Q 503600000
                                 let q8 := Tropic.Step.one q4
                                 have q10 := fun (q7 : ¬Tropic.Good q4 true false q8) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q7)
                                 have q11 := Tropic.X.D.good _ _ q6 _ q8 _ (Tropic.X.NF.one q4) (Classical.byContradiction q10)
                                 let q12 : (Hy ℝ) := hintCast 1
                                 let q13 := |q12|
                                 have q14 := Tropic.Op.aliasEq q4 q12 q8 Cash.NSARules.int_one
                                 have q15 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q4) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q4))
                                 have q16 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q15 rfl
                                 let q17 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q4))
                                 have q18 := Tropic.X.NF.scale q4 q8 q12 q17 q17 0 1 0 0 rfl q14 (Tropic.X.NF.one q4) q16
                                 have q19 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q4) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q4)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q20 := Tropic.X.NF.sub _ q5 _ _ (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q4)) _ _ (Tropic.Op.negRow q4 q12) rfl q18 q19
                                 let q21 := Tropic.Op.neg q4 q12
                                 have q22 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q4) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q4)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 let q23 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q4) q13 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q4))
                                 let q24 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q23
                                 have q25 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q4) q24
                                 have q26 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q22 q25
                                 have q27 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q13 q21) (Tropic.X.NF.atom q4 q13) q20 q26
                                 let q29 := Tropic.Op.sub q4 q13 q12
                                 have q30 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q19 q25
                                 let q31 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q4))
                                 have q32 := Tropic.X.NF.sub q4 q13 q12 q29 q24 q17 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q4) q31 q24) (Tropic.Op.subRow q4 q13 q12) (Tropic.X.NF.atom q4 q13) q18 q30
                                 have q33 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q4) q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q34 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q4) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q4))
                                 have q35 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q19 q33 q34
                                 let q37 : (Hy ℝ) := hnatCast (QN 503600000)
                                 have q38 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q4) q6 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q4)))
                                   (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 let q39 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q4) q37 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q4))
                                 let q40 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q39
                                 have q41 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q4) q40
                                 have q42 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q38 q41
                                 have q43 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q37 q6) (Tropic.X.NF.atom q4 q37) (Tropic.X.NF.atom q4 q6) q42
                                 have q44 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q37 q6) (@QN_cast _))
                                 let q45 : (Hy ℝ) := hintCast |1|
                                 let q46 : (Hy ℝ) := hintCast (hnatCast cap)
                                 have q47 := Tropic.Op.aliasEq q4 q45 q13 (Cash.NSARules.int_abs 1)
                                 have q48 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q4) q23
                                 have q49 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q48 rfl
                                 have q50 := Tropic.X.NF.scale q4 q13 q45 q24 q24 0 1 0 0 rfl q47 (Tropic.X.NF.atom q4 q13) q49
                                 have q51 := Tropic.Op.aliasEq q4 q46 q37 (Cash.NSARules.int_nat cap)
                                 have q52 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q4) q39
                                 have q53 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q52 (@Eq.refl Bool true)
                                 have q54 := Tropic.X.NF.scale q4 q37 q46 q40 q40 0 1 0 0 (@Eq.refl Bool true) q51 (Tropic.X.NF.atom q4 q37) q53
                                 have q55 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q4) q39 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 let q56 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q39
                                 have q57 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q4) q56 q24 q40 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q4)) q24 q55 q25
                                 have q58 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q45 q46) q50 q54 q57
                                 let q59 := Tropic.Op.sub q4 q45 q46
                                 have q60 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q4) q56
                                 have q61 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q4) q31 q56 q17 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q4)) q56 q19 q60
                                 have q62 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q4) q56 q24
                                 have q63 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q4) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q4) q31 q56) q24 q17 q56 (@Cash.Proof.node (NSA.Obj.El q2)
                                   (Tropic.X.NF.setup q4) q56 q24) q61 q62
                                 have q64 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q59 q8) q58 (Tropic.X.NF.one q4) q63
                                 have q65 := Tropic.X.Map.gap q4 (Hy ℤ) Cash.NSARules.instEmbeddingElFixedIntReal (|1|) (hnatCast cap) rfl
                                 have q70 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q4) q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 let q71 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q4) q6 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q4)))
                                 have q72 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q4) q71 q31
                                 let q73 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q4) q31 q71
                                 have q74 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q4) q73
                                 have q75 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q72 q70 q74
                                 have q76 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q4) q73 q24
                                 have q77 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q75 q76
                                 have q79 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q4) q71
                                 have q80 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q4) q31 q71 q17 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q4)) q71 q22 q79
                                 have q81 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q4) q23 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q82 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q4) q71
                                 let q83 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q23
                                 have q84 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q4) q17 q83 q73 q24 q71 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q4)) q71 q80 q81 q82
                                 have q90 := fun (q88 : Tropic.Good q4 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q4 true true q6) (Tropic.Op.ltNot q4 q5 q6) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q4 q6 true q88)
                                 have q93 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q22 q33 q34
                                 have q95 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q4) q83
                                 have q96 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q4) q31 q83 q17 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q4)) q83 q22 q95
                                 have q102 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q55 q82
                                 have q103 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q4) q71 q24
                                 have q104 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q4) q56 q24 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q4) q71 q40) q71 (@Cash.Proof.node (NSA.Obj.El q2)
                                   (Tropic.X.NF.setup q4) q71 q24) q102 q103
                                 have q106 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q81 q82
                                 have q110 := fun (q1 : @Not (@LE.le (Hy ℤ) _ (|1|) (hnatCast cap))) => have q68 := (fun (q66 : Tropic.Good q4 true true q59) => q1 (@Iff.mpr _ _ (@Tropic.X.Map.weak q4 _ _ _ _) q66) :);
                                   have q69 := (Tropic.X.D.good _ true q6 false _ _ q64 (Tropic.X.Gap.pos _ _ q65 q68) :); have q78 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.good _ _ q6 _ _ _ q43 q44) q69 q77 :); have q87 := (fun
                                   (q28 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) q6 q29) => have q36 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q32 q28) q35 :); have q85 := (Tropic.X.D.doneNeg _ _ _ _ _
                                   (Tropic.X.D.plus _ _ _ _ _ _ q36 q78 q84) (Tropic.X.NF.atom q4 q6) q38 :); (@Iff.mp (0 < q6) (¬Tropic.Good q4 true true q6) (Tropic.Op.ltNot q4 q5 q6) (@And.left _ _ (@Q_large _)) q85 :) :);
                                   have q91 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q87) q90 :); have q92 := (Tropic.Step.of_zero _ (Tropic.Op.sub q4 q13 q21) true (Tropic.Op.maxComp q4 q12 q21 q91) :);
                                   have q94 := (Tropic.X.D.negate q4 true q6 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q4) q17 q24) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q4) q31 q83)
                                   (Tropic.X.D.good _ _ q6 _ _ _ q27 q92) q93 :); have q97 := (Tropic.X.D.plus q4 true q6 q17 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q4) q31 q83) q83 q11 q94 q96 :); have q100 := (fun
                                   (q98 : ¬Tropic.Good q4 true false q59) => q1 (@Iff.mpr _ _ (@Tropic.X.Map.weak q4 _ _ _ _) (@Tropic.Step.sign_cover q4 q59 q98)) :); have q101 := (Tropic.X.D.good _ _ q6 _ _ _ q58
                                   (Classical.byContradiction q100) :); have q105 := (Tropic.X.D.plus _ _ _ _ _ _ q101 (Tropic.X.D.good _ _ q6 _ _ _ q43 q44) q104 :); have q107 := (Tropic.X.D.plus q4 true q6 q83 (@Cash.Proof.node
                                   (NSA.Obj.El q2) (Tropic.X.NF.setup q4) q71 q24) q71 q97 q105 q106 :); have q108 := (Tropic.X.D.doneNeg _ _ _ _ _ q107 (Tropic.X.NF.atom q4 q6) q38 :);
                                   (@Iff.mp (0 < q6) (¬Tropic.Good q4 true true q6) (Tropic.Op.ltNot q4 q5 q6) (@And.left _ _ (@Q_large _)) q108 :)
                                 exact Classical.byContradiction q110))
  unfold a
  rw [show side (entr 1) s = s by simp [side,v]]
  (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), Obj.Flag.rescore ((x d u s).val w) (dial G (entr 1) s).run (dial G (entr 1) s).mono (dial G (entr 1) s).mod (dial G (entr 1) s).legal = (x d u s).val w from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      have q1 := @id (∀ (w : NSA.Obj.El E.Ω), (Ray.bend (x d u s) (dial G (entr 1) s)).val w = (x d u s).val w) q0
      exact Ray.pilot_eq _ _ q1)); intro w; (suffices q0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → (dial G (entr 1) s).run x = x from (by
                                                set_option backward.isDefEq.respectTransparency false in
                                                rename_i qi1
                                                have q1 := @Obj.Stage.Eval.x G κ C (E.V w) ((x d u s).val w) ((x d u s).val w) (Obj.stageOf ((x d u s).val w) ((x d u s).val w))
                                                have q2 := Obj.Stage.Eval.rescore q1 _ (@Curve.mono G (dial G (entr 1) s)) (@Curve.mod G (dial G (entr 1) s)) (@Curve.legal G (dial G (entr 1) s))
                                                exact Obj.Stage.finish _ (Obj.Stage.Two.goal (Obj.Stage.Eval.eq_iff q2 q1)) q0))
  intros; simp [dial,effect,v]

variable {d}

theorem Plays.M_pair (p : d.Plays) (b s) (z : d.bay.Cal Z) :
    (d.M b s).pair Z =ₐ[peak G] ravg (fun i => (d.X (ipair b i) s).pair Z) := by
  simpa [M,atom,a_one,X] using p.avg b (linear ones) s cool z

def square (x : ℝˢ) := min |x| clip ^ 2

def wallop (G : Scale) [Deep G] (s : Bit) : Curve G where
  run x := dry.val * effect variance s (K*x)
  mono := fun _ _ h => mul_le_mul_of_nonneg_left
    (effect_mono _ _ (mul_le_mul_of_nonneg_left h (by (set_option backward.isDefEq.respectTransparency false in
                                                       have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                       let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                       let q5 := Q 507000000
                                                       have q7 := fun (q2 : ¬Tropic.Good q4 true false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _ (@Q_large _))
                                                         (Tropic.Step.sign_cover _ _ q2)
                                                       have q8 := fun (q1 : ¬0 ≤ K) => q1 (Classical.byContradiction q7)
                                                       exact Classical.byContradiction q8)))) dry.nn
  mod := by
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q4 := dry.val
     have q7 := @Nat.le_of_ble_eq_true (Nat.succ 507000000) 509000000 rfl
     have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q9 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
     let q10 := Q 507000000
     let q11 := Tropic.Step.one q9
     have q12 := @Iff.mp _ (¬Tropic.Cmp q9 q10 (Q 509000000) q11) (@Iff.refl _) (Q_gap q7)
     have q13 := Tropic.Step.cmp_link q9 (Scale.v polish) (Q 509000000) q11 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q12)
     have q17 := @Nat.le_of_ble_eq_true (Nat.succ 507000000) 510000000 rfl
     have q18 := @Iff.mp _ (¬Tropic.Cmp q9 q10 (Q 510000000) q11) (@Iff.refl _) (Q_gap q17)
     have q19 := Tropic.Step.cmp_link q9 (Scale.v G) (Q 510000000) q11 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q18)
     have q20 := Tropic.spot_intro q9 ({ base := 7, env := Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q11) fun h => Q 510000000) (Tropic.fork q9 2 (fun h => q10) fun h => Tropic.Step.cost q9 q10) }) 0 q11 7 rfl rfl
     have q21 := Tropic.spot_intro q9 ({ base := 7, env := Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q11) fun h => Q 510000000) (Tropic.fork q9 2 (fun h => q10) fun h => Tropic.Step.cost q9 q10) }) 1 (Q 510000000) 7 rfl rfl
     have q22 := Tropic.Mag.weak _ _ _ _ _ _ q21 _ _ q20 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q18) (@Tropic.Mag.rightMark q9 _ q10 _ (@Tropic.Mag.rootMark q9 _))
     have q23 := Tropic.checked q9 ({ base := 7, env := Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q11) fun h => Q 510000000) (Tropic.fork q9 2 (fun h => q10) fun h => Tropic.Step.cost q9 q10) }) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
     have q24 := Tropic.Mag.forceOut _ _ _ _ _ _ q20 _ _ q21 q18 q19 _ q22 q23
     have q27 := fun (q25 : Tropic.Good q9 false false q10) => @Iff.mp (0 < q10) (¬Tropic.Good q9 true true q10) (Tropic.Op.ltNot q9 (Tropic.Step.zero q9) q10) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q9 q10 true q25)
     let q28 := Tropic.Step.two q9
     have q29 := Tropic.spot_intro q9 ({ base := 7, env := Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q11) fun h => Q 510000000) (Tropic.fork q9 2 (fun h => q10) fun h => Tropic.Step.cost q9 q10) }) 2 q10 7 rfl rfl
     have q30 := Tropic.spot_intro q9 ({ base := 7, env := Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q11) fun h => Q 510000000) (Tropic.fork q9 2 (fun h => q10) fun h => Tropic.Step.cost q9 q10) }) 3 (Tropic.Step.cost q9 q10) 7 rfl rfl
     have q31 := Tropic.Mag.twoMark q9 (Tropic.Mag.join q9 q10 (Scale.v G))
     have q32 := Tropic.Mag.weak _ _ _ q28 _ _ q29 _ _ q30 (Tropic.Step.cost_lb q9 q10) q27 q31
     have q33 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q9 _ _ q10 _ (@Tropic.spot_intro q9 _ 3 _ 7 rfl rfl) (@Tropic.Mag.leftMark q9 _ q10 _ (@Tropic.Mag.rootMark q9 _))) _ q32
     have q34 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 _ _ _ (@Tropic.Mag.ofOne q9 _ _ q20)) _ q33
     have q37 := fun (q16 : ¬Grow (Scale.v G) K 1) => have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _ q20 _ _ (@Tropic.spot_intro q9 _ 2 q10 7 rfl rfl) q16 q19 _ q34 (@Tropic.checked q9 _ _ 7 rfl rfl) :);
       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q24 q35) :)
     have q74 := fun (q71 : (Tropic.Good q9 false false (K ^ 2) :)) => have q72 := (Tropic.Step.of_zero q9 q10 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q9 q10 _ 1 (@Eq.refl (NSA.Obj.El (fixed ℝ)) (K ^ 2 :))) q71) :);
       (@Iff.mp (0 < q10) (¬Tropic.Good q9 true true q10) (Tropic.Op.ltNot q9 (Tropic.Step.zero q9) q10) (@And.left _ _ (@Q_large _)) q72 :)
     have q80 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q9 q4 _) dry_val)
     have q101 : (∀ ⦃q1 : NSA.Obj.El (fixed ℝ)⦄, Scale.Mod G q1 → Scale.Mod G (q4 * effect variance s (K * q1))) := fun ⦃q1 : NSA.Obj.El (fixed ℝ)⦄ (q2 : Scale.Mod G q1) => let q5 := (effect variance s (K * q1) :); let q6 := (q4 * q5 :);
       have q14 := (Tropic.spot_intro q9 (({ base := 21, env := Tropic.fork q9 3 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q11) fun h => q6) (Tropic.fork q9 2 (fun h => q4) fun h => q5)) (Tropic.fork q9 5 (Tropic.fork q9 4 (fun h =>
       q10) fun h => K ^ 2) (Tropic.fork q9 6 (fun h => (K ^ 2)⁻¹) fun h => Tropic.Op.sub q9 q4 (K ^ 2)⁻¹)) } : (Tropic.Basis q9)) :) 0 q11 21 rfl rfl :); have q15 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.ofOne _ _ _ q14) :);
       have q39 := (Tropic.spot_intro q9 ({ base := 11, env := Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q11) (Tropic.fork q9 1 (fun h => Q 510000000) fun h => K * q1)) (Tropic.fork q9 3 (fun h => q10) (Tropic.fork q9 4 (fun h => q1)
       fun h => Tropic.Step.cost q9 q10)) }) 0 q11 11 rfl rfl :); have q40 := (Tropic.spot_intro q9
       ({ base := 11, env := Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q11) (Tropic.fork q9 1 (fun h => Q 510000000) fun h => K * q1)) (Tropic.fork q9 3 (fun h => q10) (Tropic.fork q9 4 (fun h => q1) fun h =>
       Tropic.Step.cost q9 q10)) }) 1 (Q 510000000) 11 rfl rfl :); have q41 := (Tropic.Mag.weak _ _ _ _ _ _ q40 _ _ q39 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q18) (@Tropic.Mag.rightMark q9 _ q10 _ (@Tropic.Mag.rootMark q9 _)) :);
       have q42 := (Tropic.checked q9 ({ base := 11, env := Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q11) (Tropic.fork q9 1 (fun h => Q 510000000) fun h => K * q1)) (Tropic.fork q9 3 (fun h => q10) (Tropic.fork q9 4 (fun h => q1)
       fun h => Tropic.Step.cost q9 q10)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 11 1))))) 11 rfl rfl :); have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _ q39 _ _ q40 q18 q19 _ q41 q42 :); have q50 := (Tropic.spot_intro q9
       ({ base := 11, env := Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q11) (Tropic.fork q9 1 (fun h => Q 510000000) fun h => K * q1)) (Tropic.fork q9 3 (fun h => q10) (Tropic.fork q9 4 (fun h => q1) fun h =>
       Tropic.Step.cost q9 q10)) }) 3 q10 11 rfl rfl :); have q51 := (Tropic.spot_intro q9 ({ base := 11, env := Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q11) (Tropic.fork q9 1 (fun h => Q 510000000) fun h => K * q1)) (Tropic.fork q9 3
       (fun h => q10) (Tropic.fork q9 4 (fun h => q1) fun h => Tropic.Step.cost q9 q10)) }) 4 q1 11 rfl rfl :); have q52 := (Tropic.spot_intro q9
       ({ base := 11, env := Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q11) (Tropic.fork q9 1 (fun h => Q 510000000) fun h => K * q1)) (Tropic.fork q9 3 (fun h => q10) (Tropic.fork q9 4 (fun h => q1) fun h =>
       Tropic.Step.cost q9 q10)) }) 2 (K * q1) 11 rfl rfl :); have q55 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q9 _ _ q10 _ (@Tropic.spot_intro q9 _ 5 _ 11 rfl rfl) (@Tropic.Mag.leftMark q9 _ q10 _ (@Tropic.Mag.rootMark q9 _))) _
       (@Tropic.Mag.weak q9 _ _ q28 q10 _ q50 _ _ (@Tropic.spot_intro q9 _ 5 _ 11 rfl rfl) (Tropic.Step.cost_lb q9 q10) q27 q31) :); have q59 := (fun (q38 : ¬Grow (Scale.v G) (K * q1) 1) => have q47 := (fun
       (q44 : Tropic.Good q9 false false q1) => have q45 := (Tropic.Step.prod_right q9 q10 q1 (K * q1) rfl q44 :); (Tropic.Step.cmp_z q9 (Scale.v G) (K * q1) q11 q38 q45 :) :); have q48 := (Tropic.Mag.weak _ _ _ _ _ _
       (@Tropic.spot_intro q9 _ 4 q1 11 rfl rfl) _ _ q39 q2 q47 (@Tropic.Mag.rightMark q9 _ q10 _ (@Tropic.Mag.rootMark q9 _)) :); have q49 := (Tropic.Step.cmp_z q9 (Scale.v G) (K * q1) q11 q38 :);
       have q53 := (Tropic.Mag.ofMul _ _ _ _ q50 _ _ q51 _ _ q52 (@Eq.refl (NSA.Obj.El (fixed ℝ)) (K * q1)) q49 :); have q54 := (Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q9 q10 (Scale.v G)) _ q53 :); have q56 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.plus _ _ _ _ q54 _ q48) _ q55 :); have q57 := (Tropic.Mag.forceOut _ _ _ _ _ _ q39 _ _ (@Tropic.spot_intro q9 _ 2 _ 11 rfl rfl) q38 q19 _ q56 (@Tropic.checked q9 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _
       (Tropic.Mag.joinOut _ _ _ _ q43 q57) :) :); have q60 := (effect_mod variance s (Classical.byContradiction q37) (Classical.byContradiction q59) :); have q67 := (Tropic.spot_intro q9
       (({ base := 21, env := Tropic.fork q9 3 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q11) fun h => q6) (Tropic.fork q9 2 (fun h => q4) fun h => q5)) (Tropic.fork q9 5 (Tropic.fork q9 4 (fun h => q10) fun h => K ^ 2)
       (Tropic.fork q9 6 (fun h => (K ^ 2)⁻¹) fun h => Tropic.Op.sub q9 q4 (K ^ 2)⁻¹)) } : (Tropic.Basis q9)) :) 4 q10 21 rfl rfl :); have q68 := (Tropic.spot_intro q9
       (({ base := 21, env := Tropic.fork q9 3 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q11) fun h => q6) (Tropic.fork q9 2 (fun h => q4) fun h => q5)) (Tropic.fork q9 5 (Tropic.fork q9 4 (fun h => q10) fun h => K ^ 2)
       (Tropic.fork q9 6 (fun h => (K ^ 2)⁻¹) fun h => Tropic.Op.sub q9 q4 (K ^ 2)⁻¹)) } : (Tropic.Basis q9)) :) 5 (K ^ 2 :) 21 rfl rfl :); have q69 := (Tropic.Mag.ofPow _ _ _ _ q67 _ _ q68 _ (@Eq.refl (NSA.Obj.El (fixed ℝ))
       (K ^ 2 :)) q27 :); have q70 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q69) :); have q75 := (Tropic.Mag.ofInv _ _ _ _ q68 _ _ (@Tropic.spot_intro q9 _ 6 _ 21 rfl rfl) rfl q74 :);
       have q76 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q75) :); have q77 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ q14 _ _ q67 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q13 :);
       have q79 := (Tropic.spot_intro q9 (({ base := 21, env := Tropic.fork q9 3 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q11) fun h => q6) (Tropic.fork q9 2 (fun h => q4) fun h => q5)) (Tropic.fork q9 5 (Tropic.fork q9 4 (fun h =>
       q10) fun h => K ^ 2) (Tropic.fork q9 6 (fun h => (K ^ 2)⁻¹) fun h => Tropic.Op.sub q9 q4 (K ^ 2)⁻¹)) } : (Tropic.Basis q9)) :) 7 (Tropic.Op.sub q9 q4 (K ^ 2)⁻¹ :) 21 rfl rfl :); have q81 := (Tropic.spot_intro q9
       (({ base := 21, env := Tropic.fork q9 3 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q11) fun h => q6) (Tropic.fork q9 2 (fun h => q4) fun h => q5)) (Tropic.fork q9 5 (Tropic.fork q9 4 (fun h => q10) fun h => K ^ 2)
       (Tropic.fork q9 6 (fun h => (K ^ 2)⁻¹) fun h => Tropic.Op.sub q9 q4 (K ^ 2)⁻¹)) } : (Tropic.Basis q9)) :) 6 ((K ^ 2)⁻¹ :) 21 rfl rfl :); have q93 := (Tropic.spot_intro q9
       (({ base := 21, env := Tropic.fork q9 3 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q11) fun h => q6) (Tropic.fork q9 2 (fun h => q4) fun h => q5)) (Tropic.fork q9 5 (Tropic.fork q9 4 (fun h => q10) fun h => K ^ 2)
       (Tropic.fork q9 6 (fun h => (K ^ 2)⁻¹) fun h => Tropic.Op.sub q9 q4 (K ^ 2)⁻¹)) } : (Tropic.Basis q9)) :) 2 q4 21 rfl rfl :); have q97 := (Tropic.spot_intro q9
       (({ base := 21, env := Tropic.fork q9 3 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q11) fun h => q6) (Tropic.fork q9 2 (fun h => q4) fun h => q5)) (Tropic.fork q9 5 (Tropic.fork q9 4 (fun h => q10) fun h => K ^ 2)
       (Tropic.fork q9 6 (fun h => (K ^ 2)⁻¹) fun h => Tropic.Op.sub q9 q4 (K ^ 2)⁻¹)) } : (Tropic.Basis q9)) :) 1 q6 21 rfl rfl :); have q98 := (Tropic.checked q9
       (({ base := 21, env := Tropic.fork q9 3 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q11) fun h => q6) (Tropic.fork q9 2 (fun h => q4) fun h => q5)) (Tropic.fork q9 5 (Tropic.fork q9 4 (fun h => q10) fun h => K ^ 2)
       (Tropic.fork q9 6 (fun h => (K ^ 2)⁻¹) fun h => Tropic.Op.sub q9 q4 (K ^ 2)⁻¹)) } : (Tropic.Basis q9)) :) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 0)) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 4)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 6)))))
       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 21 2)))))))) 21 rfl rfl :); have q100 := (fun (q3 : ¬Scale.Mod G q6) => have q63 := (fun (q61 : Tropic.Good q9 false false q5) => Tropic.Step.cmp_z q9 (Scale.v G) q6 q11 q3 (Tropic.Step.prod_right q9 q4 q5 q6 rfl q61) :);
       have q64 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q9 _ 3 q5 21 rfl rfl) _ _ q14 q60 q63 (Tropic.Mag.rootMark q9 (Scale.v G)) :); have q65 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 _ _ _
       (@Tropic.Mag.ofMul q9 _ q4 _ (@Tropic.spot_intro q9 _ 2 q4 21 rfl rfl) q5 _ (@Tropic.spot_intro q9 _ 3 q5 21 rfl rfl) q6 _ (@Tropic.spot_intro q9 _ 1 q6 21 rfl rfl) rfl (@Tropic.Step.cmp_z q9 _ q6 q11 q3))) _ q64 :);
       have q66 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q15 2) _ q65 :); have q87 := (fun (q84 : Tropic.Good q9 true true q4) => have q85 := (Tropic.Step.sign_zero q9 q4 (And.left (cost dry)) q84 :); (Tropic.Step.cmp_z q9
       (Scale.v G) q6 q11 q3 (Tropic.Step.prod_left q9 q4 q5 q6 rfl q85) :) :); have q89 := (fun (q78 : (¬Tropic.Cmp q9 q28 q4 (K ^ 2)⁻¹ :)) => have q82 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6)))
       (Tropic.Lin.ofSmall _ _ true _ true _ _ q81 q78) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q79 q80) :); have q83 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 _ _ q4 _
       (@Tropic.Lin.radd q9 _ _ _ (@Tropic.spot_intro q9 _ 7 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q9 _ 6 _ 21 rfl rfl) q4 _ (@Tropic.spot_intro q9 _ 2 q4 21 rfl rfl) (@Tropic.Op.subRow q9 q4 _))) _ q82 :); (Tropic.Lin.finish q9
       (({ base := 21, env := Tropic.fork q9 3 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q11) fun h => q6) (Tropic.fork q9 2 (fun h => q4) fun h => q5)) (Tropic.fork q9 5 (Tropic.fork q9 4 (fun h => q10) fun h => K ^ 2)
       (Tropic.fork q9 6 (fun h => (K ^ 2)⁻¹) fun h => Tropic.Op.sub q9 q4 (K ^ 2)⁻¹)) } : (Tropic.Basis q9)) :) true q4 true (Tropic.Pack.spot (Nat.pow 21 2)) (@Tropic.spot_intro q9 _ 2 q4 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 21 7))))) q83 0 (@Tropic.checked q9 _ _ 21 rfl rfl) q87 :) :); have q92 := (fun (q90 : Tropic.Good q9 false false q4) => Tropic.Step.cmp_z q9 (Scale.v G) q6 q11 q3
       (Tropic.Step.prod_left q9 q4 q5 q6 rfl q90) :); have q94 := (Tropic.Mag.weak _ _ _ _ _ _ q93 _ _ q81 (Classical.byContradiction q89) q92 (Tropic.Mag.twoMark q9 (Scale.v G)) :); have q95 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.times _ _ _ _ q77 2) _ q94 :); have q96 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q70 _ q76) _ q95 :); have q99 := (Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ q97 q3 q13 _
       (Tropic.Mag.plus _ _ _ _ q66 _ q96) q98 :); (Tropic.Mag.finish _ _ q99 :) :); (Classical.byContradiction q100 :)
     exact q101)
  legal := by exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (legal_auto
    (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty dry.val) J) (Plot.app (Plot.app (Plot.app (legal_effect J) (legal_auto variance J)) (legal_auto s J)) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ)
    (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty K) J) ‹Plot x›))))

theorem wallop_eq (s x) :
    wallop G s x = sign s * square x + 2*clip*x := by
  have k : 0 < K := by (set_option backward.isDefEq.respectTransparency false in
                        have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                        let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                        have q4 := Tropic.Op.ltNot q3 (Tropic.Step.zero q3) (Q 507000000)
                        have q5 := @Iff.mpr (0 < K) (¬Tropic.Good q3 true true (Q 507000000)) q4 (@Iff.mp _ _ q4 (@And.left _ _ (@Q_large _)))
                        exact Classical.byContradiction (fun (q1 : ¬0 < K) => q1 q5))
  simp only [wallop,effect,if_true,weigh,dry_val,square,abs_mul,abs_of_pos k]
  rw [mul_comm clip,← mul_min_of_nonneg _ _ k.le]
  field_simp

/-- Variance atom indeed given by normalized rescore. -/
theorem wind (d : Deck E) (u s) :
    d.Wind u s = (d.X u s).bend (wallop G s) := by
  unfold Wind X a
  rw [side_variance]
  (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), Obj.Flag.rescore (Obj.Flag.rescore ((x d u s).val w) (dial G variance s).run (dial G variance s).mono (dial G variance s).mod (dial G variance s).legal) (curve dry G).run (curve dry G).mono
     (curve dry G).mod (curve dry G).legal = Obj.Flag.rescore (Obj.Flag.rescore ((x d u s).val w) (curve cool G).run (curve cool G).mono (curve cool G).mod (curve cool G).legal) (wallop G s).run (wallop G s).mono (wallop G s).mod
     (wallop G s).legal from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      have q1 := @id (∀ (w : NSA.Obj.El E.Ω), (on dry (Ray.bend (x d u s) (dial G variance s))).val w = (Ray.bend (on cool (x d u s)) (wallop G s)).val w) q0
      exact Ray.pilot_eq _ _ q1)); intro w; (suffices q0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → (curve dry G).run ((dial G variance s).run x) = (wallop G s).run ((curve cool G).run x) from (by
                                                set_option backward.isDefEq.respectTransparency false in
                                                rename_i qi1
                                                have q1 := @Obj.Stage.Eval.x G κ C (E.V w) ((x d u s).val w) ((x d u s).val w) (Obj.stageOf ((x d u s).val w) ((x d u s).val w))
                                                have q2 := Obj.Stage.Eval.rescore q1 _ (@Curve.mono G (dial G variance s)) (@Curve.mod G (dial G variance s)) (@Curve.legal G (dial G variance s))
                                                have q3 := Obj.Stage.Eval.rescore q2 _ (@Curve.mono G (curve dry G)) (@Curve.mod G (curve dry G)) (@Curve.legal G (curve dry G))
                                                have q4 := Obj.Stage.Eval.rescore q1 _ (@Curve.mono G (curve cool G)) (@Curve.mod G (curve cool G)) (@Curve.legal G (curve cool G))
                                                have q5 := Obj.Stage.Eval.rescore q4 _ (@Curve.mono G (wallop G s)) (@Curve.mod G (wallop G s)) (@Curve.legal G (wallop G s))
                                                exact Obj.Stage.finish _ (Obj.Stage.Two.goal (Obj.Stage.Eval.eq_iff q3 q5)) q0))
  intros; simp [wallop,dial,curve,mul_inv_cancel_left₀ (show K ≠ 0 by (set_option backward.isDefEq.respectTransparency false in
                                                                       have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                       let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                       let q5 := Q 507000000
                                                                       have q7 := fun (q2 : Tropic.Good q4 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _
                                                                         (@Q_large _)) (Tropic.Step.of_zero q4 q5 true q2)
                                                                       have q8 := @Iff.mpr _ (¬Tropic.Good q4 false false q5) (Iff.refl (¬K = 0)) q7
                                                                       exact Classical.byContradiction (fun (q1 : ¬K ≠ 0) => q1 q8)))]

abbrev punch (G : Scale) [Deep G] := G.res' (2*clip) (by (set_option backward.isDefEq.respectTransparency false in
                                                          rename_i qi1
                                                          have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                          let q3 := 2 * clip
                                                          have q4 := @Nat.le_of_ble_eq_true (Nat.succ 504000000) 510000000 rfl
                                                          have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                          let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                          let q7 := Q 504000000
                                                          let q8 := Tropic.Step.one q6
                                                          have q9 := @Iff.mp _ (¬Tropic.Cmp q6 q7 (Q 510000000) q8) (@Iff.refl _) (Q_gap q4)
                                                          have q10 := Tropic.Step.cmp_link q6 (Scale.v G) (Q 510000000) q8 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q9)
                                                          let q11 : (Tropic.Basis q6) := { base := 9, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q3) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 3
                                                            (fun h => q7) fun h => Q 510000000)) }
                                                          have q12 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q11 0 q8 9 rfl rfl)
                                                          let q13 := Tropic.Mag.join q6 (Scale.v G) q7
                                                          have q14 := Tropic.Mag.rightMark q6 q13 (Scale.v G) q7 (Tropic.Mag.rootMark q6 q13)
                                                          have q15 := Tropic.spot_intro q6 q11 2 (Tropic.Step.cost q6 q7) 9 rfl rfl
                                                          have q16 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q13 _ q12) _ (Tropic.Mag.marked _ _ _ _ _ q15 q14)
                                                          have q19 := fun (q17 : Tropic.Good q6 false false q7) => @Iff.mp (0 < q7) (¬Tropic.Good q6 true true q7) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q7) (@And.left _ _ (@Q_large _))
                                                            (Tropic.Step.of_zero q6 q7 true q17)
                                                          let q20 := Tropic.Step.two q6
                                                          have q21 := Tropic.Mag.weak q6 q11 q13 q20 q7 (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.spot_intro q6 q11 3 q7 9 rfl rfl) (Tropic.Step.cost q6 q7) (Tropic.Pack.spot (Nat.pow 9 2)) q15
                                                            (Tropic.Step.cost_lb q6 q7) q19 (Tropic.Mag.twoMark q6 q13)
                                                          have q23 := Tropic.Op.scaleMul q6 2 q7 q3 1 2 rfl (Tropic.Op.castRow q6 2)
                                                          have q24 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q11 1 q3 9 rfl rfl) _ _ (Tropic.spot_intro q6 q11 3 q7 9 rfl rfl) _ _ q23
                                                          have q25 := Tropic.Lin.ofZero _ _ false q3 _ (Tropic.Lin.rzNeg _ _ _ q24)
                                                          have q33 := Tropic.checked q6 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus
                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2))
                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
                                                          have q36 := fun (q1 : ¬Scale.Mod G q3) => have q30 := (fun (q22 : ¬Tropic.Cmp q6 q20 q3 q7) => have q26 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                            (Tropic.spot_intro q6 q11 3 q7 9 rfl rfl) q22 :); have q27 := (Tropic.Lin.times q6 q11 false q3 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) q26 2 :);
                                                            have q28 := (Tropic.Lin.plus q6 q11 false q3 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9 1)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                            (Tropic.Pack.spot (Nat.pow 9 3)) 2)))) q25 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) 2) q27 :); (Tropic.Lin.finish q6 q11 false q3 true
                                                            (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.spot_intro q6 q11 1 q3 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                            (Nat.pow 9 1)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9 3)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) 2)) q28 0
                                                            (@Tropic.checked q6 q11 _ 9 rfl rfl) (Tropic.Step.cmp_z q6 (Scale.v G) q3 q8 q1) :) :); have q31 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q11 1 q3 9 rfl rfl) _ _
                                                            (Tropic.spot_intro q6 q11 3 q7 9 rfl rfl) (Classical.byContradiction q30) (Tropic.Step.cmp_z q6 (Scale.v G) q3 q8 q1) (Tropic.Mag.twoMark q6 q13) :);
                                                            have q32 := (Tropic.Mag.plus _ _ _ _ q16 _ (Tropic.Mag.plus _ _ _ _ q21 _ q31) :); have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q11 0 q8 9 rfl rfl) _ _
                                                            (Tropic.spot_intro q6 q11 1 q3 9 rfl rfl) q1 q10 _ q32 q33 :); have q35 := (Tropic.Mag.joinOut _ _ _ _ q34 (@Tropic.Mag.forceOut q6 q11 q13 q7 q8 _
                                                            (Tropic.spot_intro q6 q11 0 q8 9 rfl rfl) _ _ (@Tropic.spot_intro q6 q11 4 _ 9 rfl rfl) q9 q10 _ (@Tropic.Mag.weak q6 q11 q13 _ _ _ (@Tropic.spot_intro q6 q11 4 _ 9 rfl rfl) q8 _
                                                            (Tropic.spot_intro q6 q11 0 q8 9 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q9) (@Tropic.Mag.leftMark q6 q13 _ q7 (Tropic.Mag.rootMark q6 q13)))
                                                            (@Tropic.checked q6 q11 _ 9 rfl rfl)) :); (Tropic.Mag.finish _ _ q35 :)
                                                          exact Classical.byContradiction q36))

set_option maxHeartbeats 4000000 in
theorem wind_energy (d : Deck E) (u s) :
    (d.Wind u s).energy ≤
      G.res' (2*clip^4) (by (set_option backward.isDefEq.respectTransparency false in
                             rename_i qi1 _
                             have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                             let q3 := 2 * clip ^ 4
                             have q4 := @Nat.le_of_ble_eq_true (Nat.succ 504000000) 510000000 rfl
                             have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                             let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                             let q7 := Q 504000000
                             let q8 := Tropic.Step.one q6
                             have q9 := @Iff.mp _ (¬Tropic.Cmp q6 q7 (Q 510000000) q8) (@Iff.refl _) (Q_gap q4)
                             have q10 := Tropic.Step.cmp_link q6 (Scale.v G) (Q 510000000) q8 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q9)
                             have q13 := fun (q11 : Tropic.Good q6 false false q7) => @Iff.mp (0 < q7) (¬Tropic.Good q6 true true q7) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q7) (@And.left _ _ (@Q_large _))
                               (Tropic.Step.of_zero q6 q7 true q11)
                             have q14 := Tropic.spot_intro q6 (({ base := 23, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => q3) fun h => q7)) (Tropic.fork q6 3 (fun h => clip ^ 4) (Tropic.fork q6 4
                               (fun h => Tropic.Step.cost q6 q7) fun h => Q 510000000)) } : (Tropic.Basis q6)) :) 2 q7 23 rfl rfl
                             have q15 := Tropic.spot_intro q6 (({ base := 23, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => q3) fun h => q7)) (Tropic.fork q6 3 (fun h => clip ^ 4) (Tropic.fork q6 4
                               (fun h => Tropic.Step.cost q6 q7) fun h => Q 510000000)) } : (Tropic.Basis q6)) :) 3 (clip ^ 4 :) 23 rfl rfl
                             have q16 := Tropic.Mag.ofPow _ _ _ _ q14 _ _ q15 _ (@Eq.refl (NSA.Obj.El (fixed ℝ)) (clip ^ 4 :)) q13
                             have q17 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q6 (Scale.v G) q7) _ q16
                             have q18 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 0 q8 23 rfl rfl))) _ q17
                             have q19 := Tropic.spot_intro q6 (({ base := 23, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => q3) fun h => q7)) (Tropic.fork q6 3 (fun h => clip ^ 4) (Tropic.fork q6 4
                               (fun h => Tropic.Step.cost q6 q7) fun h => Q 510000000)) } : (Tropic.Basis q6)) :) 4 (Tropic.Step.cost q6 q7) 23 rfl rfl
                             have q20 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Scale.v G) q7)
                             have q21 := Tropic.Mag.marked _ _ _ _ _ q19 (Tropic.Mag.rightMark _ _ _ _ q20)
                             have q23 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q6 _ q3 _ (@Tropic.spot_intro q6 _ 1 q3 23 rfl rfl) _ _ q15 1 2 (@Tropic.Op.scaleMul q6 _ _ q3 1 2 rfl (@Tropic.Op.castRow q6 2)))
                             have q28 := Tropic.spot_intro q6 (({ base := 23, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => q3) fun h => q7)) (Tropic.fork q6 3 (fun h => clip ^ 4) (Tropic.fork q6 4
                               (fun h => Tropic.Step.cost q6 q7) fun h => Q 510000000)) } : (Tropic.Basis q6)) :) 1 q3 23 rfl rfl
                             have q29 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Scale.v G) q7)
                             have q33 := Tropic.spot_intro q6 (({ base := 23, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => q3) fun h => q7)) (Tropic.fork q6 3 (fun h => clip ^ 4) (Tropic.fork q6 4
                               (fun h => Tropic.Step.cost q6 q7) fun h => Q 510000000)) } : (Tropic.Basis q6)) :) 0 q8 23 rfl rfl
                             have q34 := Tropic.checked q6 (({ base := 23, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => q3) fun h => q7)) (Tropic.fork q6 3 (fun h => clip ^ 4) (Tropic.fork q6 4
                               (fun h => Tropic.Step.cost q6 q7) fun h => Q 510000000)) } : (Tropic.Basis q6)) :) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))
                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 2)) 4) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3)))))
                               (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) 4) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.swap
                               (Tropic.Pack.spot (Nat.pow 23 2)))) 4) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))))))) 23 rfl rfl
                             have q37 := fun (q1 : ¬Scale.Mod G q3) => have q27 := (fun (q22 : (¬Tropic.Cmp q6 (Tropic.Step.two q6) q3 (clip ^ 4) :)) => have q24 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 23 3))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q15 q22) 2 :); have q25 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q3 _ q23) _ q24 :); (Tropic.Lin.finish q6
                               (({ base := 23, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => q3) fun h => q7)) (Tropic.fork q6 3 (fun h => clip ^ 4) (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q7)
                               fun h => Q 510000000)) } : (Tropic.Basis q6)) :) false q3 true (Tropic.Pack.spot (Nat.pow 23 1)) (@Tropic.spot_intro q6 _ 1 q3 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                               (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 1)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 3)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 23 3))) 2)) q25 0 (@Tropic.checked q6 _ _ 23 rfl rfl) (Tropic.Step.cmp_z q6 (Scale.v G) q3 q8 q1) :) :); have q30 := (Tropic.Mag.weak _ _ _ _ _ _ q28 _ _ q15 (Classical.byContradiction q27)
                               (Tropic.Step.cmp_z q6 (Scale.v G) q3 q8 q1) q29 :); have q31 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 _ _ _ (@Tropic.Mag.weak q6 _ _ _ q7 _ q14 _ _ q19 (@Tropic.Step.cost_lb q6 q7) q13
                               (@Tropic.Mag.twoMark q6 _)) 4) _ q30 :); have q32 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q21 4) _ q31 :); have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _ q33 _ _ q28 q1 q10 _
                               (Tropic.Mag.plus _ _ _ _ q18 _ q32) q34 :); have q36 := (Tropic.Mag.joinOut _ _ _ _ q35 (@Tropic.Mag.forceOut q6 _ _ q7 q8 _ q33 _ _ (@Tropic.spot_intro q6 _ 5 _ 23 rfl rfl) q9 q10 _
                               (@Tropic.Mag.weak q6 _ _ _ _ _ (@Tropic.spot_intro q6 _ 5 _ 23 rfl rfl) q8 _ q33 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q9) (@Tropic.Mag.leftMark q6 _ _ q7 q20)) (@Tropic.checked q6 _ _ 23 rfl rfl)) :);
                               (Tropic.Mag.finish _ _ q36 :)
                             exact Classical.byContradiction q37)) + 2*(punch G)^2*(d.X u s).energy := by
  rw [d.wind]
  unfold punch
  (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), @LE.le (Scale.R G) _ (Obj.Flag.pair (Obj.Flag.rescore ((X d u s).val w) (wallop G s).run (wallop G s).mono (wallop G s).mod (wallop G s).legal) (Obj.Flag.rescore ((X d u s).val w) (wallop G s).run
     (wallop G s).mono (wallop G s).mod (wallop G s).legal)) (@HAdd.hAdd (Scale.R G) (Scale.R G) (Scale.R G) _ (Scale.res' G (2 * clip ^ 4) wind_energy._proof_1 * Obj.dim (E.V w)) (@HMul.hMul (Scale.R G) (Scale.R G) (Scale.R G) _
     (@HMul.hMul (Scale.R G) (Scale.R G) (Scale.R G) _ 2 (@HPow.hPow (Scale.R G) ℕ (Scale.R G) _ (@Scale.res' G (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@OfNat.ofNat (NSA.Obj.El (fixed ℝ))
     (nat_lit 2) (@instOfNatAtLeastTwo (NSA.Obj.El (fixed ℝ)) (nat_lit 2) _ punch._proof_2)) clip) (punch._proof_1 G)) 2)) (Obj.Flag.pair ((X d u s).val w) ((X d u s).val w)))) from (by
      rename_i qi1
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @Ray.stat_energy G κ C E (Ray.bend (X d u s) (wallop G s))
      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let q3 := 2 * clip ^ 4
      have q5 := @Nat.le_of_ble_eq_true (Nat.succ 504000000) 510000000 rfl
      have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
      let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
      let q8 := Q 504000000
      let q9 := Tropic.Step.one q7
      have q10 := @Iff.mp _ (¬Tropic.Cmp q7 q8 (Q 510000000) q9) (@Iff.refl _) (Q_gap q5)
      have q11 := Tropic.Step.cmp_link q7 (Scale.v G) (Q 510000000) q9 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q10)
      have q14 := fun (q12 : Tropic.Good q7 false false q8) => @Iff.mp (0 < q8) (¬Tropic.Good q7 true true q8) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q8) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q7 q8 true q12)
      have q15 := Tropic.spot_intro q7 (({ base := 23, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => q3) fun h => q8)) (Tropic.fork q7 3 (fun h => clip ^ 4) (Tropic.fork q7 4 (fun h =>
        Tropic.Step.cost q7 q8) fun h => Q 510000000)) } : (Tropic.Basis q7)) :) 2 q8 23 rfl rfl
      have q16 := Tropic.spot_intro q7 (({ base := 23, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => q3) fun h => q8)) (Tropic.fork q7 3 (fun h => clip ^ 4) (Tropic.fork q7 4 (fun h =>
        Tropic.Step.cost q7 q8) fun h => Q 510000000)) } : (Tropic.Basis q7)) :) 3 (clip ^ 4 :) 23 rfl rfl
      have q17 := Tropic.Mag.ofPow _ _ _ _ q15 _ _ q16 _ (@Eq.refl (NSA.Obj.El (fixed ℝ)) (clip ^ 4 :)) q14
      have q18 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q7 (Scale.v G) q8) _ q17
      have q19 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ (@Tropic.spot_intro q7 _ 0 q9 23 rfl rfl))) _ q18
      have q20 := Tropic.spot_intro q7 (({ base := 23, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => q3) fun h => q8)) (Tropic.fork q7 3 (fun h => clip ^ 4) (Tropic.fork q7 4 (fun h =>
        Tropic.Step.cost q7 q8) fun h => Q 510000000)) } : (Tropic.Basis q7)) :) 4 (Tropic.Step.cost q7 q8) 23 rfl rfl
      have q21 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Scale.v G) q8)
      have q22 := Tropic.Mag.marked _ _ _ _ _ q20 (Tropic.Mag.rightMark _ _ _ _ q21)
      let q24 := Tropic.Step.two q7
      have q25 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q7 _ q3 _ (@Tropic.spot_intro q7 _ 1 q3 23 rfl rfl) _ _ q16 1 2 (@Tropic.Op.scaleMul q7 _ _ q3 1 2 rfl (@Tropic.Op.castRow q7 2)))
      have q30 := Tropic.spot_intro q7 (({ base := 23, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => q3) fun h => q8)) (Tropic.fork q7 3 (fun h => clip ^ 4) (Tropic.fork q7 4 (fun h =>
        Tropic.Step.cost q7 q8) fun h => Q 510000000)) } : (Tropic.Basis q7)) :) 1 q3 23 rfl rfl
      have q31 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 (Scale.v G) q8)
      have q35 := Tropic.spot_intro q7 (({ base := 23, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => q3) fun h => q8)) (Tropic.fork q7 3 (fun h => clip ^ 4) (Tropic.fork q7 4 (fun h =>
        Tropic.Step.cost q7 q8) fun h => Q 510000000)) } : (Tropic.Basis q7)) :) 0 q9 23 rfl rfl
      have q36 := Tropic.checked q7 (({ base := 23, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => q3) fun h => q8)) (Tropic.fork q7 3 (fun h => clip ^ 4) (Tropic.fork q7 4 (fun h =>
        Tropic.Step.cost q7 q8) fun h => Q 510000000)) } : (Tropic.Basis q7)) :) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 2)) 4) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 23 4))) 4) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) 4) (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 23 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))))))) 23 rfl rfl
      have q39 := fun (q4 : ¬Scale.Mod G q3) => have q29 := (fun (q23 : (¬Tropic.Cmp q7 q24 q3 (clip ^ 4) :)) => have q26 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3)))
        (Tropic.Lin.ofSmall _ _ false _ true _ _ q16 q23) 2 :); have q27 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q3 _ q25) _ q26 :); (Tropic.Lin.finish q7
        (({ base := 23, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => q3) fun h => q8)) (Tropic.fork q7 3 (fun h => clip ^ 4) (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 q8) fun h =>
        Q 510000000)) } : (Tropic.Basis q7)) :) false q3 true (Tropic.Pack.spot (Nat.pow 23 1)) (@Tropic.spot_intro q7 _ 1 q3 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
        (Nat.pow 23 1)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 3)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) 2)) q27 0 (@Tropic.checked q7 _ _ 23 rfl rfl)
        (Tropic.Step.cmp_z q7 (Scale.v G) q3 q9 q4) :) :); have q32 := (Tropic.Mag.weak _ _ _ _ _ _ q30 _ _ q16 (Classical.byContradiction q29) (Tropic.Step.cmp_z q7 (Scale.v G) q3 q9 q4) q31 :); have q33 := (Tropic.Mag.plus _ _ _ _
        (@Tropic.Mag.times q7 _ _ _ (@Tropic.Mag.weak q7 _ _ _ q8 _ q15 _ _ q20 (@Tropic.Step.cost_lb q7 q8) q14 (@Tropic.Mag.twoMark q7 _)) 4) _ q32 :); have q34 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q22 4) _ q33 :);
        have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _ q35 _ _ q30 q4 q11 _ (Tropic.Mag.plus _ _ _ _ q19 _ q34) q36 :); have q38 := (Tropic.Mag.joinOut _ _ _ _ q37 (@Tropic.Mag.forceOut q7 _ _ q8 q9 _ q35 _ _
        (@Tropic.spot_intro q7 _ 5 _ 23 rfl rfl) q10 q11 _ (@Tropic.Mag.weak q7 _ _ _ _ _ (@Tropic.spot_intro q7 _ 5 _ 23 rfl rfl) q9 _ q35 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q10) (@Tropic.Mag.leftMark q7 _ _ q8 q21))
        (@Tropic.checked q7 _ _ 23 rfl rfl)) :); (Tropic.Mag.finish _ _ q38 :)
      have q40 := Classical.byContradiction q39
      let q41 := 2 * clip
      have q43 := Tropic.spot_intro q7 ({ base := 9, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q9) fun h => q41) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q8) (Tropic.fork q7 3 (fun h => q8) fun h =>
        Q 510000000)) }) 0 q9 9 rfl rfl
      have q44 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q7 (Scale.v G) q8) _ (Tropic.Mag.ofOne _ _ _ q43)
      have q45 := Tropic.spot_intro q7 ({ base := 9, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q9) fun h => q41) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q8) (Tropic.fork q7 3 (fun h => q8) fun h => Q 510000000)) }) 2
        (Tropic.Step.cost q7 q8) 9 rfl rfl
      have q46 := Tropic.Mag.marked _ _ _ _ _ q45 (Tropic.Mag.rightMark _ _ _ _ q21)
      have q48 := Tropic.Op.scaleMul q7 2 q8 q41 1 2 rfl (Tropic.Op.castRow q7 2)
      have q49 := Tropic.spot_intro q7 ({ base := 9, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q9) fun h => q41) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q8) (Tropic.fork q7 3 (fun h => q8) fun h =>
        Q 510000000)) }) 1 q41 9 rfl rfl
      have q50 := Tropic.spot_intro q7 ({ base := 9, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q9) fun h => q41) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q8) (Tropic.fork q7 3 (fun h => q8) fun h =>
        Q 510000000)) }) 3 q8 9 rfl rfl
      have q51 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q49 _ _ q50 _ _ q48)
      have q61 := fun (q42 : ¬Scale.Mod G q41) => have q55 := (fun (q47 : ¬Tropic.Cmp q7 q24 q41 q8) => have q52 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))
        (Tropic.Lin.ofSmall _ _ false _ true _ _ q50 q47) 2 :); have q53 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q41 _ q51) _ q52 :); (Tropic.Lin.finish q7
        ({ base := 9, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q9) fun h => q41) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q8) (Tropic.fork q7 3 (fun h => q8) fun h => Q 510000000)) }) false q41 true (Tropic.Pack.spot
        (Nat.pow 9 1)) (@Tropic.spot_intro q7 _ 1 q41 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9 1)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
        (Nat.pow 9 3)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) 2)) q53 0 (@Tropic.checked q7 _ _ 9 rfl rfl) (Tropic.Step.cmp_z q7 (Scale.v G) q41 q9 q42) :) :);
        have q56 := (Tropic.Mag.weak _ _ _ _ _ _ q49 _ _ q50 (Classical.byContradiction q55) (Tropic.Step.cmp_z q7 (Scale.v G) q41 q9 q42) q31 :); have q57 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 _ _ q24 q8 _
        (@Tropic.spot_intro q7 _ 3 q8 9 rfl rfl) _ _ q45 (@Tropic.Step.cost_lb q7 q8) q14 q31) _ q56 :); have q58 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q44 _ q46) _ q57 :); have q59 := (Tropic.Mag.forceOut _ _ _ _ _ _
        (@Tropic.spot_intro q7 _ 0 q9 9 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 1 q41 9 rfl rfl) q42 q11 _ q58 (@Tropic.checked q7 _ _ 9 rfl rfl) :); have q60 := (Tropic.Mag.joinOut _ _ _ _ q59 (@Tropic.Mag.forceOut q7 _ _ q8 q9 _ q43 _ _
        (@Tropic.spot_intro q7 _ 4 _ 9 rfl rfl) q10 q11 _ (@Tropic.Mag.weak q7 _ _ _ _ _ (@Tropic.spot_intro q7 _ 4 _ 9 rfl rfl) q9 _ q43 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q10) (@Tropic.Mag.leftMark q7 _ _ q8 q21))
        (@Tropic.checked q7 _ _ 9 rfl rfl)) :); (Tropic.Mag.finish _ _ q60 :)
      have q62 := Classical.byContradiction q61
      have q63 := @id (∀ (w : NSA.Obj.El E.Ω), Obj.Flag.pair ((Ray.bend (X d u s) (wallop G s)).val w) ((Ray.bend (X d u s) (wallop G s)).val w) ≤ Scale.res' G q3 q40 * Obj.dim (E.V w) + 2 * Scale.res' G q41 q62 ^ 2 * Obj.Flag.pair
        ((X d u s).val w) ((X d u s).val w) :) q0
      exact Stat.le q1 (@Stat.add G κ C E _ _ _ _ (@stat_const G κ C E _) (@Stat.mul G κ C E _ _ (@Ray.stat_energy G κ C E _) _)) q63)); intro w; 
                    (suffices q0 : ∀ (x : NSA.Obj.El (fixed ℝ)), ∀ (y : NSA.Obj.El (fixed ℝ)), (Scale.Mod G x) → (Scale.Mod G y) → @LE.le (NSA.Obj.El (fixed ℝ)) _ ((wallop G s).run x * (wallop G s).run x) (@HAdd.hAdd (NSA.Obj.El (fixed ℝ))
                       (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (2 * clip ^ 4 * 1) (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ))
                       (NSA.Obj.El (fixed ℝ)) _ 2 (@HPow.hPow (NSA.Obj.El (fixed ℝ)) ℕ (NSA.Obj.El (fixed ℝ)) _ (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@OfNat.ofNat (NSA.Obj.El (fixed ℝ))
                       (nat_lit 2) (@instOfNatAtLeastTwo (NSA.Obj.El (fixed ℝ)) (nat_lit 2) _ punch._proof_2)) clip) 2)) (x * x))) from (by
                        rename_i qi1
                        set_option backward.isDefEq.respectTransparency false in
                        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                        let q3 := 2 * clip ^ 4
                        have q4 := @Nat.le_of_ble_eq_true (Nat.succ 504000000) 510000000 rfl
                        have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                        let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                        let q7 := Q 504000000
                        let q8 := Tropic.Step.one q6
                        have q9 := @Iff.mp _ (¬Tropic.Cmp q6 q7 (Q 510000000) q8) (@Iff.refl _) (Q_gap q4)
                        have q10 := Tropic.Step.cmp_link q6 (Scale.v G) (Q 510000000) q8 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q9)
                        have q13 := fun (q11 : Tropic.Good q6 false false q7) => @Iff.mp (0 < q7) (¬Tropic.Good q6 true true q7) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q7) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q6 q7 true q11)
                        have q14 := Tropic.spot_intro q6 (({ base := 23, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => q3) fun h => q7)) (Tropic.fork q6 3 (fun h => clip ^ 4) (Tropic.fork q6 4 (fun h =>
                          Tropic.Step.cost q6 q7) fun h => Q 510000000)) } : (Tropic.Basis q6)) :) 2 q7 23 rfl rfl
                        have q15 := Tropic.spot_intro q6 (({ base := 23, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => q3) fun h => q7)) (Tropic.fork q6 3 (fun h => clip ^ 4) (Tropic.fork q6 4 (fun h =>
                          Tropic.Step.cost q6 q7) fun h => Q 510000000)) } : (Tropic.Basis q6)) :) 3 (clip ^ 4 :) 23 rfl rfl
                        have q16 := Tropic.Mag.ofPow _ _ _ _ q14 _ _ q15 _ (@Eq.refl (NSA.Obj.El (fixed ℝ)) (clip ^ 4 :)) q13
                        have q17 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q6 (Scale.v G) q7) _ q16
                        have q18 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 0 q8 23 rfl rfl))) _ q17
                        have q19 := Tropic.spot_intro q6 (({ base := 23, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => q3) fun h => q7)) (Tropic.fork q6 3 (fun h => clip ^ 4) (Tropic.fork q6 4 (fun h =>
                          Tropic.Step.cost q6 q7) fun h => Q 510000000)) } : (Tropic.Basis q6)) :) 4 (Tropic.Step.cost q6 q7) 23 rfl rfl
                        have q20 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Scale.v G) q7)
                        have q21 := Tropic.Mag.marked _ _ _ _ _ q19 (Tropic.Mag.rightMark _ _ _ _ q20)
                        let q23 := Tropic.Step.two q6
                        have q24 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q6 _ q3 _ (@Tropic.spot_intro q6 _ 1 q3 23 rfl rfl) _ _ q15 1 2 (@Tropic.Op.scaleMul q6 _ _ q3 1 2 rfl (@Tropic.Op.castRow q6 2)))
                        have q29 := Tropic.spot_intro q6 (({ base := 23, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => q3) fun h => q7)) (Tropic.fork q6 3 (fun h => clip ^ 4) (Tropic.fork q6 4 (fun h =>
                          Tropic.Step.cost q6 q7) fun h => Q 510000000)) } : (Tropic.Basis q6)) :) 1 q3 23 rfl rfl
                        have q30 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Scale.v G) q7)
                        have q34 := Tropic.spot_intro q6 (({ base := 23, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => q3) fun h => q7)) (Tropic.fork q6 3 (fun h => clip ^ 4) (Tropic.fork q6 4 (fun h =>
                          Tropic.Step.cost q6 q7) fun h => Q 510000000)) } : (Tropic.Basis q6)) :) 0 q8 23 rfl rfl
                        have q35 := Tropic.checked q6 (({ base := 23, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => q3) fun h => q7)) (Tropic.fork q6 3 (fun h => clip ^ 4) (Tropic.fork q6 4 (fun h =>
                          Tropic.Step.cost q6 q7) fun h => Q 510000000)) } : (Tropic.Basis q6)) :) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus
                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 2)) 4) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))))) (Tropic.Pack.plus
                          (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) 4) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                          (Nat.pow 23 2)))) 4) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))))))) 23 rfl rfl
                        have q38 := fun (q1 : ¬Scale.Mod G q3) => have q28 := (fun (q22 : (¬Tropic.Cmp q6 q23 q3 (clip ^ 4) :)) => have q25 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3)))
                          (Tropic.Lin.ofSmall _ _ false _ true _ _ q15 q22) 2 :); have q26 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q3 _ q24) _ q25 :); (Tropic.Lin.finish q6
                          (({ base := 23, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => q3) fun h => q7)) (Tropic.fork q6 3 (fun h => clip ^ 4) (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q7)
                          fun h => Q 510000000)) } : (Tropic.Basis q6)) :) false q3 true (Tropic.Pack.spot (Nat.pow 23 1)) (@Tropic.spot_intro q6 _ 1 q3 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                          (Tropic.Pack.spot (Nat.pow 23 1)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 3)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) 2)) q26 0
                          (@Tropic.checked q6 _ _ 23 rfl rfl) (Tropic.Step.cmp_z q6 (Scale.v G) q3 q8 q1) :) :); have q31 := (Tropic.Mag.weak _ _ _ _ _ _ q29 _ _ q15 (Classical.byContradiction q28) (Tropic.Step.cmp_z q6
                          (Scale.v G) q3 q8 q1) q30 :); have q32 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 _ _ _ (@Tropic.Mag.weak q6 _ _ _ q7 _ q14 _ _ q19 (@Tropic.Step.cost_lb q6 q7) q13 (@Tropic.Mag.twoMark q6 _)) 4) _ q31 :);
                          have q33 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q21 4) _ q32 :); have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ q29 q1 q10 _ (Tropic.Mag.plus _ _ _ _ q18 _ q33) q35 :);
                          have q37 := (Tropic.Mag.joinOut _ _ _ _ q36 (@Tropic.Mag.forceOut q6 _ _ q7 q8 _ q34 _ _ (@Tropic.spot_intro q6 _ 5 _ 23 rfl rfl) q9 q10 _ (@Tropic.Mag.weak q6 _ _ _ _ _
                          (@Tropic.spot_intro q6 _ 5 _ 23 rfl rfl) q8 _ q34 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q9) (@Tropic.Mag.leftMark q6 _ _ q7 q20)) (@Tropic.checked q6 _ _ 23 rfl rfl)) :); (Tropic.Mag.finish _ _ q37 :)
                        have q39 := Obj.Stage.scalar_rep _ (Classical.byContradiction q38)
                        have q40 := @Obj.Stage.dim G κ C (E.V w) ((X d u s).val w) ((X d u s).val w) (Obj.stageOf ((X d u s).val w) ((X d u s).val w))
                        let q42 := 2 * clip
                        have q43 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q42) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 3 (fun h => q7) fun h =>
                          Q 510000000)) }) 0 q8 9 rfl rfl
                        have q44 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q6 (Scale.v G) q7) _ (Tropic.Mag.ofOne _ _ _ q43)
                        have q45 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q42) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 3 (fun h => q7) fun h =>
                          Q 510000000)) }) 2 (Tropic.Step.cost q6 q7) 9 rfl rfl
                        have q46 := Tropic.Mag.marked _ _ _ _ _ q45 (Tropic.Mag.rightMark _ _ _ _ q20)
                        have q48 := Tropic.Op.scaleMul q6 2 q7 q42 1 2 rfl (Tropic.Op.castRow q6 2)
                        have q49 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q42) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 3 (fun h => q7) fun h =>
                          Q 510000000)) }) 1 q42 9 rfl rfl
                        have q50 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q42) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 3 (fun h => q7) fun h =>
                          Q 510000000)) }) 3 q7 9 rfl rfl
                        have q51 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q49 _ _ q50 _ _ q48)
                        have q61 := fun (q41 : ¬Scale.Mod G q42) => have q55 := (fun (q47 : ¬Tropic.Cmp q6 q23 q42 q7) => have q52 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))
                          (Tropic.Lin.ofSmall _ _ false _ true _ _ q50 q47) 2 :); have q53 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q42 _ q51) _ q52 :); (Tropic.Lin.finish q6
                          ({ base := 9, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q42) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 3 (fun h => q7) fun h => Q 510000000)) }) false q42 true
                          (Tropic.Pack.spot (Nat.pow 9 1)) (@Tropic.spot_intro q6 _ 1 q42 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9 1)) 1) (Tropic.Pack.swap
                          (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9 3)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) 2)) q53 0 (@Tropic.checked q6 _ _ 9 rfl rfl) (Tropic.Step.cmp_z q6
                          (Scale.v G) q42 q8 q41) :) :); have q56 := (Tropic.Mag.weak _ _ _ _ _ _ q49 _ _ q50 (Classical.byContradiction q55) (Tropic.Step.cmp_z q6 (Scale.v G) q42 q8 q41) q30 :); have q57 := (Tropic.Mag.plus _ _ _ _
                          (@Tropic.Mag.weak q6 _ _ q23 q7 _ (@Tropic.spot_intro q6 _ 3 q7 9 rfl rfl) _ _ q45 (@Tropic.Step.cost_lb q6 q7) q13 q30) _ q56 :); have q58 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q44 _ q46) _ q57 :);
                          have q59 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 0 q8 9 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 1 q42 9 rfl rfl) q41 q10 _ q58 (@Tropic.checked q6 _ _ 9 rfl rfl) :);
                          have q60 := (Tropic.Mag.joinOut _ _ _ _ q59 (@Tropic.Mag.forceOut q6 _ _ q7 q8 _ q43 _ _ (@Tropic.spot_intro q6 _ 4 _ 9 rfl rfl) q9 q10 _ (@Tropic.Mag.weak q6 _ _ _ _ _
                          (@Tropic.spot_intro q6 _ 4 _ 9 rfl rfl) q8 _ q43 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q9) (@Tropic.Mag.leftMark q6 _ _ q7 q20)) (@Tropic.checked q6 _ _ 9 rfl rfl)) :); (Tropic.Mag.finish _ _ q60 :)
                        have q62 := Obj.Stage.scalar_rep _ (Classical.byContradiction q61)
                        have q63 := Obj.Stage.Scalar.mul (@Obj.Stage.scalar_default G 2) (Obj.Stage.Scalar.pow q62 2)
                        have q64 := @Obj.Stage.Eval.x G κ C (E.V w) ((X d u s).val w) ((X d u s).val w) (Obj.stageOf ((X d u s).val w) ((X d u s).val w))
                        have q65 := Obj.Stage.Val.mul_l (Obj.Stage.Eval.pair q64 q64) q63
                        have q66 := Obj.Stage.Val.add (Obj.Stage.Val.mul_l q40 q39) q65
                        have q67 := Obj.Stage.Eval.rescore q64 _ (@Curve.mono G (wallop G s)) (@Curve.mod G (wallop G s)) (@Curve.legal G (wallop G s))
                        have q68 := @id (∀ (x : NSA.Obj.El (fixed ℝ)), ∀ (y : NSA.Obj.El (fixed ℝ)), (Scale.Mod G x) → (Scale.Mod G y) → @LE.le (NSA.Obj.El (fixed ℝ)) _ ((wallop G s).run x * (wallop G s).run x) (@HAdd.hAdd (NSA.Obj.El
                          (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (q3 * 1) (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ))
                          (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) (q42 ^ 2)) (x * x))) :) q0
                        exact Obj.Stage.finish _ (Obj.Stage.le (Obj.Stage.Eval.pair q67 q67) q66) q68))
  intro x; intros; rw [wallop_eq]
  have : (sign s * square x)^2 ≤ clip^4 := by
    rcases signs s with rfl|rfl <;> simp only [sign_plus,sign_minus,square] <;> (first
                                                                                 | (set_option backward.isDefEq.respectTransparency false in
                                                                                    let q2 := fixed ℝ
                                                                                    let q3 := min |x| clip
                                                                                    let q4 := q3 ^ 2
                                                                                    let q5 := 1 * q4
                                                                                    let q6 := q5 ^ 2
                                                                                    let q7 := clip ^ 4
                                                                                    have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                    let q10 : Tropic.Kit := { K := NSA.Obj.El q2, field := instFieldHy, order := instLinearOrderHy, strict := q9 }
                                                                                    let q11 := Q 504000000
                                                                                    let q12 := Tropic.Step.zero q10
                                                                                    have q14 := fun (q8 : Tropic.Good q10 false false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q10 true true q11) (Tropic.Op.ltNot q10 q12 q11) (@And.left _ _
                                                                                      (@Q_large _)) (Tropic.Step.of_zero q10 q11 true q8)
                                                                                    let q16 := Tropic.Op.sub q10 q11 q3
                                                                                    let q18 := Tropic.Step.two q10
                                                                                    let q19 := Tropic.Op.pow q10 q11 2
                                                                                    let q20 := Tropic.Op.sub q10 q5 q19
                                                                                    let q21 := Tropic.Op.add q10 q3 q11
                                                                                    let q22 := Tropic.Op.mul q10 q16 q21
                                                                                    let q24 := Tropic.Op.sub q10 q6 q7
                                                                                    let q25 := Tropic.Op.add q10 q5 q19
                                                                                    let q26 := Tropic.Op.mul q10 q20 q25
                                                                                    have q27 := Tropic.Op.scaleMul _ (Tropic.Step.one q10) q4 q5 _ _ rfl (Tropic.Op.oneRow q10)
                                                                                    have q28 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q10))
                                                                                    have q29 := @Cash.Proof.preB _ (Tropic.X.NF.setup q10) q3 _ _ _ 1 1 q28
                                                                                    have q30 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q29 rfl
                                                                                    have q31 := Tropic.X.NF.mul _ q3 q3 q4 _ _ _ (Tropic.Op.powTwo q10 q3) (Tropic.X.NF.atom q10 q3) (Tropic.X.NF.atom q10 q3) q30
                                                                                    let q32 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q3 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q10))
                                                                                    have q33 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q32
                                                                                    have q34 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q33 rfl
                                                                                    let q35 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q32
                                                                                    have q36 := Tropic.X.NF.scale q10 q4 q5 q35 q35 0 1 0 0 rfl q27 q31 q34
                                                                                    have q37 := @Cash.Proof.preB _ (Tropic.X.NF.setup q10) q11 _ _ _ 1 1 q28
                                                                                    have q38 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q37 rfl
                                                                                    have q39 := Tropic.X.NF.mul _ q11 q11 q19 _ _ _ (Tropic.Op.powTwo q10 q11) (Tropic.X.NF.atom q10 q11) (Tropic.X.NF.atom q10 q11) q38
                                                                                    let q40 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q11 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q10))
                                                                                    have q41 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q40 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                    have q42 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q35
                                                                                    have q43 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q41 q42
                                                                                    have q44 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q10 q5 q19) q36 q39 q43
                                                                                    have q45 := @Cash.Proof.preB _ (Tropic.X.NF.setup q10) q3 _ _ _ 2 2 q28
                                                                                    have q46 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q45 rfl
                                                                                    have q47 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q32
                                                                                    have q48 := @Cash.Proof.preR _ (Tropic.X.NF.setup q10) q11 _ _ _ 2 q47
                                                                                    have q49 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q48 rfl
                                                                                    let q50 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q11 (nat_lit 2) q32
                                                                                    let q51 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q3 (nat_lit 4)
                                                                                      (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q10)))
                                                                                    have q52 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q50) q51
                                                                                    have q53 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ q49 q46 q52
                                                                                    have q54 := @Cash.Proof.preB _ (Tropic.X.NF.setup q10) q11 _ _ _ 2 2 q28
                                                                                    have q55 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q54 rfl
                                                                                    have q56 := @Cash.Proof.preL _ (Tropic.X.NF.setup q10) q11 _ _ _ 2 q33
                                                                                    have q57 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q56 rfl
                                                                                    let q58 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q11 (nat_lit 4) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q10))
                                                                                    let q59 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q58
                                                                                    have q60 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q59 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q50)
                                                                                    have q61 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ q55 q57 q60
                                                                                    have q62 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q59 q51
                                                                                    have q63 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q50 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                    have q64 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q59 q51)
                                                                                    have q65 := @Cash.Proof.both _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ _ q62 q63 q64
                                                                                    have q66 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ q61 q53 q65
                                                                                    let q67 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q40
                                                                                    have q68 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q35 q67
                                                                                    have q69 := Tropic.X.NF.add _ q5 _ q25 _ _ _ (@Eq.refl (NSA.Obj.El q2) q25) q36 q39 q68
                                                                                    have q70 := Tropic.X.NF.mul _ _ _ _ _ _ _ (@Eq.refl (NSA.Obj.El q2) q26) q44 q69 q66
                                                                                    have q71 := Tropic.X.NF.mul _ q5 q5 q6 _ _ _ (Tropic.Op.powTwo q10 q5) q36 q36 q46
                                                                                    have q72 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q54 rfl
                                                                                    have q73 := Tropic.X.NF.mul _ _ _ _ _ _ _ (Tropic.Op.powSplit q10 q11 2 2) q39 q39 q72
                                                                                    have q74 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q58 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                    have q75 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q51
                                                                                    have q76 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q59 q51 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q58)
                                                                                      (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) q51 q74 q75
                                                                                    have q77 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q10 q6 q7) q71 q73 q76
                                                                                    let q84 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q3 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q10))
                                                                                    have q85 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q84
                                                                                    have q86 := @Cash.Proof.preL _ (Tropic.X.NF.setup q10) q11 _ _ _ 1 q85
                                                                                    have q87 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q86 rfl
                                                                                    let q88 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q11 (nat_lit 1) q84
                                                                                    have q89 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q67 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q88)
                                                                                    have q90 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ q38 q87 q89
                                                                                    have q91 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q84
                                                                                    have q92 := @Cash.Proof.preR _ (Tropic.X.NF.setup q10) q11 _ _ _ 1 q91
                                                                                    have q93 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q92 rfl
                                                                                    have q94 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q29 rfl
                                                                                    let q95 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q32
                                                                                    have q96 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q88) q95
                                                                                    have q97 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ q93 q94 q96
                                                                                    have q98 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q67 q95
                                                                                    have q99 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q88 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                    let q100 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q67 q95
                                                                                    have q101 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q100
                                                                                    have q102 := @Cash.Proof.both _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ _ q98 q99 q101
                                                                                    have q103 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ q90 q97 q102
                                                                                    have q104 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q84 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                    let q105 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q11 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q10))
                                                                                    let q106 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q105
                                                                                    have q107 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q106
                                                                                    have q108 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q104 q107
                                                                                    have q109 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q10 q11 q3) (Tropic.X.NF.atom q10 q11) (Tropic.X.NF.atom q10 q3) q108
                                                                                    let q110 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q84
                                                                                    have q111 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q110 q106
                                                                                    have q112 := Tropic.X.NF.add q10 q3 q11 q21 q110 q106 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q106 q110) (@Eq.refl (NSA.Obj.El q2) q21)
                                                                                      (Tropic.X.NF.atom q10 q3) (Tropic.X.NF.atom q10 q11) q111
                                                                                    have q113 := Tropic.X.NF.mul _ _ _ _ _ _ _ (@Eq.refl (NSA.Obj.El q2) q22) q109 q112 q103
                                                                                    have q114 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                    have q115 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q32 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                    have q116 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q10))
                                                                                    have q117 := @Cash.Proof.both _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ _ q114 q115 q116
                                                                                    have q131 := fun (q129 : ¬Tropic.Good q10 true false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q10 true true q11) (Tropic.Op.ltNot q10 q12 q11) (@And.left _ _
                                                                                      (@Q_large _)) (Tropic.Step.sign_cover _ _ q129)
                                                                                    let q132 := Tropic.Op.mul q10 q11 q16
                                                                                    have q133 := Tropic.Step.prod_sign _ _ q16 q132 rfl _ false (Classical.byContradiction q131) (Tropic.Op.minY q10 (|x|) q11)
                                                                                    let q134 := Tropic.Op.neg q10 x
                                                                                    have q135 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q10) x (nat_lit 1)
                                                                                      (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q10))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                    let q136 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (|x|) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q10))
                                                                                    have q137 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q136)
                                                                                    have q138 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q135 q137
                                                                                    have q139 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q10 (|x|) x) (Tropic.X.NF.atom q10 (|x|)) (Tropic.X.NF.atom q10 x) q138
                                                                                    have q140 := Tropic.X.D.good _ true q16 false _ _ q139 (Tropic.Op.maxX q10 x q134)
                                                                                    have q141 := Tropic.X.NF.sub _ q12 _ _ (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) _ _ (Tropic.Op.negRow q10 x) rfl
                                                                                      (Tropic.X.NF.atom q10 x) q135
                                                                                    have q142 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q10) x (nat_lit 1)
                                                                                      (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q10))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                    have q143 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q142 q137
                                                                                    have q144 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q10 (|x|) q134) (Tropic.X.NF.atom q10 (|x|)) q141 q143
                                                                                    have q145 := Tropic.X.D.good _ true q16 false _ _ q144 (Tropic.Op.maxY q10 x q134)
                                                                                    have q146 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q136 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                    let q147 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨2, 0, 0⟩) q136
                                                                                    have q148 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q147
                                                                                    have q149 := @Cash.Proof.both _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ _ q146 q135 q148
                                                                                    let q151 := Tropic.Op.sub q10 |x| q3
                                                                                    have q156 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q104 q137
                                                                                    have q157 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q10 (|x|) q3) (Tropic.X.NF.atom q10 (|x|)) (Tropic.X.NF.atom q10 q3) q156
                                                                                    have q158 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q136
                                                                                    have q159 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q158 rfl
                                                                                    have q160 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q85 rfl
                                                                                    let q161 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨0, 2, 0⟩) q136
                                                                                    have q162 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q161 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨2, 0, 0⟩) q84)
                                                                                    have q163 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ q159 q160 q162
                                                                                    have q173 := Tropic.Step.square q10 q11 q19 (Tropic.Op.powTwo q10 q11)
                                                                                    let q174 := Tropic.Op.mul q10 q3 q151
                                                                                    have q175 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q29 rfl
                                                                                    have q176 := @Cash.Proof.preR _ (Tropic.X.NF.setup q10) (|x|) _ _ _ 1 q91
                                                                                    have q177 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q176 rfl
                                                                                    let q178 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (|x|) (nat_lit 1) q84
                                                                                    let q179 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q178
                                                                                    have q180 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q179 q95
                                                                                    have q181 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ q177 q175 q180
                                                                                    have q182 := Tropic.X.NF.mul _ q3 _ q174 _ _ _ (@Eq.refl (NSA.Obj.El q2) q174) (Tropic.X.NF.atom q10 q3) q157 q181
                                                                                    have q185 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q33 rfl
                                                                                    have q186 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q178
                                                                                    have q187 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q186 (@Eq.refl Bool true)
                                                                                    let q188 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨0, 2, 0⟩) q178
                                                                                    have q189 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨2, 0, 0⟩) q32) q188
                                                                                    have q190 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ q185 q187 q189
                                                                                    have q192 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q32 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                    have q193 := @Cash.Proof.both _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ _ q114 q192 q116
                                                                                    have q194 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q32 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                    let q195 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q40
                                                                                    have q196 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q195 q35
                                                                                    have q197 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q194 q196
                                                                                    let q198 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q195 q35
                                                                                    have q199 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q198 q188
                                                                                    have q200 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q197 q199
                                                                                    have q202 := @Cash.Proof.preB _ (Tropic.X.NF.setup q10) (|x|) _ _ _ 1 1 q28
                                                                                    have q203 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q202 rfl
                                                                                    have q204 := @Cash.Proof.preL _ (Tropic.X.NF.setup q10) (|x|) _ _ _ 1 q85
                                                                                    have q205 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q204 rfl
                                                                                    let q206 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (|x|) (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q10))
                                                                                    let q207 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q206
                                                                                    let q208 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q178
                                                                                    have q209 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q207 q208
                                                                                    have q210 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ q203 q205 q209
                                                                                    have q211 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q176 rfl
                                                                                    have q212 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q29 rfl
                                                                                    have q213 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q208 q35
                                                                                    let q214 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q84
                                                                                    have q215 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10)
                                                                                      (⟨1, 0, 0⟩) q136) q214 q214 q208 q35 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q35 q208) q211 q212 q213
                                                                                    have q216 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q207 q35
                                                                                    have q217 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q178 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                    let q218 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q207 q35
                                                                                    have q219 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q218 q188
                                                                                    have q220 := @Cash.Proof.both _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ _ q216 q217 q219
                                                                                    have q221 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ q210 q215 q220
                                                                                    have q224 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q206 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                    have q225 := @Cash.Proof.both _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ _ q224 q192 q116
                                                                                    have q226 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q178 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                    let q227 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q206) q95
                                                                                    let q228 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨2, 0, 0⟩) q178
                                                                                    have q229 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q218 q188 q227 q228 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q10))
                                                                                      (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) q225 q226 q116
                                                                                    have q230 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q136
                                                                                    have q231 := @Cash.Proof.preR _ (Tropic.X.NF.setup q10) x _ _ _ 1 q230
                                                                                    have q232 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q231 rfl
                                                                                    let q233 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q10) x (nat_lit 1) q136
                                                                                    have q234 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q207 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q233)
                                                                                    have q235 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ q203 q232 q234
                                                                                    have q236 := @Cash.Proof.preL _ (Tropic.X.NF.setup q10) x _ _ _ 1 q158
                                                                                    have q237 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q236 rfl
                                                                                    have q238 := @Cash.Proof.preB _ (Tropic.X.NF.setup q10) x _ _ _ 1 1 q28
                                                                                    have q239 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q238 rfl
                                                                                    let q240 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q10) x (nat_lit 2)
                                                                                      (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q10)))
                                                                                    have q241 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q233) q240
                                                                                    have q242 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ q237 q239 q241
                                                                                    have q243 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q207 q240
                                                                                    have q244 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q233 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                    have q245 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q207 q240)
                                                                                    have q246 := @Cash.Proof.both _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ _ q243 q244 q245
                                                                                    have q247 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ q235 q242 q246
                                                                                    have q248 := @Eq.refl (NSA.Obj.El q2) (Tropic.Op.mul q10 (Tropic.Op.sub q10 |x| x) (Tropic.Op.sub q10 |x| q134))
                                                                                    have q249 := Tropic.Step.prod_sign _ _ _ _ q248 false false (Tropic.Op.maxX q10 x q134) (Tropic.Op.maxY q10 x q134)
                                                                                    have q250 := Tropic.X.D.good _ _ q19 false _ _ (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q139 q144 q247) q249
                                                                                    have q251 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q238 rfl
                                                                                    let q252 := Tropic.Op.mul q10 x x
                                                                                    have q253 := Tropic.X.NF.mul _ x x q252 _ _ _ rfl (Tropic.X.NF.atom q10 x) (Tropic.X.NF.atom q10 x) q251
                                                                                    have q254 := Tropic.X.D.good _ true q19 false _ _ q253 (Tropic.Step.square q10 x q252 rfl)
                                                                                    have q255 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q10) x (nat_lit 2)
                                                                                      (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q10))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                    have q256 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q207
                                                                                    have q257 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q255 q256
                                                                                    have q258 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q206 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                    have q259 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q95
                                                                                    have q260 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q206) q95 q207
                                                                                      (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) q95 q258 q259
                                                                                    have q261 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q95 q228
                                                                                    let q262 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q95 q228
                                                                                    have q263 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q227 q228 q207 q95 q262 q260 q261
                                                                                    have q265 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q195
                                                                                    have q266 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q195 q35 q95 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) q195 q192 q265
                                                                                    have q267 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q198 q188 q95 q228 q195 (@Cash.Proof.z (NSA.Obj.El q2)
                                                                                      (Tropic.X.NF.setup q10)) q195 q266 q226 q265
                                                                                    have q277 := @Cash.Proof.both _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ _ q41 q192 q116
                                                                                    have q282 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q105 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                    have q283 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q84 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                    have q284 := @Cash.Proof.both _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ _ q282 q283 q116
                                                                                    have q285 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q84 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                    let q286 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q105
                                                                                    have q287 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q161 q286
                                                                                    let q288 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q286 q161
                                                                                    have q289 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q288 q110
                                                                                    have q290 := @Cash.Proof.both _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ _ q287 q285 q289
                                                                                    have q292 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q136 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                    have q293 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q286
                                                                                    have q294 := @Cash.Proof.right1 (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q286 q161 q147 (@Cash.Proof.z (NSA.Obj.El q2)
                                                                                      (Tropic.X.NF.setup q10)) q286 q292 q293
                                                                                    have q295 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q286 q110
                                                                                    let q296 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q286 q110
                                                                                    have q297 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q288 q110 q147 q286 q296 q294 q295
                                                                                    have q299 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q105 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                    have q300 := @Cash.Proof.both _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ _ q299 q283 q116
                                                                                    have q304 := fun (q1 : ¬q6 ≤ q7) => have q80 := (fun (q23 : ¬Tropic.Cmp q10 q18 q24 q26) => have q78 := (Tropic.X.D.donePos _ _ _ _
                                                                                      (Tropic.X.D.small _ false _ false _ _ q70 q23) q77 :); have q79 := (@Iff.mpr _ (Tropic.Good q10 true true q24) (Tropic.Op.leSub q10 q6 q7)
                                                                                      (Tropic.Step.of_zero _ _ true q78) :); (q1 q79 :) :); have q83 := (fun (q81 : Tropic.Good q10 false false q24) => have q82 := (@Iff.mpr _
                                                                                      (Tropic.Good q10 true true q24) (Tropic.Op.leSub q10 q6 q7) (Tropic.Step.of_zero _ _ true q81) :); (q1 q82 :) :); have q121 := (fun
                                                                                      (q17 : ¬Tropic.Cmp q10 q18 q20 q22) => have q118 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q113 q17) q117 :);
                                                                                      have q119 := (Tropic.Step.prod_left _ _ _ _ (@Eq.refl (NSA.Obj.El q2) q26) (Tropic.X.D.donePos _ _ _ _ q118 q44) :); (Tropic.Step.cmp_link _ _ _ _
                                                                                      (Classical.byContradiction q80) q83 q119 :) :); have q125 := (fun (q122 : Tropic.Good q10 false false q20) => have q123 := (Tropic.Step.prod_left _ _ _ _
                                                                                      (@Eq.refl (NSA.Obj.El q2) q26) q122 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q80) q83 q123 :) :); have q128 := (fun
                                                                                      (q15 : Tropic.Good q10 false false q16) => have q126 := (Tropic.Step.prod_left _ _ _ _ (@Eq.refl (NSA.Obj.El q2) q22) q15 :);
                                                                                      (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q121) q125 q126 :) :); have q154 := (fun (q150 : ¬Tropic.Good q10 false false q151) =>
                                                                                      have q152 := (Tropic.Step.prod_left _ _ _ _ (@Eq.refl (NSA.Obj.El q2) q22) (Tropic.Op.minComp _ _ _ q150) :); (Tropic.Step.cmp_link _ _ _ _
                                                                                      (Classical.byContradiction q121) q125 q152 :) :); have q155 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q154) :);
                                                                                      have q164 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q16 _ _ _ q157 q155) q163 :); have q170 := (fun
                                                                                      (q168 : ¬Tropic.Good q10 true false q24) => q1 (@Iff.mpr _ _ (Tropic.Op.leSub q10 q6 q7) (@Tropic.Step.sign_cover q10 q24 q168)) :);
                                                                                      have q171 := (Tropic.X.D.good _ _ q26 _ _ _ q77 (Classical.byContradiction q170) :); have q183 := (Tropic.Step.prod_right _ q3 _ q174 rfl
                                                                                      (Classical.byContradiction q154) :); have q184 := (Tropic.X.D.good q10 true q19 true q174 (@Cash.Proof.node (NSA.Obj.El q2)
                                                                                      (Tropic.X.NF.setup q10) q95 q179) q182 (Tropic.Step.of_zero _ _ true q183) :); have q222 := (Tropic.Step.of_zero _ _ true
                                                                                      (@Tropic.Step.prod_left q10 q151 q151 _ rfl (Classical.byContradiction q154)) :); have q223 := (Tropic.X.D.good _ _ q19 _ _ _
                                                                                      (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q157 q157 q221) q222 :); have q264 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q223 q229)
                                                                                      (Tropic.X.D.plus _ _ _ _ _ _ q250 q254 q257) q263 :); have q271 := (fun (q172 : ¬Tropic.Good q10 true false q25) =>
                                                                                      have q191 := (Tropic.X.D.good _ true q19 true _ _ q69 (Tropic.Step.sign_cover _ _ q172) :); have q201 := (Tropic.X.D.plus _ _ _ _ _ _
                                                                                      (Tropic.X.D.negate _ _ _ _ _ q191 q193) (Tropic.X.D.scale _ _ _ _ _ _ _ _ q184 q190) q200 :); have q268 := (Tropic.X.D.plus q10 true q19 (@Cash.Proof.node
                                                                                      (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q198 q188) q262 q195 q201 q264 q267 :); have q269 := (Tropic.Step.sign_zero _ _ q173
                                                                                      (Tropic.X.D.doneNeg _ _ _ _ _ q268 q39 q41) :); (Tropic.Step.prod_nz q10 q11 q11 q19 (Tropic.Op.powTwo q10 q11) q14 q14 q269 :) :); have q275 := (fun
                                                                                      (q167 : ¬Tropic.Good q10 true false q20) => have q272 := (Tropic.Step.prod_sign _ _ _ _ rfl true _ (Tropic.Step.sign_cover _ _ q167)
                                                                                      (Classical.byContradiction q271) :); have q273 := (Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ q171 q70) q272 :); (Tropic.Step.cmp_link _ _ _ _
                                                                                      (Classical.byContradiction q80) q83 q273 :) :); have q276 := (Tropic.X.D.good _ _ q22 _ _ _ q44 (Classical.byContradiction q275) :);
                                                                                      have q278 := (Tropic.X.D.doneNeg q10 true q22 q198 q100 q276 q113 q277 :); have q280 := (fun (q165 : Tropic.Good q10 true false q21) =>
                                                                                      have q166 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ (Tropic.Op.minY q10 (|x|) q11) q165 :); (Tropic.Step.cmp_link _ _ _ _
                                                                                      (Classical.byContradiction q121) q125 (Tropic.Step.sign_zero _ _ q166 q278) :) :); have q281 := (Tropic.X.D.good _ true q16 true _ _ q112
                                                                                      (Tropic.Step.sign_cover _ _ q280) :); have q291 := (Tropic.X.D.plus _ _ _ _ _ _ q164 (Tropic.X.D.negate _ _ _ _ _ q281 q284) q290 :);
                                                                                      have q298 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q140 q145 q149) q291 q297 :); have q301 := (Tropic.X.D.doneNeg q10 true q16 q296
                                                                                      (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q106 q214) q298 q109 q300 :); have q302 := (Tropic.Step.prod_sign _ _ _ q132 rfl _ _
                                                                                      (Classical.byContradiction q131) q301 :); (Tropic.Step.prod_nz q10 q11 q16 q132 (@Eq.refl (NSA.Obj.El q2) q132) q14 q128
                                                                                                                                   (Tropic.Step.sign_zero _ _ q133 q302) :)
                                                                                    exact Classical.byContradiction q304)
                                                                                 | (set_option backward.isDefEq.respectTransparency false in
                                                                                    let q2 := fixed ℝ
                                                                                    let q3 := min |x| clip
                                                                                    let q4 := q3 ^ 2
                                                                                    let q5 := -1 * q4
                                                                                    let q6 := q5 ^ 2
                                                                                    let q7 := clip ^ 4
                                                                                    have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                    let q10 : Tropic.Kit := { K := NSA.Obj.El q2, field := instFieldHy, order := instLinearOrderHy, strict := q9 }
                                                                                    let q11 := Tropic.Op.sub q10 q6 q7
                                                                                    let q12 := Q 504000000
                                                                                    let q13 := Tropic.Op.pow q10 q12 2
                                                                                    let q14 := Tropic.Op.add q10 q5 q13
                                                                                    let q15 := Tropic.Op.mul q10 q13 q14
                                                                                    have q16 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q10))
                                                                                    have q17 := @Cash.Proof.preB _ (Tropic.X.NF.setup q10) q3 _ _ _ 1 1 q16
                                                                                    have q18 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q17 rfl
                                                                                    have q19 := Tropic.X.NF.mul _ q3 q3 q4 _ _ _ (Tropic.Op.powTwo q10 q3) (Tropic.X.NF.atom q10 q3) (Tropic.X.NF.atom q10 q3) q18
                                                                                    have q20 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                    let q21 := Tropic.Step.zero q10
                                                                                    have q22 := Tropic.X.NF.sub _ q21 _ (-1) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) _ _ (Tropic.Op.negRow q10 (Tropic.Step.one q10)) rfl
                                                                                      (Tropic.X.NF.one q10) q20
                                                                                    let q23 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q3 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q10))
                                                                                    have q24 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q23
                                                                                    have q25 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q24 rfl
                                                                                    let q26 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q23
                                                                                    have q27 := Tropic.X.NF.mul q10 (-1) q4 q5 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q2)
                                                                                      (Tropic.X.NF.setup q10))) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q23) q26 rfl q22 q19 q25
                                                                                    have q28 := @Cash.Proof.preB _ (Tropic.X.NF.setup q10) q12 _ _ _ 1 1 q16
                                                                                    have q29 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q28 rfl
                                                                                    have q30 := Tropic.X.NF.mul _ q12 q12 q13 _ _ _ (Tropic.Op.powTwo q10 q12) (Tropic.X.NF.atom q10 q12) (Tropic.X.NF.atom q10 q12) q29
                                                                                    let q31 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q12 (nat_lit 2)
                                                                                      (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q10)))
                                                                                    have q32 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q26 q31
                                                                                    have q33 := Tropic.X.NF.add _ q5 _ q14 _ _ _ (@Eq.refl (NSA.Obj.El q2) q14) q27 q30 q32
                                                                                    have q34 := @Cash.Proof.preB _ (Tropic.X.NF.setup q10) q3 _ _ _ 2 2 q16
                                                                                    have q35 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q34 rfl
                                                                                    have q36 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q23
                                                                                    have q37 := @Cash.Proof.preR _ (Tropic.X.NF.setup q10) q12 _ _ _ 2 q36
                                                                                    have q38 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q37 rfl
                                                                                    let q39 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q12 (nat_lit 2) q23
                                                                                    let q40 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q3 (nat_lit 4) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q10))
                                                                                    let q41 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q40
                                                                                    have q42 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q39) q41
                                                                                    have q43 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ q38 q35 q42
                                                                                    let q44 := Tropic.Op.mul q10 q4 q14
                                                                                    have q46 := Tropic.Step.square q10 q3 q4 (Tropic.Op.powTwo q10 q3)
                                                                                    have q47 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q17 rfl
                                                                                    let q48 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q3 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q10))
                                                                                    have q49 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q48
                                                                                    have q50 := @Cash.Proof.preR _ (Tropic.X.NF.setup q10) q12 _ _ _ 1 q49
                                                                                    have q51 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q50 rfl
                                                                                    let q52 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q12 (nat_lit 1) q48
                                                                                    have q53 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q52) q26
                                                                                    have q54 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ q51 q47 q53
                                                                                    let q55 := Tropic.Op.sub q10 q12 q3
                                                                                    let q56 := Tropic.Op.mul q10 q3 q55
                                                                                    have q57 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q48 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                    have q58 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) (@Cash.Proof.pre
                                                                                      (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q12 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q10))))
                                                                                    have q59 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q57 q58
                                                                                    have q60 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q10 q12 q3) (Tropic.X.NF.atom q10 q12) (Tropic.X.NF.atom q10 q3) q59
                                                                                    have q61 := Tropic.X.NF.mul _ q3 _ q56 _ _ _ (@Eq.refl (NSA.Obj.El q2) q56) (Tropic.X.NF.atom q10 q3) q60 q54
                                                                                    let q62 := Tropic.Op.neg q10 x
                                                                                    let q63 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q10) x (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q10))
                                                                                    have q64 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q63 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                    let q65 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (|x|) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q10))
                                                                                    have q66 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q65)
                                                                                    have q67 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q64 q66
                                                                                    have q68 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q10 (|x|) x) (Tropic.X.NF.atom q10 (|x|)) (Tropic.X.NF.atom q10 x) q67
                                                                                    have q69 := Tropic.X.D.good _ true q3 false _ _ q68 (Tropic.Op.maxX q10 x q62)
                                                                                    have q70 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q65
                                                                                    have q71 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q70 rfl
                                                                                    have q72 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q63
                                                                                    have q73 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) q72 rfl
                                                                                    have q74 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨1, 0, 1⟩) q65)
                                                                                      (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨0, 1, 1⟩) q63)
                                                                                    have q75 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ q71 q73 q74
                                                                                    have q76 := Tropic.X.NF.sub _ q21 _ _ (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q10)) _ _ (Tropic.Op.negRow q10 x) rfl (Tropic.X.NF.atom q10 x) q64
                                                                                    have q77 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q63 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                    have q78 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q77 q66
                                                                                    have q79 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q10 (|x|) q62) (Tropic.X.NF.atom q10 (|x|)) q76 q78
                                                                                    have q80 := Tropic.X.D.good _ true q3 false _ _ q79 (Tropic.Op.maxY q10 x q62)
                                                                                    have q81 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q72 rfl
                                                                                    let q82 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨1, 0, 1⟩) q63
                                                                                    have q83 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨1, 0, 1⟩) q65) q82
                                                                                    have q84 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ q71 q81 q83
                                                                                    have q91 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q48
                                                                                    have q92 := @Cash.Proof.preL _ (Tropic.X.NF.setup q10) q12 _ _ _ 1 q91
                                                                                    have q93 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q92 rfl
                                                                                    have q94 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q31 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q52)
                                                                                    have q95 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ q29 q93 q94
                                                                                    let q96 := Tropic.Op.mul q10 q12 q55
                                                                                    have q97 := Tropic.X.NF.mul _ q12 _ q96 _ _ _ rfl (Tropic.X.NF.atom q10 q12) q60 q95
                                                                                    have q100 := fun (q98 : ¬Tropic.Good q10 true false q12) => @Iff.mp (0 < q12) (¬Tropic.Good q10 true true q12) (Tropic.Op.ltNot q10 q21 q12) (@And.left _ _
                                                                                      (@Q_large _)) (Tropic.Step.sign_cover _ _ q98)
                                                                                    have q101 := Tropic.Step.prod_sign _ _ q55 q96 rfl _ false (Classical.byContradiction q100) (Tropic.Op.minY q10 (|x|) q12)
                                                                                    have q103 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q52 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                    have q104 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q31 q26)
                                                                                    have q105 := @Cash.Proof.both _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ _ q32 q103 q104
                                                                                    have q110 := @Cash.Proof.preB _ (Tropic.X.NF.setup q10) q12 _ _ _ 2 2 q16
                                                                                    have q111 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q110 rfl
                                                                                    have q112 := @Cash.Proof.preL _ (Tropic.X.NF.setup q10) q12 _ _ _ 2 q24
                                                                                    have q113 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q112 rfl
                                                                                    let q114 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q12 (nat_lit 4) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q10))
                                                                                    let q115 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q114
                                                                                    have q116 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q115 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q39)
                                                                                    have q117 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ q111 q113 q116
                                                                                    have q118 := Tropic.X.NF.mul _ _ _ _ _ _ _ (@Eq.refl (NSA.Obj.El q2) q15) q30 q33 q117
                                                                                    have q119 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q41 q115
                                                                                    have q120 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                    have q121 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q115 q41)
                                                                                    have q122 := @Cash.Proof.both _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ _ q119 q120 q121
                                                                                    have q124 := Tropic.X.NF.mul _ _ _ _ _ _ _ (Tropic.Op.powSplit q10 q12 2 2) q30 q30 q111
                                                                                    have q125 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q34 rfl
                                                                                    have q126 := Tropic.X.NF.mul _ q5 q5 q6 _ _ _ (Tropic.Op.powTwo q10 q5) q27 q27 q125
                                                                                    have q127 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q114 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                    have q128 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q40)
                                                                                    have q129 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q127 q128
                                                                                    have q130 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q10 q6 q7) q126 q124 q129
                                                                                    have q131 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q114 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                    have q132 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q40 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                    have q133 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q10))
                                                                                    have q134 := @Cash.Proof.both _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ _ q131 q132 q133
                                                                                    have q137 := Tropic.Step.square q10 q12 q13 (Tropic.Op.powTwo q10 q12)
                                                                                    have q154 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q57 q66
                                                                                    have q155 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q10 (|x|) q3) (Tropic.X.NF.atom q10 (|x|)) (Tropic.X.NF.atom q10 q3) q154
                                                                                    have q156 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q65 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                    have q157 := @Cash.Proof.both _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ _ q156 q57 q133
                                                                                    have q159 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q65 (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) rfl
                                                                                    let q160 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q48
                                                                                    have q161 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q82 q160
                                                                                    have q162 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) (⟨0, 1, 1⟩) q65)
                                                                                      (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q82 q160)
                                                                                    have q163 := @Cash.Proof.both _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ _ q159 q161 q162
                                                                                    have q165 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q65 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                                                                    have q166 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q63 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                                                                    have q167 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q10) q160
                                                                                    have q168 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q166 q167
                                                                                    have q169 := @Cash.Proof.both _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ _ q165 q168 q167
                                                                                    have q182 := fun (q1 : ¬q6 ≤ q7) => have q140 := (fun (q88 : Tropic.Good q10 true false q3) =>
                                                                                      have q102 := (Tropic.Step.prod_sign _ _ q55 q56 rfl _ false q88 (Tropic.Op.minY q10 (|x|) q12) :); have q106 := (Tropic.X.D.plus _ _ _ _ _ _
                                                                                      (Tropic.X.D.good _ _ q14 false _ _ q61 q102) (Tropic.X.D.good _ _ q14 false _ _ q97 q101) q105 :); have q107 := (Tropic.Step.prod_sign q10 q4 q14 q44
                                                                                      (@Eq.refl (NSA.Obj.El q2) q44) false false q46 (Tropic.X.D.donePos _ _ _ _ q106 q33) :); have q108 := (fun (q90 : Tropic.Promo q10 false q11 q44) =>
                                                                                      Tropic.Step.promo_sign _ _ _ _ q90 q107 :); have q109 := (Tropic.X.D.lack _ _ _ _ _ (Tropic.X.NF.mul _ q4 _ q44 _ _ _ rfl q19 q33 q43) q108 :);
                                                                                      have q136 := (fun (q89 : ¬Tropic.Promo q10 false q11 q15) => have q123 := (Tropic.X.D.plus _ _ _ _ _ _ q109 (Tropic.X.D.lack _ _ _ _ _ q118 q89) q122 :);
                                                                                      have q135 := (@Iff.mpr _ (Tropic.Good q10 true true q11) (Tropic.Op.leSub q10 q6 q7) (Tropic.X.D.doneNeg _ _ _ _ _ q123 q130 q134) :); (q1 q135 :) :);
                                                                                      have q138 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ q137 (Tropic.X.D.donePos _ _ _ _ q106 q33) :); (Tropic.Step.promo_sign _ _ _ _
                                                                                      (Classical.byContradiction q136) q138 :) :); have q152 := (fun (q85 : ¬Tropic.Good q10 false false (Tropic.Op.sub q10 |x| q3)) =>
                                                                                      have q141 := (Tropic.Step.of_zero _ _ true (Tropic.Op.minComp _ _ _ q85) :); have q142 := (Tropic.Step.prod_sign _ q3 _ q56 rfl true _
                                                                                      (Tropic.Step.sign_cover _ _ q140) q141 :); have q143 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.good _ _ q14 false _ _ q61 q142)
                                                                                      (Tropic.X.D.good _ _ q14 false _ _ q97 q101) q105 :); have q144 := (Tropic.Step.prod_sign q10 q4 q14 q44 (@Eq.refl (NSA.Obj.El q2) q44) false false q46
                                                                                      (Tropic.X.D.donePos _ _ _ _ q143 q33) :); have q145 := (fun (q87 : Tropic.Promo q10 false q11 q44) => Tropic.Step.promo_sign _ _ _ _ q87 q144 :);
                                                                                      have q146 := (Tropic.X.D.lack _ _ _ _ _ (Tropic.X.NF.mul _ q4 _ q44 _ _ _ rfl q19 q33 q43) q145 :); have q149 := (fun
                                                                                      (q86 : ¬Tropic.Promo q10 false q11 q15) => have q147 := (Tropic.X.D.plus _ _ _ _ _ _ q146 (@Tropic.X.D.lack q10 q11 _ q15 _ q118 q86) q122 :);
                                                                                      have q148 := (@Iff.mpr _ (Tropic.Good q10 true true q11) (Tropic.Op.leSub q10 q6 q7) (Tropic.X.D.doneNeg _ _ _ _ _ q147 q130 q134) :); (q1 q148 :) :);
                                                                                      have q150 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ q137 (Tropic.X.D.donePos _ _ _ _ q143 q33) :); (Tropic.Step.promo_sign _ _ _ _
                                                                                      (Classical.byContradiction q149) q150 :) :); have q153 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q152) :);
                                                                                      have q158 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q3 _ _ _ q155 q153) q157 :); have q164 := (Tropic.X.D.plus _ _ _ _ _ _
                                                                                      (Tropic.X.D.scale _ _ _ _ _ _ _ _ q80 q84) q158 q163 :); have q170 := (Tropic.X.D.plus _ _ _ _ _ _
                                                                                      (Tropic.X.D.scale _ _ _ _ _ _ _ _ q69 q75) q164 q169 :); have q171 := (Tropic.X.D.donePos _ _ _ _ q170 (Tropic.X.NF.atom q10 q3) :);
                                                                                      have q172 := (Tropic.Step.prod_sign _ _ q55 q56 rfl _ false q171 (Tropic.Op.minY q10 (|x|) q12) :); have q173 := (Tropic.X.D.plus _ _ _ _ _ _
                                                                                      (Tropic.X.D.good _ _ q14 false _ _ q61 q172) (Tropic.X.D.good _ _ q14 false _ _ q97 q101) q105 :); have q174 := (Tropic.Step.prod_sign q10 q4 q14 q44
                                                                                      (@Eq.refl (NSA.Obj.El q2) q44) false false q46 (Tropic.X.D.donePos _ _ _ _ q173 q33) :); have q175 := (fun (q45 : Tropic.Promo q10 false q11 q44) =>
                                                                                      Tropic.Step.promo_sign _ _ _ _ q45 q174 :); have q176 := (Tropic.X.D.lack _ _ _ _ _ (Tropic.X.NF.mul _ q4 _ q44 _ _ _ rfl q19 q33 q43) q175 :);
                                                                                      have q179 := (fun (q8 : ¬Tropic.Promo q10 false q11 q15) => have q177 := (Tropic.X.D.plus _ _ _ _ _ _ q176
                                                                                      (@Tropic.X.D.lack q10 q11 _ q15 _ q118 q8) q122 :); have q178 := (@Iff.mpr _ (Tropic.Good q10 true true q11) (Tropic.Op.leSub q10 q6 q7)
                                                                                      (Tropic.X.D.doneNeg _ _ _ _ _ q177 q130 q134) :); (q1 q178 :) :); have q180 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ q137
                                                                                      (Tropic.X.D.donePos _ _ _ _ q173 q33) :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q179) q180 :)
                                                                                    exact Classical.byContradiction q182))
  linarith [sq_nonneg (sign s * square x - 2*clip*x)]

end Deck
end OAI.NumberTheory.RankCircuits.XTR.Player
