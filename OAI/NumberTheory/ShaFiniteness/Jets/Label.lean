-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.ShaFiniteness.Jets.Paid
public import OAI.NumberTheory.ShaFiniteness.Jets.Reparam
public import OAI.NumberTheory.ShaFiniteness.Jets.Copy

/-!
## Heights and shape of auxiliary matrices
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits.EC FF Jet Classical Filter

variable {E : Geo} {K : Amb} {d j k : ℕ}

namespace Stamp

structure Label (x : Stamp E) (K : Amb) (n : ℕ) (p : Prop) (z : ℂ) : Prop where
  paid : x.Paid n z
  mem : z ∈ K
  shape : z ≠ 0 → p

namespace Label
variable {x : Stamp E} {n m : ℕ} {p q r : Prop} {z z' : ℂ}

lemma zero : x.Label K n p 0 := ⟨paid_zero,zero_mem _,fun h => (h rfl).elim⟩

lemma mul (h : x.Label K n p z) (h' : x.Label K m q z') (hr : p → q → r) :
    x.Label K (n+m) r (z*z') :=
  ⟨h.paid.mul h'.paid,mul_mem h.mem h'.mem,
    fun ne => hr (h.shape (left_ne_zero_of_mul ne)) (h'.shape (right_ne_zero_of_mul ne))⟩

lemma raise [NeZero m] (h : x.Label K n p z) (hle : n ≤ m*k) :
    (x.boost m).Label K k p z :=
  ⟨h.paid.raise hle,h.mem,h.shape⟩

lemma sum {f : Fin k → ℂ} (h : ∀ i, x.Label K n p (f i)) :
    x.Label K (k+n) p (∑ i, f i) := by
  refine ⟨paid_sum (fun i => (h i).paid), sum_mem (fun i _ => (h i).mem), fun ne => ?_⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
  exact (h i).shape hi

lemma scale (h : x.Label K n p z) (hc : z' ∈ K) (hx : x.w.v z' ≤ x.M) (j : ℕ) :
    x.Label K (j+n) p (z'^j * z) :=
  mul (p := True) ⟨paid_pow hx j,pow_mem hc _,fun _ => trivial⟩ h fun _ => id

end Label
end Stamp
open Stamp

structure Margin {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ι → ι → Prop) (b : ℝ)
    (B : Matrix ι ι K) : Prop where
  tag : Tag B b
  unit : IsUnit B
  shape : ∀ x y, B x y ≠ 0 → r x y

instance : (postage E).NeBot := by
  apply Filter.NeBot.mk
  intro h
  obtain ⟨f,-,k,hf⟩ := Postage.extract
    (show ∀ᶠ _ in postage E, False by rw [h]; simp)
  exact hf ⟨.inf (RingEquiv.refl _), _, k _⟩ le_rfl

lemma Postage.margin (K : Amb) {p : Stamp E → Prop} (h : ∀ᶠ x in postage E, p x) :
    ∃ c : ℝ, ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℂ},
      IsUnit B → ∀ {n : ℕ} {r : ι → ι → Prop},
        (∀ x, p x → ∀ i j, x.Label K n (r i j) (B i j)) →
        ∃ A : Matrix ι ι K, Copy A B ∧ Margin r (n*c) A := by
  obtain ⟨c,-,t⟩ := Postage.tag (K := K) h
  obtain ⟨x,hx⟩ := h.exists
  refine ⟨c, ?_⟩
  intro ι _ _ B hu n r hr
  have hc := copy_of_mem (fun i j => (hr x hx i j).mem)
  refine ⟨_,hc,t _ _ ?_, hc.unit hu, ?_⟩
  · intro y hy i j
    rw [hc i j]
    exact (hr y hy i j).paid
  · intro i j ne
    exact (hr x hx i j).shape fun e => ne (Subtype.ext ((hc i j).trans e))

def edge (i v : (Coord d j × Fin k)) : Prop :=
  i.1.1 = v.1.1 ∧ i.2 ≤ v.2

lemma edge.trans {i y v : (Coord d j × Fin k)} (h : edge i y) (h' : edge y v) :
    edge i v := ⟨h.1.trans h'.1,h.2.trans h'.2⟩

variable [NeZero d] {P : Pt}

structure GridFunds (x : Stamp E) (K : Amb) (d : ℕ) (P : Pt) (f : FF E) : Prop where
  point : P ∈ Defined E K
  based (t : Grid d) : (shift t.val f).Based K
  holds (t : Grid d) : (x.disk P).Holds (shift t.val f) x.M

namespace GridFunds

lemma eventual [NumberField K] (hp : P ∈ Defined E K) (hd : grid d ≤ Defined E K)
    {f : FF E} (hf : f.Based K) (hu : UnitGrid d P f) :
    ∀ᶠ x in postage E, GridFunds x K d P f := by
  have b (t : Grid d) := hf.shift (hd t.property)
  have h : ∀ᶠ x in postage E, ∀ t : Grid d, (x.disk P).Holds (shift t.val f) x.M :=
    eventually_all.mpr fun t => Postage.unit (b t) hp ((jump_shift ..).mpr (hu t))
  exact h.mono fun _ hx => ⟨hp,b,hx⟩

variable {x : Stamp E} {f : FF E} (h : GridFunds x K d P f)
include h

lemma here (n : ℕ) (i v : Coord d j) :
    x.Label K (46*j) (i.1=v.1) ((Read.here E P).mult d j (f ^ (j/n)) i v) := by
  rw [Read.mult_apply]
  split
  next he =>
    rw [Read.obs, Read.move_here, map_pow]
    refine ⟨?_, ((Chart.based_std h.point).jet j).get ((h.based _).pow _) _, fun _ => he.1⟩
    apply (((h.holds _).pow _).taylor x.tiny _).trans
    rw [Stamp.radius]
    apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by (set_option backward.isDefEq.respectTransparency false in
                                                                     have q3 := RankCircuits.Tropic.Op.divRow RankCircuits.Mist.kit (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit (Geo.slack E x.w) 13)
                                                                       (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))
                                                                     have q4 := RankCircuits.Tropic.Step.pow_odd RankCircuits.Mist.kit (Geo.slack E x.w) (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit (Geo.slack E x.w) 13) 6 rfl false
                                                                     have q5 := @Eq.refl ℝ (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit
                                                                       (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)))
                                                                     have q6 := RankCircuits.Tropic.Step.inv_good _ _ _ q5 true false
                                                                     have q7 := @Eq.refl ℝ (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))
                                                                     have q8 := RankCircuits.Tropic.Step.inv_good _ _ _ q7 true false
                                                                     have q9 := RankCircuits.Tropic.Step.pow_even RankCircuits.Mist.kit x.M (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32) 16 rfl
                                                                     have q14 := fun (q1 : (¬0 ≤ Geo.slack E x.w ^ 13 / (x.M ^ 32)⁻¹ :)) => have q11 := (fun (q2 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true false
                                                                       (Geo.slack E x.w)) => have q10 := (RankCircuits.Tropic.Step.prod_sign _ _ _ _ q3 _ _ (Iff.mpr q4 q2) (Iff.mpr q6 (Iff.mpr q8 q9)) :); (q1 q10 :) :);
                                                                       have q12 := (RankCircuits.Mist.Rule.bridge_np (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit) (Geo.slack E x.w) true (@Iff.mp _ _
                                                                       (@RankCircuits.Tropic.Op.leSub _ _ _) (@And.left _ _ (@Geo.slack_basic E _))) q11 :); have q13 := (RankCircuits.Tropic.Step.sign_cover RankCircuits.Mist.kit
                                                                       (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit) q12 :); (RankCircuits.Tropic.Step.pos_one _ q13 :)
                                                                     exact byContradiction q14))
      (show _ ≤ x.M ^ 45 by (set_option backward.isDefEq.respectTransparency false in
                             let q2 := Geo.slack E x.w
                             let q3 : ℝ := RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit q2 13
                             let q4 : ℝ := RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32
                             let q5 : ℝ := RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4
                             let q6 : ℝ := RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q5
                             let q7 : ℝ := RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q3) (Real.log q6)
                             let q8 : ℝ := RankCircuits.Tropic.Op.div RankCircuits.Mist.kit q3 q5
                             let q9 := Real.log q8
                             let q10 : ℝ := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q7 q9
                             let q11 : ℝ := RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 45
                             let q12 : ℝ := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q9 (Real.log q11)
                             let q13 : (RankCircuits.Tropic.Basis RankCircuits.Mist.kit) := { base := 163, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2
                                                                                                (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => Real.log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h =>
                                                                                                Real.log q2) fun h => Real.log q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => Real.log x.M)
                                                                                                (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (fun h => Real.log q5) fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)))
                                                                                                (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => Real.log q6)
                               (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => q7) fun h => q10)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => q9) fun h =>
                               Real.log q11) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => q12) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q2) (Real.log x.M)))) }
                             have q14 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q13 0 (Real.log q3) 163 rfl rfl
                             have q15 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q13 1 (Real.log q2) 163 rfl rfl
                             have q16 := RankCircuits.Tropic.Lin.rscale _ _ _ _ q14 _ _ q15 _ _ (RankCircuits.Mist.Rule.log_pow q2 13)
                             have q17 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q13 2 (Real.log q4) 163 rfl rfl
                             have q18 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q13 3 (Real.log x.M) 163 rfl rfl
                             have q19 := RankCircuits.Tropic.Lin.rscale RankCircuits.Mist.kit q13 (Real.log q4) (RankCircuits.Tropic.Pack.spot (Nat.pow 163 2)) q17 (Real.log x.M) (RankCircuits.Tropic.Pack.spot (Nat.pow 163 3)) q18 1 32
                               (RankCircuits.Mist.Rule.log_pow x.M 32)
                             have q20 := RankCircuits.Tropic.Lin.rzNeg RankCircuits.Mist.kit q13 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 163 2)) 1)
                               (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 163 3)) 32))) q19
                             have q21 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q16) _ q20
                             have q22 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q13 4 (Real.log q5) 163 rfl rfl
                             have q23 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q13 5 (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) 163 rfl rfl
                             have q24 := RankCircuits.Tropic.Lin.radd _ _ _ _ q22 _ _ q17 _ _ q23 (RankCircuits.Mist.Rule.log_inv q4)
                             have q25 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q24 _ (@RankCircuits.Tropic.Lin.rzNeg _ q13 _ (@RankCircuits.Tropic.Lin.radd _ q13 _ _ (@RankCircuits.Tropic.spot_intro _ q13 6 _ 163 rfl rfl) _ _ q22 _ _ q23
                               (@RankCircuits.Mist.Rule.log_inv q5)))
                             have q26 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q13 7 q7 163 rfl rfl
                             have q27 := RankCircuits.Tropic.Lin.radd _ _ _ _ q14 _ _ (@RankCircuits.Tropic.spot_intro _ q13 6 _ 163 rfl rfl) _ _ q26 rfl
                             have q28 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q13 8 q10 163 rfl rfl
                             have q29 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q13 9 q9 163 rfl rfl
                             have q30 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit q7 q9
                             have q31 := RankCircuits.Tropic.Lin.radd RankCircuits.Mist.kit q13 q10 (RankCircuits.Tropic.Pack.spot (Nat.pow 163 8)) q28 q9 (RankCircuits.Tropic.Pack.spot (Nat.pow 163 9)) q29 q7 (RankCircuits.Tropic.Pack.spot
                               (Nat.pow 163 7)) q26 q30
                             have q32 := RankCircuits.Tropic.Lin.rzNeg RankCircuits.Mist.kit q13 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 163 8)) (RankCircuits.Tropic.Pack.spot
                               (Nat.pow 163 9))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 163 7)))) q31
                             have q33 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q13 10 (Real.log q11) 163 rfl rfl
                             have q34 := RankCircuits.Tropic.Lin.rscale _ _ _ _ q33 _ _ q18 _ _ (RankCircuits.Mist.Rule.log_pow x.M 45)
                             have q35 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q13 11 q12 163 rfl rfl
                             have q36 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit q9 (Real.log q11)
                             have q37 := RankCircuits.Tropic.Lin.radd _ _ _ _ q35 _ _ q33 _ _ q29 q36
                             have q38 := RankCircuits.Tropic.Lin.rzNeg RankCircuits.Mist.kit q13 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 163 11)) (RankCircuits.Tropic.Pack.spot
                               (Nat.pow 163 10))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 163 9)))) q37
                             have q39 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (Real.log q2) (Real.log x.M)
                             have q40 := RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ q13 12 _ 163 rfl rfl) _ _ q18 _ _ q15 q39
                             have q41 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q38 _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q40 13)
                             have q42 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q27 _ q32) _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q34 _ q41)
                             have q43 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q21 _ q25) _ q42
                             have q44 := RankCircuits.Tropic.Lin.ofZero _ _ true q12 _ q43
                             have q45 := RankCircuits.Tropic.Op.divRow RankCircuits.Mist.kit q3 q5
                             let q48 : ℝ := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q8 q11
                             have q49 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q8 q11
                             have q52 := RankCircuits.Tropic.Step.pow_odd RankCircuits.Mist.kit x.M q11 22 rfl false
                             have q54 := RankCircuits.Tropic.Step.pow_odd RankCircuits.Mist.kit q2 q3 6 rfl false
                             have q56 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit) q2
                             have q57 := @Iff.mp (1 ≤ q2) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit) q2)) q56
                               (@And.left _ _ (@Geo.slack_basic E _))
                             have q58 := RankCircuits.Tropic.Step.pow_odd RankCircuits.Mist.kit q2 q3 6 rfl true
                             have q61 := fun (q55 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true false q3) => have q59 := (Iff.mp q58 (RankCircuits.Tropic.Step.sign_cover _ _ q55) :); have q60 := (RankCircuits.Mist.Rule.bridge_nn
                               (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit) q2 true q57 q59 :); (RankCircuits.Tropic.Step.pos_one _ q60 :)
                             have q62 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q2 x.M
                             have q63 := @Iff.mp _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q2 x.M)) q62 (@slack E x)
                             have q65 := fun (q53 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true false x.M) => RankCircuits.Mist.Rule.bridge_np q2 x.M true q63 q53 (Iff.mp q54 (byContradiction q61))
                             have q73 := fun (q71 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q2) => have q72 := (RankCircuits.Mist.Rule.bridge_nn (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit) q2 true q57 q71 :);
                               (RankCircuits.Tropic.Step.pos_one _ q72 :)
                             have q74 := RankCircuits.Mist.Rule.bridge_lr q2 x.M false q63 q73
                             have q75 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q13 12 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q2) (Real.log x.M)) 163 rfl rfl
                             have q76 := RankCircuits.Tropic.Lin.ofGood _ _ true q12 true _ _ q75 q74
                             have q77 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 163 12))) q76 13
                             have q80 := RankCircuits.Tropic.Step.inv_good RankCircuits.Mist.kit q5 q6 (@Eq.refl ℝ q6) true true
                             have q81 := RankCircuits.Tropic.Step.inv_good RankCircuits.Mist.kit q4 q5 (@Eq.refl ℝ q5) true true
                             have q82 := RankCircuits.Tropic.Step.pow_zero_link RankCircuits.Mist.kit x.M q4 31 rfl
                             have q83 := RankCircuits.Tropic.Step.pow_zero_link RankCircuits.Mist.kit x.M q11 44 rfl
                             have q94 := fun (q1 : (¬q2 ^ 13 / (x.M ^ 32)⁻¹ ≤ x.M ^ 45 :)) => have q51 := (fun (q47 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q48) => have q50 := (@Iff.mpr _
                               (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q48) q49 q47 :); (q1 q50 :) :); have q68 := (fun (q46 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q8) =>
                               have q66 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q8 true q46 :); (RankCircuits.Mist.Rule.bridge_pn q8 q11 false q51 (Iff.mpr q52 (byContradiction q65)) q66 :) :);
                               have q69 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q10 false (RankCircuits.Mist.Rule.log_mul _ _ _ q45 q68) :); have q70 := (RankCircuits.Tropic.Lin.ofGood _ _ _ q12 _ _ _ q28 q69 :);
                               have q78 := (RankCircuits.Tropic.Lin.plus _ _ _ _ (RankCircuits.Tropic.Pack.spot (Nat.pow 163 8)) q70 _ q77 :); have q91 := (fun (q79 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q11) =>
                               have q84 := (RankCircuits.Tropic.Step.sign_zero _ _ (Iff.mpr q52 (byContradiction q65)) q79 :); have q85 := (@Iff.mp (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q11)
                               (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false x.M) q83 q84 :); have q86 := (@Iff.mpr (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q4)
                               (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false x.M) q82 q85 :); have q87 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q4 true q86 :); have q88 := (@Iff.mpr
                               (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q6) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q5) q80 (Iff.mpr q81 q87) :);
                               have q89 := (RankCircuits.Tropic.Step.prod_sign _ _ _ q8 q45 _ _ (byContradiction q61) q88 :); (RankCircuits.Mist.Rule.bridge_pn q8 q11 false q51 (Iff.mpr q52 (byContradiction q65)) q89 :) :);
                               have q92 := (RankCircuits.Mist.Rule.bridge_s q8 q11 false q51 q91 :); (RankCircuits.Tropic.Lin.finish RankCircuits.Mist.kit q13 true q12 true (RankCircuits.Tropic.Pack.spot (Nat.pow 163 11))
                                                                                                        (@RankCircuits.Tropic.spot_intro _ _ 11 _ 163 rfl rfl) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                                                                        (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus
                                                                                                        (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 163 0)) 1) (RankCircuits.Tropic.Pack.swap
                                                                                                        (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 163 1)) 13)))) (RankCircuits.Tropic.Pack.swap
                                                                                                        (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 163 2)) 1)
                                                                                                        (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 163 3)) 32)))))
                                                                                                        (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot
                                                                                                        (Nat.pow 163 4)) (RankCircuits.Tropic.Pack.spot (Nat.pow 163 2))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                                                                                        (Nat.pow 163 5)))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                                                                        (RankCircuits.Tropic.Pack.spot (Nat.pow 163 6)) (RankCircuits.Tropic.Pack.spot (Nat.pow 163 4))) (RankCircuits.Tropic.Pack.swap
                                                                                                        (RankCircuits.Tropic.Pack.spot (Nat.pow 163 5))))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                                                                        (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 163 0))
                                                                                                        (RankCircuits.Tropic.Pack.spot (Nat.pow 163 6))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 163 7))))
                                                                                                        (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot
                                                                                                        (Nat.pow 163 8)) (RankCircuits.Tropic.Pack.spot (Nat.pow 163 9))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                                                                                        (Nat.pow 163 7)))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
                                                                                                        (RankCircuits.Tropic.Pack.spot (Nat.pow 163 10)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times
                                                                                                        (RankCircuits.Tropic.Pack.spot (Nat.pow 163 3)) 45))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap
                                                                                                        (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 163 11))
                                                                                                        (RankCircuits.Tropic.Pack.spot (Nat.pow 163 10))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 163 9)))))
                                                                                                        (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot
                                                                                                        (Nat.pow 163 12)) (RankCircuits.Tropic.Pack.spot (Nat.pow 163 3))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                                                                                        (Nat.pow 163 1)))) 13))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 163 8))
                                                                                                        (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 163 12))) 13)))
                                                                                                        (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q44 _ q78) 0 (@RankCircuits.Tropic.checked _ q13 _ 163 rfl rfl) q92 :)
                             exact byContradiction q94)) _) (pow_nonneg x.pos.le _))
    rw [← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ x.one (by have := Nat.div_le_self j n; omega)
  exact Label.zero

lemma path (n : ℕ) {a : Option (Arc E K)} (ha : x.Funded a) (i v : Coord d j × Fin k) :
    x.Label K (47*j+96*k) (edge i v)
      (flat ((along P a k).mult d j (f ^ (j/n))) i v) := by
  rw [flat_coeff]
  split
  next hv =>
    rw [Read.mult_apply]
    split
    next he =>
      rw [Read.obs,map_pow]
      exact ⟨(ha.move ((h.holds _).pow _) _ _).inc (by have := Nat.div_le_self j n; omega),
        (based_along h.point a k).move ((h.based _).pow _) _ _, fun _ => ⟨he.1,hv⟩⟩
    rw [map_zero]; exact Label.zero
  exact Label.zero

end GridFunds

namespace Jet

lemma rows_label {S : Jet k ℂ →ₐ[ℂ] Jet k ℂ} {x : Stamp E} {n}
    (hS : ∀ i v : Fin k, x.Paid n (cf i (S (ind ^ v.val))))
    (hb : ∀ v, (S (ind ^ v)).Based K) (i v : Coord d j × Fin k) :
    x.Label K n (edge i v) (rows S.toLinearMap i v) := by
  rcases lt_or_ge v.2 i.2 with hl|hl
  · rw [rows_upper _ _ _ hl]; exact Label.zero
  rw [rows_apply]
  split
  next he => exact ⟨hS _ _,hb _ _,fun _ => ⟨congrArg Prod.fst he,hl⟩⟩
  exact Label.zero

lemma label_mul_rows {x : Stamp E} {n m : ℕ} {S : Module.End ℂ (Jet k ℂ)}
    {B : Matrix (Coord d j × Fin k) (Coord d j × Fin k) ℂ}
    (hb : ∀ i v, x.Label K n (edge i v) (B i v))
    (hs : ∀ i v : Coord d j × Fin k, x.Label K m (edge i v) (rows S i v))
    (i v : Coord d j × Fin k) :
    x.Label K (k+(n+m)) (edge i v) ((B * rows (ι := Coord d j) S) i v) ∧
    x.Label K (k+(m+n)) (edge i v) ((rows (ι := Coord d j) S * B) i v) := by
  rw [rows,mul_separate,separate_mul]
  constructor <;> apply Label.sum <;> intro r
  · specialize hs (v.1,r) v
    rw [rows,separate_apply,if_pos rfl] at hs
    exact (hb _ _).mul hs edge.trans
  · specialize hs i (i.1,r)
    rw [rows,separate_apply,if_pos rfl] at hs
    exact hs.mul (hb _ _) edge.trans

end Jet
end OAI.NumberTheory.ShaFiniteness.Jets
