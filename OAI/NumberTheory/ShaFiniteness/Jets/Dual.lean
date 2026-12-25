-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.ShaFiniteness.Jets.Peel
public import OAI.NumberTheory.ShaFiniteness.Jets.Packet

/-!
## Dual kernels for interpolation

We estimate the value of a column at a target point by multiplying by a
function with known divisor and with a simple pole at that point. The product
has only two possible poles, and its principal part away from the target
is known by interpolation. This lets us apply the peeling estimate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets.Packet

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC FF Divisor Filter

variable {E : Geo} {w : World} {d j : ℕ} [NeZero d]
  {H : Packet E d j} {P Q : Pt} {M : ℝ}

def residueDiv (H : Packet E d j) (P : Pt) : Divisor := H.diff + atom (P+H.α) - atom P

structure Dual (H : Packet E d j) (w : World) (P) where
  g : FF E
  div : g.HasDiv (H.residueDiv P)
  c : ℝ
  pos : 0 < c
  formula : ∀ᶠ X in cofinite, g.Jump X 0 ∧
    w.v (g.eval X) = c * (E.delta w (H.b + d • X) / E.delta w (d • X)) ^ j *
      (E.delta w (X-P-H.α) / E.delta w (X-P))

lemma dual_exists (H : Packet E d j) (w : World) (P) : Nonempty (H.Dual w P) := by
  have h : degree (H.residueDiv P) = 0 := by simp [residueDiv, diff_degree]
  obtain ⟨g,hg⟩ := principal_exists E h (by simp [residueDiv, diff_abel])
  obtain ⟨c,hc,eg⟩ := hg.green_eq w
  obtain ⟨a,ha,ea⟩ := green_fiber d E w (-H.b)
  obtain ⟨b,hb,eb⟩ := green_fiber d E w 0
  refine ⟨g,hg,c * (a/b)^j,by positivity,?_⟩
  have avoid (R : Pt) : ∀ᶠ X in cofinite, X ≠ R := le_cofinite_iff_eventually_ne.mp le_rfl _
  filter_upwards [generic_zero (H.residueDiv P), avoid P, avoid (P + H.α),
    (tendsto_mul d).eventually (avoid (-H.b)), (tendsto_mul d).eventually (avoid 0)]
    with X hx hxP hxα hxb hx0
  refine ⟨(hg X).congr hx, ?_⟩
  rw [eg X hx, residueDiv, diff, poles, green_sub, green_add, green_sub,
    green_atom _ _ hxP, green_atom _ _ hxα, green_nsmul, green_nsmul,
    ea _ hxb, eb _ hx0, ← sub_sub, sub_neg_eq_add, add_comm _ H.b, sub_zero]
  simp only [div_eq_mul_inv, mul_inv, ← inv_pow, mul_pow]
  ring

namespace Dual

variable (L : H.Dual w P)

lemma at_target (hn : d • P ≠ 0) (hp : H.Clear P) :
    L.g.Jump P (-1) := by
  have ne : P ≠ P + H.α := by simpa using (show H.α ≠ 0 from H.nonzero)
  apply (L.div P).congr
  simp [residueDiv, H.diff_outside hn, poles_apply, ne, (show _ ≠ _ from hp)]

lemma off (hne : Q ≠ P) : L.g.Van Q (H.diff Q) := by
  apply (L.div Q).van.mono
  simpa [residueDiv, hne] using (atom_nonneg (P+H.α) Q : 0 ≤ atom (P+H.α) Q)

lemma zero (hne : P ≠ 0) : L.g.Van 0 (-j) := by
  rw [← H.diff_grid 0]
  exact L.off hne.symm

lemma reg (hne : Q ≠ P) (hn : d • Q ≠ 0) : L.g.Reg Q :=
  (L.off hne).reg (by rw [H.diff_outside hn, poles_apply]; split <;> omega)

lemma inv (hQ : H.Clear Q) (hne : Q ≠ P + H.α) : L.g⁻¹.Reg Q := by
  apply (L.div Q).inv.van.reg
  rw [neg_nonneg, residueDiv, Finsupp.sub_apply, Finsupp.add_apply, atom_ne hne,
    add_zero, sub_nonpos]
  apply le_trans _ (atom_nonneg P Q)
  rcases eq_or_ne (d • Q) 0 with hn|hn
  · let t : Grid d := ⟨Q, hn⟩
    change H.diff t.val ≤ 0
    rw [diff_grid]; omega
  rw [H.diff_outside hn, poles_apply, if_neg hQ]
  exact le_rfl

lemma cancel (n : Fin j) (Q) (hq : Q ≠ 0) (hne : Q ≠ P) :
    (H.column (0,n) * L.g).Reg Q := by
  have hv : (H.column (0,n)).Van Q (-H.diff Q) := by
    rcases eq_or_ne (d • Q) 0 with hn|hn
    · let t : Grid d := ⟨Q, hn⟩
      have ht : t ≠ 0 := fun he => hq (congrArg Subtype.val he)
      change (H.column (0,n)).Van t.val (-H.diff t.val)
      rw [diff_grid, neg_neg]
      exact H.column_vanish ht
    rw [H.diff_outside hn]
    exact H.column_fits _ _
  exact (hv.mul (L.off hne)).reg (by omega)

lemma estimate {D : Disk E w} (hd : D.Tiny) (h0 : D.center = 0)
    (hn : d • P ≠ 0) (hp : H.Clear P) {B : ℝ}
    (hb : D.Holds (L.g / pole E j) B) (n : Fin j) :
    w.v ((H.column (0,n)).eval P) * w.v (coeff L.g P) ≤
      B * (E.slack w ^ 40 / D.r) ^ j := by
  have hu : D.Holds (u E) 1 := by
    have := hd.param
    rw [h0, param_zero] at this
    exact this.mono (by (set_option backward.isDefEq.respectTransparency false in
                         let q2 := Geo.slack E w
                         let q3 : ℝ := Tropic.Op.pow Mist.kit q2 12
                         let q4 : ℝ := Tropic.Op.add Mist.kit (Real.log D.r) (Real.log q3)
                         let q5 : ℝ := Tropic.Op.mul Mist.kit D.r q3
                         let q6 := Real.log q5
                         let q7 : ℝ := Tropic.Op.sub Mist.kit q4 q6
                         let q8 : ℝ := Tropic.Step.one Mist.kit
                         let q9 : ℝ := Tropic.Op.sub Mist.kit q6 (Real.log q8)
                         let q10 : ℝ := Tropic.Op.pow Mist.kit q2 32
                         let q11 : ℝ := Tropic.Op.mul Mist.kit D.r q10
                         let q12 := Real.log q11
                         let q13 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log D.r) (Real.log q10)) q12
                         let q14 : (Tropic.Basis Mist.kit) := { base := 169, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q2) fun h =>
                                                                  Real.log D.r)) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => q4) fun h => q7) (Tropic.fork Mist.kit 5 (fun h => q6) fun h => q9))) (Tropic.fork Mist.kit 9
                           (Tropic.fork Mist.kit 7 (fun h => Real.log q8) (Tropic.fork Mist.kit 8 (fun h => Real.log q10) fun h => Tropic.Op.add Mist.kit (Real.log D.r) (Real.log q10))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10
                           (fun h => q13) fun h => q12) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit q12 (Real.log q8)) fun h => Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q2)))) }
                         have q15 := Tropic.spot_intro Mist.kit q14 0 (Real.log q3) 169 rfl rfl
                         have q16 := Tropic.spot_intro Mist.kit q14 1 (Real.log q2) 169 rfl rfl
                         have q17 := Tropic.Lin.rscale _ _ _ _ q15 _ _ q16 _ _ (Mist.Rule.log_pow q2 12)
                         have q18 := Tropic.spot_intro Mist.kit q14 2 (Real.log D.r) 169 rfl rfl
                         have q19 := Tropic.Lin.radd _ _ _ _ q18 _ _ q15 _ _ (Tropic.spot_intro Mist.kit q14 3 q4 169 rfl rfl) rfl
                         have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q17) _ q19
                         have q21 := Tropic.Lin.radd Mist.kit q14 q7 (Tropic.Pack.spot (Nat.pow 169 4)) (Tropic.spot_intro Mist.kit q14 4 q7 169 rfl rfl) q6 (Tropic.Pack.spot (Nat.pow 169 5))
                           (Tropic.spot_intro Mist.kit q14 5 q6 169 rfl rfl) q4 (Tropic.Pack.spot (Nat.pow 169 3)) (Tropic.spot_intro Mist.kit q14 3 q4 169 rfl rfl) (Tropic.Op.subRow Mist.kit q4 q6)
                         have q22 := Tropic.Lin.rzNeg Mist.kit q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 169 4)) (Tropic.Pack.spot (Nat.pow 169 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 169 3)))) q21
                         have q23 := Tropic.spot_intro Mist.kit q14 7 (Real.log q8) 169 rfl rfl
                         have q24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q14 6 q9 169 rfl rfl) _ _ q23 _ _ (Tropic.spot_intro Mist.kit q14 5 q6 169 rfl rfl) (Tropic.Op.subRow Mist.kit q6 (Real.log q8))
                         have q25 := Tropic.Lin.rzNeg Mist.kit q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 169 6)) (Tropic.Pack.spot (Nat.pow 169 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 169 5)))) q24
                         have q26 := Tropic.Lin.rzPlus _ _ _ q20 _ (Tropic.Lin.rzPlus _ _ _ q22 _ q25)
                         have q27 := Tropic.spot_intro Mist.kit q14 8 (Real.log q10) 169 rfl rfl
                         have q28 := Tropic.Lin.rscale _ _ _ _ q27 _ _ q16 _ _ (Mist.Rule.log_pow q2 32)
                         have q29 := Tropic.Lin.rzPlus _ _ _ q28 _ (@Tropic.Lin.rzNeg _ q14 _ (@Tropic.Lin.radd _ q14 _ _ q18 _ _ q27 _ _ (@Tropic.spot_intro _ q14 9 _ 169 rfl rfl) rfl))
                         have q30 := Tropic.spot_intro Mist.kit q14 11 q12 169 rfl rfl
                         have q31 := Tropic.spot_intro Mist.kit q14 12 (Tropic.Op.sub Mist.kit q12 (Real.log q8)) 169 rfl rfl
                         have q32 := Tropic.Lin.radd _ _ _ _ q31 _ _ q23 _ _ q30 (Tropic.Op.subRow Mist.kit q12 (Real.log q8))
                         have q33 := Tropic.Op.subRow Mist.kit (Real.log q8) (Real.log q2)
                         have q34 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q14 13 _ 169 rfl rfl) _ _ q16 _ _ q23 q33
                         have q35 := Tropic.Lin.rzPlus _ _ _ q32 _ (Tropic.Lin.rzTimes _ _ _ q34 20)
                         have q36 := Tropic.spot_intro Mist.kit q14 10 q13 169 rfl rfl
                         have q37 := Tropic.spot_intro Mist.kit q14 9 (Tropic.Op.add Mist.kit (Real.log D.r) (Real.log q10)) 169 rfl rfl
                         have q38 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log D.r) (Real.log q10)) q12
                         have q39 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q36 _ _ q30 _ _ q37 q38) _ q35
                         have q40 := Tropic.Lin.rzPlus _ _ _ q26 _ (Tropic.Lin.rzPlus _ _ _ q29 _ q39)
                         have q42 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) D.r
                         have q44 := fun (q41 : Tropic.Good Mist.kit false false D.r) => @Iff.mp (0 < D.r) (¬Tropic.Good Mist.kit true true D.r) q42 (@Disk.pos E w D) (Tropic.Step.of_zero Mist.kit D.r true q41)
                         let q47 : ℝ := Tropic.Op.sub Mist.kit q5 q8
                         have q53 := fun (q51 : ¬Tropic.Good Mist.kit true false D.r) => @Iff.mp (0 < D.r) (¬Tropic.Good Mist.kit true true D.r) q42 (@Disk.pos E w D) (Tropic.Step.sign_cover _ _ q51)
                         have q54 := Tropic.Step.prod_sign Mist.kit D.r q10 q11 (@Eq.refl ℝ q11) false false (Classical.byContradiction q53) (Tropic.Step.pow_even Mist.kit q2 q10 16 rfl)
                         have q55 := @Iff.mp (D.r * q2 ^ 32 ≤ 1 :) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q11 q8)) (Tropic.Op.leSub Mist.kit q11 q8) hd
                         have q56 := fun (q50 : ¬Tropic.Good Mist.kit true false q8) => Mist.Rule.bridge_np q11 q8 true q55 q50 q54
                         have q63 := Tropic.Step.of_zero Mist.kit (Real.log q8) false Real.log_one
                         have q64 := Tropic.Lin.times Mist.kit q14 true q9 (Tropic.Pack.spot (Nat.pow 169 7)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q23 q63) 20
                         have q84 := @Iff.mp (1 ≤ q2) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q8 q2)) (Tropic.Op.leSub Mist.kit q8 q2) (And.left (Geo.slack_basic E w))
                         have q85 := Tropic.spot_intro Mist.kit q14 13 (Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q2)) 169 rfl rfl
                         have q91 := fun (q1 : (¬D.r * q2 ^ 12 ≤ 1 :)) => have q49 := (fun (q46 : Tropic.Good Mist.kit true true q47) => have q48 := (@Iff.mpr (D.r * q2 ^ 12 ≤ 1 :) (Tropic.Good Mist.kit true true q47)
                           (Tropic.Op.leSub Mist.kit q5 q8) q46 :); (q1 q48 :) :); have q59 := (fun (q45 : Tropic.Good Mist.kit false false q3) => have q57 := (Tropic.Step.prod_sign _ _ _ q5 rfl _ _ (Classical.byContradiction q53)
                           (Tropic.Step.of_zero Mist.kit q3 true q45) :); (Mist.Rule.bridge_pn q5 q8 false q49 (Classical.byContradiction q56) q57 :) :); have q60 := (Tropic.Step.prod_nz Mist.kit D.r q3 q5 rfl q44 q59 :);
                           have q61 := (Tropic.Step.of_zero Mist.kit q7 false (Mist.Rule.log_mul _ _ _ rfl q60) :); have q62 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro Mist.kit q14 4 q7 169 rfl rfl) q61 :);
                           have q65 := (Tropic.Lin.plus Mist.kit q14 true q9 (Tropic.Pack.spot (Nat.pow 169 4)) q62 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 169 7)) 20) q64 :); have q66 := (Tropic.Lin.plus _ _ _ _ _
                           (Tropic.Lin.ofZero _ _ true q9 _ q40) _ q65 :); have q72 := (fun (q67 : Tropic.Good Mist.kit false false q10) => have q68 := (@Iff.mp (Tropic.Good Mist.kit false false q10) (Tropic.Good Mist.kit false false q2)
                           (Tropic.Step.pow_zero_link Mist.kit q2 q10 31 rfl) q67 :); have q69 := (@Iff.mpr (Tropic.Good Mist.kit false false q3) (Tropic.Good Mist.kit false false q2)
                           (Tropic.Step.pow_zero_link Mist.kit q2 q3 11 rfl) q68 :); have q70 := (Tropic.Step.prod_sign _ _ _ q5 rfl _ _ (Classical.byContradiction q53) (Tropic.Step.of_zero Mist.kit q3 true q69) :);
                           (Mist.Rule.bridge_pn q5 q8 false q49 (Classical.byContradiction q56) q70 :) :); have q73 := (Tropic.Step.prod_nz Mist.kit D.r q10 q11 rfl q44 q72 :); have q74 := (Tropic.Step.of_zero Mist.kit q13 true
                           (Mist.Rule.log_mul _ _ _ rfl q73) :); have q75 := (Tropic.Lin.ofGood Mist.kit q14 true q9 true q13 (Tropic.Pack.spot (Nat.pow 169 10)) q36 q74 :); have q78 := (fun (q76 : Tropic.Good Mist.kit true true q11) =>
                           Tropic.Step.prod_nz Mist.kit D.r q10 q11 rfl q44 q72 (Tropic.Step.sign_zero _ _ q54 q76) :); have q79 := (Tropic.Lin.ofGood _ _ true q9 true _ _ q31 (Mist.Rule.bridge_lr q11 q8 false q55 q78) :); have q83 := (fun
                           (q80 : Tropic.Good Mist.kit true true q8) => have q81 := (Tropic.Step.sign_zero _ _ q54 (Mist.Rule.bridge_nn q11 q8 true q55 q80) :); (Tropic.Step.prod_nz Mist.kit D.r q10 q11 rfl q44 q72 q81 :) :);
                           have q86 := (Tropic.Lin.ofGood _ _ true q9 true _ _ q85 (Mist.Rule.bridge_lr q8 q2 false q84 q83) :); have q87 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 169 13))) q86 20 :);
                           have q88 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 169 12))) q79 _ q87 :); have q89 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 169 10))) q75 _ q88 :);
                           (Tropic.Lin.finish Mist.kit q14 true q9 true (Tropic.Pack.spot (Nat.pow 169 6)) (@Tropic.spot_intro _ _ 6 _ 169 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                              (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 169 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 169 1)) 12)))) (Tropic.Pack.plus (Tropic.Pack.plus
                              (Tropic.Pack.spot (Nat.pow 169 2)) (Tropic.Pack.spot (Nat.pow 169 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 169 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                              (Tropic.Pack.spot (Nat.pow 169 4)) (Tropic.Pack.spot (Nat.pow 169 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 169 3))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                              (Nat.pow 169 6)) (Tropic.Pack.spot (Nat.pow 169 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 169 5))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                              (Nat.pow 169 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 169 1)) 32))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 169 2)) (Tropic.Pack.spot
                              (Nat.pow 169 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 169 9)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 169 10)) (Tropic.Pack.spot (Nat.pow 169 11)))
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 169 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 169 12)) (Tropic.Pack.spot (Nat.pow 169 7))) (Tropic.Pack.swap
                              (Tropic.Pack.spot (Nat.pow 169 11)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 169 13)) (Tropic.Pack.spot (Nat.pow 169 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                              (Nat.pow 169 7)))) 20))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 169 4)) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 169 7)) 20))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                              (Nat.pow 169 10))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 169 12))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 169 13))) 20))))
                              (Tropic.Lin.plus _ _ _ _ _ q66 _ q89) 0 (@Tropic.checked _ q14 _ 169 rfl rfl) (Mist.Rule.bridge_s q5 q8 false q49 q83) :)
                         exact Classical.byContradiction q91))
  have hp0 : P ≠ 0 := by rintro rfl; simp at hn
  have hf := H.regular hp (H.column_fits (0,n))
  have hv := (L.at_target hn hp).van
  rw [← map_mul, coeff, ← eval_mul hf (show (L.g * param E P).Reg P from
    hv.mul (jump_param E P).van), ← mul_assoc]
  have k := (hu.pow n.val).mul hb
  rw [one_pow, one_mul] at k
  apply peel hd h0 hp0 H.j_pos (hf.mul_right hv) (L.cancel n) k
  rw [mul_assoc, div_mul_cancel₀ _ (jump_pole E j).ne, ← sub_mul]
  exact ((H.column_center n).mul (L.zero hp0)).reg (by omega)

end Dual

end OAI.NumberTheory.ShaFiniteness.Jets.Packet
