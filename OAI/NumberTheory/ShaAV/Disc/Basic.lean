-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.Disc.Defs

/-!
# Elementary consequences of the disc properties
-/

public section

open OAI.NumberTheory.RankCircuits.EC (World)

namespace SAV.AV.Params

variable {X : AV} {p : X.Params} {w : World} {s t : Fin X.g → ℂ}

@[simp] theorem disc_zero [DiscKit] (p : X.Params) (w : World) :
    p.disc w 0 = 0 := by
  obtain ⟨_, h⟩ := DiscKit.local_disc p w
  exact h.zero

namespace Disc

section

variable {r : ℝ} (h : p.Disc w r)
include h

lemma zero_lt : w.sup (0 : Fin X.g → ℂ) < r := by simpa using h.pos

lemma ne (ht : w.sup t < r) : X.coord (p.disc w t) X.den ≠ 0 :=
  (h.reg ht).1

lemma inj (hs : w.sup s < r) (ht : w.sup t < r)
    (hst : p.disc w s = p.disc w t) : s = t := by
  rw [← h.eval hs, ← h.eval ht, hst]

lemma lip_zero (ht : w.sup t < r) :
    X.chord w (p.disc w t) 0 ≤ w.sup t / r := by
  simpa only [h.zero, sub_zero] using h.lip ht h.zero_lt

lemma antilip_zero (ht : w.sup t < r) :
    w.sup t ≤ X.chord w (p.disc w t) 0 / r := by
  simpa only [h.zero, sub_zero] using h.antilip ht h.zero_lt

lemma eval_lt {x} (hx : X.chord w x 0 < r ^ 2) : w.sup (p.eval x) < r := by
  obtain ⟨t, ht, rfl⟩ := h.surj hx
  rwa [h.eval ht]

lemma disc_eval {x} (hx : X.chord w x 0 < r ^ 2) : p.disc w (p.eval x) = x := by
  obtain ⟨t, ht, rfl⟩ := h.surj hx
  rw [h.eval ht]

lemma reg_of_lt {x} (hx : X.chord w x 0 < r ^ 2) : p.Reg x := by
  obtain ⟨t, ht, rfl⟩ := h.surj hx
  exact h.reg ht

variable [X.Standard] [X.Algebraic]

lemma add_lip_zero (x : X) (ht : w.sup t < r) :
    X.chord w (x + p.disc w t) x ≤ w.sup t / r := by
  simpa only [h.zero, sub_zero, add_zero] using h.add_lip x ht h.zero_lt

lemma add_antilip_zero (x : X) (ht : w.sup t < r) :
    w.sup t ≤ X.chord w (x + p.disc w t) x / r := by
  simpa only [h.zero, sub_zero, add_zero] using h.add_antilip x ht h.zero_lt

end

section Unit

variable (h : p.Disc w 1)
include h

lemma chord_eq (hs : w.sup s < 1) (ht : w.sup t < 1) :
    X.chord w (p.disc w s) (p.disc w t) = w.sup (s - t) :=
  le_antisymm (by simpa using h.lip hs ht) (by simpa using h.antilip hs ht)

lemma chord_zero (ht : w.sup t < 1) :
    X.chord w (p.disc w t) 0 = w.sup t := by
  simpa only [h.zero, sub_zero] using h.chord_eq ht h.zero_lt

variable [X.Standard] [X.Algebraic]

lemma add_chord_eq (x : X) (hs : w.sup s < 1) (ht : w.sup t < 1) :
    X.chord w (x + p.disc w s) (x + p.disc w t) = w.sup (s - t) :=
  le_antisymm (by simpa using h.add_lip x hs ht) (by simpa using h.add_antilip x hs ht)

lemma add_chord_zero (x : X) (ht : w.sup t < 1) :
    X.chord w (x + p.disc w t) x = w.sup t := by
  simpa only [h.zero, sub_zero, add_zero] using h.add_chord_eq x ht h.zero_lt

end Unit

set_option maxHeartbeats 4000000 in
lemma shrink {r' r : ℝ} (h : p.Disc w r) (h' : 0 < r') (le : r' ≤ r) :
    p.Disc w r' := by
  have hinv := one_div_le_one_div_of_le h' le
  simp only [one_div] at hinv
  have hgauss : ∀ {F : MvPowerSeries (Fin X.g) ℂ} {a b : ℝ}, a ≤ b →
      w.Gauss (fun _ => r) F a → w.Gauss (fun _ => r') F b :=
    fun hab hF =>
      ⟨fun x hx => hF.converges x (fun i => lt_of_lt_of_le (hx i) le),
       fun x hx => (hF.bound x (fun i => lt_of_lt_of_le (hx i) le)).trans hab⟩
  have hana : ∀ {f : (Fin X.g → ℂ) → ℂ}, w.Analytic (fun _ => r) f →
      w.Analytic (fun _ => r') f :=
    fun hf u hu => hf u (fun i => lt_of_lt_of_le (hu i) le)
  have weaker {u : Fin X.g → ℂ} {d : ℝ} (hd : d ≤ w.sup u / r) : d ≤ w.sup u / r' := by
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := World.sup w u
     have q3 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv r'
     let q4 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit r'
     let q5 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log q4)
     let q6 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.div OAI.NumberTheory.RankCircuits.Mist.kit q2 r'
     let q7 := Real.log q6
     let q8 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q5 q7
     let q9 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log d) q7
     let q10 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q2) (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit r))
     let q11 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.div OAI.NumberTheory.RankCircuits.Mist.kit q2 r
     let q12 := Real.log q11
     let q13 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q10 q12
     let q14 := @OAI.NumberTheory.RankCircuits.Tropic.Basis.mk OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 33) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 7)
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 3) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 1)
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 0) (fun (h : Nat) => Real.log q4) fun (h : Nat) => Real.log r')
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 2) (fun (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) fun (h : Nat) => Real.log q2))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 5) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 4) (fun (h : Nat) => q5) fun (h : Nat) => q8)
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 6) (fun (h : Nat) => q7) fun (h : Nat) => q9))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 11)
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 9) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 8) (fun (h : Nat) => Real.log d) fun
       (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log r') (Real.log r)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 10) (fun
       (h : Nat) => Real.log r) fun (h : Nat) => Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit r))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit
       (nat_lit 13) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 12) (fun (h : Nat) => q10) fun (h : Nat) => q13)
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 14) (fun (h : Nat) => q12) fun (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
       (Real.log d) q12))))
     have q15 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q14 0 (Real.log q4) 33 rfl rfl
     have q16 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q14 1 (Real.log r') 33 rfl rfl
     have q17 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q14 2 (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) 33 rfl rfl
     have q18 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q15 _ _ q16 _ _ q17 q3
     have q19 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q14 3 (Real.log q2) 33 rfl rfl
     have q20 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q14 4 q5 33 rfl rfl
     have q21 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q19 _ _ q15 _ _ q20 rfl
     have q22 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q21
     have q23 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q18 _ q22
     have q24 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q14 5 q8 33 rfl rfl
     have q25 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q14 6 q7 33 rfl rfl
     have q26 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q5 q7
     have q27 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd OAI.NumberTheory.RankCircuits.Mist.kit q14 q8 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 5)) q24 q7 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
       (Nat.pow 33 6)) q25 q5 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 4)) q20 q26
     have q28 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q14 7 q9 33 rfl rfl
     have q29 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q14 8 (Real.log d) 33 rfl rfl
     have q30 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log d) q7
     have q31 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q28 _ _ q25 _ _ q29 q30
     have q32 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg OAI.NumberTheory.RankCircuits.Mist.kit q14 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 7)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 6))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
       (Nat.pow 33 8)))) q31
     have q33 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q27 _ q32
     have q34 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q23 _ q33
     have q35 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q14 9 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log r') (Real.log r)) 33 rfl rfl
     have q36 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q14 10 (Real.log r) 33 rfl rfl
     have q37 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log r') (Real.log r)
     have q38 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q35 _ _ q36 _ _ q16 q37
     have q39 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q14 11 (Real.log (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit r)) 33 rfl rfl
     have q40 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv r
     have q41 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q39 _ _ q36 _ _ q17 q40
     have q42 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q41
     have q43 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q38 _ q42
     have q44 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q14 12 q10 33 rfl rfl
     have q45 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q19 _ _ q39 _ _ q44 rfl
     have q46 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q14 13 q13 33 rfl rfl
     have q47 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q14 14 q12 33 rfl rfl
     have q48 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q10 q12
     have q49 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd OAI.NumberTheory.RankCircuits.Mist.kit q14 q13 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 13)) q46 q12 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
       (Nat.pow 33 14)) q47 q10 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 12)) q44 q48
     have q50 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg OAI.NumberTheory.RankCircuits.Mist.kit q14 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 13)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 14))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
       (Nat.pow 33 12)))) q49
     have q51 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log d) q12
     have q52 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q14 15 _ 33 rfl rfl) _ _ q47 _ _ q29 q51
     have q53 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q50 _ q52
     have q54 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q45 _ q53
     have q55 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q43 _ q54
     have q56 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q34 _ q55
     have q57 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofZero _ _ true q9 _ q56
     have q58 := OAI.NumberTheory.RankCircuits.Tropic.Op.divRow OAI.NumberTheory.RankCircuits.Mist.kit q2 r'
     have q61 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit d q6
     have q64 := @Finite.of_fintype (Fin (g X)) (Fin.fintype (g X))
     have q66 := OAI.NumberTheory.RankCircuits.Tropic.Op.ltNot OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) r'
     have q67 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit r' q4 rfl true true
     have q70 := fun (q65 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q4) => have q68 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover _ _ q65 :);
       (@Iff.mp (0 < r') (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true r') q66 h' (Iff.mp q67 q68) :)
     have q71 := OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign OAI.NumberTheory.RankCircuits.Mist.kit q2 q4 q6 q58 false false (@World.sup_nonneg w _ q64 u) (Classical.byContradiction q70)
     have q72 := OAI.NumberTheory.RankCircuits.Tropic.Op.divRow OAI.NumberTheory.RankCircuits.Mist.kit q2 r
     have q74 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit r (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit r) rfl true false
     have q76 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit r' r
     have q77 := @Iff.mp _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit r' r)) q76 le
     have q78 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit r' q4 rfl true false
     have q80 := fun (q75 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false r) => OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_np r' r true q77 q75 (Iff.mp q78 (Classical.byContradiction q70))
     have q82 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit d q11
     have q83 := @Iff.mp _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit d q11)) q82 hd
     have q90 := fun (q87 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q4) =>
       have q88 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q4 true q87 :);
       (@Iff.mp (0 < r') (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true r') q66 h' (Iff.mp q67 q88) :)
     have q96 := @Iff.mp (0 < r') (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true r') q66 h'
     have q97 := OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr r' r false q77 q96
     have q98 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood OAI.NumberTheory.RankCircuits.Mist.kit q14 true q9 true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log r') (Real.log r))
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 9)) q35 q97
     have q100 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit r (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit r) rfl true true
     have q104 := fun (q99 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit r)) =>
       have q101 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero _ _ true q99 :); have q102 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn r' r true q77 (Iff.mp q100 q101) :);
       (@Iff.mp (0 < r') (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true r') q66 h' q102 :)
     have q111 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q14 15 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log d) q12) 33 rfl rfl
     have q122 := fun (q1 : ¬d ≤ q2 / r') => have q63 := (fun (q60 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
       (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit d q6)) => have q62 := (@Iff.mpr _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
       (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit d q6)) q61 q60 :); (q1 q62 :) :); have q86 := (fun
       (q59 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q2) => have q73 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q2 true q59 :);
       have q81 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ q11 q72 _ _ q73 (Iff.mpr q74 (Classical.byContradiction q80)) :); have q84 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn d q11 true q83 q81 :);
       (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn d q6 false q63 q71 q84 :) :); have q91 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q2 q4 q6 q58 q86 q90 :);
       have q92 := (OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ q58 q91 :); have q93 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q8 true q92 :);
       have q94 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q9 _ _ _ q24 q93 :); have q95 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q57 (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 5))) q94 :); have q105 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q2
       (OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit r) q11 q72 q86 q104 :); have q106 := (OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ q72 q105 :);
       have q107 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q13 false q106 :); have q108 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q9 _ _ _ q46 q107 :);
       have q109 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn d q6 false q63 q71 :); have q110 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr d q11 false q83 q109 :);
       have q112 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q9 true _ _ q111 q110 :); have q113 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
       (Nat.pow 33 13)) q108 (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 15))) q112 :);
       have q114 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus OAI.NumberTheory.RankCircuits.Mist.kit q14 true q9 (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 9))) q98
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 13)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
       (Nat.pow 33 15)))) q113 :); have q115 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q95 _ q114 :); have q119 := (fun
       (q116 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q6) => have q117 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ q71 q116 :);
       (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q2 q4 q6 q58 q86 q90 q117 :) :); have q120 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_s d q6 false q63 q119 :);
       (OAI.NumberTheory.RankCircuits.Tropic.Lin.finish OAI.NumberTheory.RankCircuits.Mist.kit q14 true q9 true (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 7))
          (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 7 _ 33 rfl rfl) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 0)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 1))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
          (Nat.pow 33 2)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 3))
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 0))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 4)))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 5)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 6)))
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 4)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 7)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 6))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 8))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 9)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 10))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 1)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 11)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 10))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
          (Nat.pow 33 2)))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 3))
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 11))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 12)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 13))
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 14))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 12))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 15)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 14))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 8)))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 5))))
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 9))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
          (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 13)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 15)))))) q115 0
          (@OAI.NumberTheory.RankCircuits.Tropic.checked _ q14 _ 33 rfl rfl) q120 :)
     exact Classical.byContradiction q122)
  have weaker' {u : Fin X.g → ℂ} {d : ℝ} (hd : w.sup u ≤ d / r) : w.sup u ≤ d / r' := by
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := World.sup w u
     let q4 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.div OAI.NumberTheory.RankCircuits.Mist.kit d r'
     have q5 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q2 q4
     have q8 := OAI.NumberTheory.RankCircuits.Tropic.Op.divRow OAI.NumberTheory.RankCircuits.Mist.kit d r'
     have q10 := OAI.NumberTheory.RankCircuits.Tropic.Op.divRow OAI.NumberTheory.RankCircuits.Mist.kit d r
     let q12 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit r
     have q13 := OAI.NumberTheory.RankCircuits.Tropic.Op.ltNot OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) r'
     have q14 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit r q12 rfl true true
     have q16 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit r' r
     have q17 := @Iff.mp _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit r' r)) q16 le
     have q20 := fun (q11 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q12) =>
       have q15 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q12 true q11 :); have q18 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn r' r true q17 (Iff.mp q14 q15) :);
       (@Iff.mp (0 < r') (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true r') q13 h' q18 :)
     let q22 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.div OAI.NumberTheory.RankCircuits.Mist.kit d r
     have q23 := @Finite.of_fintype (Fin (g X)) (Fin.fintype (g X))
     have q24 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q2 q22
     have q25 := @Iff.mp _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q2 q22)) q24 hd
     have q27 := fun (q21 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q22) => OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_np q2 q22 true q25 q21 (@World.sup_nonneg w _ q23 u)
     let q30 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit r'
     have q31 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit r' q30 rfl true true
     have q34 := fun (q29 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q30) => have q32 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover _ _ q29 :);
       (@Iff.mp (0 < r') (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true r') q13 h' (Iff.mp q31 q32) :)
     have q37 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv r'
     let q38 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log d) (Real.log q30)
     let q39 := Real.log q4
     let q40 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q38 q39
     let q41 := Real.log q2
     let q42 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q41 q39
     let q43 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit (Real.log d) (Real.log q12)
     let q44 := Real.log q22
     let q45 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q43 q44
     let q46 := @OAI.NumberTheory.RankCircuits.Tropic.Basis.mk OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 33) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 7)
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 3) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 1)
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 0) (fun (h : Nat) => Real.log q30) fun (h : Nat) => Real.log r')
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 2) (fun (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) fun (h : Nat) => Real.log d))
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 5) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 4) (fun (h : Nat) => q38) fun (h : Nat) => q40)
       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 6) (fun (h : Nat) => q39) fun (h : Nat) => q42))) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit
       (nat_lit 11) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 9) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 8) (fun (h : Nat) => q41) fun
       (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log r') (Real.log r)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 10) (fun
       (h : Nat) => Real.log r) fun (h : Nat) => Real.log q12)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 13) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit
       (nat_lit 12) (fun (h : Nat) => q43) fun (h : Nat) => q45) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 14) (fun (h : Nat) => q44) fun (h : Nat) =>
       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q41 q44))))
     have q47 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q46 0 (Real.log q30) 33 rfl rfl
     have q48 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q46 1 (Real.log r') 33 rfl rfl
     have q49 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q46 2 (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) 33 rfl rfl
     have q50 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q47 _ _ q48 _ _ q49 q37
     have q51 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q46 3 (Real.log d) 33 rfl rfl
     have q52 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q46 4 q38 33 rfl rfl
     have q53 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q51 _ _ q47 _ _ q52 rfl
     have q54 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q53
     have q55 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q50 _ q54
     have q56 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q46 5 q40 33 rfl rfl
     have q57 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q46 6 q39 33 rfl rfl
     have q58 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q38 q39
     have q59 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd OAI.NumberTheory.RankCircuits.Mist.kit q46 q40 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 5)) q56 q39 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
       (Nat.pow 33 6)) q57 q38 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 4)) q52 q58
     have q60 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q46 7 q42 33 rfl rfl
     have q61 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q46 8 q41 33 rfl rfl
     have q62 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q41 q39
     have q63 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q60 _ _ q57 _ _ q61 q62
     have q64 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg OAI.NumberTheory.RankCircuits.Mist.kit q46 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 7)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 6))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
       (Nat.pow 33 8)))) q63
     have q65 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q59 _ q64
     have q66 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q55 _ q65
     have q67 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q46 9 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log r') (Real.log r)) 33 rfl rfl
     have q68 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q46 10 (Real.log r) 33 rfl rfl
     have q69 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log r') (Real.log r)
     have q70 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q67 _ _ q68 _ _ q48 q69
     have q71 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q46 11 (Real.log q12) 33 rfl rfl
     have q72 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv r
     have q73 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q71 _ _ q68 _ _ q49 q72
     have q74 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q73
     have q75 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q70 _ q74
     have q76 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q46 12 q43 33 rfl rfl
     have q77 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q51 _ _ q71 _ _ q76 rfl
     have q78 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q46 13 q45 33 rfl rfl
     have q79 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q46 14 q44 33 rfl rfl
     have q80 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q43 q44
     have q81 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd OAI.NumberTheory.RankCircuits.Mist.kit q46 q45 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 13)) q78 q44 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
       (Nat.pow 33 14)) q79 q43 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 12)) q76 q80
     have q82 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg OAI.NumberTheory.RankCircuits.Mist.kit q46 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 13)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 14))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
       (Nat.pow 33 12)))) q81
     have q83 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q41 q44
     have q84 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ q46 15 _ 33 rfl rfl) _ _ q79 _ _ q61 q83
     have q85 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q82 _ q84
     have q86 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q77 _ q85
     have q87 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q75 _ q86
     have q88 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q66 _ q87
     have q89 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofZero _ _ true q42 _ q88
     have q92 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit r q12 rfl true false
     have q94 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit r' q30 rfl true false
     have q96 := fun (q93 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false r) => OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_np r' r true q17 q93 (Iff.mp q94 (Classical.byContradiction q34))
     have q103 := fun (q100 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q30) =>
       have q101 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q30 true q100 :);
       (@Iff.mp (0 < r') (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true r') q13 h' (Iff.mp q31 q101) :)
     have q109 := @Iff.mp (0 < r') (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true r') q13 h'
     have q110 := OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr r' r false q17 q109
     have q111 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood OAI.NumberTheory.RankCircuits.Mist.kit q46 true q42 true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log r') (Real.log r))
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 9)) q67 q110
     have q117 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q46 15 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q41 q44) 33 rfl rfl
     have q145 := fun (q1 : ¬q2 ≤ d / r') => have q7 := (fun (q3 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
       (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q2 q4)) => have q6 := (@Iff.mpr _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
       (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q2 q4)) q5 q3 :); (q1 q6 :) :); have q134 := (fun
       (q36 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q2) => have q99 := (fun (q90 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false d) =>
       have q91 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit d true q90 :); have q97 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ q22 q10 _ _ q91 (Iff.mpr q92
       (Classical.byContradiction q96)) :); have q98 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q2 q22 true q25 q97 :); (q36 q98 :) :);
       have q104 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit d q30 q4 q8 q99 q103 :); have q105 := (OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ q8 q104 :);
       have q106 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q40 true q105 :); have q107 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q42 _ _ _ q56 q106 :);
       have q108 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q89 (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 5))) q107 :);
       have q112 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit d q12 q22 q10 q99 q20 :); have q113 := (OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ q10 q112 :);
       have q114 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q45 false q113 :);
       have q115 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood OAI.NumberTheory.RankCircuits.Mist.kit q46 true q42 false q45 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 13)) q78 q114 :);
       have q116 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q2 q22 false q25 q36 :); have q118 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q42 true _ _ q117 q116 :);
       have q119 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 13)) q115 (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
       (Nat.pow 33 15))) q118 :); have q120 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus OAI.NumberTheory.RankCircuits.Mist.kit q46 true q42 (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 9))) q111 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 13)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 15)))) q119 :); have q121 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q108 _ q120 :); have q127 := (fun
       (q123 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false d) => have q124 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover _ _ q123 :);
       have q125 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign OAI.NumberTheory.RankCircuits.Mist.kit d q12 q22 q10 true false q124 (Iff.mpr q92 (Classical.byContradiction q96)) :);
       have q126 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q2 q22 true q25 q125 :); (q36 q126 :) :); have q128 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ q4 q8 _ _ (Classical.byContradiction q127)
       (Classical.byContradiction q34) :); have q131 := (fun (q122 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q4) =>
       have q129 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ q128 q122 :); (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit d q30 q4 q8 q99 q103 q129 :) :);
       have q132 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_s q2 q4 false q7 q131 :); (OAI.NumberTheory.RankCircuits.Tropic.Lin.finish OAI.NumberTheory.RankCircuits.Mist.kit q46 true q42 true
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 7)) (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 7 _ 33 rfl rfl) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 0)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 1))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 2)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 3)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 0))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
       (Nat.pow 33 4)))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 5))
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 6))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 4)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 7)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 6)))
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 8))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 9)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 10)))
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 1)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 11)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 10))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 2)))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 3)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 11))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
       (Nat.pow 33 12)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 13)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 14))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
       (Nat.pow 33 12))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 15)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
       (Nat.pow 33 14))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 8)))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
       (Nat.pow 33 5)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 9))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 13)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 33 15)))))) q121 0
       (@OAI.NumberTheory.RankCircuits.Tropic.checked _ q46 _ 33 rfl rfl) q132 :) :); have q136 := (fun (q28 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false d) =>
       have q35 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ q4 q8 _ _ q28 (Classical.byContradiction q34) :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q2 q4 false q7 q35 (Classical.byContradiction q134) :) :);
       have q137 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover _ _ q136 :); have q138 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign OAI.NumberTheory.RankCircuits.Mist.kit d q12 q22 q10 true false q137 (Iff.mpr q92
       (Classical.byContradiction q96)) :); have q139 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ (Classical.byContradiction q27) q138 :); have q141 := (fun
       (q9 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false d) => OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit d q12 q22 q10 q9 q20 q139 :);
       have q142 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_left OAI.NumberTheory.RankCircuits.Mist.kit d q30 q4 q8 (Classical.byContradiction q141) :);
       have q143 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q4 false q142 :); (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_pn q2 q4 false q7 q143 (Classical.byContradiction q134) :)
     exact Classical.byContradiction q145)
  refine {
    pos := h'
    le := le.trans h.le
    mat a j := (h.mat a j).trans hinv
    zero := h.zero
    reg ht := h.reg (ht.trans_le le)
    eval ht := h.eval (ht.trans_le le)
    lip hs ht := weaker (h.lip (hs.trans_le le) (ht.trans_le le))
    antilip hs ht := weaker' (h.antilip (hs.trans_le le) (ht.trans_le le))
    surj := ?_
    analytic j := hana (h.analytic j)
    aff_bound ht j := (h.aff_bound (ht.trans_le le) j).trans hinv
    seriesAt ht j := h.seriesAt (ht.trans_le le) j
    gauss j := hgauss hinv (h.gauss j)
    act hg hp hw _ ht := h.act hg hp hw (ht.trans_le le)
    add_lip x _ _ hs ht := weaker (h.add_lip x (hs.trans_le le) (ht.trans_le le))
    add_antilip x _ _ hs ht := weaker' (h.add_antilip x (hs.trans_le le) (ht.trans_le le))
    add_surj := ?_
    add_ne hi _ ht := h.add_ne hi (ht.trans_le le)
    add_peak hi _ ht := h.add_peak hi (ht.trans_le le)
    add_analytic hi j := hana (h.add_analytic hi j)
    add_seriesAt_eval hi _ ht j := h.add_seriesAt_eval hi (ht.trans_le le) j
    add_gauss_eval hi j := hgauss le_rfl (h.add_gauss_eval hi j)
    add_form_analytic hi _ _ hf := hana (h.add_form_analytic hi hf)
    add_form_seriesAt_eval hi _ _ hf _ ht := h.add_form_seriesAt_eval hi hf (ht.trans_le le)
  }
  · intro x hx
    obtain ⟨t, ht, rfl⟩ := h.surj (x := x) (by (set_option backward.isDefEq.respectTransparency false in
                                                let q2 := PV.chord X.toPV w x 0
                                                have q3 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow r' 2
                                                let q4 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit r 2
                                                let q5 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit r' 2)) (Real.log q2)
                                                have q6 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                                                  ({ base := 23, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q4) fun h => Real.log r)
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                       (Real.log q4) (Real.log q2)) fun h => Real.log q2)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log r')
                                                  (Real.log r)) fun h => Real.log r') (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit r' 2)) fun h => q5)) }) 6 (Real.log
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit r' 2)) 23 rfl rfl
                                                have q7 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                                                  ({ base := 23, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q4) fun h => Real.log r)
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                       (Real.log q4) (Real.log q2)) fun h => Real.log q2)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log r')
                                                  (Real.log r)) fun h => Real.log r') (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit r' 2)) fun h => q5)) }) 5 (Real.log r') 23 rfl rfl
                                                have q8 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ _ _ _ q6 _ _ q7 _ _ q3
                                                have q9 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q8
                                                have q10 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit r' 2)) (Real.log q2)
                                                have q11 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 7 q5 23 rfl rfl) _ _
                                                  (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 3 _ 23 rfl rfl) _ _ q6 q10
                                                have q12 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q11
                                                have q13 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q9 _ q12
                                                have q14 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log r') (Real.log r)
                                                have q15 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 4 _ 23 rfl rfl) _ _
                                                  (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 1 _ 23 rfl rfl) _ _ q7 q14
                                                have q16 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ q15 2
                                                have q17 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q16 _ q13
                                                have q18 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow r 2
                                                have q19 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                                                  ({ base := 23, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q4) fun h => Real.log r)
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                       (Real.log q4) (Real.log q2)) fun h => Real.log q2)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log r')
                                                  (Real.log r)) fun h => Real.log r') (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit r' 2)) fun h => q5)) }) 0 (Real.log q4) 23 rfl rfl
                                                have q20 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                                                  ({ base := 23, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q4) fun h => Real.log r)
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                       (Real.log q4) (Real.log q2)) fun h => Real.log q2)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log r')
                                                  (Real.log r)) fun h => Real.log r') (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit r' 2)) fun h => q5)) }) 1 (Real.log r) 23 rfl rfl
                                                have q21 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ _ _ _ q19 _ _ q20 _ _ q18
                                                have q22 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q4) (Real.log q2)
                                                have q23 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 2 _ 23 rfl rfl) _ _
                                                  (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 3 _ 23 rfl rfl) _ _ q19 q22
                                                have q24 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q21 _ q23
                                                have q25 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q24 _ q17
                                                have q26 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofZero _ _ true q5 _ q25
                                                have q27 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q4 q2
                                                have q29 := OAI.NumberTheory.RankCircuits.Tropic.Op.ltNot OAI.NumberTheory.RankCircuits.Mist.kit q2 q4
                                                have q33 := OAI.NumberTheory.RankCircuits.Tropic.Op.ltNot OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) r'
                                                have q34 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_zero_link OAI.NumberTheory.RankCircuits.Mist.kit r q4 1 rfl
                                                have q35 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_even OAI.NumberTheory.RankCircuits.Mist.kit r q4 1 rfl
                                                have q39 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit r' r
                                                have q40 := @Iff.mp _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit r' r)) q39 le
                                                have q43 := fun (q32 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q4) =>
                                                  have q36 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ q35 q32 :); have q37 := (@Iff.mp
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q4)
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false r) q34 q36 :);
                                                  have q38 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit r true q37 :);
                                                  have q41 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn r' r true q40 q38 :);
                                                  (@Iff.mp (0 < r') (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true r') q33 h' q41 :)
                                                have q45 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                                                  ({ base := 23, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q4) fun h => Real.log r)
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                       (Real.log q4) (Real.log q2)) fun h => Real.log q2)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log r')
                                                  (Real.log r)) fun h => Real.log r') (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit r' 2)) fun h => q5)) }) 2
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q4) (Real.log q2)) 23 rfl rfl
                                                have q47 := @Iff.mp (0 < r') (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true r') q33 h'
                                                have q48 := OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr r' r false q40 q47
                                                have q49 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                                                  ({ base := 23, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h => Real.log q4) fun h => Real.log r)
                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                       (Real.log q4) (Real.log q2)) fun h => Real.log q2)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5
                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log r')
                                                  (Real.log r)) fun h => Real.log r') (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit r' 2)) fun h => q5)) }) 4
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log r') (Real.log r)) 23 rfl rfl
                                                have q50 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q5 true _ _ q49 q48
                                                have q51 := OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 23 4))) q50 2
                                                have q55 := OAI.NumberTheory.RankCircuits.Tropic.Op.ltNot OAI.NumberTheory.RankCircuits.Mist.kit q2 (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit r' 2)
                                                have q56 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit r' 2) q2
                                                have q58 := fun (q54 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit r' 2) q2)) =>
                                                  have q57 := (@Iff.mpr _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit r' 2) q2)) q56 q54 :);
                                                  (Iff.mp q55 hx q57 :)
                                                have q69 := fun (q1 : (¬q2 < r ^ 2 :)) => have q30 := (fun (q28 : ¬OAI.NumberTheory.RankCircuits.Tropic.Op.le OAI.NumberTheory.RankCircuits.Mist.kit q4 q2) => q1 (Iff.mpr q29 q28) :);
                                                  have q31 := (@Iff.mp _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q4 q2)) q27 (Classical.byContradiction q30) :);
                                                  have q44 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q4 q2 false q31 q43 :); have q46 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q5 true _ _ q45 q44 :);
                                                  have q52 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                                                  (Nat.pow 23 2))) q46 _ q51 :); have q53 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q26 _ q52 :); have q66 := (fun
                                                  (q59 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q2) => have q60 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q4 q2 true q31 q59 :);
                                                  have q61 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ q35 q60 :); have q62 := (@Iff.mp
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q4)
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false r) q34 q61 :);
                                                  have q63 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit r true q62 :);
                                                  have q64 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn r' r true q40 q63 :); (@Iff.mp (0 < r')
                                                  (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true r') q33 h' q64 :) :); have q67 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_s
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit r' 2) q2 false q58 q66 :);
                                                  (OAI.NumberTheory.RankCircuits.Tropic.Lin.finish OAI.NumberTheory.RankCircuits.Mist.kit
                                                     ({ base := 23, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3
                                                          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0 (fun h =>
                                                          Real.log q4) fun h => Real.log r) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h =>
                                                          OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q4) (Real.log q2)) fun h => Real.log q2))
                                                          (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4 (fun h =>
                                                     OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log r') (Real.log r)) fun h => Real.log r')
                                                     (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log
                                                     (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit r' 2)) fun h => q5)) }) true q5 true (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 23 7))
                                                     (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 7 _ 23 rfl rfl) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
                                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 23 0)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
                                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 23 1)) 2))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 23 2)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 23 3))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 23 0))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
                                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 23 4))
                                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 23 1))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 23 5)))) 2)
                                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 23 6)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 23 5)) 2)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 23 7))
                                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 23 3))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 23 6))))))))
                                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 23 2)))
                                                     (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 23 4))) 2))) q53 0
                                                     (@OAI.NumberTheory.RankCircuits.Tropic.checked _ _ _ 23 rfl rfl) q67 :)
                                                exact Classical.byContradiction q69))
    exact ⟨t, by (set_option backward.isDefEq.respectTransparency false in
                  let q2 := World.sup w t
                  have q3 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow r' 2
                  let q4 := Real.log q2
                  let q5 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit r' 2
                  let q6 := PV.chord X.toPV w (disc p w t) 0
                  let q7 := Real.log q6
                  let q8 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q5) q7
                  let q9 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit r
                  let q10 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q7 (Real.log q9)
                  let q11 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.div OAI.NumberTheory.RankCircuits.Mist.kit q6 r
                  let q12 := Real.log q11
                  let q13 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q10 q12
                  let q14 := @OAI.NumberTheory.RankCircuits.Tropic.Basis.mk OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 31) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 6)
                    (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 2) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 0) (fun (h : Nat) =>
                    OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log r') q4) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 1) (fun (h : Nat) => q4) fun
                    (h : Nat) => Real.log r')) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 4) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 3) (fun
                    (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log r') (Real.log r)) fun (h : Nat) => Real.log r)
                    (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 5) (fun (h : Nat) => Real.log q5) fun (h : Nat) => q8)))
                    (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 9) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 7) (fun (h : Nat) => q7)
                    (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 8) (fun (h : Nat) => Real.log q9) fun (h : Nat) =>
                    OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 11)
                    (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 10) (fun (h : Nat) => q10) fun (h : Nat) => q13)
                    (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 12) (fun (h : Nat) => q12) fun (h : Nat) =>
                    OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q4 q12))))
                  have q15 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q14 5 (Real.log q5) 31 rfl rfl
                  have q16 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q14 2 (Real.log r') 31 rfl rfl
                  have q17 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ _ _ _ q15 _ _ q16 _ _ q3
                  have q18 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q17
                  have q19 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q14 6 q8 31 rfl rfl
                  have q20 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q14 7 q7 31 rfl rfl
                  have q21 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q5) q7
                  have q22 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q19 _ _ q20 _ _ q15 q21
                  have q23 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg OAI.NumberTheory.RankCircuits.Mist.kit q14 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                    (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 6)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 7))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                    (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 5)))) q22
                  have q24 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q18 _ q23
                  have q25 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q14 0 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log r') q4) 31 rfl rfl
                  have q26 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q14 1 q4 31 rfl rfl
                  have q27 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log r') q4
                  have q28 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q25 _ _ q26 _ _ q16 q27
                  have q29 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q14 3 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log r')
                    (Real.log r)) 31 rfl rfl
                  have q30 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q14 4 (Real.log r) 31 rfl rfl
                  have q31 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log r') (Real.log r)
                  have q32 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q29 _ _ q30 _ _ q16 q31
                  have q33 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus OAI.NumberTheory.RankCircuits.Mist.kit q14 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                    (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 0)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 1))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                    (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 2)))) q28 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                    (Nat.pow 31 3)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 4))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 2)))) q32
                  have q34 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q33 _ q24
                  have q35 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q14 8 (Real.log q9) 31 rfl rfl
                  have q36 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q14 10 q10 31 rfl rfl
                  have q37 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q20 _ _ q35 _ _ q36 rfl
                  have q38 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q14 9 (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) 31 rfl rfl
                  have q39 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv r
                  have q40 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd OAI.NumberTheory.RankCircuits.Mist.kit q14 (Real.log q9) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 8)) q35 (Real.log r)
                    (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 4)) q30 (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                    (Nat.pow 31 9)) q38 q39
                  have q41 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg OAI.NumberTheory.RankCircuits.Mist.kit q14 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                    (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 8)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 4))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                    (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 9)))) q40
                  have q42 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q41 _ q37
                  have q43 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q14 11 q13 31 rfl rfl
                  have q44 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q14 12 q12 31 rfl rfl
                  have q45 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q10 q12
                  have q46 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd OAI.NumberTheory.RankCircuits.Mist.kit q14 q13 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 11)) q43 q12
                    (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 12)) q44 q10 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 10)) q36 q45
                  have q47 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg OAI.NumberTheory.RankCircuits.Mist.kit q14 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                    (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 11)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 12))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                    (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 10)))) q46
                  have q48 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q4 q12
                  have q49 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q14 13 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q4 q12) 31 rfl rfl
                  have q50 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q49 _ _ q44 _ _ q26 q48
                  have q51 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q47 _ q50
                  have q52 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q42 _ q51
                  have q53 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q34 _ q52
                  have q54 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofZero _ _ true q8 _ q53
                  have q55 := @Eq.refl ℝ (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)
                  have q56 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero _ _ true q55
                  have q57 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q8 _ _ _ q38 q56
                  have q58 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit r' q2
                  have q60 := OAI.NumberTheory.RankCircuits.Tropic.Op.ltNot OAI.NumberTheory.RankCircuits.Mist.kit q2 r'
                  have q63 := OAI.NumberTheory.RankCircuits.Tropic.Op.ltNot OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) r'
                  have q64 := @Iff.mp (0 < r') (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true r') q63 h'
                  have q69 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit r' r
                  have q70 := @Iff.mp _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit r' r)) q69 le
                  have q71 := OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr r' r false q70 q64
                  have q72 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood OAI.NumberTheory.RankCircuits.Mist.kit q14 true q8 true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log r')
                    (Real.log r)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 3)) q29 q71
                  have q73 := OAI.NumberTheory.RankCircuits.Tropic.Op.divRow OAI.NumberTheory.RankCircuits.Mist.kit q6 r
                  have q77 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit r q9 rfl true true
                  have q81 := fun (q76 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q9) => have q78 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover _ _ q76 :);
                    have q79 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn r' r true q70 (Iff.mp q77 q78) :);
                    (@Iff.mp (0 < r') (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true r') q63 h' q79 :)
                  have q83 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q2 q11
                  have q84 := @Iff.mp _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q2 q11)) q83
                    (antilip_zero h ht)
                  have q93 := fun (q89 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q9) =>
                    have q90 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q9 true q89 :); have q91 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn r' r true q70 (Iff.mp q77 q90) :);
                    (@Iff.mp (0 < r') (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true r') q63 h' q91 :)
                  let q108 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q5 q6
                  have q109 := OAI.NumberTheory.RankCircuits.Tropic.Op.ltNot OAI.NumberTheory.RankCircuits.Mist.kit q6 q5
                  have q110 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q5 q6
                  have q112 := fun (q107 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q108) => have q111 := (@Iff.mpr _
                    (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q108) q110 q107 :); (Iff.mp q109 hx q111 :)
                  have q121 := fun (q1 : ¬q2 < r') => have q61 := (fun (q59 : ¬OAI.NumberTheory.RankCircuits.Tropic.Op.le OAI.NumberTheory.RankCircuits.Mist.kit r' q2) => q1 (Iff.mpr q60 q59) :); have q62 := (@Iff.mp _
                    (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit r' q2)) q58
                    (Classical.byContradiction q61) :); have q65 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr r' q2 false q62 q64 :);
                    have q66 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood OAI.NumberTheory.RankCircuits.Mist.kit q14 true q8 true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log r') q4)
                    (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 0)) q25 q65 :); have q67 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus OAI.NumberTheory.RankCircuits.Mist.kit q14 true q8
                    (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 9))) q57 (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                    (Nat.pow 31 0))) q66 :); have q68 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q54 _ q67 :); have q88 := (fun
                    (q74 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q6) =>
                    have q75 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q6 true q74 :); have q82 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ q11 q73 _ _ q75
                    (Classical.byContradiction q81) :); have q85 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q2 q11 true q84 q82 :); have q86 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn r' q2 true q62 q85 :); (@Iff.mp
                    (0 < r') (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true r') q63 h' q86 :) :);
                    have q94 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q6 q9 q11 q73 q88 q93 :); have q95 := (OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ q73 q94 :);
                    have q96 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q13 false q95 :); have q97 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q8 _ _ _ q43 q96 :);
                    have q101 := (fun (q98 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q2) => have q99 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn r' q2 true q62 q98 :); (@Iff.mp
                    (0 < r') (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true r') q63 h' q99 :) :); have q102 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q2 q11 false q84 q101 :);
                    have q103 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q8 true _ _ q49 q102 :); have q104 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                    (Nat.pow 31 11)) q97 (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 13))) q103 :); have q105 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _
                    (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 3))) q72 _ q104 :); have q106 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q68 _ q105 :);
                    have q118 := (fun (q113 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q6) => have q114 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ q11 q73 _ _ q113
                    (Classical.byContradiction q81) :); have q115 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q2 q11 true q84 q114 :); have q116 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn r' q2 true q62 q115 :);
                    (@Iff.mp (0 < r') (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true r') q63 h' q116 :) :);
                    have q119 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_s q5 q6 false q112 q118 :);
                    (OAI.NumberTheory.RankCircuits.Tropic.Lin.finish OAI.NumberTheory.RankCircuits.Mist.kit q14 true q8 true (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 6))
                       (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 6 _ 31 rfl rfl) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                       (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 0)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 1))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 2)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                       (Nat.pow 31 3)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 4))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 2)))))
                       (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
                       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 5)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                       (Nat.pow 31 2)) 2)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                       (Nat.pow 31 6)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 7))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 5)))))))
                       (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                       (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 8)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 4)))
                       (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 9))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 7)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 8))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 10))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                       (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 11)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 12)))
                       (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 10))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 13)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 12))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 1))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                       (Nat.pow 31 9))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 0))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                       (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 3))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                       (Nat.pow 31 11)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 13)))))) q106 0 (@OAI.NumberTheory.RankCircuits.Tropic.checked _ q14 _ 31 rfl rfl) q119 :)
                  exact Classical.byContradiction q121), rfl⟩
  · intro _ _ x y hy
    obtain ⟨t, ht, rfl⟩ := h.add_surj (x := x) (y := y) (by (set_option backward.isDefEq.respectTransparency false in
                                                             let q2 := PV.chord X.toPV w y x
                                                             have q3 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow r' 2
                                                             let q4 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit r 2
                                                             let q5 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                                               (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit r' 2)) (Real.log q2)
                                                             have q6 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                                                               ({ base := 23, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3
                                                                    (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0
                                                                    (fun h => Real.log q4) fun h => Real.log r) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h =>
                                                                    OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q4) (Real.log q2)) fun h => Real.log q2))
                                                                    (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
                                                               (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log r') (Real.log r)) fun h => Real.log r')
                                                               (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log
                                                               (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit r' 2)) fun h => q5)) }) 6 (Real.log
                                                               (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit r' 2)) 23 rfl rfl
                                                             have q7 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                                                               ({ base := 23, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3
                                                                    (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0
                                                                    (fun h => Real.log q4) fun h => Real.log r) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h =>
                                                                    OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q4) (Real.log q2)) fun h => Real.log q2))
                                                                    (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
                                                               (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log r') (Real.log r)) fun h => Real.log r')
                                                               (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log
                                                               (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit r' 2)) fun h => q5)) }) 5 (Real.log r') 23 rfl rfl
                                                             have q8 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ _ _ _ q6 _ _ q7 _ _ q3
                                                             have q9 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q8
                                                             have q10 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log
                                                               (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit r' 2)) (Real.log q2)
                                                             have q11 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 7 q5 23 rfl rfl) _ _
                                                               (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 3 _ 23 rfl rfl) _ _ q6 q10
                                                             have q12 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q11
                                                             have q13 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q9 _ q12
                                                             have q14 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log r') (Real.log r)
                                                             have q15 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 4 _ 23 rfl rfl) _ _
                                                               (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 1 _ 23 rfl rfl) _ _ q7 q14
                                                             have q16 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzTimes _ _ _ q15 2
                                                             have q17 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q16 _ q13
                                                             have q18 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow r 2
                                                             have q19 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                                                               ({ base := 23, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3
                                                                    (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0
                                                                    (fun h => Real.log q4) fun h => Real.log r) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h =>
                                                                    OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q4) (Real.log q2)) fun h => Real.log q2))
                                                                    (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
                                                               (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log r') (Real.log r)) fun h => Real.log r')
                                                               (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log
                                                               (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit r' 2)) fun h => q5)) }) 0 (Real.log q4) 23 rfl rfl
                                                             have q20 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                                                               ({ base := 23, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3
                                                                    (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0
                                                                    (fun h => Real.log q4) fun h => Real.log r) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h =>
                                                                    OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q4) (Real.log q2)) fun h => Real.log q2))
                                                                    (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
                                                               (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log r') (Real.log r)) fun h => Real.log r')
                                                               (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log
                                                               (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit r' 2)) fun h => q5)) }) 1 (Real.log r) 23 rfl rfl
                                                             have q21 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ _ _ _ q19 _ _ q20 _ _ q18
                                                             have q22 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q4) (Real.log q2)
                                                             have q23 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 2 _ 23 rfl rfl) _ _
                                                               (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 3 _ 23 rfl rfl) _ _ q19 q22
                                                             have q24 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q21 _ q23
                                                             have q25 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q24 _ q17
                                                             have q26 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofZero _ _ true q5 _ q25
                                                             have q27 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q4 q2
                                                             have q29 := OAI.NumberTheory.RankCircuits.Tropic.Op.ltNot OAI.NumberTheory.RankCircuits.Mist.kit q2 q4
                                                             have q33 := OAI.NumberTheory.RankCircuits.Tropic.Op.ltNot OAI.NumberTheory.RankCircuits.Mist.kit
                                                               (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) r'
                                                             have q34 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_zero_link OAI.NumberTheory.RankCircuits.Mist.kit r q4 1 rfl
                                                             have q35 := OAI.NumberTheory.RankCircuits.Tropic.Step.pow_even OAI.NumberTheory.RankCircuits.Mist.kit r q4 1 rfl
                                                             have q39 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit r' r
                                                             have q40 := @Iff.mp _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
                                                               (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit r' r)) q39 le
                                                             have q43 := fun (q32 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q4) =>
                                                               have q36 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ q35 q32 :); have q37 := (@Iff.mp
                                                               (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q4)
                                                               (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false r) q34 q36 :);
                                                               have q38 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit r true q37 :);
                                                               have q41 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn r' r true q40 q38 :);
                                                               (@Iff.mp (0 < r') (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true r') q33 h' q41 :)
                                                             have q45 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                                                               ({ base := 23, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3
                                                                    (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0
                                                                    (fun h => Real.log q4) fun h => Real.log r) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h =>
                                                                    OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q4) (Real.log q2)) fun h => Real.log q2))
                                                                    (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
                                                               (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log r') (Real.log r)) fun h => Real.log r')
                                                               (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log
                                                               (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit r' 2)) fun h => q5)) }) 2
                                                               (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q4) (Real.log q2)) 23 rfl rfl
                                                             have q47 := @Iff.mp (0 < r') (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true r') q33 h'
                                                             have q48 := OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr r' r false q40 q47
                                                             have q49 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit
                                                               ({ base := 23, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3
                                                                    (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0
                                                                    (fun h => Real.log q4) fun h => Real.log r) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h =>
                                                                    OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q4) (Real.log q2)) fun h => Real.log q2))
                                                                    (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
                                                               (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log r') (Real.log r)) fun h => Real.log r')
                                                               (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log
                                                               (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit r' 2)) fun h => q5)) }) 4
                                                               (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log r') (Real.log r)) 23 rfl rfl
                                                             have q50 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q5 true _ _ q49 q48
                                                             have q51 := OAI.NumberTheory.RankCircuits.Tropic.Lin.times _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                                                               (Nat.pow 23 4))) q50 2
                                                             have q55 := OAI.NumberTheory.RankCircuits.Tropic.Op.ltNot OAI.NumberTheory.RankCircuits.Mist.kit q2
                                                               (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit r' 2)
                                                             have q56 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit
                                                               (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit r' 2) q2
                                                             have q58 := fun (q54 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
                                                               (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                               (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit r' 2) q2)) => have q57 := (@Iff.mpr _
                                                               (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit
                                                               (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit r' 2) q2)) q56 q54 :); (Iff.mp q55 hy q57 :)
                                                             have q69 := fun (q1 : (¬q2 < r ^ 2 :)) => have q30 := (fun (q28 : ¬OAI.NumberTheory.RankCircuits.Tropic.Op.le OAI.NumberTheory.RankCircuits.Mist.kit q4 q2) => q1
                                                               (Iff.mpr q29 q28) :); have q31 := (@Iff.mp _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true
                                                               (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q4 q2)) q27 (Classical.byContradiction q30) :);
                                                               have q44 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q4 q2 false q31 q43 :);
                                                               have q46 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q5 true _ _ q45 q44 :); have q52 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _
                                                               (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 23 2))) q46 _ q51 :);
                                                               have q53 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q26 _ q52 :); have q66 := (fun
                                                               (q59 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q2) =>
                                                               have q60 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q4 q2 true q31 q59 :); have q61 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_zero _ _ q35 q60 :);
                                                               have q62 := (@Iff.mp (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q4)
                                                               (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false r) q34 q61 :);
                                                               have q63 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit r true q62 :);
                                                               have q64 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn r' r true q40 q63 :); (@Iff.mp (0 < r')
                                                               (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true r') q33 h' q64 :) :); have q67 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_s
                                                               (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit r' 2) q2 false q58 q66 :);
                                                               (OAI.NumberTheory.RankCircuits.Tropic.Lin.finish OAI.NumberTheory.RankCircuits.Mist.kit
                                                                  ({ base := 23, env := OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 3
                                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 1 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 0
                                                                       (fun h => Real.log q4) fun h => Real.log r) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 2 (fun h =>
                                                                       OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q4) (Real.log q2)) fun h => Real.log q2))
                                                                       (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 5 (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 4
                                                                  (fun h => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log r') (Real.log r)) fun h => Real.log r')
                                                                  (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit 6 (fun h => Real.log
                                                                  (OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit r' 2)) fun h => q5)) }) true q5 true (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                                                                  (Nat.pow 23 7)) (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 7 _ 23 rfl rfl) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                                  (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                                  (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 23 0)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                                                                  (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 23 1)) 2))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                                  (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 23 2)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                                                                  (Nat.pow 23 3))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 23 0)))))
                                                                  (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                                  (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 23 4)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                                                                  (Nat.pow 23 1))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 23 5)))) 2)
                                                                  (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                                                                  (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 23 6)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                                                                  (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 23 5)) 2)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                                                                  (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 23 7))
                                                                  (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 23 3))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                                                                  (Nat.pow 23 6)))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                                                                  (Nat.pow 23 2))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                                                                  (Nat.pow 23 4))) 2))) q53 0 (@OAI.NumberTheory.RankCircuits.Tropic.checked _ _ _ 23 rfl rfl) q67 :)
                                                             exact Classical.byContradiction q69))
    exact ⟨t, by (set_option backward.isDefEq.respectTransparency false in
                  rename_i qi1 qi2
                  let q2 := World.sup w t
                  have q3 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_pow r' 2
                  let q4 := Real.log q2
                  let q5 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.pow OAI.NumberTheory.RankCircuits.Mist.kit r' 2
                  let q6 := PV.chord X.toPV w (x + disc p w t) x
                  let q7 := Real.log q6
                  let q8 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q5) q7
                  let q9 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.inv OAI.NumberTheory.RankCircuits.Mist.kit r
                  let q10 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.add OAI.NumberTheory.RankCircuits.Mist.kit q7 (Real.log q9)
                  let q11 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.div OAI.NumberTheory.RankCircuits.Mist.kit q6 r
                  let q12 := Real.log q11
                  let q13 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q10 q12
                  let q14 := @OAI.NumberTheory.RankCircuits.Tropic.Basis.mk OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 31) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 6)
                    (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 2) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 0) (fun (h : Nat) =>
                    OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log r') q4) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 1) (fun (h : Nat) => q4) fun
                    (h : Nat) => Real.log r')) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 4) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 3) (fun
                    (h : Nat) => OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log r') (Real.log r)) fun (h : Nat) => Real.log r)
                    (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 5) (fun (h : Nat) => Real.log q5) fun (h : Nat) => q8)))
                    (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 9) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 7) (fun (h : Nat) => q7)
                    (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 8) (fun (h : Nat) => Real.log q9) fun (h : Nat) =>
                    OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)) (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 11)
                    (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 10) (fun (h : Nat) => q10) fun (h : Nat) => q13)
                    (OAI.NumberTheory.RankCircuits.Tropic.fork OAI.NumberTheory.RankCircuits.Mist.kit (nat_lit 12) (fun (h : Nat) => q12) fun (h : Nat) =>
                    OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q4 q12))))
                  have q15 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q14 5 (Real.log q5) 31 rfl rfl
                  have q16 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q14 2 (Real.log r') 31 rfl rfl
                  have q17 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rscale _ _ _ _ q15 _ _ q16 _ _ q3
                  have q18 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg _ _ _ q17
                  have q19 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q14 6 q8 31 rfl rfl
                  have q20 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q14 7 q7 31 rfl rfl
                  have q21 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log q5) q7
                  have q22 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q19 _ _ q20 _ _ q15 q21
                  have q23 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg OAI.NumberTheory.RankCircuits.Mist.kit q14 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                    (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 6)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 7))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                    (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 5)))) q22
                  have q24 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q18 _ q23
                  have q25 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q14 0 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log r') q4) 31 rfl rfl
                  have q26 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q14 1 q4 31 rfl rfl
                  have q27 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log r') q4
                  have q28 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q25 _ _ q26 _ _ q16 q27
                  have q29 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q14 3 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log r')
                    (Real.log r)) 31 rfl rfl
                  have q30 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q14 4 (Real.log r) 31 rfl rfl
                  have q31 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit (Real.log r') (Real.log r)
                  have q32 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q29 _ _ q30 _ _ q16 q31
                  have q33 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus OAI.NumberTheory.RankCircuits.Mist.kit q14 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                    (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 0)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 1))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                    (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 2)))) q28 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                    (Nat.pow 31 3)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 4))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 2)))) q32
                  have q34 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q33 _ q24
                  have q35 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q14 8 (Real.log q9) 31 rfl rfl
                  have q36 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q14 10 q10 31 rfl rfl
                  have q37 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q20 _ _ q35 _ _ q36 rfl
                  have q38 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q14 9 (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) 31 rfl rfl
                  have q39 := OAI.NumberTheory.RankCircuits.Mist.Rule.log_inv r
                  have q40 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd OAI.NumberTheory.RankCircuits.Mist.kit q14 (Real.log q9) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 8)) q35 (Real.log r)
                    (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 4)) q30 (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                    (Nat.pow 31 9)) q38 q39
                  have q41 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg OAI.NumberTheory.RankCircuits.Mist.kit q14 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                    (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 8)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 4))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                    (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 9)))) q40
                  have q42 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q41 _ q37
                  have q43 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q14 11 q13 31 rfl rfl
                  have q44 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q14 12 q12 31 rfl rfl
                  have q45 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q10 q12
                  have q46 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd OAI.NumberTheory.RankCircuits.Mist.kit q14 q13 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 11)) q43 q12
                    (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 12)) q44 q10 (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 10)) q36 q45
                  have q47 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzNeg OAI.NumberTheory.RankCircuits.Mist.kit q14 (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                    (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 11)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 12))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                    (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 10)))) q46
                  have q48 := OAI.NumberTheory.RankCircuits.Tropic.Op.subRow OAI.NumberTheory.RankCircuits.Mist.kit q4 q12
                  have q49 := OAI.NumberTheory.RankCircuits.Tropic.spot_intro OAI.NumberTheory.RankCircuits.Mist.kit q14 13 (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q4 q12) 31 rfl rfl
                  have q50 := OAI.NumberTheory.RankCircuits.Tropic.Lin.radd _ _ _ _ q49 _ _ q44 _ _ q26 q48
                  have q51 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q47 _ q50
                  have q52 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q42 _ q51
                  have q53 := OAI.NumberTheory.RankCircuits.Tropic.Lin.rzPlus _ _ _ q34 _ q52
                  have q54 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofZero _ _ true q8 _ q53
                  have q55 := @Eq.refl ℝ (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit)
                  have q56 := OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero _ _ true q55
                  have q57 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q8 _ _ _ q38 q56
                  have q58 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit r' q2
                  have q60 := OAI.NumberTheory.RankCircuits.Tropic.Op.ltNot OAI.NumberTheory.RankCircuits.Mist.kit q2 r'
                  have q63 := OAI.NumberTheory.RankCircuits.Tropic.Op.ltNot OAI.NumberTheory.RankCircuits.Mist.kit (OAI.NumberTheory.RankCircuits.Tropic.Step.zero OAI.NumberTheory.RankCircuits.Mist.kit) r'
                  have q64 := @Iff.mp (0 < r') (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true r') q63 h'
                  have q69 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit r' r
                  have q70 := @Iff.mp _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit r' r)) q69 le
                  have q71 := OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr r' r false q70 q64
                  have q72 := OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood OAI.NumberTheory.RankCircuits.Mist.kit q14 true q8 true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log r')
                    (Real.log r)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 3)) q29 q71
                  have q73 := OAI.NumberTheory.RankCircuits.Tropic.Op.divRow OAI.NumberTheory.RankCircuits.Mist.kit q6 r
                  have q77 := OAI.NumberTheory.RankCircuits.Tropic.Step.inv_good OAI.NumberTheory.RankCircuits.Mist.kit r q9 rfl true true
                  have q81 := fun (q76 : ¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true false q9) => have q78 := (OAI.NumberTheory.RankCircuits.Tropic.Step.sign_cover _ _ q76 :);
                    have q79 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn r' r true q70 (Iff.mp q77 q78) :);
                    (@Iff.mp (0 < r') (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true r') q63 h' q79 :)
                  have q83 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q2 q11
                  have q84 := @Iff.mp _ (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q2 q11)) q83
                    (@add_antilip_zero _ _ _ _ _ h qi1 qi2 x ht)
                  have q93 := fun (q89 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q9) =>
                    have q90 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q9 true q89 :); have q91 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn r' r true q70 (Iff.mp q77 q90) :);
                    (@Iff.mp (0 < r') (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true r') q63 h' q91 :)
                  let q108 : ℝ := OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit q5 q6
                  have q109 := OAI.NumberTheory.RankCircuits.Tropic.Op.ltNot OAI.NumberTheory.RankCircuits.Mist.kit q6 q5
                  have q110 := OAI.NumberTheory.RankCircuits.Tropic.Op.leSub OAI.NumberTheory.RankCircuits.Mist.kit q5 q6
                  have q112 := fun (q107 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q108) => have q111 := (@Iff.mpr _
                    (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q108) q110 q107 :); (Iff.mp q109 hy q111 :)
                  have q121 := fun (q1 : ¬q2 < r') => have q61 := (fun (q59 : ¬OAI.NumberTheory.RankCircuits.Tropic.Op.le OAI.NumberTheory.RankCircuits.Mist.kit r' q2) => q1 (Iff.mpr q60 q59) :); have q62 := (@Iff.mp _
                    (OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit r' q2)) q58
                    (Classical.byContradiction q61) :); have q65 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr r' q2 false q62 q64 :);
                    have q66 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood OAI.NumberTheory.RankCircuits.Mist.kit q14 true q8 true (OAI.NumberTheory.RankCircuits.Tropic.Op.sub OAI.NumberTheory.RankCircuits.Mist.kit (Real.log r') q4)
                    (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 0)) q25 q65 :); have q67 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus OAI.NumberTheory.RankCircuits.Mist.kit q14 true q8
                    (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 9))) q57 (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                    (Nat.pow 31 0))) q66 :); have q68 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q54 _ q67 :); have q88 := (fun
                    (q74 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit false false q6) =>
                    have q75 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q6 true q74 :); have q82 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ q11 q73 _ _ q75
                    (Classical.byContradiction q81) :); have q85 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q2 q11 true q84 q82 :); have q86 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn r' q2 true q62 q85 :); (@Iff.mp
                    (0 < r') (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true r') q63 h' q86 :) :);
                    have q94 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_nz OAI.NumberTheory.RankCircuits.Mist.kit q6 q9 q11 q73 q88 q93 :); have q95 := (OAI.NumberTheory.RankCircuits.Mist.Rule.log_mul _ _ _ q73 q94 :);
                    have q96 := (OAI.NumberTheory.RankCircuits.Tropic.Step.of_zero OAI.NumberTheory.RankCircuits.Mist.kit q13 false q95 :); have q97 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ _ q8 _ _ _ q43 q96 :);
                    have q101 := (fun (q98 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q2) => have q99 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn r' q2 true q62 q98 :); (@Iff.mp
                    (0 < r') (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true r') q63 h' q99 :) :); have q102 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_lr q2 q11 false q84 q101 :);
                    have q103 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.ofGood _ _ true q8 true _ _ q49 q102 :); have q104 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                    (Nat.pow 31 11)) q97 (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 13))) q103 :); have q105 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _
                    (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 3))) q72 _ q104 :); have q106 := (OAI.NumberTheory.RankCircuits.Tropic.Lin.plus _ _ _ _ _ q68 _ q105 :);
                    have q118 := (fun (q113 : OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true q6) => have q114 := (OAI.NumberTheory.RankCircuits.Tropic.Step.prod_sign _ _ _ q11 q73 _ _ q113
                    (Classical.byContradiction q81) :); have q115 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn q2 q11 true q84 q114 :); have q116 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_nn r' q2 true q62 q115 :);
                    (@Iff.mp (0 < r') (¬OAI.NumberTheory.RankCircuits.Tropic.Good OAI.NumberTheory.RankCircuits.Mist.kit true true r') q63 h' q116 :) :);
                    have q119 := (OAI.NumberTheory.RankCircuits.Mist.Rule.bridge_s q5 q6 false q112 q118 :);
                    (OAI.NumberTheory.RankCircuits.Tropic.Lin.finish OAI.NumberTheory.RankCircuits.Mist.kit q14 true q8 true (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 6))
                       (@OAI.NumberTheory.RankCircuits.Tropic.spot_intro _ _ 6 _ 31 rfl rfl) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                       (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 0)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 1))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 2)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                       (Nat.pow 31 3)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 4))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 2)))))
                       (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.times
                       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 5)) 1) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.times (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                       (Nat.pow 31 2)) 2)))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                       (Nat.pow 31 6)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 7))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 5)))))))
                       (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                       (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 8)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 4)))
                       (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 9))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 7)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 8))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 10))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                       (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 11)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 12)))
                       (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 10))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 13)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 12))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap
                       (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 1))))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                       (Nat.pow 31 9))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 0))))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus
                       (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 3))) (OAI.NumberTheory.RankCircuits.Tropic.Pack.plus (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot
                       (Nat.pow 31 11)) (OAI.NumberTheory.RankCircuits.Tropic.Pack.swap (OAI.NumberTheory.RankCircuits.Tropic.Pack.spot (Nat.pow 31 13)))))) q106 0 (@OAI.NumberTheory.RankCircuits.Tropic.checked _ q14 _ 31 rfl rfl) q119 :)
                  exact Classical.byContradiction q121), rfl⟩

end Disc
end SAV.AV.Params
